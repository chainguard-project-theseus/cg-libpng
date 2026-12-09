//! A byte string of bounded length that lives where it is declared: the core
//! allocates nothing (design 5.5), so what upstream builds on the stack stays
//! on the stack here.
//!
//! Verified (verus/theorems/FX1.md): every method keeps the length at or
//! below `N`, writes only inside the buffer, and changes the bytes exactly
//! as its contract says; a byte past `N` is dropped, never written.

use std::ops::Deref;
use vstd::prelude::*;

verus! {

/// Up to `N` bytes. Pushing past `N` drops the byte: every user sizes `N`
/// for the longest value it can build.
#[derive(Clone, Copy, Debug)]
pub struct Fixed<const N: usize> {
    buf: [u8; N],
    len: usize,
}

impl<const N: usize> Fixed<N> {
    /// The length never passes the buffer: true of every `Fixed`, which each
    /// method takes as given and Verus checks at each field write.
    #[verifier::type_invariant]
    closed spec fn inv(&self) -> bool {
        self.len <= N
    }

    /// The bytes held.
    pub closed spec fn view(&self) -> Seq<u8> {
        self.buf@.subrange(0, self.len as int)
    }

    pub const fn new() -> (r: Self)
        ensures
            r@ == Seq::<u8>::empty(),
    {
        let r = Fixed { buf: [0;N], len: 0 };
        proof {
            assert(r@ =~= Seq::<u8>::empty());
        }
        r
    }

    /// The bytes of `bytes`, cut at `N`.
    pub fn of(bytes: &[u8]) -> (r: Self)
        ensures
            r@ == bytes@.subrange(0, if bytes@.len() <= N { bytes@.len() as int } else { N as int }),
    {
        let mut f = Self::new();
        f.extend_from_slice(bytes);
        proof {
            assert(Seq::<u8>::empty() + bytes@.subrange(
                0,
                if bytes@.len() <= N { bytes@.len() as int } else { N as int },
            ) =~= bytes@.subrange(
                0,
                if bytes@.len() <= N { bytes@.len() as int } else { N as int },
            ));
        }
        f
    }

    /// The number of bytes held.
    pub fn len(&self) -> (r: usize)
        ensures
            r == self@.len(),
            r <= N,
    {
        proof {
            use_type_invariant(self);
        }
        self.len
    }

    /// Whether nothing is held.
    pub fn is_empty(&self) -> (r: bool)
        ensures
            r == (self@.len() == 0),
    {
        proof {
            use_type_invariant(self);
        }
        self.len == 0
    }

    /// Appends `b`, or drops it when `N` bytes are held.
    pub fn push(&mut self, b: u8)
        ensures
            final(self)@ == if old(self)@.len() < N {
                old(self)@.push(b)
            } else {
                old(self)@
            },
    {
        proof {
            use_type_invariant(&*self);
        }
        if self.len < N {
            let at = self.len;
            self.buf[at] = b;
            self.len = at + 1;
            proof {
                assert(self@ =~= old(self)@.push(b));
            }
        }
    }

    /// Removes and returns the last byte.
    pub fn pop(&mut self) -> (r: Option<u8>)
        ensures
            old(self)@.len() == 0 ==> r is None && final(self)@ == old(self)@,
            old(self)@.len() > 0 ==> r == Some(old(self)@.last()) && final(self)@
                == old(self)@.drop_last(),
    {
        proof {
            use_type_invariant(&*self);
        }
        if self.len == 0 {
            return None;
        }
        self.len -= 1;
        proof {
            assert(self@ =~= old(self)@.drop_last());
        }
        Some(self.buf[self.len])
    }

    /// Appends as many bytes of `bytes` as fit.
    pub fn extend_from_slice(&mut self, bytes: &[u8])
        ensures
            final(self)@ == old(self)@ + bytes@.subrange(
                0,
                if bytes@.len() <= N - old(self)@.len() {
                    bytes@.len() as int
                } else {
                    N - old(self)@.len()
                },
            ),
    {
        proof {
            use_type_invariant(&*self);
        }
        let room = N - self.len;
        let n = if bytes.len() <= room {
            bytes.len()
        } else {
            room
        };
        let start = self.len;
        let mut i: usize = 0;
        while i < n
            invariant
                start == old(self).len,
                n <= bytes@.len(),
                start + n <= N,
                i <= n,
                self.len == start + i,
                self@ == old(self)@ + bytes@.subrange(0, i as int),
            decreases n - i,
        {
            let ghost before = self.buf@;
            self.buf[start + i] = bytes[i];
            self.len = start + i + 1;
            proof {
                assert(self.buf@ == before.update(start + i, bytes@[i as int]));
                assert forall|k: int| 0 <= k < start + i + 1 implies #[trigger] self.buf@[k] == (
                old(self)@ + bytes@.subrange(0, i + 1))[k] by {
                    if k < start + i {
                        assert(before[k] == (old(self)@ + bytes@.subrange(0, i as int))[k]);
                    }
                }
                assert(self@ =~= old(self)@ + bytes@.subrange(0, i + 1));
            }
            i += 1;
        }
    }

    /// Keeps the first `len` bytes, or all of them when fewer are held.
    pub fn truncate(&mut self, len: usize)
        ensures
            final(self)@ == old(self)@.subrange(
                0,
                if len < old(self)@.len() { len as int } else { old(self)@.len() as int },
            ),
    {
        proof {
            use_type_invariant(&*self);
        }
        if len < self.len {
            self.len = len;
        }
        proof {
            assert(self@ =~= old(self)@.subrange(
                0,
                if len < old(self)@.len() { len as int } else { old(self)@.len() as int },
            ));
        }
    }

    /// The bytes held.
    pub fn as_slice(&self) -> (r: &[u8])
        ensures
            r@ == self@,
    {
        proof {
            use_type_invariant(self);
        }
        vstd::slice::slice_subrange(self.buf.as_slice(), 0, self.len)
    }
}

impl<const N: usize> Default for Fixed<N> {
    fn default() -> (r: Self)
        ensures
            r@ == Seq::<u8>::empty(),
    {
        Self::new()
    }
}

impl<const N: usize> Deref for Fixed<N> {
    type Target = [u8];

    fn deref(&self) -> (r: &[u8])
        ensures
            r@ == self@,
    {
        self.as_slice()
    }
}

impl<const N: usize> PartialEq for Fixed<N> {
    fn eq(&self, other: &Self) -> (r: bool)
        ensures
            r == (self@ == other@),
    {
        proof {
            use_type_invariant(self);
            use_type_invariant(other);
        }
        let a = self.as_slice();
        let b = other.as_slice();
        if a.len() != b.len() {
            return false;
        }
        let mut i: usize = 0;
        while i < a.len()
            invariant
                a@ == self@,
                b@ == other@,
                a@.len() == b@.len(),
                i <= a@.len(),
                forall|k: int| 0 <= k < i ==> a@[k] == b@[k],
            decreases a@.len() - i,
        {
            if a[i] != b[i] {
                return false;
            }
            i += 1;
        }
        proof {
            assert(self@ =~= other@);
        }
        true
    }
}

#[cfg(verus_keep_ghost)]
impl<const N: usize> vstd::std_specs::cmp::PartialEqSpecImpl for Fixed<N> {
    open spec fn obeys_eq_spec() -> bool {
        true
    }

    open spec fn eq_spec(&self, other: &Self) -> bool {
        self@ == other@
    }
}

impl<const N: usize> Eq for Fixed<N> {}

/// Up to `N` values of a `Copy` type, in the order pushed. Pushing past `N`
/// drops the value: every user sizes `N` for the most it can push.
#[derive(Copy, Debug, PartialEq, Eq)]
pub struct Few<T: Copy, const N: usize> {
    items: [Option<T>; N],
    len: usize,
}

impl<T: Copy, const N: usize> Default for Few<T, N> {
    fn default() -> (r: Self)
        ensures
            r@ == Seq::<T>::empty(),
    {
        Self::new()
    }
}

impl<T: Copy, const N: usize> Clone for Few<T, N> {
    fn clone(&self) -> (r: Self)
        ensures
            r == *self,
    {
        *self
    }
}

impl<T: Copy, const N: usize> Few<T, N> {
    /// The first `len` slots hold values.
    #[verifier::type_invariant]
    closed spec fn inv(&self) -> bool {
        self.len <= N && forall|i: int| 0 <= i < self.len ==> self.items@[i] is Some
    }

    /// The values held, in order.
    pub closed spec fn view(&self) -> Seq<T> {
        Seq::new(self.len as nat, |i: int| self.items@[i]->Some_0)
    }

    pub const fn new() -> (r: Self)
        ensures
            r@ == Seq::<T>::empty(),
    {
        let r = Few { items: [None;N], len: 0 };
        proof {
            assert(r@ =~= Seq::<T>::empty());
        }
        r
    }

    /// Appends `t` and returns true, or returns false and changes nothing
    /// when `N` values are held.
    pub fn push(&mut self, t: T) -> (r: bool)
        ensures
            r == (old(self)@.len() < N),
            final(self)@ == if r {
                old(self)@.push(t)
            } else {
                old(self)@
            },
    {
        proof {
            use_type_invariant(&*self);
        }
        if self.len < N {
            let at = self.len;
            self.items[at] = Some(t);
            self.len = at + 1;
            proof {
                assert(self@ =~= old(self)@.push(t));
            }
            true
        } else {
            false
        }
    }

    /// The number of values held.
    pub fn len(&self) -> (r: usize)
        ensures
            r == self@.len(),
            r <= N,
    {
        proof {
            use_type_invariant(self);
        }
        self.len
    }

    /// Whether nothing is held.
    pub fn is_empty(&self) -> (r: bool)
        ensures
            r == (self@.len() == 0),
    {
        self.len == 0
    }

    /// The value at `i`.
    pub fn get(&self, i: usize) -> (r: &T)
        requires
            i < self@.len(),
        ensures
            *r == self@[i as int],
    {
        proof {
            use_type_invariant(self);
        }
        match &self.items[i] {
            Some(t) => t,
            None => vstd::pervasive::unreached(),
        }
    }
}

} // verus!

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn it_holds_what_fits_and_drops_the_rest() {
        let mut f = Fixed::<4>::new();
        for b in b"abcdef" {
            f.push(*b);
        }
        assert_eq!(&*f, b"abcd");
        assert_eq!(f.pop(), Some(b'd'));
        f.extend_from_slice(b"xyz");
        assert_eq!(&*f, b"abcx");
        f.truncate(1);
        assert_eq!(&*f, b"a");
        assert_eq!(Fixed::<2>::of(b"hello").len(), 2);
        assert_eq!(Fixed::<3>::new().pop(), None);
    }

    #[test]
    fn a_few_holds_what_fits_in_order() {
        let mut f = Few::<u32, 2>::new();
        assert!(f.is_empty());
        assert!(f.push(7));
        assert!(f.push(9));
        assert!(!f.push(11));
        assert_eq!((f.len(), *f.get(0), *f.get(1)), (2, 7, 9));
    }
}
