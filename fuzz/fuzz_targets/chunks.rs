#![no_main]

use cg_libpng_core::chunk::{self, CHUNK_OVERHEAD, FrameError, MAX_CHUNK_LEN, SIGNATURE};
use libfuzzer_sys::fuzz_target;

// Any bytes must give a clean sequence of chunks ending in an error or the
// end of the input, and the chunks must account for bytes of the input.
fuzz_target!(|data: &[u8]| {
    let Ok(iter) = chunk::chunks(data) else {
        assert!(!data.starts_with(&SIGNATURE));
        return;
    };
    assert!(data.starts_with(&SIGNATURE));

    let mut consumed = SIGNATURE.len();
    let mut ended_on_error = false;
    for item in iter {
        assert!(!ended_on_error, "an item after an error");
        match item {
            Ok(c) => {
                assert!(c.data.len() <= MAX_CHUNK_LEN as usize);
                consumed += CHUNK_OVERHEAD + c.data.len();
                assert!(consumed <= data.len(), "chunks cover more than the input");
                // The chunk reports the type and CRC bytes it was read from.
                let start = consumed - CHUNK_OVERHEAD - c.data.len();
                assert_eq!(c.kind[..], data[start + 4..start + 8]);
                let stored = u32::from_be_bytes(data[consumed - 4..consumed].try_into().unwrap());
                let crc = chunk::crc32_update(chunk::crc32_update(0, &c.kind), c.data);
                assert_eq!(c.crc_ok, crc == stored);
            }
            Err(e) => {
                assert!(matches!(
                    e,
                    FrameError::Truncated | FrameError::LengthTooLarge | FrameError::BadType
                ));
                ended_on_error = true;
            }
        }
    }
    // Without an error the chunks cover the whole input.
    assert!(ended_on_error || consumed == data.len());
});
