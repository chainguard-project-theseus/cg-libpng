# cg-libpng build entry points. `make help` lists the targets.

HOST_ARCH := $(shell uname -m | sed -e 's/x86_64/amd64/' -e 's/aarch64/arm64/')
ARCH      ?= $(HOST_ARCH)

# LIBDIR and INCLUDEDIR are relative to PREFIX (scripts/install.sh).
PREFIX     ?= /usr/local
LIBDIR     ?= lib
INCLUDEDIR ?= include
CARGO      ?= cargo

FUZZ_TARGET  ?= all
FUZZ_SECONDS ?= 600
NAME         ?= all
CHALLOC_LIB  ?= /usr/lib/libchalloc.so.0

# Each target runs its command through RUN, which is sh -c while NATIVE is
# not empty (the default, NATIVE=1). develop.mk, where it exists, can add
# targets, empty NATIVE, set REMOTE_RUN to the command that runs the
# commands instead, and set RUN_ENV to variable assignments that go before
# the command; it is read here so that its settings come first. Test
# the expanded NATIVE: `ifdef` sees an unexpanded $(if ...) text, which is
# never empty.
-include develop.mk
NATIVE ?= 1
ifneq ($(strip $(NATIVE)),)
  RUN = $(RUN_ENV)sh -c
else
  RUN = $(RUN_ENV)$(or $(REMOTE_RUN),$(error NATIVE is empty, and nothing sets REMOTE_RUN))
endif

# The release staticlib, then libpng16.so.16 linked from it.
BUILD = CARGO="$(CARGO)" sh scripts/build.sh

# ---- .PHONY declarations grouped by category ----

# Core
.PHONY: help run clean

# Build & test
.PHONY: build test smoke sanitize mutate-frees mutate-allocs

# Lint & docs
.PHONY: lint doc

# Conformance & consumers
.PHONY: conformance challoc consumers

# Fuzz
.PHONY: fuzz fuzz-replay fuzz-diff

# Install & packaging
.PHONY: install install-check

# Benchmarks
.PHONY: bench bench-vm

# The optional targets at the end of this file carry their own .PHONY line,
# so that uncommenting a target takes its declaration along.

help: ## list the targets
	@awk -F':.*## ' '/^[a-z-]+:.*## / { printf "  %-16s %s\n", $$1, $$2 }' $(MAKEFILE_LIST)

# ------------------------------------------------------------------- run

# CMD reaches the recipe through the environment, so its quotes stay its own.
export CMD
run: ## one shell command: CMD='...' (escape $ as $$)
	@[ -n "$$CMD" ] || { echo "make run: CMD is empty" >&2; exit 2; }
	$(RUN) "$$CMD"

# ------------------------------------------------------------------- build

build: ## release staticlib + link libpng16.so.16 (scripts/build.sh)
	$(RUN) '$(BUILD)'

# -------------------------------------------------------------------- test

test: ## cargo test over the workspace + C ABI checks (ci/abi.sh)
	$(RUN) '$(BUILD) && $(CARGO) test --locked --workspace && sh ci/abi.sh'

smoke: ## build + C ABI checks only
	$(RUN) '$(BUILD) && sh ci/abi.sh'

sanitize: ## the C ABI smoke test, tests/abi/api.c and tests/abi/callback_types.c under ASan and UBSan (ci/sanitize.sh), after its fixture tests
	$(RUN) 'sh ci/sanitize-test.sh && $(BUILD) && sh ci/sanitize.sh'

# -------------------------------------------------------------------- lint

# The handoff, bootstrap and graduation checks run only where the files
# they read are in the tree: .chainguard/ci, and for the handoff check
# docs/handoff.md.
LINT_CI = $(wildcard .chainguard/ci)
LINT_HANDOFF = $(and $(LINT_CI),$(wildcard docs/handoff.md))

lint: ## rustfmt, clippy -D warnings, rustdoc -D warnings, zone check, unsafe budget, guard and FFI guard checks, core allocation check, the ci/lib.sh helper tests, the handoff, bootstrap and graduation checks where the files they read are present, on-request, ABI check, install link, melange helper and consumers driver fixture tests, the bench harness self-test, the copy-tree.sh tests, shellcheck, the check that every ci/*-test.sh is named in a check's command, the ABI ledger and theorem file checks and the docs scripts' tests
	$(RUN) '$(CARGO) fmt --all --check \
	  && $(CARGO) clippy --locked --workspace --all-targets -- -D warnings \
	  && RUSTDOCFLAGS="-D warnings" $(CARGO) doc --locked --workspace --no-deps \
	  && sh ci/lint-unsafe.sh \
	  && sh ci/unsafe-budget-test.sh \
	  && sh ci/unsafe-budget.sh \
	  && sh ci/lint-guard.sh \
	  && sh ci/lint-ffi-guard.sh \
	  && sh ci/lint-core-alloc.sh \
	  && sh ci/lib-test.sh \
	  $(if $(LINT_HANDOFF),&& sh ci/check-handoff.sh) \
	  $(if $(LINT_CI),&& sh ci/bootstrap-check.sh) \
	  $(if $(LINT_CI),&& sh ci/graduation.sh) \
	  && sh ci/on-request-test.sh \
	  && sh ci/abi-test.sh \
	  && sh ci/install-test.sh \
	  && sh ci/melange-test.sh \
	  && sh ci/consumers-test.sh \
	  && sh ci/bench.sh --suite consumers --selftest \
	  && sh ci/bench.sh --suite rows --selftest \
	  && sh ci/bench.sh --suite unkchunks --selftest \
	  && sh ci/bench-vm.sh --selftest \
	  && sh ci/copy-tree-check.sh \
	  $(LINT_EXTRA) \
	  && sh ci/shellcheck.sh \
	  && sh ci/self-tests-named.sh \
	  && sh scripts/abi-ledger.sh --check \
	  && sh scripts/theorems.sh --check \
	  && sh scripts/docs-test.sh'

doc: ## cargo doc with -D warnings (RUSTDOCFLAGS, as the rustdoc check)
	$(RUN) 'RUSTDOCFLAGS="-D warnings" $(CARGO) doc --locked --workspace --no-deps'

# -------------------------------------------------------------- conformance

conformance: ## upstream conformance tests against the ratchet; ARGS=--update drops fixed entries
	$(RUN) 'sh ci/conformance.sh $(ARGS)'

mutate-frees: ## switch each free off in turn; every test run must fail but the accepted survivors (slow: a build per site)
	$(RUN) 'sh ci/mutate-memory.sh'

mutate-allocs: ## leak one block at each allocation in turn; same rule (slow: a build per site)
	$(RUN) 'sh ci/mutate-memory.sh --allocs'

challoc: ## abi and conformance with challoc preloaded; installs challoc with apk when CHALLOC_LIB (default /usr/lib/libchalloc.so.0) is missing
	$(RUN) '{ [ -e "$(CHALLOC_LIB)" ] || apk add challoc; } && sh scripts/build.sh && CHALLOC_LIB="$(CHALLOC_LIB)" sh ci/challoc.sh'

# ---------------------------------------------------------------- consumers

consumers: ## consumer test suites: NAME=<consumer> (default all)
	$(RUN) 'sh ci/consumers.sh $(NAME)'

# -------------------------------------------------------------------- fuzz

fuzz: ## fuzzing: FUZZ_TARGET=<target> (default all) for FUZZ_SECONDS (600)
	$(RUN) 'sh ci/fuzz.sh run $(FUZZ_TARGET) $(FUZZ_SECONDS)'

fuzz-replay: ## replay all fuzz regression files
	$(RUN) 'sh ci/fuzz.sh replay'

fuzz-diff: ## differential fuzzing against upstream for FUZZ_SECONDS (600; fuzz/diff/README.md)
	$(RUN) 'sh ci/fuzz.sh diff $(FUZZ_SECONDS)'

# ------------------------------------------------------------------- bench

# The suite NAME names; NAME's default (all, for `make consumers`) names none.
BENCH_SUITE = $(filter-out all,$(NAME))

bench: ## benchmarks against upstream (ci/bench.sh): NAME=<suite> (consumers), ARGS; results in target/remote-out
	$(RUN) 'sh ci/bench.sh $(if $(BENCH_SUITE),--suite $(BENCH_SUITE)) $(ARGS)'

# bench-vm: the reportable run, on a c4a and a c4 spot VM in PROJECT
# (ci/bench-vm.sh); results in target/vm-out/<run>/. Runs on this machine.
bench-vm: ## reportable benchmarks on GCE c4a and c4 spot VMs (ci/bench-vm.sh): PROJECT (required), NAME=<suite> (consumers), ARGS
	sh ci/bench-vm.sh --project "$(PROJECT)" --suite "$(or $(BENCH_SUITE),consumers)" -- $(ARGS)

# ----------------------------------------------------------------- install

# install: build, then write upstream's file set under DESTDIR at PREFIX
# (scripts/install.sh). DESTDIR has no default.
INSTALL_ARGS = --prefix $(PREFIX) --libdir $(LIBDIR) --includedir $(INCLUDEDIR)
install: ## install under DESTDIR + PREFIX (LIBDIR, INCLUDEDIR relative to PREFIX)
ifneq ($(strip $(NATIVE)),)
	DESTDIR="$(DESTDIR)" sh scripts/install.sh $(INSTALL_ARGS)
else
	$(RUN) 'DESTDIR="$(DESTDIR)" sh scripts/install.sh $(INSTALL_ARGS)'
endif

install-check: ## verify the install produces upstream's file set
	$(RUN) 'sh ci/install-check.sh'

# ----------------------------------------------------------------- melange

# melange runs only as the on-request CI check (ci/melange.sh), so there is
# no target for it here.

# ------------------------------------------------------------------- clean

clean: ## remove build artifacts
	$(CARGO) clean

# ------------------------------------------------------------------ proofs

# The proof targets every proved port shares, from the proved-port kit
# (proved-port.mk, installed by the theseus-proved-port package under
# PROVED_PORT_HOME; verus/README.md, "Counter"): verus, verus-proofs,
# verus-count, verus-count-test, verus-headers, kani, kani-list,
# kani-regular and verify (every target VERIFY_TARGETS lists, by default
# verus kani, which a package build runs).
# Unlike the targets above they run
# where make is invoked, not through RUN, as the verus checks run them. A
# local run passes VERUS_BASE=none; the verus checks pass the base
# revision.
#
# Verus checks zone S, the core, where the first proofs go (verus/README.md);
# the counter counts both shipped crates (verus/count.toml).
VERUS_CRATES = cg-libpng-core
KANI_CRATES  ?= $(VERUS_CRATES)
# The proved-port kit, from the theseus-proved-port package.
# PROVED_PORT_VERSION is the kit release, which the theseus-proved-port
# pins in .chainguard/ci/verus.yaml and .chainguard/ci/env/dev.yaml name
# too; the kit targets fail on any other install. Where the package is not
# installed, the kit targets fail with the message below, and every other
# target still runs; point PROVED_PORT_HOME at a root laid out as
# /usr/share/proved-port (make/, templates/ and KIT) and VERUS_COUNT at a
# counter built from the kit at that tag to run them (verus/README.md,
# "Counter").
PROVED_PORT_VERSION = 0.4.13
PROVED_PORT_HOME ?= /usr/share/proved-port
ifneq ($(wildcard $(PROVED_PORT_HOME)/make/proved-port.mk),)
include $(PROVED_PORT_HOME)/make/proved-port.mk
else
PROVED_PORT_TARGETS = verus verus-proofs verus-count verus-count-test verus-headers kani kani-list kani-regular verify
.PHONY: $(PROVED_PORT_TARGETS)
$(PROVED_PORT_TARGETS):
	@echo "$@: no proved-port kit at $(PROVED_PORT_HOME): install theseus-proved-port~$(PROVED_PORT_VERSION), or set PROVED_PORT_HOME to a kit install root (make/, templates/ and KIT, as the package lays out /usr/share/proved-port)" >&2; exit 1
endif

# ------------------------------------------------------ optional targets
# Uncomment these when your project uses them, each with its .PHONY line:
# without it, a directory named after the target makes the target "up to
# date", and make runs nothing and exits 0.

# The miri checks are opt-in (.chainguard/ci/miri.yaml says how to turn
# them on, with ci/miri.sh from the kit's templates).
# .PHONY: miri
# miri: ## Miri UB detection over cg-libpng-capi's tests (ci/miri.sh)
# 	$(RUN) 'sh ci/miri.sh'
