# The trust ledger

What `vbm-mcp` relies on without proof: the facilities outside this library that every proof and every run assumes. `vbm-mcp` is pure Lean (`Init` + `LeanJson` + `VbmJsonrpc` + `LeanSse` only): it has no C and no foreign function of its own.

### T01. The Lean toolchain and build pins
- **What:** the Lean compiler and kernel, the runtime (`lean.h`, `libleanrt`), and the bundled clang and ld.lld, pinned by `lean-toolchain` and `mise.toml`; `lakefile.lean` drives the build.
- **Enters:** `lean-toolchain`, `mise.toml`, `lakefile.lean`; the kernel checks every proof and the compiler builds the library and vector checker.
- **Assumes:** the kernel is sound and the compiler is faithful: no written contract beyond Lean's own documentation.
- **Test:** the axiom gate (`.land/tool/bin/land-lean axiom`) and `lake build` re-check every proof; `vectors/Main.lean` exercises the compiled client profile.
- **Owner:** the owner
- **Plan:** accept, because the kernel, compiler, and runtime are part of the pinned Lean release.
- **Covers:** `file:lean-toolchain` `file:mise.toml` `file:lakefile.lean` `lean-compiler` `lean-runtime` `clang-lld`

### T02. The process tools
- **What:** `lake` builds the library and proofs; `python3` runs the trust-ledger checker.
- **Enters:** `scripts/tier1.sh`, `lakefile.lean`.
- **Assumes:** each behaves as documented; no written contract.
- **Test:** none beyond the tools' own checks; a wrong build fails the proofs.
- **Owner:** the owner
- **Plan:** accept, because they run only in the build/gate process and not in any library artifact.
- **Covers:** `tool:lake` `tool:python3`
