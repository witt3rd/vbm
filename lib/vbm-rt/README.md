# vbm-rt
vbm-rt: the freestanding runtime shim of the VBM family (allocator, `mem*` replacements, Lean runtime stubs; WebAssembly and native) and the ABI description tools (C header generator and ABI consistency checker); vendored by pinned signed tag.

## Contents
- `scripts/rt/runtime/rt.c` and `scripts/rt/runtime/include/`: freestanding C/WASM runtime shim (`-ffreestanding -nostdlib -nostdlibinc`), parameterised via `VBM_RT_SYM(name)` (default `vbm_rt_<name>`) and `VBM_RT_ARENA_BYTES`.
- `scripts/abi/gen_header.py`: generates a freestanding + hosted C header from a `*.abi.json` description (`--out`, `--check`).
- `scripts/abi/check_abi.py`: verifies that a C header and its `*.abi.json` agree (`--selftest` verifies negative mutants fail).

## Tests
- `tests/test_mem.sh`: byte-for-byte `memcpy`, `memmove`, `memset`, `memcmp` against libc.
- `tests/test_rt.sh`: freestanding native + `wasm32` zero-warning builds and allocator/Lean object lifecycle smoke check.
- `tests/test_abi.sh`: header generation, `--check` drift detection, freestanding/hosted C compile, and `check_abi.py --selftest` against `vbm-sse` and `vbm-json`.
