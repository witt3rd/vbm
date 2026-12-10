# vbm-chunk

Lossless, byte-offset-verified text and paragraph chunking with bounded windows, written in Lean 4 (`Init` only).

> **Status: incubating (pre-release).** Nothing is published to a package registry; build from source or vendor from the `vbm` family repository.

## What it provides

- **Validated configurations (`VbmChunk.Types`)**:
  - `WindowConfig.make windowBytes overlapBytes`: refuses `0` window size or `overlapBytes ≥ windowBytes`, guaranteeing `0 < cfg.step`.
  - `ParagraphConfig.make maxBytes`: refuses `0` max paragraph bytes.
  - `Limits.default`: bounded `maxInputBytes` (16 MiB) and `maxChunks` (65,536).
- **Bounded sliding-window chunking (`VbmChunk.Window`)**:
  - `chunkBytes` / `chunkString`: partitions inputs into `Chunk`s `[startByte, endByte)` with `endByte - startByte ≤ windowBytes`, strictly advancing by `step > 0`, covering `[0, inputByteLen)`, and losslessly reconstructing the input via `reconstructBytes` when `overlapBytes = 0`.
- **Paragraph-boundary chunking (`VbmChunk.Paragraph`)**:
  - `chunkParagraphBytes` / `chunkParagraphString`: splits on `\n\n` (`0x0a 0x0a`) when a boundary falls within `maxBytes`, falling back to `maxBytes` slices otherwise, with contiguous `[startByte, endByte)` coverage (`c1.endByte = c2.startByte`) and lossless reconstruction (`reconstructBytes`).

## What is proved

Every claim in [`docs/proof-ledger.md`](docs/proof-ledger.md) is machine-checked by Lean's kernel with zero `sorry`, zero `axiom`, and zero `unsafe`:

- Configuration refusals and positivity (`WindowConfig.step_pos`, `ParagraphConfig.make_zero`).
- Window chunk bounds, non-empty progress, full byte coverage, and zero-overlap lossless reconstruction.
- Paragraph chunk bounds (`0 < endByte - startByte ≤ maxBytes`), contiguous coverage (`c1.endByte = c2.startByte`), and lossless reconstruction.

What stays trusted (toolchain, `lake`, `mise`, `python3`) is listed in [`docs/trust-ledger.md`](docs/trust-ledger.md).

## Build and test

```sh
mise exec -- scripts/tier1.sh
```

Tier 1 runs forbidden-constructs scan, import isolation (`VbmChunk` imports `Init` and itself only), zero-warning `lake build`, axiom audit, trust-ledger check, kernel recheck, and obligation-ledger verification.

## License

Apache-2.0. See [`LICENSE`](LICENSE) and [`NOTICE`](NOTICE).
