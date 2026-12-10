# vbm-chunk: specification

Status: written BEFORE implementation (hub guideline: spec first).

## Purpose
Lossless, byte-offset-verified text and paragraph chunking with bounded windows.

## Core first
`VbmChunk` imports Lean's `Init` only (enforced by Tier 1). It uses `ByteArray`, `String`, `Nat`, `List`, and `Except`.

## Conventions
- All definitions live in namespace `VbmChunk`.
- Every operation is total; invalid parameters return `Except.error Refusal` (never panic, never silently clamp invalid bounds).
- Byte offsets are 0-based `Nat` indices into the UTF-8 byte sequence of the input text (`text.toUTF8`).
- Every produced `Chunk` records its exact `[startByte, endByte)` byte range alongside its slice `text`.
- Lossless reconstruction: concatenating the `text` (or byte slices) of all chunks in order, taking overlap into account or with zero overlap, reconstructs the input text without loss.

## Types

### `Refusal`
```lean
inductive Refusal where
  | zeroWindowSize
  | overlapExceedsWindow (windowSize overlap : Nat)
  | zeroMaxParagraphBytes
  | inputExceedsLimit (byteLen maxBytes : Nat)
```
Typed refusal for invalid chunking configurations or inputs exceeding configured limits.

### `Limits`
```lean
structure Limits where
  maxInputBytes : Nat -- default 16777216 (16 MiB)
  maxChunks : Nat     -- default 65536
```
`Limits.default` provides bounded resource limits for untrusted inputs.

### `WindowConfig`
```lean
structure WindowConfig where
  windowBytes : Nat
  overlapBytes : Nat
  valid_pos : 0 < windowBytes
  valid_overlap : overlapBytes < windowBytes
```
Validates at construction via `WindowConfig.make (windowBytes overlapBytes : Nat) : Except Refusal WindowConfig`. The step size `windowBytes - overlapBytes` is strictly positive (`0 < step`), guaranteeing termination and non-empty progress.

### `ParagraphConfig`
```lean
structure ParagraphConfig where
  maxBytes : Nat
  valid_pos : 0 < maxBytes
```
Validates at construction via `ParagraphConfig.make (maxBytes : Nat) : Except Refusal ParagraphConfig`.

### `Chunk`
```lean
structure Chunk where
  index : Nat
  startByte : Nat
  endByte : Nat
  text : String
  bounds_valid : startByte ≤ endByte
```
Represents one contiguous chunk `[startByte, endByte)` with its 0-based `index` and `text`.

## Planned Modules & Properties to Prove

1. **Core Types (`VbmChunk.Types`)**:
   - `WindowConfig.make` refuses `windowBytes = 0` with `.zeroWindowSize` and `overlapBytes ≥ windowBytes` with `.overlapExceedsWindow`.
   - `WindowConfig.step` (`windowBytes - overlapBytes`) is strictly positive (`0 < cfg.step`).
   - `ParagraphConfig.make` refuses `maxBytes = 0` with `.zeroMaxParagraphBytes`.
   - `Chunk` carries `startByte ≤ endByte`; `Chunk.byteLen = endByte - startByte`.

2. **Bounded Window Chunking (`VbmChunk.Window`, `VbmChunkProofs.Window`)**:
   - Partitioning a byte array / UTF-8 string into windows of at most `windowBytes` with step `windowBytes - overlapBytes`.
   - Every chunk satisfies `endByte ≤ inputByteLen` and `0 < endByte - startByte` (for non-empty input).
   - Non-empty progress: consecutive chunks strictly advance `startByte` by `step > 0`.
   - Lossless reconstruction: when `overlapBytes = 0`, concatenating chunk slices equals the input bytes; in general, the union of `[startByte, endByte)` covers `[0, inputByteLen)`.

3. **Paragraph-Boundary Chunking (`VbmChunk.Paragraph`, `VbmChunkProofs.Paragraph`)**:
   - Splits on paragraph boundaries (`\n\n`) while respecting `maxBytes` (falling back to bounded window splits when a single paragraph exceeds `maxBytes`).
   - Every chunk satisfies `0 ≤ startByte ≤ endByte ≤ inputByteLen` and `endByte - startByte ≤ maxBytes`.
   - Lossless coverage: adjacent chunks are contiguous (`c_{i}.endByte = c_{i+1}.startByte`), starting at `0` and ending at `inputByteLen`, so concatenating all chunk slices reconstructs the input bytes.
