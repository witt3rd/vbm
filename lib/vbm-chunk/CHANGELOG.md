# Changelog

## 0.1.0 (unreleased)

- **Paragraph-boundary chunking (`VbmChunk.Paragraph`, `VbmChunkProofs.Paragraph`)**: added `findParagraphEnd`, `nextParagraphStop`, `chunkParagraphBytes`, and `chunkParagraphString` splitting on `\n\n` (`0x0a 0x0a`) within `ParagraphConfig.maxBytes`, with machine-checked proofs of offset bounds, contiguous coverage, lossless reconstruction, and a non-vacuity split witness.
- **Bounded sliding-window chunking (`VbmChunk.Window`, `VbmChunkProofs.Window`)**: added `chunkBytes`, `chunkString`, and `reconstructBytes` with proofs of bounds, progress, coverage, and zero-overlap lossless reconstruction.
- **Core types (`VbmChunk.Types`, `VbmChunkProofs.Ledger`)**: `Refusal`, `Limits`, `WindowConfig`, `ParagraphConfig`, `Chunk`, and the obligation ledger.
