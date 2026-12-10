module

public import VbmChunk.Types

/-! # Paragraph-boundary chunking

Partitions a `ByteArray` or UTF-8 `String` on paragraph boundaries (`\n\n`, byte `0x0a 0x0a`),
falling back to bounded slices of size at most `cfg.maxBytes` when a paragraph exceeds `cfg.maxBytes`.
Every chunk records its exact `[startByte, endByte)` byte range with `startByte < endByte ≤ bytes.size`,
`endByte - startByte ≤ cfg.maxBytes`, contiguous coverage of `[0, bytes.size)`, and lossless reconstruction.
-/

namespace VbmChunk

@[expose] public section

/-- Scan forward from `pos` up to `limit` (with `limit ≤ bytes.size`) for the end of the next
paragraph boundary (`0x0a 0x0a`). If `bytes[i] = 0x0a` and `bytes[i+1] = 0x0a` with `i + 2 ≤ limit`,
returns `some (i + 2)` (so the separator is included at the end of the chunk, preserving lossless
contiguity). Otherwise returns `none`. -/
def findParagraphEnd (bytes : ByteArray) (pos limit : Nat) : Option Nat :=
  if h : pos + 1 < limit ∧ pos + 1 < bytes.size then
    if bytes[pos] == 0x0a && bytes[pos + 1] == 0x0a then
      some (pos + 2)
    else
      findParagraphEnd bytes (pos + 1) limit
  else
    none
termination_by limit - pos
decreasing_by
  omega

/-- Choose the end byte offset for a paragraph chunk starting at `start` (with `start < bytes.size`),
bounded by `limit = min bytes.size (start + cfg.maxBytes)`.
If a `\n\n` boundary ends within `(start, limit]`, splits there; otherwise takes `limit`. -/
def nextParagraphStop (bytes : ByteArray) (cfg : ParagraphConfig) (start : Nat) : Nat :=
  let limit := min bytes.size (start + cfg.maxBytes)
  match findParagraphEnd bytes start limit with
  | some pEnd => if start < pEnd ∧ pEnd ≤ limit then pEnd else limit
  | none => limit

theorem nextParagraphStop_gt (bytes : ByteArray) (cfg : ParagraphConfig) (start : Nat)
    (hStart : start < bytes.size) :
    start < nextParagraphStop bytes cfg start := by
  unfold nextParagraphStop
  dsimp only
  split
  · split
    · exact ‹start < _ ∧ _›.1
    · exact Nat.lt_min.mpr ⟨hStart, Nat.lt_add_of_pos_right cfg.valid_pos⟩
  · exact Nat.lt_min.mpr ⟨hStart, Nat.lt_add_of_pos_right cfg.valid_pos⟩

/-- Recursive helper for `chunkParagraphBytes` starting at `start` with chunk index `idx`. -/
def chunkParagraphBytesAux (bytes : ByteArray) (cfg : ParagraphConfig) (start idx : Nat) :
    List Chunk :=
  if hStart : start < bytes.size then
    let stop := nextParagraphStop bytes cfg start
    let hBounds : start ≤ stop := Nat.le_of_lt (nextParagraphStop_gt bytes cfg start hStart)
    let slice := bytes.extract start stop
    let chunk : Chunk :=
      { index := idx
      , startByte := start
      , endByte := stop
      , text := String.fromUTF8! slice
      , bounds_valid := hBounds }
    chunk :: chunkParagraphBytesAux bytes cfg stop (idx + 1)
  else
    []
termination_by bytes.size - start
decreasing_by
  have := nextParagraphStop_gt bytes cfg start hStart
  omega

/-- Partition a `ByteArray` into bounded paragraph-boundary chunks.
Returns `.error (.inputExceedsLimit bytes.size limits.maxInputBytes)` if the input exceeds `limits.maxInputBytes`. -/
def chunkParagraphBytes (bytes : ByteArray) (cfg : ParagraphConfig)
    (limits : Limits := Limits.default) : Except Refusal (List Chunk) :=
  if bytes.size ≤ limits.maxInputBytes then
    .ok (chunkParagraphBytesAux bytes cfg 0 0)
  else
    .error (.inputExceedsLimit bytes.size limits.maxInputBytes)

/-- Partition a UTF-8 `String` into bounded paragraph-boundary chunks. -/
def chunkParagraphString (s : String) (cfg : ParagraphConfig)
    (limits : Limits := Limits.default) : Except Refusal (List Chunk) :=
  chunkParagraphBytes s.toUTF8 cfg limits

end

end VbmChunk
