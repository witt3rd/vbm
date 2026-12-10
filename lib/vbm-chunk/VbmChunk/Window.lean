module

public import VbmChunk.Types

/-! # Bounded sliding-window chunking

Partitions a `ByteArray` or UTF-8 `String` into bounded `Chunk`s `[startByte, endByte)`
with `endByte - startByte ≤ cfg.windowBytes` and step `cfg.step = cfg.windowBytes - cfg.overlapBytes > 0`.
-/

namespace VbmChunk

@[expose] public section

/-- Recursive helper for `chunkBytes` starting at byte offset `start` with chunk index `idx`. -/
def chunkBytesAux (bytes : ByteArray) (cfg : WindowConfig) (start idx : Nat)
    (hStep : 0 < cfg.step) : List Chunk :=
  if hStart : start < bytes.size then
    let stop := min bytes.size (start + cfg.windowBytes)
    let hBounds : start ≤ stop := Nat.le_min.mpr ⟨Nat.le_of_lt hStart, Nat.le_add_right start cfg.windowBytes⟩
    let slice := bytes.extract start stop
    let chunk : Chunk :=
      { index := idx
      , startByte := start
      , endByte := stop
      , text := String.fromUTF8! slice
      , bounds_valid := hBounds }
    let nextStart := start + cfg.step
    if _hNext : nextStart < bytes.size then
      chunk :: chunkBytesAux bytes cfg nextStart (idx + 1) hStep
    else
      [chunk]
  else
    []
termination_by bytes.size - start
decreasing_by
  have : start + cfg.step > start := Nat.lt_add_of_pos_right hStep
  omega

/-- Partition a `ByteArray` into bounded sliding-window chunks.
Returns `.error (.inputExceedsLimit bytes.size limits.maxInputBytes)` if the input exceeds `limits.maxInputBytes`. -/
def chunkBytes (bytes : ByteArray) (cfg : WindowConfig)
    (limits : Limits := Limits.default) : Except Refusal (List Chunk) :=
  if bytes.size ≤ limits.maxInputBytes then
    let hStep : 0 < cfg.step := Nat.sub_pos_of_lt cfg.valid_overlap
    .ok (chunkBytesAux bytes cfg 0 0 hStep)
  else
    .error (.inputExceedsLimit bytes.size limits.maxInputBytes)

/-- Partition a UTF-8 `String` into bounded sliding-window chunks. -/
def chunkString (s : String) (cfg : WindowConfig)
    (limits : Limits := Limits.default) : Except Refusal (List Chunk) :=
  chunkBytes s.toUTF8 cfg limits

/-- Reconstruct a `ByteArray` by concatenating the byte slices `[c.startByte, c.endByte)` of each chunk. -/
def reconstructBytes (bytes : ByteArray) (chunks : List Chunk) : ByteArray :=
  chunks.foldl (fun acc c => acc ++ bytes.extract c.startByte c.endByte) ByteArray.empty

end

end VbmChunk
