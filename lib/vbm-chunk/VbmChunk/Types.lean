module

/-! # Core types for vbm-chunk

Typed refusals, resource limits, validated window/paragraph configurations,
and byte-offset-tracked chunk records.
-/

namespace VbmChunk

@[expose] public section

/-- The library's name, as the registry and the scorecard spell it. -/
def libraryName : String := "vbm-chunk"

/-- Typed refusal returned on invalid configuration or limit violation. -/
inductive Refusal where
  | zeroWindowSize
  | overlapExceedsWindow (windowSize overlap : Nat)
  | zeroMaxParagraphBytes
  | inputExceedsLimit (byteLen maxBytes : Nat)
  deriving Repr, DecidableEq

/-- Resource limits for untrusted inputs. -/
structure Limits where
  maxInputBytes : Nat
  maxChunks : Nat
  deriving Repr, DecidableEq

/-- Default limits: 16 MiB input, 65,536 chunks. -/
def Limits.default : Limits :=
  { maxInputBytes := 16777216, maxChunks := 65536 }

/-- Validated sliding-window configuration with guaranteed positive step. -/
structure WindowConfig where
  windowBytes : Nat
  overlapBytes : Nat
  valid_pos : 0 < windowBytes
  valid_overlap : overlapBytes < windowBytes
  deriving Repr

/-- Step size between consecutive windows; always strictly positive. -/
def WindowConfig.step (cfg : WindowConfig) : Nat :=
  cfg.windowBytes - cfg.overlapBytes

/-- Construct a validated `WindowConfig`, refusing zero window or invalid overlap. -/
def WindowConfig.make (windowBytes overlapBytes : Nat) : Except Refusal WindowConfig :=
  if hPos : 0 < windowBytes then
    if hOv : overlapBytes < windowBytes then
      .ok { windowBytes := windowBytes, overlapBytes := overlapBytes, valid_pos := hPos, valid_overlap := hOv }
    else
      .error (.overlapExceedsWindow windowBytes overlapBytes)
  else
    .error .zeroWindowSize

/-- Validated paragraph-boundary chunking configuration. -/
structure ParagraphConfig where
  maxBytes : Nat
  valid_pos : 0 < maxBytes
  deriving Repr

/-- Construct a validated `ParagraphConfig`, refusing zero `maxBytes`. -/
def ParagraphConfig.make (maxBytes : Nat) : Except Refusal ParagraphConfig :=
  if hPos : 0 < maxBytes then
    .ok { maxBytes := maxBytes, valid_pos := hPos }
  else
    .error .zeroMaxParagraphBytes

/-- A contiguous byte-offset-tracked chunk `[startByte, endByte)`. -/
structure Chunk where
  index : Nat
  startByte : Nat
  endByte : Nat
  text : String
  bounds_valid : startByte ≤ endByte
  deriving Repr

/-- Byte span of a chunk. -/
def Chunk.byteLen (c : Chunk) : Nat :=
  c.endByte - c.startByte

end

end VbmChunk
