module

public import VbmChunk.Types
public import VbmChunk.Window
public import VbmChunk.Paragraph
import VbmChunkProofs.Window
import VbmChunkProofs.Paragraph

/-! # Non-vacuity witnesses for `VbmChunkProofs`

Concrete examples showing the hypotheses of the conditional theorems are satisfiable:
* `WindowConfig.make_overlap_ge`, `WindowConfig.step_pos`, `ParagraphConfig.make_zero`
* `chunkBytes_exceeds_limit`, `chunkBytes_chunk_props`, `chunkBytes_adjacent_progress`,
  `chunkBytes_covers`, `chunkBytes_reconstruct_lossless`
* `chunkParagraphBytes_exceeds_limit`, `chunkParagraphBytes_chunk_props`,
  `chunkParagraphBytes_contiguous`, `chunkParagraphBytes_reconstruct_lossless`
-/

namespace VbmChunk

@[expose] public section

/-! ### Config & refusal witnesses -/

example :
    (0 : Nat) < 4 ∧ (4 : Nat) ≤ 4 ∧
    WindowConfig.make 4 4 = .error (.overlapExceedsWindow 4 4) := by
  exact ⟨by decide, by decide, rfl⟩

example :
    WindowConfig.make 0 0 = .error .zeroWindowSize ∧
    ParagraphConfig.make 0 = .error .zeroMaxParagraphBytes :=
  ⟨rfl, rfl⟩

/-! ### Window chunking witnesses -/

example :
    let cfg : WindowConfig := ⟨4, 2, by decide, by decide⟩
    let limits : Limits := { maxInputBytes := 2, maxChunks := 10 }
    let bytes : ByteArray := ⟨#[1, 2, 3]⟩
    limits.maxInputBytes < bytes.size ∧
    chunkBytes bytes cfg limits = .error (.inputExceedsLimit 3 2) := by
  dsimp only
  exact ⟨by decide, chunkBytes_exceeds_limit ⟨#[1, 2, 3]⟩ ⟨4, 2, by decide, by decide⟩
    { maxInputBytes := 2, maxChunks := 10 } (by decide)⟩

example :
    ∃ cfg : WindowConfig, ∃ bytes : ByteArray, ∃ chunks : List Chunk,
      chunkBytes bytes cfg = .ok chunks ∧
      (∀ c ∈ chunks, c.startByte < c.endByte ∧ c.endByte ≤ bytes.size ∧ c.endByte - c.startByte ≤ cfg.windowBytes) ∧
      (∀ p, p < bytes.size → ∃ c ∈ chunks, c.startByte ≤ p ∧ p < c.endByte) ∧
      reconstructBytes bytes chunks = bytes := by
  obtain ⟨cfg, bytes, chunks, _, _, hOk, _, hRec⟩ := chunkBytes_lossless_witness
  exact ⟨cfg, bytes, chunks, hOk,
    fun c hc => chunkBytes_chunk_props bytes cfg Limits.default chunks hOk c hc,
    fun p hp => chunkBytes_covers bytes cfg Limits.default chunks hOk p hp,
    hRec⟩

example :
    ∃ cfg : WindowConfig, ∃ bytes : ByteArray, ∃ chunks : List Chunk,
      chunkBytes bytes cfg = .ok chunks ∧
      chunks.length = 3 ∧
      0 < cfg.step := by
  obtain ⟨cfg, bytes, chunks, _, _, hOk, hLen⟩ := chunkBytes_overlap_witness
  exact ⟨cfg, bytes, chunks, hOk, hLen, Nat.sub_pos_of_lt cfg.valid_overlap⟩

/-! ### Paragraph chunking witnesses -/

example :
    let cfg : ParagraphConfig := ⟨4, by decide⟩
    let limits : Limits := { maxInputBytes := 2, maxChunks := 10 }
    let bytes : ByteArray := ⟨#[1, 2, 3]⟩
    limits.maxInputBytes < bytes.size ∧
    chunkParagraphBytes bytes cfg limits = .error (.inputExceedsLimit 3 2) := by
  dsimp only
  exact ⟨by decide, chunkParagraphBytes_exceeds_limit ⟨#[1, 2, 3]⟩ ⟨4, by decide⟩
    { maxInputBytes := 2, maxChunks := 10 } (by decide)⟩

example :
    ∃ cfg : ParagraphConfig, ∃ bytes : ByteArray, ∃ chunks : List Chunk,
      chunkParagraphBytes bytes cfg = .ok chunks ∧
      chunks.length = 2 ∧
      (∀ c ∈ chunks, c.startByte < c.endByte ∧ c.endByte ≤ bytes.size ∧ c.endByte - c.startByte ≤ cfg.maxBytes) ∧
      reconstructBytes bytes chunks = bytes := by
  obtain ⟨cfg, bytes, chunks, _, _, hOk, hLen, hRec⟩ := chunkParagraphBytes_split_witness
  exact ⟨cfg, bytes, chunks, hOk, hLen,
    fun c hc => chunkParagraphBytes_chunk_props bytes cfg Limits.default chunks hOk c hc,
    hRec⟩

end

end VbmChunk
