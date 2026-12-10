import VbmChunk.Types
import VbmChunkProofs.Window
import VbmChunkProofs.Paragraph
import LandLedger

/-! # Core type proofs & obligation ledger for vbm-chunk -/

namespace VbmChunk

theorem libraryName_nonempty : libraryName ≠ "" := by
  decide

theorem WindowConfig.step_pos (cfg : WindowConfig) : 0 < cfg.step := by
  unfold WindowConfig.step
  exact Nat.sub_pos_of_lt cfg.valid_overlap

theorem WindowConfig.make_zero :
    WindowConfig.make 0 0 = .error .zeroWindowSize := by
  rfl

theorem WindowConfig.make_overlap_ge {w o : Nat} (hw : 0 < w) (ho : w ≤ o) :
    WindowConfig.make w o = .error (.overlapExceedsWindow w o) := by
  unfold WindowConfig.make
  have hnot : ¬ (o < w) := Nat.not_lt.mpr ho
  simp [hw, hnot]

theorem WindowConfig.make_ok_witness :
    ∃ cfg : WindowConfig, WindowConfig.make 64 16 = .ok cfg ∧ cfg.step = 48 := by
  refine ⟨⟨64, 16, by decide, by decide⟩, rfl, rfl⟩

theorem ParagraphConfig.make_zero :
    ParagraphConfig.make 0 = .error .zeroMaxParagraphBytes := by
  rfl

theorem ParagraphConfig.make_ok_witness :
    ∃ cfg : ParagraphConfig, ParagraphConfig.make 256 = .ok cfg ∧ cfg.maxBytes = 256 := by
  refine ⟨⟨256, by decide⟩, rfl, rfl⟩

theorem Limits.default_values :
    Limits.default.maxInputBytes = 16777216 ∧ Limits.default.maxChunks = 65536 := by
  exact ⟨rfl, rfl⟩

theorem Chunk.byteLen_add (c : Chunk) : c.startByte + c.byteLen = c.endByte := by
  unfold Chunk.byteLen
  exact Nat.add_sub_of_le c.bounds_valid

end VbmChunk

open Land.Ledger

def ledger : List Obligation := [
  O "the-library-has-a-name" (.proved [``VbmChunk.libraryName_nonempty]),
  O "window-config-step-pos" (.proved [``VbmChunk.WindowConfig.step_pos, ``VbmChunk.WindowConfig.make_ok_witness]),
  O "window-config-refusals" (.proved [``VbmChunk.WindowConfig.make_zero, ``VbmChunk.WindowConfig.make_overlap_ge]),
  O "paragraph-config-valid" (.proved [``VbmChunk.ParagraphConfig.make_zero, ``VbmChunk.ParagraphConfig.make_ok_witness]),
  O "limits-default-values" (.proved [``VbmChunk.Limits.default_values]),
  O "chunk-byteLen-exact" (.proved [``VbmChunk.Chunk.byteLen_add]),
  O "window-chunk-bounds" (.proved [``VbmChunk.chunkBytes_empty, ``VbmChunk.chunkBytes_exceeds_limit, ``VbmChunk.chunkBytes_chunk_props]),
  O "window-nonempty-progress" (.proved [``VbmChunk.chunkBytes_adjacent_progress, ``VbmChunk.chunkBytes_overlap_witness]),
  O "window-byte-coverage" (.proved [``VbmChunk.chunkBytes_covers]),
  O "window-lossless-reconstruction" (.proved [``VbmChunk.chunkBytes_reconstruct_lossless, ``VbmChunk.chunkBytes_lossless_witness]),
  O "paragraph-chunk-bounds" (.proved [``VbmChunk.chunkParagraphBytes_empty, ``VbmChunk.chunkParagraphBytes_exceeds_limit, ``VbmChunk.chunkParagraphBytes_chunk_props]),
  O "paragraph-contiguous-coverage" (.proved [``VbmChunk.chunkParagraphBytes_contiguous]),
  O "paragraph-lossless-reconstruction" (.proved [``VbmChunk.chunkParagraphBytes_reconstruct_lossless, ``VbmChunk.chunkParagraphBytes_split_witness])
]
