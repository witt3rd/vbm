module

public import VbmChunk.Paragraph
public import VbmChunk.Window

/-! # Proofs for paragraph-boundary chunking

Proves empty/limit refusal, per-chunk offset bounds (`startByte < endByte ≤ bytes.size`
and `endByte - startByte ≤ cfg.maxBytes`), contiguous coverage (`c1.endByte = c2.startByte`),
and lossless reconstruction (`reconstructBytes bytes chunks = bytes`).
-/

namespace VbmChunk

private theorem byteArray_extract_append_extract (a : ByteArray) (i j k : Nat)
    (hij : i ≤ j) (hjk : j ≤ k) (hk : k ≤ a.size) :
    a.extract i j ++ a.extract j k = a.extract i k := by
  apply ByteArray.ext
  rw [ByteArray.data_append]
  apply Array.ext
  · simp; omega
  · intro idx h1 h2
    rw [Array.getElem_append h1]
    have h2' : idx < (a.extract i k).size := h2
    change (if h' : idx < (a.extract i j).size then (a.extract i j)[idx]
      else (a.extract j k)[idx - (a.extract i j).size]'(by simp at h1 h' ⊢; omega)) = (a.extract i k)[idx]
    rw [ByteArray.getElem_extract h2']
    split
    · rename_i hlt
      rw [ByteArray.getElem_extract hlt]
    · rename_i hge
      have hlt' : idx - (a.extract i j).size < (a.extract j k).size := by
        simp at h1 hge ⊢; omega
      rw [ByteArray.getElem_extract hlt']
      congr 1
      simp at hge ⊢; omega

private theorem byteArray_extract_zero_size (a : ByteArray) :
    a.extract 0 a.size = a := by
  apply ByteArray.ext
  apply Array.ext
  · simp
  · intro idx h1 h2
    have h1' : idx < (a.extract 0 a.size).size := h1
    change (a.extract 0 a.size)[idx] = a[idx]
    rw [ByteArray.getElem_extract h1']
    simp

private theorem byteArray_append_empty (a : ByteArray) :
    ByteArray.empty ++ a = a := by
  apply ByteArray.ext
  rw [ByteArray.data_append]
  have hemp : ByteArray.empty.data = #[] := rfl
  rw [hemp]
  simp

private theorem byteArray_append_assoc (a b c : ByteArray) :
    (a ++ b) ++ c = a ++ (b ++ c) := by
  apply ByteArray.ext
  simp [ByteArray.data_append, Array.append_assoc]

@[expose] public section

/-- `nextParagraphStop` always stays within `[start + 1, min bytes.size (start + cfg.maxBytes)]`
when `start < bytes.size`. -/
theorem nextParagraphStop_bounds (bytes : ByteArray) (cfg : ParagraphConfig) (start : Nat)
    (hStart : start < bytes.size) :
    start < nextParagraphStop bytes cfg start ∧
    nextParagraphStop bytes cfg start ≤ bytes.size ∧
    nextParagraphStop bytes cfg start - start ≤ cfg.maxBytes := by
  have hGt := nextParagraphStop_gt bytes cfg start hStart
  have hLe : nextParagraphStop bytes cfg start ≤ min bytes.size (start + cfg.maxBytes) := by
    unfold nextParagraphStop
    dsimp only
    split
    · split
      · exact ‹start < _ ∧ _›.2
      · exact Nat.le_refl _
    · exact Nat.le_refl _
  have h1 : nextParagraphStop bytes cfg start ≤ bytes.size :=
    Nat.le_trans hLe (Nat.min_le_left _ _)
  have h2 : nextParagraphStop bytes cfg start ≤ start + cfg.maxBytes :=
    Nat.le_trans hLe (Nat.min_le_right _ _)
  exact ⟨hGt, h1, by omega⟩

/-- Empty input produces no paragraph chunks. -/
theorem chunkParagraphBytesAux_empty (bytes : ByteArray) (cfg : ParagraphConfig) (start idx : Nat)
    (hEmpty : bytes.size = 0) :
    chunkParagraphBytesAux bytes cfg start idx = [] := by
  unfold chunkParagraphBytesAux
  have hnot : ¬ (start < bytes.size) := by omega
  simp [hnot]

/-- `chunkParagraphBytes` on `ByteArray.empty` succeeds with `[]`. -/
theorem chunkParagraphBytes_empty (cfg : ParagraphConfig) (limits : Limits := Limits.default) :
    chunkParagraphBytes ByteArray.empty cfg limits = .ok [] := by
  unfold chunkParagraphBytes
  have hle : ByteArray.empty.size ≤ limits.maxInputBytes := Nat.zero_le _
  split
  · congr 1
    exact chunkParagraphBytesAux_empty ByteArray.empty cfg 0 0 rfl
  · contradiction

/-- `chunkParagraphBytes` refuses inputs larger than `limits.maxInputBytes`. -/
theorem chunkParagraphBytes_exceeds_limit (bytes : ByteArray) (cfg : ParagraphConfig) (limits : Limits)
    (hExceeds : limits.maxInputBytes < bytes.size) :
    chunkParagraphBytes bytes cfg limits = .error (.inputExceedsLimit bytes.size limits.maxInputBytes) := by
  unfold chunkParagraphBytes
  have hnot : ¬ (bytes.size ≤ limits.maxInputBytes) := Nat.not_le.mpr hExceeds
  split
  · contradiction
  · rfl

/-- Every chunk produced by `chunkParagraphBytesAux` is non-empty, within `bytes.size`,
bounded by `cfg.maxBytes`, and starts at or after `start`. -/
theorem chunkParagraphBytesAux_chunk_props (bytes : ByteArray) (cfg : ParagraphConfig)
    (start idx : Nat) (c : Chunk)
    (hc : c ∈ chunkParagraphBytesAux bytes cfg start idx) :
    start ≤ c.startByte ∧
    c.startByte < c.endByte ∧
    c.endByte ≤ bytes.size ∧
    c.endByte - c.startByte ≤ cfg.maxBytes := by
  unfold chunkParagraphBytesAux at hc
  split at hc
  · rename_i hStart
    dsimp only at hc
    simp only [List.mem_cons] at hc
    have hb := nextParagraphStop_bounds bytes cfg start hStart
    rcases hc with rfl | hTail
    · exact ⟨Nat.le_refl _, hb.1, hb.2.1, hb.2.2⟩
    · have ih := chunkParagraphBytesAux_chunk_props bytes cfg
        (nextParagraphStop bytes cfg start) (idx + 1) c hTail
      exact ⟨Nat.le_trans (Nat.le_of_lt hb.1) ih.1, ih.2⟩
  · simp at hc
termination_by bytes.size - start
decreasing_by
  have := nextParagraphStop_gt bytes cfg start ‹start < bytes.size›
  omega

/-- Every chunk produced by `chunkParagraphBytes` is non-empty, within `bytes.size`,
and bounded by `cfg.maxBytes`. -/
theorem chunkParagraphBytes_chunk_props (bytes : ByteArray) (cfg : ParagraphConfig)
    (limits : Limits) (chunks : List Chunk)
    (hOk : chunkParagraphBytes bytes cfg limits = .ok chunks)
    (c : Chunk) (hc : c ∈ chunks) :
    c.startByte < c.endByte ∧
    c.endByte ≤ bytes.size ∧
    c.endByte - c.startByte ≤ cfg.maxBytes := by
  unfold chunkParagraphBytes at hOk
  split at hOk
  · simp only [Except.ok.injEq] at hOk
    subst hOk
    exact (chunkParagraphBytesAux_chunk_props bytes cfg 0 0 c hc).2
  · simp at hOk

/-- Helper: when `start < bytes.size`, the head of `chunkParagraphBytesAux` has
`startByte = start`, `endByte = nextParagraphStop bytes cfg start`, and `index = idx`. -/
theorem chunkParagraphBytesAux_head (bytes : ByteArray) (cfg : ParagraphConfig)
    (start idx : Nat) (hStart : start < bytes.size) :
    ∃ c rest, chunkParagraphBytesAux bytes cfg start idx = c :: rest ∧
      c.startByte = start ∧ c.endByte = nextParagraphStop bytes cfg start ∧ c.index = idx := by
  unfold chunkParagraphBytesAux
  split
  · exact ⟨_, _, rfl, rfl, rfl, rfl⟩
  · contradiction

/-- Adjacent chunks in `chunkParagraphBytesAux` are contiguous (`c1.endByte = c2.startByte`),
strictly advancing, and increment `index` by `1`. -/
theorem chunkParagraphBytesAux_contiguous (bytes : ByteArray) (cfg : ParagraphConfig)
    (start idx : Nat) (pre suf : List Chunk) (c1 c2 : Chunk)
    (hEq : chunkParagraphBytesAux bytes cfg start idx = pre ++ c1 :: c2 :: suf) :
    c1.endByte = c2.startByte ∧
    c1.startByte < c2.startByte ∧
    c2.index = c1.index + 1 := by
  unfold chunkParagraphBytesAux at hEq
  split at hEq
  · rename_i hStart
    dsimp only at hEq
    cases pre with
    | nil =>
      simp only [List.nil_append, List.cons.injEq] at hEq
      obtain ⟨rfl, hTail⟩ := hEq
      have hNext : nextParagraphStop bytes cfg start < bytes.size := by
        by_cases hLt : nextParagraphStop bytes cfg start < bytes.size
        · exact hLt
        · have hNil : chunkParagraphBytesAux bytes cfg (nextParagraphStop bytes cfg start) (idx + 1) = [] := by
            unfold chunkParagraphBytesAux
            simp [hLt]
          rw [hNil] at hTail
          simp at hTail
      obtain ⟨hd, rest, hHd, hStart2, _, hIdx2⟩ :=
        chunkParagraphBytesAux_head bytes cfg (nextParagraphStop bytes cfg start) (idx + 1) hNext
      rw [hHd] at hTail
      simp only [List.cons.injEq] at hTail
      obtain ⟨rfl, _⟩ := hTail
      have hGt := nextParagraphStop_gt bytes cfg start hStart
      exact ⟨hStart2.symm, by dsimp; omega, hIdx2⟩
    | cons p ps =>
      simp only [List.cons_append, List.cons.injEq] at hEq
      exact chunkParagraphBytesAux_contiguous bytes cfg
        (nextParagraphStop bytes cfg start) (idx + 1) ps suf c1 c2 hEq.2
  · cases pre with
    | nil => simp at hEq
    | cons p ps => simp at hEq
termination_by bytes.size - start
decreasing_by
  have := nextParagraphStop_gt bytes cfg start ‹start < bytes.size›
  omega

/-- Adjacent chunks in `chunkParagraphBytes` are contiguous (`c1.endByte = c2.startByte`). -/
theorem chunkParagraphBytes_contiguous (bytes : ByteArray) (cfg : ParagraphConfig)
    (limits : Limits) (chunks : List Chunk)
    (hOk : chunkParagraphBytes bytes cfg limits = .ok chunks)
    (pre suf : List Chunk) (c1 c2 : Chunk) (hEq : chunks = pre ++ c1 :: c2 :: suf) :
    c1.endByte = c2.startByte ∧
    c1.startByte < c2.startByte ∧
    c2.index = c1.index + 1 := by
  unfold chunkParagraphBytes at hOk
  split at hOk
  · simp only [Except.ok.injEq] at hOk
    subst hOk
    exact chunkParagraphBytesAux_contiguous bytes cfg 0 0 pre suf c1 c2 hEq
  · simp at hOk

/-- Foldl-reconstruction invariant for `chunkParagraphBytesAux`. -/
theorem chunkParagraphBytesAux_foldl_reconstruct (bytes : ByteArray) (cfg : ParagraphConfig)
    (start idx : Nat) (hStartLe : start ≤ bytes.size) (acc : ByteArray) :
    (chunkParagraphBytesAux bytes cfg start idx).foldl
      (fun a c => a ++ bytes.extract c.startByte c.endByte) acc =
    acc ++ bytes.extract start bytes.size := by
  unfold chunkParagraphBytesAux
  split
  · rename_i hStart
    dsimp only
    rw [List.foldl_cons]
    have hb := nextParagraphStop_bounds bytes cfg start hStart
    rw [chunkParagraphBytesAux_foldl_reconstruct bytes cfg
      (nextParagraphStop bytes cfg start) (idx + 1) hb.2.1]
    rw [byteArray_append_assoc]
    congr 1
    exact byteArray_extract_append_extract bytes start
      (nextParagraphStop bytes cfg start) bytes.size
      (Nat.le_of_lt hb.1) hb.2.1 (Nat.le_refl _)
  · rename_i hNoStart
    rw [List.foldl_nil]
    have hEq : start = bytes.size := by omega
    subst hEq
    apply ByteArray.ext
    rw [ByteArray.data_append]
    apply Array.ext
    · simp
    · intro i h1 h2
      have h1' : i < (acc.data ++ (bytes.extract bytes.size bytes.size).data).size := h2
      rw [Array.getElem_append h1']
      have hlt : i < acc.data.size := h1
      split
      · rfl
      · contradiction
termination_by bytes.size - start
decreasing_by
  have := nextParagraphStop_gt bytes cfg start ‹start < bytes.size›
  omega

/-- Lossless reconstruction: when `chunkParagraphBytes` succeeds,
`reconstructBytes bytes chunks = bytes`. -/
theorem chunkParagraphBytes_reconstruct_lossless (bytes : ByteArray) (cfg : ParagraphConfig)
    (limits : Limits) (chunks : List Chunk)
    (hOk : chunkParagraphBytes bytes cfg limits = .ok chunks) :
    reconstructBytes bytes chunks = bytes := by
  unfold chunkParagraphBytes at hOk
  split at hOk
  · simp only [Except.ok.injEq] at hOk
    subst hOk
    unfold reconstructBytes
    rw [chunkParagraphBytesAux_foldl_reconstruct bytes cfg 0 0 (Nat.zero_le _) ByteArray.empty]
    rw [byteArray_append_empty, byteArray_extract_zero_size]
  · simp at hOk

private theorem chunkParagraphBytesAux_length_cons (bytes : ByteArray) (cfg : ParagraphConfig)
    (start idx : Nat) (hStart : start < bytes.size) :
    (chunkParagraphBytesAux bytes cfg start idx).length =
      1 + (chunkParagraphBytesAux bytes cfg (nextParagraphStop bytes cfg start) (idx + 1)).length := by
  rw [chunkParagraphBytesAux.eq_def]
  simp only [hStart, ↓reduceDIte, List.length_cons]
  omega

/-- Non-vacuity witness: paragraph-boundary chunking of a 6-byte `"ab\n\ncd"` input with `maxBytes = 10`
splits on `0x0a 0x0a` into 2 contiguous chunks and reconstructs the input losslessly. -/
theorem chunkParagraphBytes_split_witness :
    ∃ cfg : ParagraphConfig, ∃ bytes : ByteArray, ∃ chunks : List Chunk,
      ParagraphConfig.make 10 = .ok cfg ∧
      bytes.size = 6 ∧
      chunkParagraphBytes bytes cfg = .ok chunks ∧
      chunks.length = 2 ∧
      reconstructBytes bytes chunks = bytes := by
  let cfg : ParagraphConfig := ⟨10, by decide⟩
  let bytes : ByteArray := ⟨#[0x61, 0x62, 0x0a, 0x0a, 0x63, 0x64]⟩
  let chunks := chunkParagraphBytesAux bytes cfg 0 0
  have hOk : chunkParagraphBytes bytes cfg = .ok chunks := by
    unfold chunkParagraphBytes
    have hle : bytes.size ≤ Limits.default.maxInputBytes := by decide
    split
    · rfl
    · contradiction
  have hf2 : findParagraphEnd bytes 2 6 = some 4 := by
    rw [findParagraphEnd.eq_def]
    simp [bytes]
    exact ⟨by decide, fun h => False.elim (h rfl rfl)⟩
  have hf1 : findParagraphEnd bytes 1 6 = some 4 := by
    rw [findParagraphEnd.eq_def]
    simp [bytes, hf2]
    exact ⟨by decide, fun h => by cases h⟩
  have hf0 : findParagraphEnd bytes 0 6 = some 4 := by
    rw [findParagraphEnd.eq_def]
    simp [bytes, hf1]
    exact ⟨by decide, fun h => by cases h⟩
  have hStop0 : nextParagraphStop bytes cfg 0 = 4 := by
    unfold nextParagraphStop
    dsimp only
    have hmin : min bytes.size (0 + cfg.maxBytes) = 6 := by decide
    rw [hmin, hf0]
    decide
  have hf5 : findParagraphEnd bytes 5 6 = none := by
    rw [findParagraphEnd.eq_def]
    simp [bytes]
  have hf4 : findParagraphEnd bytes 4 6 = none := by
    rw [findParagraphEnd.eq_def]
    simp [bytes, hf5]
    exact fun _ h => by cases h
  have hStop4 : nextParagraphStop bytes cfg 4 = 6 := by
    unfold nextParagraphStop
    dsimp only
    have hmin : min bytes.size (4 + cfg.maxBytes) = 6 := by decide
    rw [hmin, hf4]
  have hLen : chunks.length = 2 := by
    dsimp only [chunks]
    rw [chunkParagraphBytesAux_length_cons bytes cfg 0 0 (by decide), hStop0]
    rw [chunkParagraphBytesAux_length_cons bytes cfg 4 1 (by decide), hStop4]
    rw [chunkParagraphBytesAux.eq_def]
    have h6 : ¬ (6 < bytes.size) := by decide
    simp [h6]
  refine ⟨cfg, bytes, chunks, rfl, rfl, hOk, hLen, ?_⟩
  exact chunkParagraphBytes_reconstruct_lossless bytes cfg Limits.default chunks hOk

end

end VbmChunk
