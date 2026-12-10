module

public import VbmChunk.Window

/-! # Proofs for bounded sliding-window chunking

Proves boundedness, non-empty chunk progress, byte-range coverage,
and lossless reconstruction when `overlapBytes = 0`.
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

/-- Empty input produces no chunks. -/
theorem chunkBytesAux_empty (bytes : ByteArray) (cfg : WindowConfig) (start idx : Nat)
    (hStep : 0 < cfg.step) (hEmpty : bytes.size = 0) :
    chunkBytesAux bytes cfg start idx hStep = [] := by
  unfold chunkBytesAux
  have hnot : ¬ (start < bytes.size) := by omega
  simp [hnot]

/-- `chunkBytes` on `ByteArray.empty` succeeds with `[]`. -/
theorem chunkBytes_empty (cfg : WindowConfig) (limits : Limits := Limits.default) :
    chunkBytes ByteArray.empty cfg limits = .ok [] := by
  unfold chunkBytes
  have hle : ByteArray.empty.size ≤ limits.maxInputBytes := Nat.zero_le _
  split
  · dsimp only
    congr 1
    exact chunkBytesAux_empty ByteArray.empty cfg 0 0 _ rfl
  · contradiction

/-- `chunkBytes` refuses inputs larger than `limits.maxInputBytes`. -/
theorem chunkBytes_exceeds_limit (bytes : ByteArray) (cfg : WindowConfig) (limits : Limits)
    (hExceeds : limits.maxInputBytes < bytes.size) :
    chunkBytes bytes cfg limits = .error (.inputExceedsLimit bytes.size limits.maxInputBytes) := by
  unfold chunkBytes
  have hnot : ¬ (bytes.size ≤ limits.maxInputBytes) := Nat.not_le.mpr hExceeds
  split
  · contradiction
  · rfl

/-- Every chunk produced by `chunkBytesAux` is non-empty, within `bytes.size`,
bounded by `cfg.windowBytes`, and starts at or after `start`. -/
theorem chunkBytesAux_chunk_props (bytes : ByteArray) (cfg : WindowConfig) (start idx : Nat)
    (hStep : 0 < cfg.step) (c : Chunk)
    (hc : c ∈ chunkBytesAux bytes cfg start idx hStep) :
    start ≤ c.startByte ∧
    c.startByte < c.endByte ∧
    c.endByte ≤ bytes.size ∧
    c.endByte - c.startByte ≤ cfg.windowBytes ∧
    c.endByte = min bytes.size (c.startByte + cfg.windowBytes) := by
  unfold chunkBytesAux at hc
  split at hc
  · rename_i hStart
    dsimp only at hc
    split at hc
    · simp only [List.mem_cons] at hc
      rcases hc with rfl | hTail
      · refine ⟨Nat.le_refl _, ?_, Nat.min_le_left _ _, ?_, rfl⟩
        · exact Nat.lt_min.mpr ⟨hStart, Nat.lt_add_of_pos_right cfg.valid_pos⟩
        · have hle : min bytes.size (start + cfg.windowBytes) ≤ start + cfg.windowBytes :=
            Nat.min_le_right _ _
          change min bytes.size (start + cfg.windowBytes) - start ≤ cfg.windowBytes
          omega
      · have ih := chunkBytesAux_chunk_props bytes cfg (start + cfg.step) (idx + 1) hStep c hTail
        omega
    · simp only [List.mem_singleton] at hc
      subst hc
      refine ⟨Nat.le_refl _, ?_, Nat.min_le_left _ _, ?_, rfl⟩
      · exact Nat.lt_min.mpr ⟨hStart, Nat.lt_add_of_pos_right cfg.valid_pos⟩
      · have hle : min bytes.size (start + cfg.windowBytes) ≤ start + cfg.windowBytes :=
          Nat.min_le_right _ _
        change min bytes.size (start + cfg.windowBytes) - start ≤ cfg.windowBytes
        omega
  · simp at hc
termination_by bytes.size - start
decreasing_by
  have : start + cfg.step > start := Nat.lt_add_of_pos_right hStep
  omega

/-- Every chunk produced by `chunkBytes` is non-empty, within `bytes.size`,
and bounded by `cfg.windowBytes`. -/
theorem chunkBytes_chunk_props (bytes : ByteArray) (cfg : WindowConfig) (limits : Limits)
    (chunks : List Chunk) (hOk : chunkBytes bytes cfg limits = .ok chunks)
    (c : Chunk) (hc : c ∈ chunks) :
    c.startByte < c.endByte ∧
    c.endByte ≤ bytes.size ∧
    c.endByte - c.startByte ≤ cfg.windowBytes := by
  unfold chunkBytes at hOk
  split at hOk
  · simp only [Except.ok.injEq] at hOk
    subst hOk
    have hp := chunkBytesAux_chunk_props bytes cfg 0 0 (Nat.sub_pos_of_lt cfg.valid_overlap) c hc
    exact ⟨hp.2.1, hp.2.2.1, hp.2.2.2.1⟩
  · simp at hOk

/-- Helper: when `start < bytes.size`, the head of `chunkBytesAux` has `startByte = start` and `index = idx`. -/
theorem chunkBytesAux_head (bytes : ByteArray) (cfg : WindowConfig) (start idx : Nat)
    (hStep : 0 < cfg.step) (hStart : start < bytes.size) :
    ∃ c rest, chunkBytesAux bytes cfg start idx hStep = c :: rest ∧
      c.startByte = start ∧ c.index = idx := by
  unfold chunkBytesAux
  split
  · dsimp only
    split
    · exact ⟨_, _, rfl, rfl, rfl⟩
    · exact ⟨_, _, rfl, rfl, rfl⟩
  · contradiction

/-- Adjacent chunks in `chunkBytesAux` strictly advance `startByte` by `cfg.step > 0`
and increment `index` by `1`. -/
theorem chunkBytesAux_adjacent_progress (bytes : ByteArray) (cfg : WindowConfig)
    (start idx : Nat) (hStep : 0 < cfg.step)
    (pre suf : List Chunk) (c1 c2 : Chunk)
    (hEq : chunkBytesAux bytes cfg start idx hStep = pre ++ c1 :: c2 :: suf) :
    c2.startByte = c1.startByte + cfg.step ∧
    c1.startByte < c2.startByte ∧
    c2.index = c1.index + 1 := by
  unfold chunkBytesAux at hEq
  split at hEq
  · rename_i hStart
    dsimp only at hEq
    split at hEq
    · rename_i hNext
      cases pre with
      | nil =>
        simp only [List.nil_append, List.cons.injEq] at hEq
        obtain ⟨rfl, hTail⟩ := hEq
        obtain ⟨hd, rest, hHd, hStart2, hIdx2⟩ :=
          chunkBytesAux_head bytes cfg (start + cfg.step) (idx + 1) hStep hNext
        rw [hHd] at hTail
        simp only [List.cons.injEq] at hTail
        obtain ⟨rfl, _⟩ := hTail
        exact ⟨hStart2, by dsimp; omega, hIdx2⟩
      | cons p ps =>
        simp only [List.cons_append, List.cons.injEq] at hEq
        exact chunkBytesAux_adjacent_progress bytes cfg (start + cfg.step) (idx + 1) hStep ps suf c1 c2 hEq.2
    · cases pre with
      | nil => simp at hEq
      | cons p ps => simp at hEq
  · cases pre with
    | nil => simp at hEq
    | cons p ps => simp at hEq
termination_by bytes.size - start
decreasing_by
  have : start + cfg.step > start := Nat.lt_add_of_pos_right hStep
  omega

/-- Adjacent chunks in `chunkBytes` strictly advance `startByte` by `cfg.step > 0`. -/
theorem chunkBytes_adjacent_progress (bytes : ByteArray) (cfg : WindowConfig) (limits : Limits)
    (chunks : List Chunk) (hOk : chunkBytes bytes cfg limits = .ok chunks)
    (pre suf : List Chunk) (c1 c2 : Chunk) (hEq : chunks = pre ++ c1 :: c2 :: suf) :
    c2.startByte = c1.startByte + cfg.step ∧
    c1.startByte < c2.startByte ∧
    c2.index = c1.index + 1 := by
  unfold chunkBytes at hOk
  split at hOk
  · simp only [Except.ok.injEq] at hOk
    subst hOk
    exact chunkBytesAux_adjacent_progress bytes cfg 0 0
      (Nat.sub_pos_of_lt cfg.valid_overlap) pre suf c1 c2 hEq
  · simp at hOk

/-- Every byte offset `p` with `start ≤ p < bytes.size` is covered by at least one chunk. -/
theorem chunkBytesAux_covers (bytes : ByteArray) (cfg : WindowConfig) (start idx : Nat)
    (hStep : 0 < cfg.step) (p : Nat) (hpLo : start ≤ p) (hpHi : p < bytes.size) :
    ∃ c ∈ chunkBytesAux bytes cfg start idx hStep, c.startByte ≤ p ∧ p < c.endByte := by
  unfold chunkBytesAux
  have hStart : start < bytes.size := Nat.lt_of_le_of_lt hpLo hpHi
  split
  · dsimp only
    split
    · rename_i hNext
      by_cases hpWin : p < start + cfg.windowBytes
      · refine ⟨_, List.mem_cons_self, hpLo, ?_⟩
        exact Nat.lt_min.mpr ⟨hpHi, hpWin⟩
      · have hpNext : start + cfg.step ≤ p := by
          have hle : cfg.step ≤ cfg.windowBytes := Nat.sub_le _ _
          omega
        obtain ⟨c, hcMem, hcLo, hcHi⟩ :=
          chunkBytesAux_covers bytes cfg (start + cfg.step) (idx + 1) hStep p hpNext hpHi
        exact ⟨c, List.mem_cons_of_mem _ hcMem, hcLo, hcHi⟩
    · rename_i hNoNext
      have hpWin : p < start + cfg.windowBytes := by
        have hle : cfg.step ≤ cfg.windowBytes := Nat.sub_le _ _
        omega
      refine ⟨_, List.mem_singleton.mpr rfl, hpLo, ?_⟩
      exact Nat.lt_min.mpr ⟨hpHi, hpWin⟩
  · contradiction
termination_by bytes.size - start
decreasing_by
  have : start + cfg.step > start := Nat.lt_add_of_pos_right hStep
  omega

/-- Every byte offset `p < bytes.size` is covered by at least one chunk in `chunkBytes`. -/
theorem chunkBytes_covers (bytes : ByteArray) (cfg : WindowConfig) (limits : Limits)
    (chunks : List Chunk) (hOk : chunkBytes bytes cfg limits = .ok chunks)
    (p : Nat) (hp : p < bytes.size) :
    ∃ c ∈ chunks, c.startByte ≤ p ∧ p < c.endByte := by
  unfold chunkBytes at hOk
  split at hOk
  · simp only [Except.ok.injEq] at hOk
    subst hOk
    exact chunkBytesAux_covers bytes cfg 0 0 (Nat.sub_pos_of_lt cfg.valid_overlap) p (Nat.zero_le p) hp
  · simp at hOk

/-- Foldl-reconstruction invariant for `chunkBytesAux` when `cfg.overlapBytes = 0`. -/
theorem chunkBytesAux_foldl_reconstruct (bytes : ByteArray) (cfg : WindowConfig)
    (hZeroOv : cfg.overlapBytes = 0) (start idx : Nat) (hStep : 0 < cfg.step)
    (hStartLe : start ≤ bytes.size) (acc : ByteArray) :
    (chunkBytesAux bytes cfg start idx hStep).foldl
      (fun a c => a ++ bytes.extract c.startByte c.endByte) acc =
    acc ++ bytes.extract start bytes.size := by
  have hStepEq : cfg.step = cfg.windowBytes := by
    unfold WindowConfig.step
    omega
  unfold chunkBytesAux
  split
  · rename_i hStart
    dsimp only
    split
    · rename_i hNext
      rw [List.foldl_cons]
      have hStopEq : min bytes.size (start + cfg.windowBytes) = start + cfg.step := by
        rw [hStepEq]
        exact Nat.min_eq_right (Nat.le_of_lt (by omega))
      rw [chunkBytesAux_foldl_reconstruct bytes cfg hZeroOv (start + cfg.step) (idx + 1) hStep
        (Nat.le_of_lt hNext)]
      rw [byteArray_append_assoc]
      congr 1
      dsimp only
      rw [hStopEq]
      exact byteArray_extract_append_extract bytes start (start + cfg.step) bytes.size
        (Nat.le_add_right _ _) (Nat.le_of_lt hNext) (Nat.le_refl _)
    · rename_i hNoNext
      rw [List.foldl_cons, List.foldl_nil]
      have hStopEq : min bytes.size (start + cfg.windowBytes) = bytes.size := by
        apply Nat.min_eq_left
        omega
      dsimp only
      rw [hStopEq]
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
  have : start + cfg.step > start := Nat.lt_add_of_pos_right hStep
  omega

/-- Lossless reconstruction: when `cfg.overlapBytes = 0` and `chunkBytes` succeeds,
`reconstructBytes bytes chunks = bytes`. -/
theorem chunkBytes_reconstruct_lossless (bytes : ByteArray) (cfg : WindowConfig)
    (limits : Limits) (hZeroOv : cfg.overlapBytes = 0) (chunks : List Chunk)
    (hOk : chunkBytes bytes cfg limits = .ok chunks) :
    reconstructBytes bytes chunks = bytes := by
  unfold chunkBytes at hOk
  split at hOk
  · simp only [Except.ok.injEq] at hOk
    subst hOk
    unfold reconstructBytes
    rw [chunkBytesAux_foldl_reconstruct bytes cfg hZeroOv 0 0
      (Nat.sub_pos_of_lt cfg.valid_overlap) (Nat.zero_le _) ByteArray.empty]
    rw [byteArray_append_empty, byteArray_extract_zero_size]
  · simp at hOk

/-- Non-vacuity witness: zero-overlap chunking of a 5-byte input reconstructs the exact input. -/
theorem chunkBytes_lossless_witness :
    ∃ cfg : WindowConfig, ∃ bytes : ByteArray, ∃ chunks : List Chunk,
      WindowConfig.make 2 0 = .ok cfg ∧
      bytes.size = 5 ∧
      chunkBytes bytes cfg = .ok chunks ∧
      chunks.length = 3 ∧
      reconstructBytes bytes chunks = bytes := by
  let cfg : WindowConfig := ⟨2, 0, by decide, by decide⟩
  let bytes : ByteArray := ⟨#[1, 2, 3, 4, 5]⟩
  have hStep : 0 < cfg.step := by decide
  let chunks := chunkBytesAux bytes cfg 0 0 hStep
  have hOk : chunkBytes bytes cfg = .ok chunks := by
    unfold chunkBytes
    have hle : bytes.size ≤ Limits.default.maxInputBytes := by decide
    split
    · rfl
    · contradiction
  have hLen : chunks.length = 3 := by
    dsimp only [chunks]
    rw [chunkBytesAux.eq_def]; simp [bytes, cfg, WindowConfig.step]
    rw [chunkBytesAux.eq_def]; simp [WindowConfig.step]
    rw [chunkBytesAux.eq_def]; simp [WindowConfig.step]
    have hs : ({ data := #[1, 2, 3, 4, 5] } : ByteArray).size = 5 := rfl
    simp [hs]
  refine ⟨cfg, bytes, chunks, rfl, rfl, hOk, hLen, ?_⟩
  exact chunkBytes_reconstruct_lossless bytes cfg Limits.default rfl chunks hOk

/-- Non-vacuity witness: overlapping chunking of a 6-byte input produces 3 chunks with step 2. -/
theorem chunkBytes_overlap_witness :
    ∃ cfg : WindowConfig, ∃ bytes : ByteArray, ∃ chunks : List Chunk,
      WindowConfig.make 4 2 = .ok cfg ∧
      bytes.size = 6 ∧
      chunkBytes bytes cfg = .ok chunks ∧
      chunks.length = 3 := by
  let cfg : WindowConfig := ⟨4, 2, by decide, by decide⟩
  let bytes : ByteArray := ⟨#[1, 2, 3, 4, 5, 6]⟩
  have hStep : 0 < cfg.step := by decide
  let chunks := chunkBytesAux bytes cfg 0 0 hStep
  have hOk : chunkBytes bytes cfg = .ok chunks := by
    unfold chunkBytes
    have hle : bytes.size ≤ Limits.default.maxInputBytes := by decide
    split
    · rfl
    · contradiction
  have hLen : chunks.length = 3 := by
    dsimp only [chunks]
    rw [chunkBytesAux.eq_def]; simp [bytes, cfg, WindowConfig.step]
    rw [chunkBytesAux.eq_def]; simp [WindowConfig.step]
    rw [chunkBytesAux.eq_def]; simp [WindowConfig.step]
    have hs : ({ data := #[1, 2, 3, 4, 5, 6] } : ByteArray).size = 6 := rfl
    simp [hs]
  exact ⟨cfg, bytes, chunks, rfl, rfl, hOk, hLen⟩

end

end VbmChunk
