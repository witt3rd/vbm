module

public import VbmJsonrpc.Peer
/-! # `VbmJsonrpcProofs.Peer`: bounded table, unique IDs, and transition invariants -/
namespace VbmJsonrpcProofs

open VbmJsonrpc

@[expose] public section

theorem sendRequest_null_refused (p : Peer) (m : String) (ps : Option Params) :
    step p (.sendRequest m ps .null) = .error .nullIdNotAllowed := by
  simp [step]

theorem sendRequest_full_refused (p : Peer) (m : String) (ps : Option Params) (id : RpcId)
    (hne : id ≠ .null) (hnodup : p.hasId id = false) (hfull : p.pending.length ≥ p.config.maxPending) :
    step p (.sendRequest m ps id) = .error .tableFull := by
  have hbeq : (id == .null) = false := beq_false_of_ne hne
  simp [step, hbeq, hnodup, hfull]

theorem sendRequest_duplicate_refused (p : Peer) (m : String) (ps : Option Params) (id : RpcId)
    (hne : id ≠ .null) (hdup : p.hasId id = true) :
    step p (.sendRequest m ps id) = .error .duplicateId := by
  have hbeq : (id == .null) = false := beq_false_of_ne hne
  simp [step, hbeq, hdup]

theorem removeFirstById_length_lt (id : RpcId) (xs : List PendingEntry) (e : PendingEntry) (rest : List PendingEntry)
    (h : removeFirstById id xs = some (e, rest)) :
    rest.length + 1 = xs.length := by
  induction xs generalizing e rest with
  | nil => simp [removeFirstById] at h
  | cons x xs ih =>
    simp only [removeFirstById] at h
    split at h
    · cases h; simp
    · cases hrec : removeFirstById id xs with
      | none => simp [hrec] at h
      | some p =>
        simp [hrec] at h
        obtain ⟨rfl, rfl⟩ := h
        have := ih p.1 p.2 hrec
        simp [List.length_cons]
        omega

theorem step_bounded (p p' : Peer) (ev : PeerEvent) (effs : List PeerEffect)
    (hbound : p.pending.length ≤ p.config.maxPending)
    (hstep : step p ev = .ok (p', effs)) :
    p'.pending.length ≤ p'.config.maxPending := by
  cases ev with
  | sendRequest m ps id =>
    simp only [step] at hstep
    split at hstep
    · cases hstep
    · split at hstep
      · cases hstep
      · split at hstep
        · cases hstep
        · cases hstep
          rename_i _ _ hlt
          simp only [List.length_append, List.length_singleton]
          omega
  | recvResponse resp =>
    simp only [step] at hstep
    cases hrem : removeFirstById resp.id p.pending with
    | none => simp [hrem] at hstep
    | some pair =>
      simp [hrem] at hstep
      obtain ⟨rfl, _⟩ := hstep
      have hlen := removeFirstById_length_lt resp.id p.pending pair.1 pair.2 hrem
      dsimp only
      omega
  | cancelRequest id =>
    simp only [step] at hstep
    cases hrem : removeFirstById id p.pending with
    | none =>
      simp [hrem] at hstep
      obtain ⟨rfl, _⟩ := hstep
      exact hbound
    | some pair =>
      simp [hrem] at hstep
      obtain ⟨rfl, _⟩ := hstep
      have hlen := removeFirstById_length_lt id p.pending pair.1 pair.2 hrem
      dsimp only
      omega
  | tick delta =>
    simp only [step] at hstep
    cases hstep
    simp only [List.partition_eq_filter_filter]
    exact Nat.le_trans (List.length_filter_le _ _) hbound


/-! ## Non-vacuity witnesses: every hypothesis above can hold -/

def witnessPeer0 : Peer := { config := { maxPending := 2, timeoutTicks := 10 } }
def witnessEntry1 : PendingEntry := { id := .str "1", method := "ping", sentAt := 0 }
def witnessEntry2 : PendingEntry := { id := .str "2", method := "pong", sentAt := 5 }
def witnessPeerFull : Peer := { config := { maxPending := 2, timeoutTicks := 10 }, now := 5, pending := [witnessEntry1, witnessEntry2] }
def witnessResp1 : Response := { body := .ok .null, id := .str "1" }

example : step witnessPeer0 (.sendRequest "ping" none .null) = .error .nullIdNotAllowed := by rfl

example : step witnessPeerFull (.sendRequest "echo" none (.str "3")) = .error .tableFull := by rfl

example : step witnessPeerFull (.sendRequest "echo" none (.str "1")) = .error .duplicateId := by rfl

example :
    (step witnessPeer0 (.sendRequest "ping" none (.str "1"))).isOk = true := by rfl

example :
    let p1 : Peer := { witnessPeer0 with pending := [witnessEntry1] }
    (step p1 (.recvResponse witnessResp1)).map (fun (p', effs) => (p'.pending.length, effs.length)) = .ok (0, 1) := by rfl

example :
    let p1 : Peer := { witnessPeer0 with pending := [witnessEntry1] }
    (step p1 (.cancelRequest (.str "1"))).map (fun (p', effs) => (p'.pending.length, effs.length)) = .ok (0, 1) := by rfl

example :
    (step witnessPeerFull (.tick 5)).map (fun (p', effs) => (p'.pending.length, effs.length)) = .ok (1, 1) := by rfl

end

end VbmJsonrpcProofs
