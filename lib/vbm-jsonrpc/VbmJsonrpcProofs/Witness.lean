module

public import VbmJsonrpc.Wire
public import VbmJsonrpc.Codec
public import VbmJsonrpc.Framing
public import VbmJsonrpc.Peer
import VbmJsonrpcProofs.Wire
import VbmJsonrpcProofs.Codec
import VbmJsonrpcProofs.Framing
import VbmJsonrpcProofs.Peer

/-! # Non-vacuity witnesses for `VbmJsonrpcProofs`

Concrete examples showing the hypotheses of the conditional theorems in
`Wire`, `Codec`, `Framing`, and `Peer` are satisfiable.
(`Bytes.lean` carries its own non-vacuity witnesses inline.) -/

namespace VbmJsonrpcProofs

open VbmJsonrpc

@[expose] public section

/-! ### Codec witnesses -/

/-- Witness: `decodeMessage_nonobject_refused`, `decodeMessage_missing_version`,
and `decodeMessage_bad_version` hypotheses hold on concrete JSON values. -/
example :
    (∀ ms, LeanJson.Value.str "hi" ≠ .obj ms) ∧
    decodeMessage (.str "hi") = .error .notAnObject ∧
    lookupOpt [("method", .str "ping")] "jsonrpc" = none ∧
    decodeMessage (.obj [("method", .str "ping")]) = .error .missingVersion ∧
    lookupOpt [("jsonrpc", .str "1.0")] "jsonrpc" = some (.str "1.0") ∧
    "1.0" ≠ jsonrpcVersion ∧
    decodeMessage (.obj [("jsonrpc", .str "1.0")]) = .error (.badVersion "1.0") := by
  have hnonobj : ∀ ms, LeanJson.Value.str "hi" ≠ .obj ms := fun _ h => by cases h
  have hbad : "1.0" ≠ jsonrpcVersion := by decide
  exact ⟨hnonobj, decodeMessage_nonobject_refused _ hnonobj, rfl,
    decodeMessage_missing_version _ rfl, rfl, hbad,
    decodeMessage_bad_version _ "1.0" rfl hbad⟩

/-! ### Framing witnesses -/

/-- Witness: `stripTrailingCr_no_cr`, `splitLinesGo_no_lf`, and `splitLines_single_line_list`
hypotheses hold on concrete byte lists. -/
example :
    (∀ rest : List UInt8, [0x7b, 0x7d] ≠ rest ++ [0x0D]) ∧
    stripTrailingCr [0x7b, 0x7d] = [0x7b, 0x7d] ∧
    (∀ b ∈ ([0x7b, 0x7d] : List UInt8), b ≠ 0x0A) ∧
    splitLinesGo [] [] [0x7b, 0x7d] = .error (.parseError .syntax) ∧
    ¬ (stripTrailingCr [0x7b, 0x7d]).isEmpty ∧
    (splitLinesGo [] [] ([0x7b, 0x7d] ++ [0x0A])).map
      (fun ls => ls.map fun l => (⟨l.toArray⟩ : ByteArray)) = .ok [⟨#[0x7b, 0x7d]⟩] := by
  have hnocr : ∀ rest : List UInt8, ([0x7b, 0x7d] : List UInt8) ≠ rest ++ [0x0D] := by
    intro rest h
    cases rest with
    | nil => simp at h
    | cons x xs =>
      cases xs with
      | nil => simp at h
      | cons y ys => cases ys <;> simp at h
  have hnolf : ∀ b ∈ ([0x7b, 0x7d] : List UInt8), b ≠ 0x0A := by decide
  have hne : ¬ (stripTrailingCr [0x7b, 0x7d]).isEmpty := by decide
  refine ⟨hnocr, stripTrailingCr_no_cr _ hnocr, hnolf, ?_, hne,
    splitLines_single_line_list [0x7b, 0x7d] hne hnolf⟩
  simpa using splitLinesGo_no_lf [] [] [0x7b, 0x7d] hnolf

/-! ### Peer witnesses -/

/-- Witness: `sendRequest_full_refused`, `sendRequest_duplicate_refused`, and `step_bounded`
hypotheses hold on concrete `Peer` states. -/
example :
    let p0 : Peer := { config := { maxPending := 1, timeoutTicks := 10 } }
    let e1 : PendingEntry := { id := .str "1", method := "ping", sentAt := 0 }
    let pFull : Peer := { p0 with pending := [e1] }
    pFull.pending.length ≥ pFull.config.maxPending ∧
    step pFull (.sendRequest "echo" none (.str "2")) = .error .tableFull ∧
    pFull.hasId (.str "1") = true ∧
    step pFull (.sendRequest "echo" none (.str "1")) = .error .duplicateId ∧
    p0.pending.length ≤ p0.config.maxPending ∧
    ∃ p' effs, step p0 (.sendRequest "ping" none (.str "1")) = .ok (p', effs) ∧
      p'.pending.length ≤ p'.config.maxPending := by
  dsimp only
  let p0 : Peer := { config := { maxPending := 1, timeoutTicks := 10 } }
  let e1 : PendingEntry := { id := .str "1", method := "ping", sentAt := 0 }
  let pFull : Peer := { p0 with pending := [e1] }
  have hfull : pFull.pending.length ≥ pFull.config.maxPending := by decide
  have hdup : pFull.hasId (.str "1") = true := by decide
  have hbound : p0.pending.length ≤ p0.config.maxPending := by decide
  refine ⟨hfull, sendRequest_full_refused pFull "echo" none (.str "2") (by decide) (by decide) hfull,
    hdup, sendRequest_duplicate_refused pFull "echo" none (.str "1") (by decide) hdup,
    hbound, pFull, [.sendMessage (.request { method := "ping", params := none, id := .str "1" })],
    rfl, step_bounded p0 pFull (.sendRequest "ping" none (.str "1")) _ hbound rfl⟩

end

end VbmJsonrpcProofs
