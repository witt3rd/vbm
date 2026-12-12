module

public import VbmJsonrpc.Codec
import VbmJsonrpcProofs.Codec
import LeanJsonProofs.Fast
import LeanJsonProofs.PrintBytes
/-! # `VbmJsonrpcProofs.Bytes`: byte-level round-trip over `LeanJson.parseFast` / `LeanJson.printBytes` -/
namespace VbmJsonrpcProofs

open VbmJsonrpc

@[expose] public section

private theorem list_mapM_ok {α β ε : Type} (f : α → Except ε β) (g : β → α)
    (h : ∀ b, f (g b) = .ok b) (bs : List β) :
    (bs.map g).mapM f = .ok bs := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    simp [List.mapM_cons, h b, ih, pure, Except.pure, bind, Except.bind]

theorem decodePayload_encodePayload_single (m : Message) :
    decodePayload (encodePayload (.single m)) = .ok (.single m) := by
  have hm := decodeMessage_encodeMessage m
  cases m with
  | request req =>
    simp [encodePayload, encodeMessage, decodePayload, Except.map] at hm ⊢
    rw [hm]
  | notification notif =>
    simp [encodePayload, encodeMessage, decodePayload, Except.map] at hm ⊢
    rw [hm]
  | response resp =>
    simp [encodePayload, encodeMessage, decodePayload, Except.map] at hm ⊢
    rw [hm]

theorem decodePayload_encodePayload_batch (ms : List Message) (hne : ms ≠ []) :
    decodePayload (encodePayload (.batch ms)) = .ok (.batch ms) := by
  cases ms with
  | nil => contradiction
  | cons m rest =>
    simp only [encodePayload, List.map_cons, decodePayload, decodeBatch]
    have hm : (encodeMessage m :: rest.map encodeMessage).mapM decodeMessage = .ok (m :: rest) := by
      simpa [List.map_cons] using list_mapM_ok decodeMessage encodeMessage decodeMessage_encodeMessage (m :: rest)
    simp [hm, Except.map]

theorem decodePayload_encodePayload (p : Payload) (hnonempty : ∀ ms, p = .batch ms → ms ≠ []) :
    decodePayload (encodePayload p) = .ok p := by
  cases p with
  | single m => exact decodePayload_encodePayload_single m
  | batch ms => exact decodePayload_encodePayload_batch ms (hnonempty ms rfl)

theorem parseFast_printBytes (v : LeanJson.Value) (hdepth : v.depth ≤ LeanJson.maxDepth) :
    LeanJson.parseFast (LeanJson.printBytes v) = .ok v := by
  rw [LeanJson.printBytes_eq]
  exact LeanJson.parseFast_print hdepth

theorem decodeBytes_encodeBytes (p : Payload)
    (hnonempty : ∀ ms, p = .batch ms → ms ≠ [])
    (hdepth : (encodePayload p).depth ≤ LeanJson.maxDepth) :
    decodeBytes (encodeBytes p) = .ok p := by
  unfold decodeBytes encodeBytes
  rw [parseFast_printBytes (encodePayload p) hdepth]
  exact decodePayload_encodePayload p hnonempty

-- Non-vacuity witnesses
private def witnessReq : Request := { method := "ping", params := none, id := .num (intToNumber 1) }
private def witnessPayloadSingle : Payload := .single (.request witnessReq)
private def witnessPayloadBatch : Payload := .batch [.notification { method := "notify", params := none }]

example : decodeBytes (encodeBytes witnessPayloadSingle) = .ok witnessPayloadSingle :=
  decodeBytes_encodeBytes witnessPayloadSingle (fun _ h => by cases h) (by decide)

example : decodeBytes (encodeBytes witnessPayloadBatch) = .ok witnessPayloadBatch :=
  decodeBytes_encodeBytes witnessPayloadBatch (fun _ h => by cases h; simp) (by decide)

end

end VbmJsonrpcProofs
