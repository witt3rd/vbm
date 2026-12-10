module

public import VbmAcp.Framing
public import VbmJsonrpcProofs.Framing
/-! # `VbmAcpProofs.Framing`: stdio newline-delimited JSON-RPC framing invariants -/
namespace VbmAcpProofs

open VbmAcp

@[expose] public section

theorem splitStdioFrames_empty :
    splitStdioFrames ByteArray.empty = .ok [] :=
  VbmJsonrpcProofs.splitLines_empty

theorem splitStdioFrames_torn_refused (bs : ByteArray) (hne : bs.toList ≠ [])
    (hnolf : ∀ b ∈ bs.toList, b ≠ 0x0A) :
    splitStdioFrames bs = .error (.parseError .syntax) :=
  VbmJsonrpcProofs.splitLines_torn_refused bs hne hnolf

theorem frameStdioPayload_data (p : VbmJsonrpc.Payload) :
    (frameStdioPayload p).data = (VbmJsonrpc.encodeBytes p).data.push 0x0A :=
  VbmJsonrpcProofs.framePayload_data p

/-! ## Non-vacuity witnesses -/

example : splitStdioFrames ByteArray.empty = .ok [] :=
  splitStdioFrames_empty

example : VbmJsonrpc.splitLinesGo [] [] [0x7b, 0x7d, 0x0a] = .ok [[0x7b, 0x7d]] := by rfl

example : VbmJsonrpc.splitLinesGo [] [] [0x7b, 0x7d, 0x0d, 0x0a] = .ok [[0x7b, 0x7d]] := by rfl

example : VbmJsonrpc.splitLinesGo [] [] [0x7b, 0x7d] = .error (.parseError .syntax) := by rfl

example : VbmJsonrpc.splitLinesGo [] [] [0x0d, 0x0a, 0x0a] = .ok [] := by rfl

example :
    (frameStdioPayload (.single (.notification { method := "ping", params := none }))).data.back? =
      some 0x0A := by
  simp [frameStdioPayload_data, Array.back?_push]

end

end VbmAcpProofs
