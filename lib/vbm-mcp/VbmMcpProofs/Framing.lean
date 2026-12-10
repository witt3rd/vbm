module

public import VbmMcp.Framing
public import VbmJsonrpcProofs.Framing
/-! # `VbmMcpProofs.Framing`: stdio and SSE transport framing bridge proofs -/
namespace VbmMcpProofs

open VbmMcp

@[expose] public section

theorem splitStdioFrames_empty : splitStdioFrames ByteArray.empty = .ok [] :=
  VbmJsonrpcProofs.splitLines_empty

theorem splitStdioFrames_torn_refused (bs : ByteArray) (hne : bs.toList ≠ [])
    (hnolf : ∀ b ∈ bs.toList, b ≠ 0x0A) :
    splitStdioFrames bs = .error (.parseError .syntax) :=
  VbmJsonrpcProofs.splitLines_torn_refused bs hne hnolf

theorem splitStdioFrames_single_line (bs : ByteArray) (line : List UInt8)
    (hlist : bs.toList = line ++ [0x0A])
    (hne : ¬ (VbmJsonrpc.stripTrailingCr line).isEmpty)
    (hnolf : ∀ b ∈ line, b ≠ 0x0A) :
    splitStdioFrames bs = .ok [⟨(VbmJsonrpc.stripTrailingCr line).toArray⟩] := by
  unfold splitStdioFrames VbmJsonrpc.splitLines
  rw [hlist]
  exact VbmJsonrpcProofs.splitLines_single_line_list line hne hnolf

theorem frameStdioPayload_data (p : VbmJsonrpc.Payload) :
    (frameStdioPayload p).data = (VbmJsonrpc.encodeBytes p).data.push 0x0A :=
  VbmJsonrpcProofs.framePayload_data p

theorem parseSseEvents_eq_parse (bs : ByteArray) :
    parseSseEvents bs = (LeanSse.parse bs.toList).1 :=
  rfl

theorem parseSseEvents_empty : parseSseEvents ByteArray.empty = [] := by
  simp [parseSseEvents, ByteArray.toList, ByteArray.toList.loop, LeanSse.parse,
    LeanSse.stripBOM, LeanSse.splitLines, LeanSse.runLines]

/-! ## Non-vacuity witnesses -/

example : splitStdioFrames ByteArray.empty = .ok [] := splitStdioFrames_empty

example : ∀ bs : ByteArray, bs.toList = [0x7b, 0x7d, 0x0a] →
    splitStdioFrames bs = .ok [⟨#[0x7b, 0x7d]⟩] := by
  intro bs h
  exact splitStdioFrames_single_line bs [0x7b, 0x7d] h (by decide) (by decide)

example : ∀ bs : ByteArray, bs.toList = [0x7b, 0x7d] →
    splitStdioFrames bs = .error (.parseError .syntax) := by
  intro bs h
  apply splitStdioFrames_torn_refused bs
  · rw [h]; decide
  · rw [h]; decide

example : parseSseEvents ByteArray.empty = [] := parseSseEvents_empty

example : (LeanSse.parse [100, 97, 116, 97, 58, 32, 104, 105, 10, 10]).1 =
    [{ type := LeanSse.tMessage, data := [104, 105], lastEventId := [] }] := by
  decide

end

end VbmMcpProofs
