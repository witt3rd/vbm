module

public import VbmJsonrpc.Framing
public import LeanSse.Spec
/-! # `VbmMcp.Framing`: stdio and SSE transport framing bridges

- Stdio transport uses newline-delimited JSON-RPC framing (`VbmJsonrpc.Framing`).
- Streamable HTTP/SSE transport reuses `LeanSse.Spec.parse` to extract `data` payloads.
-/
namespace VbmMcp

@[expose] public section

def splitStdioFrames (bs : ByteArray) : Except VbmJsonrpc.CodecError (List ByteArray) :=
  VbmJsonrpc.splitLines bs

def frameStdioPayload (p : VbmJsonrpc.Payload) : ByteArray :=
  VbmJsonrpc.framePayload p

def parseSseEvents (bs : ByteArray) : List LeanSse.Event :=
  (LeanSse.parse bs.toList).1

end

end VbmMcp
