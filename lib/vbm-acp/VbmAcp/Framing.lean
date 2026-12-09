module

public import VbmJsonrpc.Framing
/-! # `VbmAcp.Framing`: stdio newline-delimited JSON-RPC framing bridge -/
namespace VbmAcp

@[expose] public section

def splitStdioFrames (bs : ByteArray) : Except VbmJsonrpc.CodecError (List ByteArray) :=
  VbmJsonrpc.splitLines bs

def frameStdioPayload (p : VbmJsonrpc.Payload) : ByteArray :=
  VbmJsonrpc.framePayload p

end

end VbmAcp
