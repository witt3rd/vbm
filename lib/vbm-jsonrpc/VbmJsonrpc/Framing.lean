module

public import VbmJsonrpc.Codec
/-! # `VbmJsonrpc.Framing`: newline-delimited JSON-RPC framing (stdio transport)

Splits a `ByteArray` / `List UInt8` stream on `
` (0x0A), stripping optional trailing `` (0x0D)
before `
`, refusing a torn (unterminated) final line, and skipping empty lines.
-/
namespace VbmJsonrpc

@[expose] public section

def stripTrailingCr (bs : List UInt8) : List UInt8 :=
  match bs.reverse with
  | 0x0D :: rest => rest.reverse
  | _ => bs

def splitLinesGo (acc : List UInt8) (lines : List (List UInt8)) : List UInt8 → Except CodecError (List (List UInt8))
  | [] =>
    if acc.isEmpty then .ok lines.reverse
    else .error (.parseError .syntax)
  | b :: rest =>
    if b == 0x0A then
      let line := stripTrailingCr acc.reverse
      let lines' := if line.isEmpty then lines else line :: lines
      splitLinesGo [] lines' rest
    else
      splitLinesGo (b :: acc) lines rest

def splitLines (bs : ByteArray) : Except CodecError (List ByteArray) :=
  (splitLinesGo [] [] bs.toList).map (fun ls => ls.map fun l => ⟨l.toArray⟩)

def framePayload (p : Payload) : ByteArray :=
  (encodeBytes p).push 0x0A

end

end VbmJsonrpc
