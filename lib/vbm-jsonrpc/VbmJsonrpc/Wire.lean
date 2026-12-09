module

public import LeanJson.Value
public import LeanJson.Print
/-! # `VbmJsonrpc.Wire`: reading and converting `LeanJson.Value` fields for JSON-RPC 2.0

Uses `LeanJson.Value` directly (Init-only). Duplicate keys in objects follow `vbm-json`
input-order semantics with last-binding-wins lookup (`lookup`), and `lookupOpt` distinguishes
an absent key (`none`) from a key explicitly bound to `null` (`some .null`), which is critical
for JSON-RPC 2.0:
- `id`: absent means Notification (§4.1); present `null` means Request/Response with `RpcId.null` (§4, §5).
- `result`: `"result": null` is a valid result response (§5), whereas absent `result` is not.
-/
namespace VbmJsonrpc

@[expose] public section

/-- Last binding of `k` in an object member list, or `none` if absent. -/
def lookupOpt (ms : List (String × LeanJson.Value)) (k : String) : Option LeanJson.Value :=
  ms.foldl (fun acc p => if p.1 == k then some p.2 else acc) none

/-- Convert a `LeanJson.Number` to `Int` iff it has no fraction and no exponent. -/
def numberToInt? (n : LeanJson.Number) : Option Int :=
  if n.frac.isSome || n.exp.isSome then none
  else
    let mag : Nat := match n.int with
      | .zero => 0
      | .nz lead rest => rest.foldl (fun acc d => acc * 10 + d.val) (lead.val + 1)
    if n.neg then some (-(mag : Int)) else some (mag : Int)

/-- Convert an `Int` to `LeanJson.Number` lexeme. -/
def natToDigits (n : Nat) (fuel : Nat) (acc : List LeanJson.Digit) : List LeanJson.Digit :=
  match fuel with
  | 0 => acc
  | f + 1 =>
    let d : LeanJson.Digit := ⟨n % 10, Nat.mod_lt _ (by decide)⟩
    if n < 10 then d :: acc
    else natToDigits (n / 10) f (d :: acc)

def natToIntPart (n : Nat) : LeanJson.IntPart :=
  if n == 0 then .zero
  else match natToDigits n (n + 1) [] with
    | [] => .zero
    | d :: rest =>
      if h : d.val = 0 then .zero
      else .nz ⟨d.val - 1, by have := d.isLt; omega⟩ rest

def intToNumber (i : Int) : LeanJson.Number :=
  if i == 0 then
    { neg := false, int := .zero, frac := none, exp := none }
  else if i < 0 then
    { neg := true, int := natToIntPart i.natAbs, frac := none, exp := none }
  else
    { neg := false, int := natToIntPart i.natAbs, frac := none, exp := none }

end

end VbmJsonrpc
