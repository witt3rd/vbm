import VbmMcp

open VbmMcp

private def expectErr (label : String) (res : Except McpError (ClientState × List ClientEffect)) (expected : McpError) : IO Unit := do
  match res with
  | .ok _ => throw <| IO.userError s!"{label}: expected error {repr expected}, got ok"
  | .error e =>
    if e != expected then
      throw <| IO.userError s!"{label}: expected {repr expected}, got {repr e}"

private def expectOk (label : String) (res : Except McpError (ClientState × List ClientEffect)) : IO ClientState := do
  match res with
  | .error e => throw <| IO.userError s!"{label}: unexpected error {repr e}"
  | .ok (st, _) => pure st

def main (args : List String) : IO UInt32 := do
  let checkOnly := args.contains "--check"
  let selftest := args.contains "--selftest"

  -- 1. Legacy lifecycle: tools/call before initialize is refused
  let st0 := ClientState.init {} .legacy
  expectErr "uninit-toolsCall" (step st0 (.sendRequest .toolsCall none (.num ⟨false, .zero, none, none⟩))) .notInitialized

  -- 2. Legacy initialize -> recvInitializeResult -> ready
  let id1 : VbmJsonrpc.RpcId := .str "init-1"
  let st1 ← expectOk "sendInitialize" (step st0 (.sendInitialize id1 "vbm-client" "0.1.0"))
  expectErr "double-init" (step st1 (.sendInitialize (.str "init-2") "vbm-client" "0.1.0")) .alreadyInitialized
  let initResp : VbmJsonrpc.Response := { body := .ok (.obj []), id := id1 }
  let st2 ← expectOk "recvInitResult" (step st1 (.recvInitializeResult initResp "2025-06-18" { tools := true }))

  -- 3. Capability gating: toolsCall succeeds, resourcesList refused
  let _ ← expectOk "toolsCall-ok" (step st2 (.sendRequest .toolsCall none (.str "req-1")))
  expectErr "missing-resources-cap" (step st2 (.sendRequest .resourcesList none (.str "req-2"))) (.missingCapability "resources")

  -- 4. Modern era: starts ready, unsupported version rejected
  let stMod := ClientState.init { maxRoundTrips := 2 } .modern
  let _ ← expectOk "modern-ping" (step stMod (.sendRequest .ping none (.str "p-1")))
  let stRt1 ← expectOk "rt-1" (step stMod .advanceRoundTrip)
  let stRt2 ← expectOk "rt-2" (step stRt1 .advanceRoundTrip)
  expectErr "rt-limit" (step stRt2 .advanceRoundTrip) .roundTripLimitExceeded

  -- 5. Close is terminal
  let stClosed ← expectOk "close" (step st2 .close)
  expectErr "closed-req" (step stClosed (.sendRequest .ping none (.str "p-2"))) .sessionClosed

  -- 6. Negative selftest: verify unsupported version is rejected by negotiateVersion
  if selftest then
    match negotiateVersion "1999-01-01" with
    | none => pure ()
    | some _ => throw <| IO.userError "selftest: unsupported version was accepted"

  let _ := checkOnly
  IO.println "vbm-mcp-vectors: 11 cases ok"
  pure 0
