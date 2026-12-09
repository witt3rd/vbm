import VbmAcp

open VbmAcp

private def expectErr (label : String) (res : Except AcpError (AcpState × List AcpEffect)) (expected : AcpError) : IO Unit := do
  match res with
  | .ok _ => throw <| IO.userError s!"{label}: expected error {repr expected}, got ok"
  | .error e =>
    if e != expected then
      throw <| IO.userError s!"{label}: expected {repr expected}, got {repr e}"

private def expectOk (label : String) (res : Except AcpError (AcpState × List AcpEffect)) : IO AcpState := do
  match res with
  | .error e => throw <| IO.userError s!"{label}: unexpected error {repr e}"
  | .ok (st, _) => pure st

def main (args : List String) : IO UInt32 := do
  let checkOnly := args.contains "--check"
  let selftest := args.contains "--selftest"

  -- 1. Uninitialized prompt is refused
  let st0 := AcpState.init {}
  expectErr "uninit-prompt" (step st0 (.sendPrompt (.str "p-0") "hi")) .notInitialized

  -- 2. Initialize -> recvInitializeResult -> initialized -> openSession -> sessionReady
  let idInit : VbmJsonrpc.RpcId := .str "init-1"
  let st1 ← expectOk "sendInitialize" (step st0 (.sendInitialize idInit 1 {}))
  expectErr "double-init" (step st1 (.sendInitialize (.str "init-2") 1 {})) .alreadyInitialized
  let initResp : VbmJsonrpc.Response := { body := .ok (.obj []), id := idInit }
  let st2 ← expectOk "recvInitResult" (step st1 (.recvInitializeResult initResp 1 {}))
  expectErr "prompt-before-session" (step st2 (.sendPrompt (.str "p-0b") "hi")) .sessionNotReady

  let st3 ← expectOk "openSession" (step st2 (.openSession (.str "sess-1") "s-100"))

  -- 3. Prompt turn, maxInFlightPrompts=1 enforcement, permission lifecycle
  let st4 ← expectOk "sendPrompt" (step st3 (.sendPrompt (.str "p-1") "explain"))
  expectErr "second-prompt-refused" (step st4 (.sendPrompt (.str "p-2") "concurrent")) .promptAlreadyInFlight

  let permId : VbmJsonrpc.RpcId := .str "perm-1"
  let st5 ← expectOk "reqPerm" (step st4 (.requestPermission permId))
  expectErr "complete-with-unresolved-perm" (step st5 (.promptComplete .endTurn)) .unresolvedPermissions
  let st6 ← expectOk "ansPerm" (step st5 (.answerPermission permId))
  let st7 ← expectOk "promptComplete" (step st6 (.promptComplete .endTurn))

  -- 4. Cancel clears in-flight prompt and pending permissions
  let st8 ← expectOk "sendPrompt-2" (step st7 (.sendPrompt (.str "p-3") "cancel me"))
  let st9 ← expectOk "reqPerm-2" (step st8 (.requestPermission (.str "perm-2")))
  let st10 ← expectOk "cancelPrompt" (step st9 .cancelPrompt)
  if st10.inFlightPrompts != 0 || !st10.pendingPermissions.isEmpty then
    throw <| IO.userError "cancelPrompt did not clear inFlightPrompts and pendingPermissions"

  -- 5. Close is terminal
  let stClosed ← expectOk "close" (step st10 .close)
  expectErr "closed-prompt" (step stClosed (.sendPrompt (.str "p-4") "after close")) .sessionClosed

  -- 6. Negative selftest: verify unsupported version is rejected by negotiateVersion
  if selftest then
    match negotiateVersion 99 with
    | none => pure ()
    | some _ => throw <| IO.userError "selftest: unsupported version was accepted"

  let _ := checkOnly
  IO.println "vbm-acp-vectors: 13 cases ok"
  pure 0
