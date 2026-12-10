import VbmAcpProofs.Framing
import VbmAcpProofs.Session
import VbmAcpProofs.SessionBounds
import VbmAcpProofs.SessionTurnBounds
import VbmAcpProofs.SessionTransitions
import LandLedger
/-! # The obligation ledger for `vbm-acp` -/

open Land.Ledger

def ledger : List Obligation := [
  O "acp-spec-fidelity" (.limit "ACP v1/v2 schema and prose fidelity is checked by review against the pinned schema and spec; no machine decides prose fidelity"),
  O "stdio-framing-bridge" (.proved [
    ``VbmAcpProofs.splitStdioFrames_empty,
    ``VbmAcpProofs.splitStdioFrames_torn_refused,
    ``VbmAcpProofs.frameStdioPayload_data
  ]),
  O "version-negotiation-sound" (.proved [
    ``VbmAcpProofs.negotiateVersion_sound,
    ``VbmAcpProofs.negotiateVersion_unsupported
  ]),
  O "lifecycle-and-prompt-gating" (.proved [
    ``VbmAcpProofs.close_terminal,
    ``VbmAcpProofs.sendPrompt_closed_refused,
    ``VbmAcpProofs.sendPrompt_uninitialized_refused,
    ``VbmAcpProofs.sendPrompt_not_ready_refused,
    ``VbmAcpProofs.sendInitialize_already_refused,
    ``VbmAcpProofs.sendPrompt_inFlight_refused,
    ``VbmAcpProofs.requestPermission_limit_refused,
    ``VbmAcpProofs.close_transitions_to_closed,
    ``VbmAcpProofs.openSession_closed_refused,
    ``VbmAcpProofs.openSession_uninitialized_refused,
    ``VbmAcpProofs.openSession_initializing_refused,
    ``VbmAcpProofs.openSession_transitions_to_ready
  ]),
  O "cancel-and-permission-invariants" (.proved [
    ``VbmAcpProofs.promptComplete_unresolved_refused,
    ``VbmAcpProofs.promptComplete_decrements,
    ``VbmAcpProofs.cancelPrompt_clears,
    ``VbmAcpProofs.answerPermission_closed_refused,
    ``VbmAcpProofs.answerPermission_unknown_refused,
    ``VbmAcpProofs.answerPermission_removes_and_emits
  ]),
  O "bounded-pending-prompts-permissions" (.proved [
    ``VbmAcpProofs.step_peer_bounded,
    ``VbmAcpProofs.step_inFlight_bounded,
    ``VbmAcpProofs.step_permissions_bounded
  ])
]
