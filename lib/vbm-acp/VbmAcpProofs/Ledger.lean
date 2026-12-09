import VbmAcpProofs.Session
import LandLedger
/-! # The obligation ledger for `vbm-acp` -/

open Land.Ledger

def ledger : List Obligation := [
  O "acp-spec-fidelity" (.limit "ACP v1/v2 schema and prose fidelity is checked by review against the pinned schema and spec; no machine decides prose fidelity"),
  O "version-negotiation-sound" (.proved [
    ``VbmAcpProofs.negotiateVersion_sound
  ]),
  O "lifecycle-and-prompt-gating" (.proved [
    ``VbmAcpProofs.sendPrompt_closed_refused,
    ``VbmAcpProofs.sendPrompt_uninitialized_refused,
    ``VbmAcpProofs.sendPrompt_not_ready_refused,
    ``VbmAcpProofs.sendInitialize_already_refused,
    ``VbmAcpProofs.sendPrompt_inFlight_refused
  ]),
  O "cancel-and-permission-invariants" (.proved [
    ``VbmAcpProofs.promptComplete_unresolved_refused,
    ``VbmAcpProofs.cancelPrompt_clears
  ]),
  O "bounded-pending-prompts-permissions" (.proved [
    ``VbmAcpProofs.step_peer_bounded,
    ``VbmAcpProofs.step_inFlight_bounded,
    ``VbmAcpProofs.step_permissions_bounded
  ])
]
