import VbmJsonrpcProofs.Wire
import VbmJsonrpcProofs.Codec
import VbmJsonrpcProofs.Framing
import VbmJsonrpcProofs.Peer
import LandLedger
/-! # The obligation ledger for `vbm-jsonrpc` -/

open Land.Ledger

def ledger : List Obligation := [
  O "jsonrpc-2-0-spec-fidelity" (.limit "JSON-RPC 2.0 specification (2010-03-26) fidelity is checked by review against the frozen spec and specification examples; no machine decides prose fidelity"),
  O "error-codes-roundtrip-and-reserved" (.proved [
    ``VbmJsonrpcProofs.errorCode_roundtrip_parseError,
    ``VbmJsonrpcProofs.errorCode_roundtrip_invalidRequest,
    ``VbmJsonrpcProofs.errorCode_roundtrip_methodNotFound,
    ``VbmJsonrpcProofs.errorCode_roundtrip_invalidParams,
    ``VbmJsonrpcProofs.errorCode_roundtrip_internalError,
    ``VbmJsonrpcProofs.reserved_codes_are_reserved
  ]),
  O "codec-refusals" (.proved [
    ``VbmJsonrpcProofs.decodeMessage_nonobject_refused,
    ``VbmJsonrpcProofs.decodePayload_empty_batch_refused,
    ``VbmJsonrpcProofs.decodeMessage_missing_version,
    ``VbmJsonrpcProofs.decodeMessage_bad_version
  ]),
  O "codec-message-roundtrip" (.proved [
    ``VbmJsonrpcProofs.numberToInt?_intToNumber,
    ``VbmJsonrpcProofs.decodeErrorObject_encodeErrorObject,
    ``VbmJsonrpcProofs.decodeMessage_encodeMessage_request,
    ``VbmJsonrpcProofs.decodeMessage_encodeMessage_notification,
    ``VbmJsonrpcProofs.decodeMessage_encodeMessage_response,
    ``VbmJsonrpcProofs.decodeMessage_encodeMessage
  ]),
  O "codec-bytes-roundtrip" (.open_ "Byte-level round-trip over parseFast/printBytes (within LeanJson.maxDepth)"),
  O "framing-split-and-frame" (.proved [
    ``VbmJsonrpcProofs.stripTrailingCr_append_cr,
    ``VbmJsonrpcProofs.stripTrailingCr_no_cr,
    ``VbmJsonrpcProofs.splitLines_empty,
    ``VbmJsonrpcProofs.splitLines_torn_refused,
    ``VbmJsonrpcProofs.splitLines_single_line_list,
    ``VbmJsonrpcProofs.splitLinesGo_blank_skipped,
    ``VbmJsonrpcProofs.splitLinesGo_crlf_blank_skipped,
    ``VbmJsonrpcProofs.framePayload_data
  ]),
  O "peer-bounded-table-and-id-discipline" (.proved [
    ``VbmJsonrpcProofs.sendRequest_null_refused,
    ``VbmJsonrpcProofs.sendRequest_full_refused,
    ``VbmJsonrpcProofs.sendRequest_duplicate_refused,
    ``VbmJsonrpcProofs.step_bounded
  ])
]
