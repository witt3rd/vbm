---
name: new-vbm-project
description: Start an independent verified bare-metal product or migrate one component. Use before choosing libraries, defining the trust boundary or commissioning implementation.
---

# Start with one consequential operation

1. Record the intended user outcome, the prohibited effect and the deployment target. Choose one operation that crosses a real boundary. For example: a disconnected stream must never dispatch a partial tool call.
2. Draw its path from input to effect. Assign a single authority to each state change. Identify which inputs are untrusted, what survives a restart and which irreversible operations need confirmation. Write down what must happen if a dependency is unavailable.
3. Pin the Lean toolchain. Check Core and Std first. For each shared library, verify the release signature and dependency hashes against an independently trusted key. Build the selected closure together. Do not assume the latest tags are compatible.
4. Separate the executable specification, proofs and I/O bindings. Give each boundary an input/output contract, possible failures, assumptions and a compiled conformance check. Keep policy out of the bindings. Specify the permitted runtime symbols for the freestanding artifact separately from the hosted development tools.
5. Use `lean4-vbm` to implement the operation. Map each obligation to a theorem or an explicit gap. Build the proof roots, audit axioms, replay proofs, check the linked artifact's actual imports and exercise the real entry point. Record commands and versions so another team can reproduce the evidence.
6. Commission an independent `lean4-spec-auditor` review, then `vbm-system-auditor` on the integrated path. Publish the supported scope and outstanding assumptions. Expand only after the first path works.

Deliver a buildable project, a worked operation and a reproducible evidence trail. No particular agent host, CI service or repository layout is required.
