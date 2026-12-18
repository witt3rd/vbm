# Code placement: core first, then the family, then the product

Independent agents working in parallel reinvent the same small things, because nothing tells them not to and no gate can see it. One sweep, after a single afternoon of parallel work on a few repositories, found 71 names defined in more than one of them, a rational-number type in three places, and ten hand-written sorts in one repository, while the proof assistant's own core already ships exact rationals and a verified merge sort with its lemmas, and the standard library ships calendar dates. Every copy is trusted code, a surface to prove or to attack, and a place for behaviour to drift.

## Reuse order for the family

Start from the required behavior, proof obligations, deployment targets and resource budgets. Check the pinned versions, not just package names. Follow this order:

1. **Lean `Init` and `Std`.** Use the existing implementation when it meets the contract. Prove missing properties on the functions actually called. For HTTP framing, inspect `Std.Http.Protocol.H1` before writing a parser.
2. **Existing VBM libraries.** [Pin](vendor-and-pin.md) the compatible implementation. Preserve deliberate specializations: use `vbm-json` for the family's SIMD JSON path, even when `Std.Http` handles the surrounding HTTP message. A generic codec is not a substitute for that performance contract.
3. **Extend VBM.** Add only the missing reusable behavior, proofs or measured optimization to the library that owns the concept. Apply [library design](library-design.md) before creating a package. A planned registry entry is not an implementation or a mandate to build one.
4. **Product Lean.** Keep product-specific decisions here, including which providers to try and when to retry. Mark unstable general code as a candidate for extraction in its first consumer.
5. **Generate target code and bindings.** Compile Lean to the target (including C23); generate mechanical interfaces rather than maintaining a second implementation or hand-copying signatures.
6. **Handwrite only irreducible foreign effects.** Prefer existing facilities for sockets, TLS and database access. Keep the adapter to byte movement, resource lifetimes and effect receipts. Do not put application decisions in the adapter or move them into another repository unchanged.

A match must respect the library's import rules. A freestanding `Init`-only target cannot silently acquire a hosted runtime. If a candidate falls short, name the specific gap and the evidence for it (for example, a target link failure, a conformance difference or a comparable benchmark). A missing proof alone calls for a proof, not a second implementation. Reuse does not extend a theorem to unproved dependencies: record the boundary in the trust ledger.

## The rule of two

A general thing defined in a SECOND repository is a defect on arrival. That is the moment to extract it into a library, or to adopt an existing implementation if one now fits. Extraction is complete only when the consumers call the shared implementation, the integration is checked and the superseded production copies are removed. Do not wait for a third copy: the second one is the cheapest to remove and the first time anyone can see the duplication.

## Who decides generality

Generality is a judgment (see `decision-kinds.md`): a person makes it, or a decision model whose typed answer a gate turns into a decision. Part of it is decidable, and that part is a gate:
- no private name in a library (the public lint);
- no import of a product module by a library;
- the sweep: the same top-level name defined in two repositories.

## What a gate can and cannot check

A duplicated-definitions sweep counts top-level names defined in more than one repository of the family, and reports the number and the names. It is a candidate card metric (not built). It sees a copy that kept its name; it cannot see one that was renamed, written differently, or written for a different type, and it cannot say whether a shared name is general or a coincidence. A name flagged twice is a question for the judgment above, not a verdict. Nothing a gate sees tells you that the core already had it: the first step is a habit of looking, and the rule is written down so that the agent looks.

## Failure modes

- **A micro-library for three theorems over the core.** A repository costs a release, a pin and a gate. It is worth it when there is a second consumer, or a non-trivial adapter (code that bridges the core's form to the one the family needs). Without either, the theorems stay incubated in their first consumer.
- **Extracting too early.** A thing still changing is incubated, not extracted; extract at its first stable point.
- **Calling everything general.** A product that pushes its specific rules into the family makes every library depend on one product's decisions. A library never imports a product.
- **Reimplementing for a small gap.** If the core is almost right, use it and prove the missing part on top; a copy that differs in one case is a worse trusted base than a lemma.

## What this does not claim

It does not say that duplicates are always wrong: a deliberate second implementation, such as a reference for differential testing, is a decision to record, not a defect. It does not say where the line between general and specific falls; that is a judgment, and the sweep only finds candidates. It does not say that a library is better than a local copy before there is a second user.
