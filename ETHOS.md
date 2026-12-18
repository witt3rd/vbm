# What we mean by verified

Start with the failure a user cannot afford. Work backwards from the point where the system could cause it. A green build answers a narrower question.

Consider a connection that drops after a model emits a tool call but before it finishes the response. Proving that a completion event sets a terminal bit says nothing about whether a caller can execute that tool when the event never arrives. The property we need is that an unfinished stream cannot authorize execution. Follow that claim through the decoder, the adapter and the consumer that invokes the tool.

For each consequential claim, ask four questions:

1. **Proof validity.** What exactly did the kernel check, and on which assumptions? Show a concrete case that satisfies the hypotheses. Try to construct a counterexample to the intended claim, not just to its formal wording.
2. **Coverage.** What could still go wrong if every theorem were true? Include interruption, replay, missing evidence and refusal. Record omissions as open obligations. A theorem count is not a measure of safety.
3. **Runtime fidelity.** Which production entry point uses the proved decision? Trace the actual values and effects. A parallel implementation, a discarded verdict or a permissive fallback breaks the argument. Check the compiled boundary where the proof ends.
4. **Boundary integrity.** Name what we trust outside the proof. Show that the system refuses the prohibited effect when evidence is absent, malformed or stale. Plant a fault and demonstrate that the check catches it. A failed analyzer is not an empty finding.

Audit in order of consequence. A change that protects every consumer belongs in the shared library. A consumer still owes evidence that its integration preserves the property. Distinguish what is proved, what was observed and what remains assumed.

Spend verification resources deliberately. Share work across identical inputs, isolate independent checks and bind release evidence to the exact candidate. Never improve a score by moving the boundary, dropping a failure or weakening the claim.
