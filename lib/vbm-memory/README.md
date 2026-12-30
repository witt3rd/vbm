# vbm-memory

**Verified agent memory.** The theory of what an agent's memory may and may not do, written once in Lean 4 and machine-checked: scopes (a class, a domain, an identity), verbatim append-only notes, recall that returns only what was retained, in the scopes asked for, and cites its sources, and supersession without deletion.

> **Status: pre-release.** The first slice only. Nothing is published to a package registry.

## What it is, and what it is not

A specification, its proofs, a reference model (a small in-memory implementation) and conformance vectors: language-neutral scenarios with their expected results, which any implementation runs in its own tests. It is not a retrieval engine: how relevant a note is, how hits are ranked and how many are shown belong to the implementation. What an implementation may return is the specification's.

## Authority

`VbmMemory.Authority` houses `VbmAuthority`, a pure policy over arbitrary resource keys and operations. The host supplies the authenticated actor and trusted current policy. One principal can act, own or author; claimed authorship is not an input to permission. Unknown ownership denies. Owners may act directly. Only the owner may issue or revoke an exact resource/operation grant. A grant cannot authorize a different operation, resource or recipient. Revocation removes delegated authority, not ownership. The policy snapshot is trusted state, never decoded from an operation's payload. A historical snapshot is not authority to act now.

The existing privacy rules still govern visibility across memory channels. Membership and recorded flow grants are not ownership or a right to write. Neither policy authenticates a network client.

## Memory at an occasion of use

Which histories must a reader distinguish at this decision? Supply a finite list of such pairs and the observations actually available in time to that reader. `Occasion.gaps` returns every supplied pair still indistinguishable. An unavailable path can be modeled by an explicit status, never assumed to have delivered its contents.

- **Coverage.** No gaps exactly when each required pair differs on at least one delivered observation.
- **Residual.** Adding observations need only separate the gaps left by the old ones, provided the old observations remain available unchanged. An integration that replaces or compresses them must be checked again against the original pairs.
- **Necessity.** Given full coverage, a path is indispensable exactly when it alone distinguishes some required pair. This is relative to the other paths, not a minimum-cost claim.

An arrival record cannot by itself tell a reader whether the arrival has already been acknowledged. The examples in `VbmMemoryProofs.Occasion` distinguish anticipation, arrival and acknowledgement. The results concern information available under the specified observations, not semantic accuracy, user intent, an obligation to greet, or whether any agent noticed the difference.

## Build and test

Prerequisites: `git`, [mise](https://mise.jdx.dev). `mise exec -- scripts/tier1.sh` is the gate (Lean 4.35.0, pinned in `mise.toml`).

## How it is built

Agents write it under mechanical gates instead of line-by-line review, to the [VBM standard](https://github.com/witt3rd/vbm). It lands directly on `main` with `.land/land-direct`, a pinned copy of [vbm-land](https://github.com/witt3rd/vbm-land).

## License

Apache-2.0. See [LICENSE](LICENSE) and [NOTICE](NOTICE).
