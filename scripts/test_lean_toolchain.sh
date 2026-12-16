#!/usr/bin/env bash
# Tier 1: single-source Lean toolchain drift guard (scripts/check-lean-toolchain.sh) + negative self-tests.
set -euo pipefail
export LC_ALL=C
cd "$(dirname "$0")/.."
. .land/tool/lib/ran.sh

fail() { echo "tier1: lean_toolchain: $*" >&2; exit 1; }

# 1. Real repository passes
scripts/check-lean-toolchain.sh >/dev/null && ran_case || fail "real repo failed check-lean-toolchain.sh"

# 2. Negative self-tests on an isolated fixture
T=$(mktemp -d); trap 'rm -rf "$T"' EXIT
mkdir -p "$T/lib/vbm-alpha"
printf "leanprover/lean4:v4.37.0\n" > "$T/lean-toolchain"
printf "leanprover/lean4:v4.37.0\n" > "$T/lib/vbm-alpha/lean-toolchain"
printf "[tools]\n\"github:leanprover/lean4\" = \"4.37.0\"\n" > "$T/lib/vbm-alpha/mise.toml"
touch "$T/lib/vbm-alpha/lakefile.lean"

scripts/check-lean-toolchain.sh --root "$T" >/dev/null && ran_case || fail "clean fixture failed"

# Drifted lib lean-toolchain must fail
printf "leanprover/lean4:v4.36.0\n" > "$T/lib/vbm-alpha/lean-toolchain"
must_fail "drifted lib lean-toolchain" scripts/check-lean-toolchain.sh --root "$T"
printf "leanprover/lean4:v4.37.0\n" > "$T/lib/vbm-alpha/lean-toolchain"

# Drifted lib mise.toml must fail
printf "[tools]\n\"github:leanprover/lean4\" = \"4.35.0\"\n" > "$T/lib/vbm-alpha/mise.toml"
must_fail "drifted lib mise.toml" scripts/check-lean-toolchain.sh --root "$T"
printf "[tools]\n\"github:leanprover/lean4\" = \"4.37.0\"\n" > "$T/lib/vbm-alpha/mise.toml"

# Missing lib lean-toolchain when lakefile.lean exists must fail
rm "$T/lib/vbm-alpha/lean-toolchain"
must_fail "missing lib lean-toolchain" scripts/check-lean-toolchain.sh --root "$T"
printf "leanprover/lean4:v4.37.0\n" > "$T/lib/vbm-alpha/lean-toolchain"

# Missing root lean-toolchain must fail
rm "$T/lean-toolchain"
must_fail "missing root lean-toolchain" scripts/check-lean-toolchain.sh --root "$T"

ran_done lean_toolchain
