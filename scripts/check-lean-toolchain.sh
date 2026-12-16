#!/usr/bin/env bash
# Single-source Lean toolchain drift guard: every Lean library under lib/vbm-* must pin the exact
# toolchain declared in the repository root lean-toolchain (both lib/*/lean-toolchain and the
# github:leanprover/lean4 pin in lib/*/mise.toml).
set -euo pipefail
export LC_ALL=C

root=
while [ $# -gt 0 ]; do
  case $1 in
    --root) root=${2:?--root requires a directory}; shift ;;
    -h|--help) echo "usage: check-lean-toolchain.sh [--root DIR]"; exit 0 ;;
    *) echo "check-lean-toolchain: unknown argument: $1" >&2; exit 2 ;;
  esac
  shift
done
[ -n "$root" ] || root=$(cd "$(dirname "$0")/.." && pwd)

root_tc="$root/lean-toolchain"
if [ ! -f "$root_tc" ]; then
  echo "check-lean-toolchain: missing root lean-toolchain at $root_tc" >&2
  exit 1
fi

expected=$(tr -d "[:space:]" < "$root_tc")
if ! [[ "$expected" =~ ^leanprover/lean4:v([0-9]+\.[0-9]+\.[0-9]+.*)$ ]]; then
  echo "check-lean-toolchain: invalid root lean-toolchain format: $expected" >&2
  exit 1
fi
expected_ver="${BASH_REMATCH[1]}"

bad=0
checked=0
for d in "$root"/lib/vbm-*; do
  [ -d "$d" ] || continue
  name=$(basename "$d")
  has_lake=0
  if [ -f "$d/lakefile.lean" ] || [ -f "$d/lakefile.toml" ] || [ -f "$d/lean-toolchain" ]; then
    has_lake=1
  fi
  [ "$has_lake" = 1 ] || continue
  checked=$((checked + 1))

  tc_file="$d/lean-toolchain"
  if [ ! -f "$tc_file" ]; then
    echo "DRIFT: lib/$name/lean-toolchain is missing (expected $expected)" >&2
    bad=1
  else
    got=$(tr -d "[:space:]" < "$tc_file")
    if [ "$got" != "$expected" ]; then
      echo "DRIFT: lib/$name/lean-toolchain is $got (expected $expected)" >&2
      bad=1
    fi
  fi

  mise_file="$d/mise.toml"
  if [ -f "$mise_file" ] && grep -q "github:leanprover/lean4" "$mise_file"; then
    got_ver=$(sed -n 's/.*"github:leanprover\/lean4"[[:space:]]*=[[:space:]]*"\([^"]*\)".*/\1/p' "$mise_file" | head -n 1)
    if [ "$got_ver" != "$expected_ver" ]; then
      echo "DRIFT: lib/$name/mise.toml pins github:leanprover/lean4 = \"${got_ver:-<missing>}\" (expected \"$expected_ver\")" >&2
      bad=1
    fi
  fi
done

if [ "$checked" = 0 ]; then
  echo "check-lean-toolchain: no Lean libraries found under $root/lib/vbm-*" >&2
  exit 1
fi

if [ "$bad" != 0 ]; then
  exit 1
fi

echo "check-lean-toolchain: ok ($checked libraries pinned to $expected)"
