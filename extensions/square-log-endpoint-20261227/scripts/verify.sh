#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
target=DotJac20261227.DayActualCandidateCoverage177
src=DotJac20261227/DayActualCandidateCoverage177.lean
audit=AuditDayActualCandidateCoverage177.lean
out=.verification-run/"$(date -u +%Y%m%dT%H%M%SZ)-$$"
mkdir -p "$out"
run() {
  local kind="$1"; shift
  set +e
  "$@" >"$out/$kind.log" 2>&1
  local rc=$?
  set -e
  printf '%s\n' "$rc" >"$out/$kind.rc"
  if [[ $rc != 0 ]]; then tail -n 30 "$out/$kind.log"; return "$rc"; fi
  echo "$kind: RC0"
}
run source python3 scripts/check_sources.py
lean --version >"$out/lean-version.txt"
sha256sum lean-toolchain lake-manifest.json lakefile.toml "$src" "$audit" >"$out/before.sha256"
# Explicit optional Mathlib cache retrieval, not a change of pins.
if [[ "${CACHE_GET:-0}" == 1 ]]; then run mathlib-cache lake exe cache get Mathlib; fi
run build lake --no-cache --no-ansi build "+$target"
run strict lake env lean -DwarningAsError=true "$src"
run direct lake env leanchecker "$target"
run audit lake env lean -DwarningAsError=true "$audit"
run whitelist python3 scripts/check_axioms.py "$out/audit.log"
if [[ "${1:-}" == "--fresh" ]]; then
  run fresh lake env leanchecker --verbose --fresh "$target"
fi
sha256sum --check "$out/before.sha256"
run source-after python3 scripts/check_sources.py
printf 'Verification outputs: %s\n' "$out"
