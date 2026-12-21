#!/usr/bin/env bash
set -euo pipefail
ulimit -c 0
here=$(cd "$(dirname "$0")" && pwd)
mkdir -p "${1:?supply the build directory}"
tools=$(cd "$1" && pwd)
report=$(cd "${2:?supply the results from check.sh}" && pwd)
repo="$tools/con-leche"
revision=2605918cd2ebcb897eb357b29d3a3b7f8298a31e
if [ ! -e "$repo" ]; then
    git init -q "$repo"
    git -C "$repo" remote add origin https://github.com/leanprover/con-leche.git
    git -C "$repo" fetch -q --depth 1 origin "$revision"
    git -C "$repo" checkout -q --detach "$revision"
fi
cd "$repo"
test "$(git rev-parse HEAD)" = "$revision"
test -z "$(git status --porcelain)"
lean --version | grep -F 'version 4.37.0'
lake build con-leche ConLeche.MainTheorem > "$report/model-build.log" 2>&1
tail -1 "$report/model-build.log"
lake env lean "$here/Model.lean" | tee "$report/model-proof.log"
exe="$repo/.lake/build/bin/con-leche"
cd "$report"
"$exe" -- suspensions.ndjson 2>&1 | tee con-leche.log
"$exe" -- control.ndjson > control-leche.log 2>&1
status=0
"$exe" -- wrong.ndjson > wrong-leche.log 2>&1 || status=$?
test "$status" -eq 1
grep -F 'type mismatch in theorem Suspension.Transfer.coordinate_pair_separator' wrong-leche.log
printf 'control con-leche=0\nwrong con-leche=%s\n' "$status" | tee model-control.log
