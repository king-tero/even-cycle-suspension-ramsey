#!/usr/bin/env bash
set -euo pipefail
root=$(cd "${1:?supply the path to the extracted suspensions directory}/lean" && pwd)
mkdir -p "${2:?supply a build directory}"
tools=$(cd "$2" && pwd)
cd "$root"
export PATH="$(lean --print-prefix)/bin:$PATH"
lean --version | grep -F 'version 4.34.1'
cd "$tools"

checkout() {
    local name="$1" upstream="$2" revision="$3"
    if [ ! -e "$name" ]; then
        git init -q "$name"
        git -C "$name" remote add origin "https://github.com/$upstream.git"
        git -C "$name" fetch -q --depth 1 origin "$revision"
        git -C "$name" checkout -q --detach "$revision"
    fi
    test "$(git -C "$name" rev-parse HEAD)" = "$revision"
    test -z "$(git -C "$name" status --porcelain)"
    printf '%s %s\n' "$name" "$revision"
}

checkout lean4export leanprover/lean4export 076e8e57707e813375e8f9da8bf989799ace9680
checkout con-ron leanprover/con-ron 204009c7a601a060ccbbfb5c823013f36bf48591
checkout nanoda_lib ammkrn/nanoda_lib 7aa17cf6d5aca6a298db935f5a317076db2d1e25
lake -d lean4export build
cargo build --locked --release --jobs 4 --manifest-path con-ron/Cargo.toml -p con-ron
cargo build --locked --release --jobs 4 --manifest-path nanoda_lib/Cargo.toml

