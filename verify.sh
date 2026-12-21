#!/bin/sh
# Verify an isolated build, then check the exported dependency closure.
set -eu
case "$#:${1-}" in
    0:) set -- --rebuild ;;
    1:--fast) set -- ;;
    *) echo "Usage: sh verify.sh [--fast]" >&2; exit 2 ;;
esac

src=$(CDPATH='' cd -- "$(dirname -- "$0")" && pwd)
tmp_base=${TMPDIR:-"$src/../../../tmp/volatile"}
mkdir -p "$tmp_base"
build=$(CDPATH="" cd -- "$tmp_base" && mktemp -d "$PWD/vln-verify.XXXXXXXX")
trap 'rm -rf -- "$build"' EXIT
trap 'exit 1' HUP INT TERM

rocq-proof audit --root "$src" --entry theories/Metatheory.v --no-section-vars --strict
rocq-proof verify --root "$src" "$@" --kernel --strict --export-vo "$build"
# rocq check accepts declared axioms, so also require an empty summary.
if ! rocq check -silent -o -Q "$build/theories" VLN VLN.Metatheory >"$build/context" 2>&1; then
    cat "$build/context" >&2
    exit 1
fi
cat "$build/context"
grep -q '^[*] Axioms: <none>[[:space:]]*$' "$build/context"
