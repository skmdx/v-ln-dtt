#!/bin/sh
set -eu
case "$#:${1-}" in
    0:) set -- --rebuild ;;
    1:--fast) set -- ;;
    *) echo "Usage: sh verify.sh [--fast]" >&2; exit 2 ;;
esac

src=$(CDPATH='' cd -- "$(dirname -- "$0")" && pwd)
exec rocq-proof verify --root "$src" --entry theories/Metatheory.v --no-section-vars "$@"
