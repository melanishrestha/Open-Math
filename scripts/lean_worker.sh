#!/usr/bin/env bash
# One independent worker. Invoked from lean/ after the Lake build.
set -euo pipefail
: "${LEAN_PATH:?Run workers under lake env from the project directory}"
tmp=$1
source=$2
name=$(basename "$source" .lean)
case "$source" in
    ./*.lean)
        lean -DwarningAsError=true "$source" >"$tmp/$name" || {
            cat "$tmp/$name"
            exit 1
        }
        cat "$tmp/$name"
        leanchecker --verbose "$name" >"$tmp/$name.replay" 2>&1 || {
            tail -n 30 "$tmp/$name.replay"
            exit 1
        }
        grep -Fx "replaying $name" "$tmp/$name.replay"
        ;;
    ../tests/Inventory.lean)
        echo "Run the inventory separately." >&2
        exit 2
        ;;
    ../tests/*.lean)
        lean -DwarningAsError=true --stdin <"$source" >"$tmp/$name.probe" || {
            cat "$tmp/$name.probe"
            exit 1
        }
        echo "Passed $source"
        ;;
    *)
        echo "Unexpected Lean input $source" >&2
        exit 2
        ;;
esac
