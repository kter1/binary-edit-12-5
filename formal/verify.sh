#!/bin/sh
# Verify from source with the pinned Lean toolchain. Start from a clean directory.
set -eu
umask 077
ulimit -c 0
cd "$(dirname "$0")"
export PYTHONDONTWRITEBYTECODE=1
if [ "$#" -gt 2 ] || { [ "$#" -eq 2 ] && [ "$2" != "--resume" ]; }; then
  echo 'Usage: sh verify.sh [workers] [--resume]' >&2
  exit 2
fi
if [ "${2:-}" != "--resume" ] && { [ -e work ] || [ -L work ]; }; then
  echo 'Existing formal/work directory. Use a clean extraction or explicitly request --resume.' >&2
  exit 2
fi
python3 -B audit.py --source-only
python3 -u run.py -j "${1:-4}"
sh table
export LEAN_PATH="$PWD/work"
(
  cd lean
  for m in Sound Evidence Controls Assemble; do
    lean -j1 -DwarningAsError=true -o "../work/$m.olean" "./$m.lean"
  done
)
python3 -u assemble.py
