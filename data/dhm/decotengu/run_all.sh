#!/usr/bin/env bash
# Run DecoTengu on all grids with every anchor, then count. About five minutes on one core. Python standard library only.
# Needs drivers/build/decotengu (cd ../../../drivers && bash build_all.sh decotengu).
set -euo pipefail
cd "$(dirname "$0")"
SRC=${1:-../../../drivers/build/decotengu/decotengu-0.14.1}
for a in own same 12 21 30; do for g in bt gl b eq; do python3 -O dt_runs.py "$SRC" "$a" "$g" "dt_${g}_${a}.jsonl"; done; done
python3 count.py > count.out
