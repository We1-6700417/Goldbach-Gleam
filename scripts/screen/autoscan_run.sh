#!/usr/bin/env bash
# autoscan_run.sh — build the Lean files produced by `autoscan.py gen` inside the working clone,
# N lanes in parallel, then remove them (the clone must stay clean).
#
# Usage:  autoscan_run.sh SCAN_DIR [LANES]
# Logs:   SCAN_DIR/logs/<module>.log   Verdicts: SCAN_DIR/verdicts.json
set -u
G=/d/math/Goldbach
export ELAN_HOME="$G/tools/elan"
export PATH="$ELAN_HOME/bin:$PATH"
PY=/c/Users/w1857/miniconda3/envs/goldbach/python.exe
SCAN=$1; LANES=${2:-3}
L=$G/lean/gp/lean
mkdir -p "$SCAN/logs"
MODS=$(cd "$SCAN" && ls ScanTmp*.lean | sed 's/\.lean$//')
lane() {   # lane <index>: build every k-th module, k = index
  for m in $MODS; do
    i=${m#ScanTmp}; i=$((10#$i))
    [ $((i % LANES)) -eq "$1" ] || continue
    cp "$SCAN/$m.lean" "$L/Conjectures/Cuts/" || return
    ( cd "$L" && s=$(date +%s); lake build "+Conjectures.Cuts.$m" > "$SCAN/logs/$m.log" 2>&1
      echo "exit=$? secs=$(( $(date +%s) - s ))" >> "$SCAN/logs/$m.log" )
    rm -f "$L/Conjectures/Cuts/$m.lean"
    echo "[$(date '+%H:%M:%S')] done $m ($(tail -1 "$SCAN/logs/$m.log"))"
  done
}
t0=$(date +%s)
for k in $(seq 0 $((LANES - 1))); do lane $k & done
wait
rm -f "$L"/Conjectures/Cuts/ScanTmp*.lean
echo "wall $(( $(date +%s) - t0 )) s; clone dirty entries: $(cd "$G/lean/gp" && git status --porcelain | wc -l)"
"$PY" -I "$G/scripts/screen/autoscan.py" parse "$(cygpath -w "$SCAN/manifest.json")" \
   $(for f in "$SCAN"/logs/*.log; do cygpath -w "$f"; done)
