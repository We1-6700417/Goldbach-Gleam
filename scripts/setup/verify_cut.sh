#!/usr/bin/env bash
# verify_cut.sh — run the collaborative repository's verification pipeline locally on a cut proof.
#
# Usage:  bash scripts/setup/verify_cut.sh <proof.lean> <parent_statement.txt> [reduce|check|refute]
#
# Steps:
#   1. the desk's static guard (tools/goldbach.py : local_check_proof), read-only from lean/gp;
#   2. copy the proof into the working clone under a temporary module name (the checker requires
#      theorem name = module name);
#   3. lake build of that module and of ResearchSupport.Defs with the pinned toolchain;
#   4. checklemma (the kernel checker Jenkins uses) on the frozen parent statement;
#   5. remove the temporary file, leaving the clone clean.  Nothing is claimed or submitted.
#
# Logs go to logs/verify_cut_<module>.log.
set -u
G=/d/math/Goldbach
export ELAN_HOME="$G/tools/elan"
export PATH="$ELAN_HOME/bin:$PATH"
PY=/c/Users/w1857/miniconda3/envs/goldbach/python.exe

PROOF=$1; STMT=$2; KIND=${3:-reduce}
[ -f "$PROOF" ] && [ -f "$STMT" ] || { echo "usage: verify_cut.sh <proof.lean> <parent_statement.txt> [reduce|check|refute]"; exit 2; }
cd "$G" || exit 2
# The checker runs inside lean/gp/lean, so it needs an absolute Windows path for the statement.
STMT_ABS=$(cygpath -w "$(realpath "$STMT")")
MOD="Conjectures.Cuts.VerifyTmp$(date +%H%M%S)"
NAME=${MOD##*.}          # file name is the last component of the module name
DEST="$G/lean/gp/lean/Conjectures/Cuts/$NAME.lean"
LOG="$G/logs/verify_cut_$NAME.log"
cleanup() { rm -f "$DEST"; }
trap cleanup EXIT
step() { echo "[$(date '+%H:%M:%S')] $*" | tee -a "$LOG"; }

step "1/4 static guard"
"$PY" -I scripts/screen/verify_guard.py "$PROOF" --module "$MOD" 2>&1 | tee -a "$LOG"
[ "${PIPESTATUS[0]}" -eq 0 ] || { step "GUARD REFUSED"; exit 1; }

step "2/4 stage as temporary module $MOD"
FIRST=$(grep -m1 -oE '^theorem[[:space:]]+[A-Za-z_][A-Za-z0-9_.]*' "$PROOF" | awk '{print $2}')
[ -n "$FIRST" ] || { step "no theorem declaration found"; exit 1; }
awk -v first="theorem $FIRST" -v repl="theorem $MOD" '!done && index($0, first) == 1 { sub(first, repl); done = 1 } { print }' "$PROOF" > "$DEST"
grep -q "^theorem $MOD" "$DEST" || { step "failed to rename the theorem"; exit 1; }

step "3/4 lake build (pinned Lean 4.36.0 + Mathlib)"
( cd lean/gp/lean && lake build "+$MOD" +ResearchSupport.Defs ) >> "$LOG" 2>&1 || { step "BUILD FAILED"; tail -30 "$LOG"; exit 1; }

step "4/4 checklemma $KIND"
( cd lean/gp/lean && GOLDBACH_IN_QUEUE=1 lake env .lake/build/bin/checklemma "$MOD" "$STMT_ABS" "$KIND" ) 2>&1 | tee -a "$LOG" | cut -c1-400 | grep -E '^(CHILD|ACCEPTED|REJECTED|CHECKER|checker)' 
VERDICT=$(grep -E '^(ACCEPTED|REJECTED)' "$LOG" | tail -1 | cut -c1-200)
step "verdict: ${VERDICT:-<none>}"
[ -n "$VERDICT" ] || { step "CHECKER FAULT (no verdict); see $LOG"; exit 1; }
[[ "$VERDICT" == ACCEPTED* ]]
