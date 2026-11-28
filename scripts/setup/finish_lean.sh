#!/usr/bin/env bash
# finish_lean.sh — steps 5–6 of install_lean.sh, with a choice of network route for the Mathlib cache.
#   LEAN_CACHE_VIA_PROXY=1  (default)  download the cache through the local VPN port
#   LEAN_CACHE_VIA_PROXY=0             download directly from cache.mathlib.org
# On 2026-11-29 direct download ran at ~1 file/s (2.5 h for 9117 files); see logs/lake_cache_get*.log.
set -u
G=/d/math/Goldbach
PROXY=http://127.0.0.1:10808
export ELAN_HOME="$G/tools/elan"
export PATH="$ELAN_HOME/bin:$PATH"
export NO_PROXY=localhost,127.0.0.1 no_proxy=localhost,127.0.0.1
if [ "${LEAN_CACHE_VIA_PROXY:-1}" = "1" ]; then
  export HTTPS_PROXY=$PROXY HTTP_PROXY=$PROXY https_proxy=$PROXY http_proxy=$PROXY
  echo "route: cache via proxy $PROXY"
else
  unset HTTPS_PROXY HTTP_PROXY https_proxy http_proxy
  echo "route: cache direct"
fi
cd "$G/lean/gp/lean" || { echo "no lean dir"; exit 1; }
echo "[$(date '+%H:%M:%S')] lake exe cache get"
lake exe cache get > "$G/logs/lake_cache_get.log" 2>&1; rc=$?
tail -c 400 "$G/logs/lake_cache_get.log" | tr '\r' '\n' | tail -4
[ $rc -eq 0 ] || { echo "cache get failed (rc=$rc)"; exit 1; }
echo "[$(date '+%H:%M:%S')] lake build checklemma"
lake build checklemma > "$G/logs/lake_build_checklemma.log" 2>&1 || { echo "checklemma build failed"; tail -20 "$G/logs/lake_build_checklemma.log"; exit 1; }
ls -la .lake/build/bin/ 2>/dev/null | head
echo "[$(date '+%H:%M:%S')] DONE"
