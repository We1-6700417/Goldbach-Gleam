#!/usr/bin/env bash
# install_lean.sh — self-contained Lean toolchain for the Goldbach project (Windows, Git Bash).
#
# Installs, in this order:
#   1. elan, portably, under D:\math\Goldbach\tools\elan        (PATH is NOT modified)
#   2. a dedicated clone of goldbach-proofs under lean/gp        (the working clone for claim/submit)
#   3. Lean 4.36.0, the version pinned by the repository's lean-toolchain
#   4. the Mathlib .olean cache (several GB) into lean/gp/lean/.lake
#   5. checklemma, the kernel checker Jenkins uses
#
# GitHub is reached through the local VPN port; the Mathlib cache host (Azure) is reached directly.
# Usage: bash scripts/setup/install_lean.sh      (log: logs/install_lean.log)
set -u
G=/d/math/Goldbach
export ELAN_HOME="$G/tools/elan"
PROXY=http://127.0.0.1:10808
export HTTPS_PROXY=$PROXY HTTP_PROXY=$PROXY https_proxy=$PROXY http_proxy=$PROXY
export NO_PROXY=localhost,127.0.0.1 no_proxy=localhost,127.0.0.1
TOOLCHAIN=leanprover/lean4:v4.36.0
LEAN_VER=4.36.0
mkdir -p "$ELAN_HOME" "$G/tools/toolchains" "$G/logs" "$G/lean"
step(){ echo "[$(date '+%H:%M:%S')] $*"; }
fail(){ echo "[$(date '+%H:%M:%S')] FAILED: $*" >&2; exit 1; }

step "1/6 elan: download + install (portable, no PATH change)"
cd "$ELAN_HOME" || fail "elan dir"
curl -sS -L --retry 3 -m 600 -o elan.zip \
  "https://github.com/leanprover/elan/releases/latest/download/elan-x86_64-pc-windows-msvc.zip" || fail "elan download"
unzip -o -q elan.zip -d elan_tmp || fail "elan unzip"
./elan_tmp/elan-init.exe -y --default-toolchain none --no-modify-path || fail "elan-init"
export PATH="$ELAN_HOME/bin:$PATH"
elan --version || fail "elan"

step "2/6 clone goldbach-proofs (dedicated working clone)"
[ -d "$G/lean/gp/.git" ] || git clone https://github.com/CGandGameEngineLearner/goldbach-proofs.git "$G/lean/gp" || fail "clone"
git -C "$G/lean/gp" log -1 --format='%H %cd'

step "3/6 toolchain $TOOLCHAIN"
if elan toolchain list 2>/dev/null | grep -q "v$LEAN_VER"; then
  echo "already installed"
else
  step "3a download tarball via proxy (resume until complete)"
  URL="https://releases.lean-lang.org/lean4/v$LEAN_VER/lean-$LEAN_VER-windows.tar.zst"
  OUT="$G/tools/lean-$LEAN_VER-windows.tar.zst"
  EXPECTED=615922273     # Content-Length reported by the server on 2026-11-29
  for i in $(seq 1 60); do
    sz=$(stat -c %s "$OUT" 2>/dev/null || echo 0)
    [ "$sz" -ge "$EXPECTED" ] && break
    # The VPN connection drops every few minutes on a large file; -C - resumes from what is on disk.
    curl -sS -L -C - -m 1800 -o "$OUT" "$URL" || echo "   attempt $i interrupted at $(stat -c %s "$OUT" 2>/dev/null) bytes; resuming"
    sleep 2
  done
  sz=$(stat -c %s "$OUT" 2>/dev/null || echo 0)
  [ "$sz" -ge "$EXPECTED" ] || fail "toolchain download incomplete ($sz / $EXPECTED bytes)"
  step "3b extract"
  (cd "$G/tools/toolchains" && /c/Windows/System32/tar.exe -xf "../lean-$LEAN_VER-windows.tar.zst") || fail "tar"
  TC_DIR=$(find "$G/tools/toolchains" -maxdepth 1 -mindepth 1 -type d | head -1)
  [ -n "$TC_DIR" ] || fail "extracted toolchain dir not found"
  step "3c link $TC_DIR -> $TOOLCHAIN"
  elan toolchain link "$TOOLCHAIN" "$TC_DIR" || fail "link"
fi

step "4/6 verify: lake env lean --version (inside lean/)"
cd "$G/lean/gp/lean" || fail "no lean dir"
lake env lean --version || fail "lean version"

step "5/6 Mathlib cache: lake exe cache get   (log: logs/lake_cache_get.log)"
# The Azure cache host answers directly; unset the proxy so the many parallel curl calls go there.
unset HTTPS_PROXY HTTP_PROXY https_proxy http_proxy
lake exe cache get > "$G/logs/lake_cache_get.log" 2>&1; rc=$?
tail -5 "$G/logs/lake_cache_get.log"
[ $rc -eq 0 ] || fail "cache get (rc=$rc)"

step "6/6 build the checker Jenkins uses (checklemma)"
lake build checklemma > "$G/logs/lake_build_checklemma.log" 2>&1 || fail "checklemma build"
ls -la .lake/build/bin/ 2>/dev/null | head
step "DONE"
