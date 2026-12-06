#!/usr/bin/env bash
# Replays the independent exact checks of the hardening pass for the paper orders-4-6, one script at a time.
# Usage:  bash run_all.sh [full]
#   default: indep_windows.py runs in quick mode (skips the (3,3) natural-slope Poisson window, about 170 s);
#   full   : runs it as well.  Total: about 2 min by default, about 5 min with full.  Memory: under 400 MB.
# Field of every computation: Q (exact).  No Groebner basis, no external solver, no Lean (Lean goes through the gate).
# The paper's own script is replayed last (read-only folder; SymPy Groebner over Q for two small windows, about 40 s).
set -u
here="$(cd "$(dirname "$0")" && pwd)"
cd "$here" || exit 1
export PYTHONDONTWRITEBYTECODE=1
mode="quick"; [ "${1:-}" = "full" ] && mode=""
fail=0
run() { # name, time limit in seconds, command...
  local name="$1" tl="$2"; shift 2
  echo "== $name"
  timeout "$tl" "$@" > "$name.log" 2>&1
  local rc=$?
  tail -n 1 "$name.log"
  if [ $rc -ne 0 ]; then echo "   exit code $rc"; fail=1; fi
}
run indep_global 300 python -X utf8 indep_global.py
run indep_pe     300 python -X utf8 indep_pe.py
run indep_local  300 python -X utf8 indep_local.py
if [ -z "$mode" ]; then run indep_windows 800 python -X utf8 indep_windows.py
else run indep_windows_quick 400 python -X utf8 indep_windows.py quick; fi
orig="$here/../../../orders-4-6/checks"
if [ -f "$orig/check_orders46.py" ]; then
  echo "== rerun_original (the paper's script)"
  ( cd "$orig" && timeout 600 python -X utf8 check_orders46.py ) > "$here/rerun_original.log" 2>&1 || fail=1
  tail -n 1 "$here/rerun_original.log"
fi
if [ $fail -eq 0 ]; then echo "PASS run_all"; else echo "FAIL run_all"; exit 1; fi
