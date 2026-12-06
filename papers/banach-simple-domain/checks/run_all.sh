#!/bin/bash
# Replays all exact checks of the hardening pass (run from anywhere).
set -e
D="$(cd "$(dirname "$0")" && pwd)"
python -X utf8 "$D/check_note1.py"
python -X utf8 "$D/check_hardening.py"
python -X utf8 "$D/check_basis.py"
python -X utf8 "$D/check_ore.py"
echo "PASS run_all"
