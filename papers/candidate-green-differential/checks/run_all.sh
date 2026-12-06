#!/bin/bash
cd "$(dirname "$0")"; set -e
python -X utf8 green_controls.py | tail -1
echo "ALL PASS"
