#!/bin/bash
# Rebuilds P* and runs every check.  Each script prints PASS/FAIL and exits non-zero on failure.
cd "$(dirname "$0")"
set -e
python -X utf8 build_pstar.py        > logs/build_pstar.log
python -X utf8 verify_periods.py     > logs/verify_periods.log
python -X utf8 verify_local.py       > logs/verify_local.log
python -X utf8 verify_trace.py       > logs/verify_trace.log
python -X utf8 verify_toy.py         > logs/verify_toy.log
python -X utf8 verify_series.py      > logs/verify_series.log
python -X utf8 verify_p0.py          > logs/verify_p0.log
python -X utf8 verify_flat_trace.py   > logs/verify_flat_trace.log
echo ALL PASS
# beyond fourteen (slow, about 8 minutes): scalar edit giving P**, then checks with PFILE=pstar2.json
if [ "$1" = "extend" ]; then
python -X utf8 extend_scalar.py 19 30 > logs/extend_scalar.log
PFILE=pstar2.json python -X utf8 verify_periods.py pstar2.json 22 > logs/verify_periods_pstar2.log
PFILE=pstar2.json python -X utf8 verify_local.py > logs/verify_local_pstar2.log
PFILE=pstar2.json python -X utf8 verify_trace.py > logs/verify_trace_pstar2.log
PFILE=pstar2.json KMAX=19 python -X utf8 verify_series.py > logs/verify_series_pstar2.log
fi
