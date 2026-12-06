#!/bin/bash
# run ratio_two_rank.py over [LO,HI] in chunks of 50, retrying a chunk if the shared machine runs out of memory
cd "$(dirname "$0")"
LO=$1; HI=$2; P=${3:-1000000007}
mkdir -p out/chunks
for ((a=LO; a<=HI; a+=50)); do
  b=$((a+49)); if ((b>HI)); then b=$HI; fi
  f=out/chunks/p${P}_${a}_${b}.out
  if grep -q "^PASS" "$f" 2>/dev/null; then continue; fi
  for try in 1 2 3 4 5 6 7 8; do
    python -X utf8 ratio_two_rank.py $a $b $P > "$f" 2>&1 && break
    sleep 40
  done
done
echo finished > out/chunks/done_${LO}_${HI}
