#!/bin/sh
# Checks the hypotheses (Python 3, stdlib) and computes P_{x,w} exactly (C++17).
set -e
cd "$(dirname "$0")"
python3 check_structure.py
c++ -O2 -std=c++17 klrec.cpp -o klrec
echo "--- S10 witness (expect ascending=[1,11,38,56,33,4], so mu = 4) ---"
./klrec 0543219876 5789023461 | tail -1
echo "--- S12 witness (expect ascending=[1,15,70,143,134,50,4], so mu = 4; ~30 s) ---"
./klrec 10765432ba98 479ab0135682 | tail -1
echo "(The S13 mu = 7 witness takes much longer; run ./klrec 54b2a10c87639 abc4567890123 to check it.)"
