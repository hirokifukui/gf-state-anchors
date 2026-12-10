#!/usr/bin/env bash
# Rebuild the time-consistency harness inputs from the stored outputs: columns D BT GFlo GFhi, descent 20 m/min.
# The case lists themselves were selected earlier; the script that selected them is not included.
# Usage: bash tc_inputs.sh  ->  hwos_tc_in.txt, ostc4_tc_in.txt
cd "$(dirname "$0")"
awk '{print $1,$2,$3,$4,20}' hwos_timeconsistency.txt  > hwos_tc_in.txt
awk '{print $1,$2,$3,$4,20}' ostc4_timeconsistency.txt > ostc4_tc_in.txt
