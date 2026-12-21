#!/usr/bin/env bash
# Orders 13 and 14. PROOF.md gives the reduction that these runs complete.
# Requires a C17 compiler with unsigned __int128, Python 3, and nauty's geng.
# Set SANITIZE=1 to repeat the main modes under AddressSanitizer and
# UndefinedBehaviorSanitizer.
set -euo pipefail
cd "$(dirname "$0")"
mkdir -p .build
"${CC:-cc}" -std=c17 -O3 -Wall -Wextra -Werror -o .build/verifier verifier.c

run() {
    local log=$1
    shift
    /usr/bin/time -p .build/verifier "$@" > "$log" 2>&1
}

run order12_forced.log 12 audit
run order13.log 13 audit
run order13_all_edges.log 13 all-edges
run order13_all_labels.log 13 all-labels
run order14.log 14
run order14_edges.log 14 edges14 audit
run order14_all_edges.log 14 edges14 all-edges
run order14_two_forced.log 12 two-forced audit
run order14_one_forced.log 13 marked13 audit
python3 shape_counts.py > shape_counts.log

for n in 1 2 3 4 5 6 7 8; do
    printf 'n=%s\n' "$n"
    geng -q "$n" | .build/verifier brute
done > brute.log 2>&1

if [ "${SANITIZE:-0}" = 1 ]; then
    "${CC:-cc}" -std=c17 -O1 -g -fsanitize=address,undefined -fno-omit-frame-pointer \
        -o .build/verifier_sanitized verifier.c
    {
        .build/verifier_sanitized 12 two-forced audit
        .build/verifier_sanitized 13 audit
        .build/verifier_sanitized 13 marked13 audit
        .build/verifier_sanitized 14 edges14 audit
        geng -q 8 | .build/verifier_sanitized brute
    } > sanitizers.log 2>&1
fi
