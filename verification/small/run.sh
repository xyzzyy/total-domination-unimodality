#!/bin/sh
set -eu
cd "$(dirname "$0")"

for n in 2 3 4 5 6 7 8 9 10; do
    printf 'n=%s ' "$n"
    FULL_CHECK=1 .build/check -qd1 "$n"
done

unset FULL_CHECK
pids=
for shard in 0 1 2 3 4 5 6 7; do
    .build/check -qd1 11 "$shard/8" > ".build/order11.$shard.log" &
    pids="$pids $!"
done
for pid in $pids; do
    wait "$pid"
done
for shard in 0 1 2 3 4 5 6 7; do
    printf 'n=11 shard=%s/8 ' "$shard"
    cat ".build/order11.$shard.log"
done

printf 'n=12 junction enumeration '
FULL_CHECK=1 .build/skeleton
