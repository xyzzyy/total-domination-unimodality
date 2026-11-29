#!/bin/sh
set -eu
cd "$(dirname "$0")"
mkdir -p .build
cd .build

if [ ! -f nauty2_9_3/makefile ]; then
    curl -fLsS https://pallini.di.uniroma1.it/nauty2_9_3.tar.gz -o nauty2_9_3.tar.gz
    tar -xzf nauty2_9_3.tar.gz
    (cd nauty2_9_3 && ./configure --disable-popcnt)
fi

cd nauty2_9_3
make geng
"${CC:-cc}" -O3 -DWORDSIZE=32 -DMAXN=32 -DOUTPROC=check_graph -DSUMMARY=report \
    -I. -o ../check geng.c ../../exhaustive.c gtoolsW.o nautyW1.o nautilW1.o \
    naugraphW1.o schreierW.o naurng.o
"${CC:-cc}" -O3 -DWORDSIZE=32 -DMAXN=32 -I. -o ../skeleton \
    ../../skeleton.c ../../exhaustive.c gtoolsW.o nautyW1.o nautilW1.o \
    naugraphW1.o schreierW.o naurng.o
