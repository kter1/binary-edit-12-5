#!/bin/sh
set -eu
ulimit -c 0
cd "$(dirname "$0")/lean"
export LEAN_PATH="$PWD/../work-sample"
mkdir "$LEAN_PATH"
toolchain=$(lean --print-prefix)
lean --version
/usr/bin/clang --version | head -2
echo 'Engine and Jobs freshly compiled using /usr/bin/clang, -O2. Linker via leanc.'
for m in Engine Jobs; do
  lean -j1 -DwarningAsError=true -o "../work-sample/$m.olean" -c "../work-sample/$m.c" "./$m.lean"
  /usr/bin/clang -O2 -DLEAN_EXPORTING -I"$toolchain/include" -c "../work-sample/$m.c" -o "../work-sample/$m.o"
done
leanc -shared ../work-sample/Engine.o ../work-sample/Jobs.o -o ../work-sample/libJobs.dylib
run_one(){
  sec=$(date +%s)
  lean -j1 -DwarningAsError=true "--plugin=$LEAN_PATH/libJobs.dylib=initialize_Jobs" -o "../work-sample/Shard$1.olean" "./Shard$1.lean" > "../work-sample/Shard$1.log" 2>&1
  grep -q "passed$1._native.native_decide.ax_1_1" "../work-sample/Shard$1.log"
  echo "PASS new native evaluation of part $1 in $(($(date +%s)-sec)) seconds"
}
run_one 000 & a=$!
run_one 128 & b=$!
run_one 255 & c=$!
wait "$a"
wait "$b"
wait "$c"
cat ../work-sample/Shard*.log
