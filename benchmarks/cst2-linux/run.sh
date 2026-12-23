#!/usr/bin/env bash
# One complete experiment, Linux x86-64. Use a clean copy for each run.
set -euo pipefail
cd "$(dirname "$0")"
umask 077
export LC_ALL=C.UTF-8 PYTHONDONTWRITEBYTECODE=1
export RUSTFLAGS='-C target-cpu=native' RAYON_NUM_THREADS=8 COL_HASH=sha256
export CARGO_TERM_COLOR=never CARGO_PROFILE_RELEASE_LTO=thin
unset CARGO_ENCODED_RUSTFLAGS CARGO_TARGET_DIR CARGO_BUILD_TARGET CST_VERIFY_CPU
export CARGO_BUILD_JOBS=8
if [[ -d vendor ]]; then
    test -s .cargo/config.toml
    export CARGO_NET_OFFLINE=true
fi
[[ $(uname -sm) = "Linux x86_64" ]]
for cmd in cargo rustc cc python3 lscpu tar sha256sum flock; do command -v "$cmd" >/dev/null; done
python3 -c 'import os,sys; assert sys.version_info >= (3,9) and len(os.sched_getaffinity(0))>=8'
exec 9>run.lock
flock -n 9 || exit 72
if [[ -e results || -e results.tar.gz ]]; then echo 'Use a fresh copy. Existing results preserved.' >&2; exit 73; fi
mkdir -p results/logs bin
trap 'rc=$?; echo "$rc" > exitcode; date -u; echo "END rc=$rc"' EXIT
echo running >exitcode
sha256sum --check SHA256SUMS >results/logs/inputs.log
cp SHA256SUMS results/source.sha256
{
    date -u
    uname -srm
    cat /etc/os-release
    lscpu
    lscpu -e
    free -h
    python3 -V
    rustc -vV
    cargo -Vv
    rustc -C target-cpu=native --print cfg
    grep Cpus_allowed_list /proc/self/status
    echo "RUSTFLAGS=$RUSTFLAGS CARGO_PROFILE_RELEASE_LTO=$CARGO_PROFILE_RELEASE_LTO RAYON_NUM_THREADS=8 COL_HASH=sha256"
    for n in cpu.max memory.max cpu.stat; do
        if [[ -f "/sys/fs/cgroup/$n" ]]; then echo "$n"; cat "/sys/fs/cgroup/$n"; fi
    done
} >results/logs/environment.txt
echo "Begin $(date -u) $(rustc -V)"
cargo_job() {
    local crate=$1 field=$2 action=$3
    shift 3
    local -a args=(--manifest-path "$crate/Cargo.toml" --target-dir "target/$crate" --release --locked)
    if [[ "$field" = baby ]]; then args+=(--features baby); fi
    local log="results/logs/$action-$crate-$field.log"
    echo "$(date -u +%T) $action $crate $field"
    if [[ "$action" = test ]]; then
        CARGO_PROFILE_RELEASE_LTO=off cargo "$action" "$@" "${args[@]}" >"$log" 2>&1 || { tail -40 "$log";return 1; }
    else
        cargo "$action" "$@" "${args[@]}" >"$log" 2>&1 || { tail -40 "$log";return 1; }
    fi
}
for f in koala baby; do
    cargo_job base "$f" test --lib --tests
    cargo_job p1 "$f" test --lib --test p1_tests
done
for f in koala baby; do
    cargo_job base "$f" build --bins
    cp target/base/release/column-switch31 "bin/hybrid_$f"
    cp target/base/release/rational "bin/v4_$f"
    cargo_job p1 "$f" build --bin p1
    cp target/p1/release/p1 "bin/p1_$f"
done
cargo_job p3sha both build --bin p3-whir-sha
cp target/p3sha/release/p3-whir-sha bin/sha
sha256sum bin/{hybrid_koala,hybrid_baby,p1_koala,p1_baby,v4_koala,v4_baby,sha} >results/binaries.sha256
run_panel() {
    local name=$1 first=$2
    shift 2
    local -a cpu_args=()
    if [[ -n "${VERIFY_CPU:-}" ]]; then cpu_args+=(--cpu "$VERIFY_CPU"); fi
    echo "$(date -u +%T) $name"
    python3 -Bu bench.py --first "$first" --out "results/$name" "${cpu_args[@]}" "$@" | tee "results/logs/$name.log"
}
run_panel smoke 71100 --smoke
run_panel first 72100 --samples 24
run_panel second 72124 --samples 24
python3 -B combine.py results/first results/second results/pooled
sha256sum -c results/binaries.sha256
python3 -B audit.py results | tee results/logs/audit.log
(
    cd results
    find . -type f ! -name CHECKSUMS -print0 | LC_ALL=C sort -z | xargs -0 sha256sum >CHECKSUMS
    sha256sum -c --quiet CHECKSUMS
)
tar -czf results.tar.gz results
sha256sum results.tar.gz
