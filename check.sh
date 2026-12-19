#!/usr/bin/env bash
set -euo pipefail

export PATH="$HOME/.elan/bin:$PATH"

echo "=== 1. Building EulerNonexistence ==="
lake build

echo "=== 2. Scanning for sorry / admit / custom axiom declarations ==="
python3 - <<'PY'
import glob, re, sys

bad = []
for path in sorted(glob.glob("proof/*.lean") + glob.glob("support/*.lean")):
    with open(path) as f:
        src = f.read()
    # Strip block comments (including doc comments) and line comments
    src = re.sub(r"/-.*?-/", "", src, flags=re.S)
    src = re.sub(r"--.*", "", src)
    for idx, line in enumerate(src.splitlines(), 1):
        if re.search(r"\b(sorry|admit)\b", line) or re.match(r"^\s*axiom\b", line):
            bad.append(f"{path}:{idx}: {line.strip()}")

if bad:
    print("ERROR: Found sorry, admit, or axiom declaration:")
    for b in bad:
        print(" ", b)
    sys.exit(1)
print("OK: zero sorry / admit / axiom declarations in code.")
PY

echo "=== 3. Checking #print axioms for all 21 exported results ==="
OUT="$(lake env lean --stdin <<'EOF'
import NewProofMain

#print axioms CurrentEuler.Main.proposition5_half_disk_nonexistence
#print axioms CurrentEuler.Main.theorem1_critical_nonexistence
#print axioms CurrentEuler.Main.corollary2_no_swirl_stagnation
#print axioms CurrentEuler.Main.corollary2_sublinear_variant
#print axioms CurrentEuler.Main.corollary3_no_derivative_decay
#print axioms CurrentEuler.Main.corollary4_sublinear_meridional_velocity
#print axioms CurrentEuler.Main.proposition5_half_disk
#print axioms CurrentEuler.Main.remark6_linear_growth_example
#print axioms CurrentEuler.Main.lemma7_vorticity_on_critical_set
#print axioms CurrentEuler.Main.lemma8_part_i_dense_regular_values
#print axioms CurrentEuler.Main.lemma8_part_ii_regular_level_arc
#print axioms CurrentEuler.Main.lemma9_lyapunov_function
#print axioms CurrentEuler.Main.lemma10_lyapunov_min_set
#print axioms CurrentEuler.Main.lemma10_backward_speed_bound
#print axioms CurrentEuler.Main.proposition11_local_min
#print axioms CurrentEuler.Main.lemma12_transverse_fibers
#print axioms CurrentEuler.Main.lemma13_dilation_general
#print axioms CurrentEuler.Main.lemma14_confinement
#print axioms CurrentEuler.Main.lemma15_transverse_analyticity
#print axioms CurrentEuler.Main.lemma16_vacuum_continuation
#print axioms CurrentEuler.Main.appendixB1_elliptic_system
EOF
)"
echo "$OUT"

if echo "$OUT" | grep -qE 'sorryAx|Lean\.ofReduceBool|Lean\.trustCompiler'; then
  echo "ERROR: Non-standard axiom detected!"
  exit 1
fi

echo "=== 4. Running lake comparator against challenge/Challenge.lean ==="
./run_comparator.sh

echo "=== ALL CHECKS PASSED ==="
