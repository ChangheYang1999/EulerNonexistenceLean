# EulerNonexistence (Lean 4 Formalization)

Machine-verified Lean 4 (`v4.29.0`) formalization of the **current proof** of nonexistence of critical self-similar axisymmetric Euler solutions with swirl.

This repository contains **only** the current proof (`proof/`) and the minimal transitive set of analytic, elliptic, ODE, and topological support lemmas it imports (`support/`). All superseded proof modules (the old chamber/contour/center-manifold proof) have been removed.

## Directory Layout

```text
.
├── lean-toolchain      # Lean 4 v4.29.0
├── lakefile.toml       # Lake build configuration (Support + NewProofMain)
├── lake-manifest.json  # Pinned Mathlib4 commit
├── check.sh            # Full build, sorry/axiom scan, and #print axioms audit
├── proof/              # The 10 modules of the current proof
│   ├── NewProofMain.lean
│   ├── Section1Results.lean
│   ├── Section2Global.lean
│   ├── Section2Manifold.lean
│   ├── Section3Chart.lean
│   ├── Section3Confinement.lean
│   ├── Section3Analytic.lean
│   ├── AppendixADilation.lean
│   ├── AppendixBSystem.lean
│   └── AppendixBAnalytic.lean
└── support/            # 180 minimal support modules (no old proof drivers)
```

## Mapping to the Manuscript

| Manuscript Result | Lean Declaration | File |
|---|---|---|
| Theorem 1 (`thm:main`) | `CurrentEuler.Main.theorem1_critical_nonexistence` | `proof/NewProofMain.lean`, `proof/Section1Results.lean` |
| Corollary 2 (`cor:no-swirl-stagnation`) | `CurrentEuler.Main.corollary2_no_swirl_stagnation` | `proof/NewProofMain.lean`, `proof/Section1Results.lean` |
| Corollary 2 (sublinear variant) | `CurrentEuler.Main.corollary2_sublinear_variant` | `proof/NewProofMain.lean`, `proof/Section1Results.lean` |
| Corollary 3 (`cor:decay`) | `CurrentEuler.Main.corollary3_no_derivative_decay` | `proof/NewProofMain.lean`, `proof/Section1Results.lean` |
| Corollary 4 (`cor:sublinear`) | `CurrentEuler.Main.corollary4_sublinear_meridional_velocity` | `proof/NewProofMain.lean`, `proof/Section1Results.lean` |
| Proposition 5 (`lem:disk`) | `CurrentEuler.Main.proposition5_half_disk_nonexistence`, `CurrentEuler.Main.proposition5_half_disk` | `proof/NewProofMain.lean`, `proof/Section2Manifold.lean`, `proof/Section1Results.lean` |
| Remark 6 (`remark:nonzero-vorticity`) | `CurrentEuler.Main.remark6_linear_growth_example` | `proof/Section1Results.lean` |
| Lemma 7 (`lem:vac`) | `CurrentEuler.Main.lemma7_vorticity_on_critical_set` | `proof/Section2Global.lean` |
| Lemma 8(i)–(ii) (`lem:cap`) | `CurrentEuler.Main.lemma8_part_i_dense_regular_values`, `CurrentEuler.Main.lemma8_part_ii_regular_level_arc` | `proof/Section2Global.lean` |
| Lemma 9 (`lem:lyapunov`) | `CurrentEuler.Main.lemma9_lyapunov_function` | `proof/Section2Global.lean` |
| Lemma 10(i)–(ii) (`lem:min-set`) | `CurrentEuler.Main.lemma10_lyapunov_min_set`, `CurrentEuler.Main.lemma10_backward_speed_bound` | `proof/Section2Global.lean` |
| Proposition 11 (`prop:local-min`) | `CurrentEuler.Main.proposition11_local_min` | `proof/Section3Analytic.lean` |
| Lemma 12 (`lem:fibers`) | `CurrentEuler.Main.lemma12_transverse_fibers` | `proof/Section3Chart.lean` |
| Lemma 13 (`lem:dilation-general`) | `CurrentEuler.Main.lemma13_dilation_general` | `proof/AppendixADilation.lean` |
| Lemma 14 (`lem:confinement`) | `CurrentEuler.Main.lemma14_confinement` | `proof/Section3Confinement.lean` |
| Lemma 15 (`lem:analytic`) | `CurrentEuler.Main.lemma15_transverse_analyticity` | `proof/AppendixBAnalytic.lean` |
| Lemma 16 (`lem:cont`) | `CurrentEuler.Main.lemma16_vacuum_continuation` | `proof/Section3Analytic.lean` |
| Appendix B.1 (`eq:source`, `eq:E`) | `CurrentEuler.Main.appendixB1_elliptic_system` | `proof/AppendixBSystem.lean` |

All main results in Section 1 are wired exclusively through:

```lean
theorem proposition5_half_disk_nonexistence : HalfDiskNonexistence :=
  CurrentEuler.Section2.prop5_from_prop11 CurrentEuler.Section3.proposition11_local_min
```

## Build & Verify

```bash
lake build
./check.sh
```

Every exported result in `NewProofMain` depends only on the standard Lean axioms `[propext, Classical.choice, Quot.sound]`, with zero `sorry`, `admit`, or custom `axiom` declarations.
