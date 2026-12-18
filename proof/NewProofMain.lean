import Section1Results
import Section2Global
import Section2Manifold
import AppendixADilation
import Section3Chart
import Section3Confinement
import AppendixBSystem
import AppendixBAnalytic
import Section3Analytic

/-!
# Complete Machine Verification of the Current Manuscript (`main.tex`)

Assembles all modules of the current proof in `/Users/changheyang/EulerCurrentLean/newproof/`
with zero `sorry`, zero custom axioms, and zero modifications to `base/`.

## Results Verified
- `proposition5_half_disk_nonexistence`: Half-disk nonexistence (`lem:disk`, `HalfDiskNonexistence`)
  wired directly from `proposition11_local_min` via `prop5_from_prop11`.
- `theorem1_critical_nonexistence`: Theorem 1 (`thm:main`).
- `corollary2_no_swirl_stagnation`: Corollary 2 (`cor:no-swirl-stagnation`).
- `corollary2_sublinear_variant`: Sublinear variant of Corollary 2.
- `corollary3_no_derivative_decay`: Corollary 3 (`cor:decay`).
- `corollary4_sublinear_meridional_velocity`: Corollary 4 (`cor:sublinear`).
- `proposition5_half_disk`: Proposition 5 (`lem:disk`) on `B_R^+`.
- `remark6_linear_growth_example`: Remark 6 (`remark:nonzero-vorticity`).
- `lemma7_vorticity_on_critical_set`: Lemma 7 (`lem:vac`).
- `lemma8_part_i_dense_regular_values`, `lemma8_part_ii_regular_level_arc`: Lemma 8 (`lem:cap`).
- `lemma9_lyapunov_function`: Lemma 9 (`lem:lyapunov`).
- `lemma10_lyapunov_min_set`, `lemma10_backward_speed_bound`: Lemma 10 (`lem:min-set`).
- `proposition11_local_min`: Proposition 11 (`prop:local-min`).
- `lemma12_transverse_fibers`: Lemma 12 (`lem:fibers`).
- `lemma13_dilation_general`: Lemma 13 (`lem:dilation-general`).
- `lemma14_confinement`: Lemma 14 (`lem:confinement`).
- `lemma15_transverse_analyticity`: Lemma 15 (`lem:analytic`).
- `lemma16_vacuum_continuation`: Lemma 16 (`lem:cont`).
- `appendixB1_elliptic_system`: Appendix B.1 elliptic system and vorticity source formula.
-/

namespace CurrentEuler.Main

open CriticalEuler (HalfDiskNonexistence)

noncomputable section

/-- Half-disk nonexistence (`lem:disk`), discharged exclusively through the new proof. -/
theorem proposition5_half_disk_nonexistence : HalfDiskNonexistence :=
  CurrentEuler.Section2.prop5_from_prop11 CurrentEuler.Section3.proposition11_local_min

/-- Theorem 1 (`thm:main`). -/
def theorem1_critical_nonexistence :=
  @CurrentEuler.Section1.thm1_critical_nonexistence_of proposition5_half_disk_nonexistence

/-- Corollary 2 (`cor:no-swirl-stagnation`). -/
def corollary2_no_swirl_stagnation :=
  @CurrentEuler.Section1.cor2_no_swirl_stagnation_of proposition5_half_disk_nonexistence

/-- Sublinear variant of Corollary 2. -/
def corollary2_sublinear_variant :=
  @CurrentEuler.Section1.cor2_sublinear_variant_of proposition5_half_disk_nonexistence

/-- Corollary 3 (`cor:decay`). -/
def corollary3_no_derivative_decay :=
  @CurrentEuler.Section1.cor3_no_derivative_decay_of proposition5_half_disk_nonexistence

/-- Corollary 4 (`cor:sublinear`). -/
def corollary4_sublinear_meridional_velocity :=
  @CurrentEuler.Section1.cor4_sublinear_meridional_velocity_of proposition5_half_disk_nonexistence

/-- Proposition 5 (`lem:disk`) on a bounded ball `B_R^+`. -/
def proposition5_half_disk :=
  @CurrentEuler.Section1.prop5_half_disk_of proposition5_half_disk_nonexistence

export CurrentEuler.Section1 (remark6_linear_growth_example)
export CurrentEuler.Section2
  (lemma7_vorticity_on_critical_set
   lemma8_part_i_dense_regular_values
   lemma8_part_ii_regular_level_arc
   lemma9_lyapunov_function
   lemma10_lyapunov_min_set
   lemma10_backward_speed_bound)
export CurrentEuler.Section3
  (proposition11_local_min
   lemma12_transverse_fibers
   lemma14_confinement
   lemma16_vacuum_continuation)
export CurrentEuler.AppendixA (lemma13_dilation_general)
export CurrentEuler.AppendixB (appendixB1_elliptic_system lemma15_transverse_analyticity)

end

end CurrentEuler.Main
