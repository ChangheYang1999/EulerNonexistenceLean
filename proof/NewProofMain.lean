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

Assembles all modules of the current proof with zero `sorry`, zero custom axioms,
and exact explicit theorem declarations matching `challenge/Challenge.lean` for
`lake comparator`.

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

open CriticalEuler
open CriticalEuler.LocalHalfDiskProfiles (SmoothAxisRegularOnDisk)
open CurrentEuler.Section1

noncomputable section

/-- Half-disk nonexistence (`lem:disk`), discharged exclusively through the new proof. -/
theorem proposition5_half_disk_nonexistence : HalfDiskNonexistence :=
  CurrentEuler.Section2.prop5_from_prop11 CurrentEuler.Section3.proposition11_local_min

/-- Theorem 1 (`thm:main`). -/
theorem theorem1_critical_nonexistence
    {U Ω Ψ : Scalar} (hU : SmoothAxisRegular U) (hΩ : SmoothAxisRegular Ω)
    (hΨ : SmoothAxisRegular Ψ) (hEquations : CriticalEquationsOn U Ω Ψ {x | 0 < x.1})
    (hFar : FarFieldSmall (fun x => |Ψ x| + physicalGradientLength Ψ x)) :
    ∀ x : Plane, 0 ≤ x.1 → U x = 0 ∧ Ω x = 0 ∧ Ψ x = 0 :=
  CurrentEuler.Section1.thm1_critical_nonexistence_of proposition5_half_disk_nonexistence
    hU hΩ hΨ hEquations hFar

/-- Corollary 2 (`cor:no-swirl-stagnation`). -/
theorem corollary2_no_swirl_stagnation
    {lam : ℝ} {U Ω Ψ : Scalar}
    (hU : SmoothAxisRegular U) (hΩ : SmoothAxisRegular Ω) (hΨ : SmoothAxisRegular Ψ)
    (hEquations : SelfSimilarEquationsOn lam U Ω Ψ {x | 0 < x.1})
    (hFar : FarFieldSmall (fun x => |Ψ x| + physicalGradientLength Ψ x)) :
    ¬ ∃ p : Plane, 0 < p.1 ∧ driftLambda₁ lam Ψ p = 0 ∧ driftLambda₂ lam Ψ p = 0 ∧
      p.1 * U p ≠ 0 :=
  CurrentEuler.Section1.cor2_no_swirl_stagnation_of proposition5_half_disk_nonexistence
    hU hΩ hΨ hEquations hFar

/-- Sublinear variant of Corollary 2. -/
theorem corollary2_sublinear_variant
    {lam : ℝ} {U Ω Ψ : Scalar}
    (hU : SmoothAxisRegular U) (hΩ : SmoothAxisRegular Ω) (hΨ : SmoothAxisRegular Ψ)
    (hEquations : SelfSimilarEquationsOn lam U Ω Ψ {x | 0 < x.1})
    (hSub : SublinearMeridional Ψ) :
    ¬ ∃ p : Plane, 0 < p.1 ∧ driftLambda₁ lam Ψ p = 0 ∧ driftLambda₂ lam Ψ p = 0 ∧
      p.1 * U p ≠ 0 :=
  CurrentEuler.Section1.cor2_sublinear_variant_of proposition5_half_disk_nonexistence
    hU hΩ hΨ hEquations hSub

/-- Corollary 3 (`cor:decay`). -/
theorem corollary3_no_derivative_decay
    {U Ω Ψ : Scalar} (hU : SmoothAxisRegular U) (hΩ : SmoothAxisRegular Ω)
    (hΨ : SmoothAxisRegular Ψ) (hEquations : CriticalEquationsOn U Ω Ψ {x | 0 < x.1})
    (hPsiFar : FarFieldSmall Ψ) (hOmegaFar : FarFieldSmall Ω) :
    ∀ x : Plane, 0 ≤ x.1 → U x = 0 ∧ Ω x = 0 ∧ Ψ x = 0 :=
  CurrentEuler.Section1.cor3_no_derivative_decay_of proposition5_half_disk_nonexistence
    hU hΩ hΨ hEquations hPsiFar hOmegaFar

/-- Corollary 4 (`cor:sublinear`). -/
theorem corollary4_sublinear_meridional_velocity
    {U Ω Ψ : Scalar} (hU : SmoothAxisRegular U) (hΩ : SmoothAxisRegular Ω)
    (hΨ : SmoothAxisRegular Ψ) (hEquations : CriticalEquationsOn U Ω Ψ {x | 0 < x.1})
    (hSub : SublinearMeridional Ψ) :
    ∃ C₀ : ℝ, ∀ p : Plane, 0 ≤ p.1 →
      U p = 0 ∧ Ω p = 0 ∧ Ψ p = C₀ ∧ meridionalVel₁ Ψ p = 0 ∧ meridionalVel₂ Ψ p = 2 * C₀ :=
  CurrentEuler.Section1.cor4_sublinear_meridional_velocity_of proposition5_half_disk_nonexistence
    hU hΩ hΨ hEquations hSub

/-- Proposition 5 (`lem:disk`) on a bounded ball `B_R^+`. -/
theorem proposition5_half_disk
    {U Ω Ψ : Scalar} {L R : ℝ} (hL : 0 < L) (hLR : L < R)
    (hU : SmoothAxisRegularOnDisk U R) (hΩ : SmoothAxisRegularOnDisk Ω R)
    (hΨ : SmoothAxisRegularOnDisk Ψ R)
    (hEquations : CriticalEquationsOn U Ω Ψ {x | 0 < x.1 ∧ radiusSquared x < L ^ 2})
    (hOut : ∀ x : Plane, 0 < x.1 → radiusSquared x = L ^ 2 →
      0 < x.1 * physicalDrift₁ Ψ x + x.2 * physicalDrift₂ Ψ x) :
    ∀ x : Plane, 0 ≤ x.1 → radiusSquared x ≤ L ^ 2 → U x = 0 ∧ Ω x = 0 :=
  CurrentEuler.Section1.prop5_half_disk_of proposition5_half_disk_nonexistence
    hL hLR hU hΩ hΨ hEquations hOut

/-- Remark 6 (`remark:nonzero-vorticity`). -/
theorem remark6_linear_growth_example :
    SmoothAxisRegular remarkU ∧ SmoothAxisRegular remarkOmega ∧ SmoothAxisRegular remarkPsi ∧
    CriticalEquationsOn remarkU remarkOmega remarkPsi {p : Plane | 0 < p.1} ∧
    (∃ C ≥ (0 : ℝ), ∀ p : Plane, 0 ≤ p.1 → meridionalSpeed remarkPsi p ≤ C * physicalRadius p) ∧
    (∃ p : Plane, 0 < p.1 ∧ remarkOmega p ≠ 0) :=
  CurrentEuler.Section1.remark6_linear_growth_example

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
