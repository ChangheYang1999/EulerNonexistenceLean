import LocalHalfDiskProfiles
import Section1Defs

/-!
# Reference Challenge Specification for `lake comparator`

Trusted specification of the 8 headline results of the manuscript (`main.tex`),
importing only the lightweight definition modules `LocalHalfDiskProfiles` and
`Section1Defs`. Used by `lake comparator` (configured in `comparator.json`) to
verify that `NewProofMain` proves the exact same statements using only the
standard Lean axioms `[propext, Classical.choice, Quot.sound]`.
-/

namespace CurrentEuler.Main

open CriticalEuler
open CriticalEuler.LocalHalfDiskProfiles (SmoothAxisRegularOnDisk)
open CurrentEuler.Section1

noncomputable section

/-- Half-disk nonexistence (`lem:disk`). -/
theorem proposition5_half_disk_nonexistence : HalfDiskNonexistence := by
  sorry

/-- Theorem 1 (`thm:main`). -/
theorem theorem1_critical_nonexistence
    {U Ω Ψ : Scalar} (hU : SmoothAxisRegular U) (hΩ : SmoothAxisRegular Ω)
    (hΨ : SmoothAxisRegular Ψ) (hEquations : CriticalEquationsOn U Ω Ψ {x | 0 < x.1})
    (hFar : FarFieldSmall (fun x => |Ψ x| + physicalGradientLength Ψ x)) :
    ∀ x : Plane, 0 ≤ x.1 → U x = 0 ∧ Ω x = 0 ∧ Ψ x = 0 := by
  sorry

/-- Corollary 2 (`cor:no-swirl-stagnation`). -/
theorem corollary2_no_swirl_stagnation
    {lam : ℝ} {U Ω Ψ : Scalar}
    (hU : SmoothAxisRegular U) (hΩ : SmoothAxisRegular Ω) (hΨ : SmoothAxisRegular Ψ)
    (hEquations : SelfSimilarEquationsOn lam U Ω Ψ {x | 0 < x.1})
    (hFar : FarFieldSmall (fun x => |Ψ x| + physicalGradientLength Ψ x)) :
    ¬ ∃ p : Plane, 0 < p.1 ∧ driftLambda₁ lam Ψ p = 0 ∧ driftLambda₂ lam Ψ p = 0 ∧
      p.1 * U p ≠ 0 := by
  sorry

/-- Sublinear variant of Corollary 2. -/
theorem corollary2_sublinear_variant
    {lam : ℝ} {U Ω Ψ : Scalar}
    (hU : SmoothAxisRegular U) (hΩ : SmoothAxisRegular Ω) (hΨ : SmoothAxisRegular Ψ)
    (hEquations : SelfSimilarEquationsOn lam U Ω Ψ {x | 0 < x.1})
    (hSub : SublinearMeridional Ψ) :
    ¬ ∃ p : Plane, 0 < p.1 ∧ driftLambda₁ lam Ψ p = 0 ∧ driftLambda₂ lam Ψ p = 0 ∧
      p.1 * U p ≠ 0 := by
  sorry

/-- Corollary 3 (`cor:decay`). -/
theorem corollary3_no_derivative_decay
    {U Ω Ψ : Scalar} (hU : SmoothAxisRegular U) (hΩ : SmoothAxisRegular Ω)
    (hΨ : SmoothAxisRegular Ψ) (hEquations : CriticalEquationsOn U Ω Ψ {x | 0 < x.1})
    (hPsiFar : FarFieldSmall Ψ) (hOmegaFar : FarFieldSmall Ω) :
    ∀ x : Plane, 0 ≤ x.1 → U x = 0 ∧ Ω x = 0 ∧ Ψ x = 0 := by
  sorry

/-- Corollary 4 (`cor:sublinear`). -/
theorem corollary4_sublinear_meridional_velocity
    {U Ω Ψ : Scalar} (hU : SmoothAxisRegular U) (hΩ : SmoothAxisRegular Ω)
    (hΨ : SmoothAxisRegular Ψ) (hEquations : CriticalEquationsOn U Ω Ψ {x | 0 < x.1})
    (hSub : SublinearMeridional Ψ) :
    ∃ C₀ : ℝ, ∀ p : Plane, 0 ≤ p.1 →
      U p = 0 ∧ Ω p = 0 ∧ Ψ p = C₀ ∧ meridionalVel₁ Ψ p = 0 ∧ meridionalVel₂ Ψ p = 2 * C₀ := by
  sorry

/-- Proposition 5 (`lem:disk`) on a bounded ball `B_R^+`. -/
theorem proposition5_half_disk
    {U Ω Ψ : Scalar} {L R : ℝ} (hL : 0 < L) (hLR : L < R)
    (hU : SmoothAxisRegularOnDisk U R) (hΩ : SmoothAxisRegularOnDisk Ω R)
    (hΨ : SmoothAxisRegularOnDisk Ψ R)
    (hEquations : CriticalEquationsOn U Ω Ψ {x | 0 < x.1 ∧ radiusSquared x < L ^ 2})
    (hOut : ∀ x : Plane, 0 < x.1 → radiusSquared x = L ^ 2 →
      0 < x.1 * physicalDrift₁ Ψ x + x.2 * physicalDrift₂ Ψ x) :
    ∀ x : Plane, 0 ≤ x.1 → radiusSquared x ≤ L ^ 2 → U x = 0 ∧ Ω x = 0 := by
  sorry

/-- Remark 6 (`remark:nonzero-vorticity`). -/
theorem remark6_linear_growth_example :
    SmoothAxisRegular remarkU ∧ SmoothAxisRegular remarkOmega ∧ SmoothAxisRegular remarkPsi ∧
    CriticalEquationsOn remarkU remarkOmega remarkPsi {p : Plane | 0 < p.1} ∧
    (∃ C ≥ (0 : ℝ), ∀ p : Plane, 0 ≤ p.1 → meridionalSpeed remarkPsi p ≤ C * physicalRadius p) ∧
    (∃ p : Plane, 0 < p.1 ∧ remarkOmega p ≠ 0) := by
  sorry

end

end CurrentEuler.Main
