import Global
import AxisymmetricLiftPoisson
import PoissonTwoPoint
import ActualWeakDecay

/-! The global conclusion using the five-dimensional harmonic lift. -/

open Set Laplacian
open scoped ContDiff

namespace CriticalEuler.HarmonicLiftLiouville

open AxisymmetricRadialLift
open ActualWeakDecay (FiveSpace)

/-- An arbitrary-radius Poisson estimate forces a bounded entire harmonic
function on a finite-dimensional Euclidean space to have zero derivative. -/
theorem bounded_harmonic_constant
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {f : E → ℝ} (hf : ContDiff ℝ 2 f)
    (hHarmonic : ∀ x, (Δ f) x = 0) {A : ℝ} (hBound : ∀ x, |f x| ≤ A) :
    ∀ p q, f p = f q := by
  apply is_const_of_fderiv_eq_zero (hf.differentiable (by norm_num))
  intro p
  apply norm_eq_zero.mp
  by_contra hD
  have hDpos : 0 < ‖fderiv ℝ f p‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hD)
  have hA : 0 ≤ A := (abs_nonneg _).trans (hBound p)
  let C := 4 * (Module.finrank ℝ E : ℝ) * A
  let R := (C + 1) / ‖fderiv ℝ f p‖
  have hR : 0 < R := by dsimp [R, C]; positivity
  have h := PoissonTwoPoint.gradient_bound_on_ball hf p hR
    (A := A) (W := 0) (fun x _ => ⟨hBound x, by simp [hHarmonic x]⟩)
  have hb : ‖fderiv ℝ f p‖ * R ≤ C :=
    (le_div_iff₀ hR).mp (by simpa only [mul_zero, zero_add] using h)
  have hExact : ‖fderiv ℝ f p‖ * R = C + 1 := by
    dsimp [R]
    field_simp
  linarith

private theorem bounded_on_physical_half_plane {psi : Scalar}
    (hpsi : Continuous psi) (hDecay : FarFieldSmall psi) :
    ∃ A : ℝ, ∀ p : Plane, 0 ≤ p.1 → |psi p| ≤ A := by
  obtain ⟨L, hL, hFar⟩ := hDecay 1 zero_lt_one
  let K := Metric.closedBall (0 : Plane) L
  have hK : IsCompact (psi '' K) := (isCompact_closedBall (0 : Plane) L).image hpsi
  obtain ⟨A, _, hA⟩ := hK.isBounded.exists_pos_norm_le
  refine ⟨max A 1, fun p hp => ?_⟩
  by_cases hr : L ^ 2 ≤ radiusSquared p
  · exact (hFar p hp hr).le.trans (le_max_right _ _)
  · have hr' : p.1 ^ 2 + p.2 ^ 2 < L ^ 2 := lt_of_not_ge hr
    have h₁ : |p.1| ≤ L := abs_le_of_sq_le_sq (by linarith [sq_nonneg p.2]) hL.le
    have h₂ : |p.2| ≤ L := abs_le_of_sq_le_sq (by linarith [sq_nonneg p.1]) hL.le
    have hpK : p ∈ K := by
      change dist p 0 ≤ L
      rw [dist_zero_right, Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
      exact max_le h₁ h₂
    exact (hA (psi p) ⟨p, hpK, rfl⟩).trans (le_max_left _ _)

private theorem physical_preimage (p : Plane) (hp : 0 ≤ p.1) :
    ∃ q : FiveSpace, cylindrical q = p := by
  refine ⟨WithLp.toLp 2 (PiLp.single 2 (β := fun _ : Fin 4 => ℝ) (0 : Fin 4) p.1, p.2), ?_⟩
  apply Prod.ext
  · change ‖PiLp.single 2 (β := fun _ : Fin 4 => ℝ) (0 : Fin 4) p.1‖ = p.1
    rw [PiLp.norm_single, Real.norm_of_nonneg hp]
  · rfl

/-- The lifted stream function is harmonic across the axis, so its far-field
decay forces it to vanish throughout the physical half-plane. -/
theorem decaying_axisymmetric_harmonic_zero_via_lift {psi : Scalar}
    (hpsi : SmoothAxisRegular psi) (hDecay : FarFieldSmall psi)
    (hPoisson : ∀ p : Plane, 0 < p.1 → -axisymmetricLaplacian psi p = 0) :
    ∀ p : Plane, 0 ≤ p.1 → psi p = 0 := by
  have hpsi4 : ContDiff ℝ 4 psi := hpsi.1.of_le (by decide)
  have hLift : ContDiff ℝ 2 (lift psi : FiveSpace → ℝ) := lift_contDiff_two hpsi4 hpsi.2
  have hHarmonic (q : FiveSpace) : (Δ (lift psi : FiveSpace → ℝ)) q = 0 := by
    have h := lift_poisson_four (omega := fun _ => 0) hpsi4 hpsi.2 continuous_const hPoisson q
    exact neg_eq_zero.mp h
  obtain ⟨A, hA⟩ := bounded_on_physical_half_plane hpsi.1.continuous hDecay
  have hc := bounded_harmonic_constant hLift hHarmonic
    (fun q => hA (cylindrical q) (norm_nonneg _))
  have hpConst (p q : Plane) (hp : 0 ≤ p.1) (hq : 0 ≤ q.1) : psi p = psi q := by
    obtain ⟨x, rfl⟩ := physical_preimage p hp
    obtain ⟨y, rfl⟩ := physical_preimage q hq
    exact hc x y
  intro p hp
  by_contra hn
  obtain ⟨L, _, hL⟩ := hDecay (|psi p|) (abs_pos.mpr hn)
  have h := hL (0, L) (le_refl 0) (by simp [radiusSquared])
  rw [← hpConst p (0, L) hp (le_refl 0)] at h
  exact (lt_irrefl _) h


end CriticalEuler.HarmonicLiftLiouville

#print axioms CriticalEuler.HarmonicLiftLiouville.bounded_harmonic_constant
#print axioms CriticalEuler.HarmonicLiftLiouville.decaying_axisymmetric_harmonic_zero_via_lift
