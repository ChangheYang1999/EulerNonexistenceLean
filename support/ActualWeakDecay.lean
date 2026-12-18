import AxisymmetricLiftPoisson
import PoissonTwoPoint

/-! The weaker far-field decay deduction using the actual Poisson equation. -/

open InnerProductSpace Laplacian
open scoped ContDiff

namespace CriticalEuler.ActualWeakDecay

open AxisymmetricRadialLift

abbrev FiveSpace := AxialSpace (EuclideanSpace ℝ (Fin 4))

private theorem five_dimensional : Module.finrank ℝ FiveSpace = 5 := by
  calc
    _ = Module.finrank ℝ (EuclideanSpace ℝ (Fin 4) × ℝ) :=
      (WithLp.linearEquiv 2 ℝ (EuclideanSpace ℝ (Fin 4) × ℝ)).finrank_eq
    _ = _ := by simp

private theorem cylindrical_preimage (p : Plane) (hp : 0 ≤ p.1) :
    ∃ q : FiveSpace, cylindrical q = p := by
  refine ⟨WithLp.toLp 2 (PiLp.single 2 (β := fun _ : Fin 4 => ℝ) (0 : Fin 4) p.1,p.2),?_⟩
  apply Prod.ext
  · change ‖PiLp.single 2 (β := fun _ : Fin 4 => ℝ) (0 : Fin 4) p.1‖ = p.1
    rw [PiLp.norm_single,Real.norm_of_nonneg hp]
  · rfl

private theorem cylindrical_radius (q : FiveSpace) :
    physicalRadius (cylindrical q) = ‖q‖ := by
  unfold physicalRadius radiusSquared cylindrical
  rw [WithLp.prod_norm_eq_of_L2]
  simp [Real.norm_eq_abs,sq_abs]

/-- The physical gradient estimate in the actual annulus, including points on the axis. -/
theorem physical_gradient_bound_of_poisson {u omega : Scalar} (hu : ContDiff ℝ 4 u)
    (heven : ∀ r z, u (-r,z) = u (r,z)) (ho : Continuous omega)
    (hPoisson : ∀ p : Plane, 0 < p.1 → -axisymmetricLaplacian u p = omega p) :
    ∀ (p : Plane), 0 ≤ p.1 → 0 < physicalRadius p → ∀ A W : ℝ,
      (∀ q : Plane, 0 ≤ q.1 → physicalRadius p / 2 ≤ physicalRadius q →
        physicalRadius q ≤ 3*physicalRadius p/2 → |u q| ≤ A ∧ |omega q| ≤ W) →
      physicalGradientLength u p ≤ 40*(A/physicalRadius p+physicalRadius p*W) := by
  intro p hp hRad A W hAnn
  obtain ⟨c,hc⟩ := cylindrical_preimage p hp
  let R := physicalRadius p/2
  have hR : 0 < R := half_pos hRad
  have hC : ‖c‖ = physicalRadius p := by rw [← cylindrical_radius c,hc]
  have hLift : ContDiff ℝ 2 (lift u : FiveSpace → ℝ) := lift_contDiff_two hu heven
  have hPDE := lift_poisson_four hu heven ho hPoisson
  have hBall (q : FiveSpace) (hq : q ∈ Metric.closedBall c R) :
      |lift u q| ≤ A ∧ |(Δ (lift u : FiveSpace → ℝ)) q| ≤ W := by
    have qdist : ‖q-c‖ ≤ R := by simpa only [dist_eq_norm] using Metric.mem_closedBall.mp hq
    have ht := abs_le.mp ((abs_norm_sub_norm_le q c).trans qdist)
    rw [hC] at ht
    have h₁ : physicalRadius p/2 ≤ physicalRadius (cylindrical q) := by
      rw [cylindrical_radius]
      dsimp [R] at ht
      linarith [ht.1]
    have h₂ : physicalRadius (cylindrical q) ≤ 3*physicalRadius p/2 := by
      rw [cylindrical_radius]
      dsimp [R] at ht
      linarith [ht.2]
    obtain ⟨hU,hO⟩ := hAnn (cylindrical q) (norm_nonneg _) h₁ h₂
    refine ⟨hU,?_⟩
    calc
      |(Δ (lift u : FiveSpace → ℝ)) q| = |-(Δ (lift u : FiveSpace → ℝ)) q| :=
        (abs_neg _).symm
      _ = |lift omega q| := congrArg abs (hPDE q)
      _ ≤ _ := hO
  have h := PoissonTwoPoint.gradient_bound_on_ball hLift c hR hBall
  rw [norm_lift_fderiv_eq (hu.of_le (by norm_num)) heven c,hc,five_dimensional] at h
  refine h.trans ?_
  have hW : 0 ≤ W := (abs_nonneg _).trans (hBall c (Metric.mem_closedBall_self hR.le)).2
  dsimp [R]
  have hA : 4*(5 : ℝ)*A/(physicalRadius p/2) = 40*A/physicalRadius p := by
    norm_num
    field_simp
    ring
  rw [hA,show 40*A/physicalRadius p = 40*(A/physicalRadius p) by ring,mul_add]
  rw [add_comm (40*(A/physicalRadius p))]
  apply add_le_add_left
  calc
    physicalRadius p/2*W = (1/2 : ℝ)*(physicalRadius p*W) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (by norm_num) (mul_nonneg hRad.le hW)

/-- The stream-function gradient decays under the two undifferentiated assumptions. -/
theorem gradient_decay_of_actual_poisson {u omega : Scalar}
    (hu : SmoothAxisRegular u) (ho : Continuous omega)
    (hPoisson : ∀ p : Plane, 0 < p.1 → -axisymmetricLaplacian u p = omega p)
    (hDecay : FarFieldSmall u)
    (hSource : FarFieldSmall (fun p => physicalRadius p*omega p)) :
    FarFieldSmall (physicalGradientLength u) :=
  gradient_decay_of_poisson_estimate (C := 40) (by norm_num) hDecay hSource
    (physical_gradient_bound_of_poisson (hu.1.of_le (by
      change ((4 : ENat) : WithTop ENat) ≤ ((⊤ : ENat) : WithTop ENat)
      exact WithTop.coe_le_coe.mpr le_top)) hu.2 ho hPoisson)

/-- Under the bounded-domain assertion, the weaker far-field assumptions imply
the original global conclusion with no hypothesis on differentiated decay. -/
theorem critical_nonexistence_of_actual_weak_decay (hdisk : HalfDiskNonexistence)
    {U omega psi : Scalar}
    (hU : SmoothAxisRegular U) (ho : SmoothAxisRegular omega) (hs : SmoothAxisRegular psi)
    (heuler : CriticalEquationsOn U omega psi {p | 0 < p.1})
    (hdecay : FarFieldSmall psi)
    (homega : FarFieldSmall (fun p => physicalRadius p*omega p)) :
    ∀ p : Plane, 0 ≤ p.1 → U p = 0 ∧ omega p = 0 ∧ psi p = 0 :=
  critical_nonexistence_from_half_disk hdisk U omega psi hU ho hs heuler hdecay
    (gradient_decay_of_actual_poisson hs ho.1.continuous (fun p hp => (heuler p hp).2.2)
      hdecay homega)

end CriticalEuler.ActualWeakDecay
