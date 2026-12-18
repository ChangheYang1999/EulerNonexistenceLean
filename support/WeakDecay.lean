import Global

/-! The decay corollary from a rescaled Poisson gradient estimate. -/

namespace CriticalEuler

noncomputable section

def physicalRadius (p : Plane) : ℝ := Real.sqrt (radiusSquared p)

lemma physicalRadius_sq (p : Plane) : physicalRadius p ^ 2 = radiusSquared p :=
  Real.sq_sqrt (by unfold radiusSquared; positivity)

lemma physicalRadius_nonnegative (p : Plane) : 0 ≤ physicalRadius p :=
  Real.sqrt_nonneg _

/-- The analytic estimate here is the ball estimate after using the enclosing annulus
    in the radial lift. The theorem proves the decay deduction from that estimate. -/
theorem gradient_decay_of_poisson_estimate {psi omega : Scalar} {C : ℝ} (hC : 0 ≤ C)
    (hpsi : FarFieldSmall psi)
    (homega : FarFieldSmall (fun p => physicalRadius p * omega p))
    (hestimate : ∀ (p : Plane), 0 ≤ p.1 → 0 < physicalRadius p → ∀ A W : ℝ,
      (∀ q : Plane, 0 ≤ q.1 → physicalRadius p / 2 ≤ physicalRadius q →
        physicalRadius q ≤ 3 * physicalRadius p / 2 → |psi q| ≤ A ∧ |omega q| ≤ W) →
      physicalGradientLength psi p ≤ C * (A / physicalRadius p + physicalRadius p * W)) :
    FarFieldSmall (physicalGradientLength psi) := by
  intro ε hε
  let η := ε / (6 * (C + 1))
  have hη : 0 < η := by dsimp [η]; positivity
  obtain ⟨Rp, hRp, hp⟩ := hpsi η hη
  obtain ⟨Rw, hRw, hw⟩ := homega η hη
  let L := max 1 (2 * max Rp Rw)
  have hL₁ : 1 ≤ L := le_max_left _ _
  have hL : 0 < L := zero_lt_one.trans_le hL₁
  have hpL : 2 * Rp ≤ L :=
    (mul_le_mul_of_nonneg_left (le_max_left Rp Rw) (by norm_num)).trans (le_max_right _ _)
  have hwL : 2 * Rw ≤ L :=
    (mul_le_mul_of_nonneg_left (le_max_right Rp Rw) (by norm_num)).trans (le_max_right _ _)
  refine ⟨L, hL, ?_⟩
  intro p hp₁ hp₂
  let r := physicalRadius p
  have hr : L ≤ r := by nlinarith [physicalRadius_nonnegative p, physicalRadius_sq p]
  have hr₁ : 1 ≤ r := hL₁.trans hr
  have hrpos : 0 < r := zero_lt_one.trans_le hr₁
  have hAnn : ∀ q : Plane, 0 ≤ q.1 → r / 2 ≤ physicalRadius q →
      physicalRadius q ≤ 3 * r / 2 → |psi q| ≤ η ∧ |omega q| ≤ 2 * η / r := by
    intro q hq hAnn₁ _
    have hq₁ : Rp ≤ physicalRadius q := by linarith
    have hq₂ : Rw ≤ physicalRadius q := by linarith
    have hs₁ : Rp ^ 2 ≤ radiusSquared q := by
      nlinarith [physicalRadius_sq q, physicalRadius_nonnegative q]
    have hs₂ : Rw ^ 2 ≤ radiusSquared q := by
      nlinarith [physicalRadius_sq q, physicalRadius_nonnegative q]
    refine ⟨(hp q hq hs₁).le, ?_⟩
    have hvol := hw q hq hs₂
    change |physicalRadius q * omega q| < η at hvol
    rw [abs_mul, abs_of_nonneg (physicalRadius_nonnegative q)] at hvol
    have hprod := mul_le_mul_of_nonneg_right hAnn₁ (abs_nonneg (omega q))
    apply (le_div_iff₀ hrpos).2
    linarith
  have h := hestimate p hp₁ hrpos η (2 * η / r) hAnn
  have hterm : r * (2 * η / r) = 2 * η := by field_simp
  rw [hterm] at h
  have heta : η / r ≤ η := by
    apply (div_le_iff₀ hrpos).2
    nlinarith [mul_nonneg hη.le (sub_nonneg.mpr hr₁)]
  have hsmall : C * (η / r + 2 * η) ≤ 3 * C * η := by
    calc
      _ ≤ C * (η + 2 * η) := mul_le_mul_of_nonneg_left (add_le_add heta le_rfl) hC
      _ = _ := by ring
  have hηeq : η * (6 * (C + 1)) = ε := by
    dsimp [η]
    field_simp
  have hlt : 3 * C * η < ε := by
    nlinarith [mul_nonneg hC hη.le]
  rw [abs_of_nonneg (show 0 ≤ physicalGradientLength psi p from Real.sqrt_nonneg _)]
  exact (h.trans hsmall).trans_lt hlt

theorem critical_nonexistence_of_weak_decay (hdisk : HalfDiskNonexistence)
    {U omega psi : Scalar} {C : ℝ} (hC : 0 ≤ C)
    (hU : SmoothAxisRegular U) (ho : SmoothAxisRegular omega) (hs : SmoothAxisRegular psi)
    (heuler : CriticalEquationsOn U omega psi {p | 0 < p.1})
    (hdecay : FarFieldSmall psi)
    (homega : FarFieldSmall (fun p => physicalRadius p * omega p))
    (hestimate : ∀ (p : Plane), 0 ≤ p.1 → 0 < physicalRadius p → ∀ A W : ℝ,
      (∀ q : Plane, 0 ≤ q.1 → physicalRadius p / 2 ≤ physicalRadius q →
        physicalRadius q ≤ 3 * physicalRadius p / 2 → |psi q| ≤ A ∧ |omega q| ≤ W) →
      physicalGradientLength psi p ≤ C * (A / physicalRadius p + physicalRadius p * W)) :
    ∀ p : Plane, 0 ≤ p.1 → U p = 0 ∧ omega p = 0 ∧ psi p = 0 :=
  critical_nonexistence_from_half_disk hdisk U omega psi hU ho hs heuler hdecay
    (gradient_decay_of_poisson_estimate hC hdecay homega hestimate)

end

end CriticalEuler
