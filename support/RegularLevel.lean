import PhysicalArea

/-! Differentiating the oriented tangency factor on a regular level. -/

open Filter Set
open scoped Topology ContDiff

namespace CriticalEuler

noncomputable section

def levelFactor (B₁ B₂ q : Scalar) : Scalar :=
  fun p => (B₁ p * (-second q p) + B₂ p * first q p) /
    (first q p ^ 2 + second q p ^ 2)

lemma tangent_factor_entries {B₁ B₂ q : Scalar} {p : Plane}
    (hr : first q p ^ 2 + second q p ^ 2 ≠ 0)
    (htan : B₁ p * first q p + B₂ p * second q p = 0) :
    B₁ p = -second q p * levelFactor B₁ B₂ q p ∧
      B₂ p = first q p * levelFactor B₁ B₂ q p := by
  constructor
  · unfold levelFactor
    field_simp
    linear_combination first q p * htan
  · unfold levelFactor
    field_simp
    linear_combination second q p * htan

lemma factor_zero_iff_stationary {B₁ B₂ q : Scalar} {p : Plane}
    (hr : first q p ^ 2 + second q p ^ 2 ≠ 0)
    (htan : B₁ p * first q p + B₂ p * second q p = 0) :
    levelFactor B₁ B₂ q p = 0 ↔ B₁ p = 0 ∧ B₂ p = 0 := by
  constructor
  · intro h
    obtain ⟨h₁, h₂⟩ := tangent_factor_entries hr htan
    simp [h] at h₁ h₂
    exact ⟨h₁, h₂⟩
  · rintro ⟨h₁, h₂⟩
    simp [levelFactor, h₁, h₂]

theorem regular_level_identity {B₁ B₂ q : Scalar} {p : Plane}
    (hq : ContDiffAt ℝ 2 q p)
    (h₁ : DifferentiableAt ℝ B₁ p) (h₂ : DifferentiableAt ℝ B₂ p)
    (hr : first q p ^ 2 + second q p ^ 2 ≠ 0)
    (htan : ∀ᶠ x in 𝓝 p, B₁ x * first q x + B₂ x * second q x = 0)
    (hdiv : first B₁ p + second B₂ p = 3 / 2) :
    (-second q p) * first (levelFactor B₁ B₂ q) p +
      first q p * second (levelFactor B₁ B₂ q) p = 3 / 2 := by
  have hq₁ := (first_smooth hq).differentiableAt one_ne_zero
  have hq₂ := (second_smooth hq).differentiableAt one_ne_zero
  have hn : DifferentiableAt ℝ
      (fun p => B₁ p * (-second q p) + B₂ p * first q p) p :=
    (h₁.mul hq₂.neg).add (h₂.mul hq₁)
  have hd : DifferentiableAt ℝ (fun p => first q p ^ 2 + second q p ^ 2) p :=
    (hq₁.pow 2).add (hq₂.pow 2)
  have hf : DifferentiableAt ℝ (levelFactor B₁ B₂ q) p := by
    unfold levelFactor
    simpa only [div_eq_mul_inv, Pi.mul_def, Pi.inv_def] using hn.mul (hd.inv hr)
  have hreg : ∀ᶠ x in 𝓝 p, first q x ^ 2 + second q x ^ 2 ≠ 0 :=
    hd.continuousAt.eventually (isOpen_ne.mem_nhds hr)
  have ee₁ : B₁ =ᶠ[𝓝 p] (-second q) * levelFactor B₁ B₂ q := by
    filter_upwards [hreg, htan] with x hx ht
    exact (tangent_factor_entries hx ht).1
  have ee₂ : B₂ =ᶠ[𝓝 p] (first q) * levelFactor B₁ B₂ q := by
    filter_upwards [hreg, htan] with x hx ht
    exact (tangent_factor_entries hx ht).2
  have de₁ : first B₁ p = first ((-second q) * levelFactor B₁ B₂ q) p :=
    congrArg (fun A : Plane →L[ℝ] ℝ => A (1, 0)) (ee₁.fderiv_eq (𝕜 := ℝ))
  have de₂ : second B₂ p = second ((first q) * levelFactor B₁ B₂ q) p :=
    congrArg (fun A : Plane →L[ℝ] ℝ => A (0, 1)) (ee₂.fderiv_eq (𝕜 := ℝ))
  rw [de₁, de₂, (hasDerivAt_first (hq₂.neg.mul hf)).unique
    ((hasDerivAt_first hq₂).neg.mul (hasDerivAt_first hf)),
    (hasDerivAt_second (hq₁.mul hf)).unique
      ((hasDerivAt_second hq₁).mul (hasDerivAt_second hf))] at hdiv
  change -first (second q) p * levelFactor B₁ B₂ q p +
      (-second q p) * first (levelFactor B₁ B₂ q) p +
      (second (first q) p * levelFactor B₁ B₂ q p +
        first q p * second (levelFactor B₁ B₂ q) p) = 3 / 2 at hdiv
  rw [first_second hq] at hdiv
  linarith

/-- The factor has one and only one zero along an oriented regular level with
opposite signs at its two ends, once its derivative in the chosen parameter is positive. -/
theorem unique_factor_zero {a b : ℝ} {α : ℝ → ℝ}
    (hab : a < b) (hc : ContinuousOn α (Icc a b))
    (hderiv : ∀ x ∈ Ioo a b, 0 < deriv α x)
    (ha : α a < 0) (hb : 0 < α b) :
    ∃! x, x ∈ Ioo a b ∧ α x = 0 := by
  obtain ⟨x, hx, hx0⟩ :=
    (intermediate_value_Icc hab.le hc) (show (0 : ℝ) ∈ Icc (α a) (α b) from ⟨ha.le, hb.le⟩)
  have hxm : x ∈ Ioo a b := by
    refine ⟨lt_of_le_of_ne hx.1 ?_, lt_of_le_of_ne hx.2 ?_⟩
    · intro he
      rw [he, hx0] at ha
      exact lt_irrefl _ ha
    · intro he
      rw [← he, hx0] at hb
      exact lt_irrefl _ hb
  have hmono : StrictMonoOn α (Icc a b) := strictMonoOn_of_deriv_pos
    (convex_Icc a b) hc (by simpa [interior_Icc] using hderiv)
  refine ⟨x, ⟨hxm, hx0⟩, fun y hy => hmono.injOn (Ioo_subset_Icc_self hy.1) hx ?_⟩
  exact hy.2.trans hx0.symm

end

end CriticalEuler
