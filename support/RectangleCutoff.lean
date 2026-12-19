import PhysicalArea
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-! The cutoffs used in the interior estimate, with loss inverse to the inset gap. -/

open Filter Set
open scoped Topology ContDiff

namespace CriticalEuler.RectangleCutoff

private theorem transition_derivative_bound :
    ∃ C > 0, ∀ x : ℝ, |deriv Real.smoothTransition x| ≤ C := by
  have hCont : Continuous (deriv Real.smoothTransition) :=
    (Real.smoothTransition.contDiff (n := 1)).continuous_deriv (by norm_num)
  obtain ⟨M, hM⟩ := isCompact_Icc.bddAbove_image (continuous_abs.comp_continuousOn
    (hCont.continuousOn (s := Icc (0 : ℝ) 1)))
  refine ⟨max M 1, zero_lt_one.trans_le (le_max_right _ _), ?_⟩
  intro x
  by_cases hx : x ∈ Icc (0 : ℝ) 1
  · exact (hM (mem_image_of_mem _ hx)).trans (le_max_left _ _)
  · have hout : x < 0 ∨ 1 < x := by
      by_cases hu : x < 0
      · exact Or.inl hu
      · exact Or.inr (lt_of_not_ge fun hv => hx ⟨le_of_not_gt hu, hv⟩)
    rcases hout with h | h
    · have he : Real.smoothTransition =ᶠ[𝓝 x] (fun _ => 0) := by
        filter_upwards [Iio_mem_nhds h] with z hz
        exact Real.smoothTransition.zero_of_nonpos hz.le
      rw [he.deriv_eq, deriv_const, abs_zero]
      exact zero_le_one.trans (le_max_right _ _)
    · have he : Real.smoothTransition =ᶠ[𝓝 x] (fun _ => 1) := by
        filter_upwards [Ioi_mem_nhds h] with z hz
        exact Real.smoothTransition.one_of_one_le hz.le
      rw [he.deriv_eq, deriv_const, abs_zero]
      exact zero_le_one.trans (le_max_right _ _)

private noncomputable def lineCutoff (a b δ x : ℝ) : ℝ :=
  Real.smoothTransition (4 * (x - a - δ / 4) / δ) *
    Real.smoothTransition (4 * (b - x - δ / 4) / δ)

private theorem line_smooth (a b δ : ℝ) : ContDiff ℝ ∞ (lineCutoff a b δ) := by
  unfold lineCutoff
  fun_prop

private theorem line_value (a b δ x : ℝ) :
    0 ≤ lineCutoff a b δ x ∧ lineCutoff a b δ x ≤ 1 := by
  unfold lineCutoff
  constructor
  · exact mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _)
  · simpa using mul_le_mul (Real.smoothTransition.le_one (4 * (x - a - δ / 4) / δ))
      (Real.smoothTransition.le_one (4 * (b - x - δ / 4) / δ))
      (Real.smoothTransition.nonneg _) (show (0 : ℝ) ≤ 1 by norm_num)

private theorem line_support {a b δ : ℝ} (hδ : 0 < δ) :
    Function.support (lineCutoff a b δ) ⊆ Icc (a + δ / 4) (b - δ / 4) := by
  intro x hx
  constructor
  · by_contra! h
    apply hx
    unfold lineCutoff
    rw [Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg
      (by linarith) hδ.le), zero_mul]
  · by_contra! h
    apply hx
    unfold lineCutoff
    have hnum : 4 * (b - x - δ / 4) / δ ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (by linarith) hδ.le
    rw [Real.smoothTransition.zero_of_nonpos hnum, mul_zero]

private theorem line_one_germ {a b δ x : ℝ} (hδ : 0 < δ) (hx : x ∈ Icc (a + δ) (b - δ)) :
    lineCutoff a b δ =ᶠ[𝓝 x] (fun _ => 1) := by
  have h₁ : a + δ / 2 < x := by linarith [hx.1]
  have h₂ : x < b - δ / 2 := by linarith [hx.2]
  filter_upwards [Ioo_mem_nhds h₁ h₂] with z hz
  unfold lineCutoff
  rw [Real.smoothTransition.one_of_one_le ((le_div_iff₀ hδ).mpr (by linarith [hz.1])),
    Real.smoothTransition.one_of_one_le ((le_div_iff₀ hδ).mpr (by linarith [hz.2])), mul_one]

private theorem line_derivative_bound {a b δ M : ℝ} (hδ : 0 < δ)
    (hM : ∀ z : ℝ, |deriv Real.smoothTransition z| ≤ M) (x : ℝ) :
    |deriv (lineCutoff a b δ) x| ≤ 8 * M / δ := by
  let L := fun x : ℝ => 4 * (x - a - δ / 4) / δ
  let R := fun x : ℝ => 4 * (b - x - δ / 4) / δ
  have hL : HasDerivAt L (4 / δ) x := by
    simpa using ((((hasDerivAt_id x).sub_const a).sub_const (δ / 4)).const_mul 4).div_const δ
  have hR : HasDerivAt R (-(4 / δ)) x := by
    simpa only [R, id_eq, zero_sub, mul_neg, mul_one, neg_div] using
      ((((hasDerivAt_const x b).fun_sub (hasDerivAt_id x)).sub_const
        (δ / 4)).const_mul 4).div_const δ
  have hder := Real.smoothTransition.contDiff.differentiable (n := 1) one_ne_zero
  have h₁ := (hder (L x)).hasDerivAt.comp x hL
  have h₂ := (hder (R x)).hasDerivAt.comp x hR
  have h : deriv (lineCutoff a b δ) x =
      (deriv Real.smoothTransition (L x) * (4 / δ)) * Real.smoothTransition (R x) +
      Real.smoothTransition (L x) * (deriv Real.smoothTransition (R x) * (-(4 / δ))) :=
    (h₁.mul h₂).deriv
  rw [h]
  have hq : 0 ≤ 4 / δ := by positivity
  have hMa := (abs_nonneg (deriv Real.smoothTransition (L x))).trans (hM _)
  calc
    _ ≤ |(deriv Real.smoothTransition (L x) * (4 / δ)) * Real.smoothTransition (R x)| +
        |Real.smoothTransition (L x) * (deriv Real.smoothTransition (R x) * (-(4 / δ)))| :=
      abs_add_le _ _
    _ ≤ M * (4 / δ) + M * (4 / δ) := by
      simp only [abs_mul, abs_neg, abs_of_nonneg hq,
        abs_of_nonneg (Real.smoothTransition.nonneg _)]
      have hb₁ := mul_le_mul_of_nonneg_right (hM (L x)) hq
      have hb₂ := mul_le_mul_of_nonneg_right (hM (R x)) hq
      exact add_le_add
        ((mul_le_mul_of_nonneg_left (Real.smoothTransition.le_one _)
          (mul_nonneg (abs_nonneg _) hq)).trans (by simpa using hb₁))
        ((mul_le_mul_of_nonneg_right (Real.smoothTransition.le_one _)
          (mul_nonneg (abs_nonneg _) hq)).trans (by simpa using hb₂))
    _ = _ := by ring

/-- Smooth cutoffs in any rectangle. A buffer on both rectangles leaves the
cutoff equal to one as a germ and the support compactly inside the outer box. -/
theorem exists_rectangle_inset_cutoff :
    ∃ C > 0, ∀ (a b : Plane) (δ : ℝ), 0 < δ →
      ∃ χ : Scalar, ContDiff ℝ ∞ χ ∧
        (∀ p, 0 ≤ χ p ∧ χ p ≤ 1) ∧
        Function.support χ ⊆ Icc (a + (δ / 4, δ / 4)) (b - (δ / 4, δ / 4)) ∧
        (∀ p ∈ Icc (a + (δ, δ)) (b - (δ, δ)), χ =ᶠ[𝓝 p] (fun _ => 1)) ∧
        ∀ p, first χ p ^ 2 + second χ p ^ 2 ≤ C / δ ^ 2 := by
  obtain ⟨M, hMpos, hM⟩ := transition_derivative_bound
  refine ⟨128 * M ^ 2, by positivity, ?_⟩
  intro a b δ hδ
  let u := lineCutoff a.1 b.1 δ
  let v := lineCutoff a.2 b.2 δ
  let χ := fun p : Plane => u p.1 * v p.2
  have hu : ContDiff ℝ ∞ u := line_smooth _ _ _
  have hv : ContDiff ℝ ∞ v := line_smooth _ _ _
  have hχ : ContDiff ℝ ∞ χ := (hu.comp contDiff_fst).mul (hv.comp contDiff_snd)
  have huV : ∀ x, 0 ≤ u x ∧ u x ≤ 1 := line_value _ _ _
  have hvV : ∀ x, 0 ≤ v x ∧ v x ≤ 1 := line_value _ _ _
  have hVal (p : Plane) : 0 ≤ χ p ∧ χ p ≤ 1 := by
    constructor
    · exact mul_nonneg (huV p.1).1 (hvV p.2).1
    · simpa only [χ, mul_one] using mul_le_mul (huV p.1).2 (hvV p.2).2
        (hvV p.2).1 (show (0 : ℝ) ≤ 1 by norm_num)
  refine ⟨χ, hχ, hVal, ?_, ?_, ?_⟩
  · intro p hp
    have hne : u p.1 * v p.2 ≠ 0 := hp
    obtain ha := line_support hδ (show u p.1 ≠ 0 from fun h => hne (by rw [h, zero_mul]))
    obtain hb := line_support hδ (show v p.2 ≠ 0 from fun h => hne (by rw [h, mul_zero]))
    exact ⟨⟨ha.1, hb.1⟩, ⟨ha.2, hb.2⟩⟩
  · intro p hp
    have hu1 := (line_one_germ hδ (show p.1 ∈ Icc (a.1 + δ) (b.1 - δ) from
      ⟨hp.1.1, hp.2.1⟩)).comp_tendsto continuous_fst.continuousAt
    have hv1 := (line_one_germ hδ (show p.2 ∈ Icc (a.2 + δ) (b.2 - δ) from
      ⟨hp.1.2, hp.2.2⟩)).comp_tendsto continuous_snd.continuousAt
    filter_upwards [hu1, hv1] with q hq hq'
    change u q.1 * v q.2 = 1
    rw [show u q.1 = 1 from hq, show v q.2 = 1 from hq', mul_one]
  · intro p
    have huD := hu.differentiable (by simp) p.1
    have hvD := hv.differentiable (by simp) p.2
    have hDu : first χ p = v p.2 * deriv u p.1 := by
      simpa only [mul_comm (deriv u p.1) (v p.2)] using
        (hasDerivAt_first (hχ.differentiable (by simp) p)).unique
          (huD.hasDerivAt.mul_const (v p.2))
    have hDv : second χ p = u p.1 * deriv v p.2 := by
      have hd : HasDerivAt (fun z => χ (p.1, z)) (u p.1 * deriv v p.2) p.2 :=
        hvD.hasDerivAt.const_mul (u p.1)
      exact (hasDerivAt_second (hχ.differentiable (by simp) p)).unique hd
    have hbound₁ : |first χ p| ≤ 8 * M / δ := by
      rw [hDu, abs_mul, abs_of_nonneg (hvV p.2).1]
      exact (mul_le_mul_of_nonneg_right (hvV p.2).2 (abs_nonneg _)).trans
        (by simpa using line_derivative_bound (a := a.1) (b := b.1) hδ hM p.1)
    have hbound₂ : |second χ p| ≤ 8 * M / δ := by
      rw [hDv, abs_mul, abs_of_nonneg (huV p.1).1]
      exact (mul_le_mul_of_nonneg_right (huV p.1).2 (abs_nonneg _)).trans
        (by simpa using line_derivative_bound (a := a.2) (b := b.2) hδ hM p.2)
    have hs₁ := pow_le_pow_left₀ (abs_nonneg _) hbound₁ 2
    have hs₂ := pow_le_pow_left₀ (abs_nonneg _) hbound₂ 2
    rw [sq_abs] at hs₁ hs₂
    calc
      _ ≤ (8 * M / δ) ^ 2 + (8 * M / δ) ^ 2 := add_le_add hs₁ hs₂
      _ = _ := by ring

end CriticalEuler.RectangleCutoff

#print axioms CriticalEuler.RectangleCutoff.exists_rectangle_inset_cutoff
