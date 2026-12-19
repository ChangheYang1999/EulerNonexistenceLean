import Mathlib

open Set Filter
open scoped NNReal ENNReal Topology BigOperators ContDiff

namespace EulerNonexistence.FactorialAnalytic

private theorem nat_succ_le_two_pow (n : ℕ) : (n : ℝ) + 1 ≤ 2 ^ n := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [Nat.cast_succ, pow_succ]
    linarith [Nat.cast_nonneg (α := ℝ) n]

private theorem order_le_smooth (n : ℕ) : (n : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := by
  rw [← WithTop.coe_natCast, WithTop.coe_le_coe]
  exact le_top

/-- Taylor's remainder bound on the unordered interval between two points in an open set. -/
private theorem taylor_error {f : ℝ → ℝ} {s : Set ℝ} (hs : IsOpen s)
    (hf : ContDiffOn ℝ ∞ f s) {B C : ℝ} (hC : 0 < C)
    (hbound : ∀ (k : ℕ) (t : ℝ), t ∈ s → ‖iteratedDeriv k f t‖ ≤ B * C ^ k * k.factorial)
    (n : ℕ) (x z : ℝ) (hsegment : uIcc x z ⊆ s) :
    ‖f z - taylorWithinEval f n s x z‖ ≤ B * ((n : ℝ) + 1) * (C * ‖z - x‖) ^ (n + 1) := by
  have hn : ContDiffOn ℝ (n + 1) f s := hf.of_le (by simpa using order_le_smooth (n + 1))
  have hfd : DifferentiableOn ℝ (iteratedDerivWithin n f s) s :=
    hn.differentiableOn_iteratedDerivWithin (by exact_mod_cast Nat.lt_succ_self n) hs.uniqueDiffOn
  let D (t : ℝ) : ℝ := (((n.factorial : ℝ)⁻¹ * (z - t) ^ n) • iteratedDerivWithin (n + 1) f s t)
  have hd (t : ℝ) (ht : t ∈ uIcc x z) :
      HasDerivWithinAt (fun y => taylorWithinEval f n s y z) (D t) (uIcc x z) t :=
    (hasDerivWithinAt_taylorWithinEval hs.uniqueDiffOn self_mem_nhdsWithin
      (hsegment ht) Subset.rfl hn.of_succ (hfd t (hsegment ht))).mono hsegment
  have hD (t : ℝ) (ht : t ∈ uIcc x z) : ‖D t‖ ≤
      B * ((n : ℝ) + 1) * C ^ (n + 1) * ‖z - x‖ ^ n := by
    have ht' : ContDiffAt ℝ (n + 1) f t := hn.contDiffAt (hs.mem_nhds (hsegment ht))
    have hfd_eq := iteratedDerivWithin_eq_iteratedDeriv hs.uniqueDiffOn ht' (hsegment ht)
    have hsub : ‖z - t‖ ≤ ‖z - x‖ := by
      simpa only [Real.norm_eq_abs] using abs_sub_right_of_mem_uIcc ht
    have hfact : 0 < (n.factorial : ℝ) := by positivity
    calc
      ‖D t‖ = (n.factorial : ℝ)⁻¹ * ‖z - t‖ ^ n * ‖iteratedDeriv (n + 1) f t‖ := by
        dsimp only [D]
        rw [hfd_eq, norm_smul, norm_mul, norm_inv, norm_pow, Real.norm_eq_abs (n.factorial : ℝ),
          abs_of_nonneg hfact.le]
      _ ≤ (n.factorial : ℝ)⁻¹ * ‖z - x‖ ^ n * (B * C ^ (n + 1) * (n + 1).factorial) := by
        gcongr
        exact hbound (n + 1) t (hsegment ht)
      _ = _ := by
        rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ]
        field_simp [hfact.ne']
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hd hD
    (convex_Icc _ _) left_mem_uIcc right_mem_uIcc
  rw [taylorWithinEval_self] at h
  calc
    _ ≤ (B * ((n : ℝ) + 1) * C ^ (n + 1) * ‖z - x‖ ^ n) * ‖z - x‖ := h
    _ = _ := by rw [mul_pow, pow_succ ‖z - x‖]; ring

/-- The factorial bounds give the Taylor series on any admissible ball. The radius condition
is independent of any auxiliary parameter on which the function may depend. -/
theorem hasPowerSeriesOnBall_of_factorial_bound {f : ℝ → ℝ} {s : Set ℝ} (hs : IsOpen s)
    (hf : ContDiffOn ℝ ∞ f s) {B C : ℝ} (hB : 0 ≤ B) (hC : 0 < C)
    (hbound : ∀ (n : ℕ) (t : ℝ), t ∈ s → ‖iteratedDeriv n f t‖ ≤ B * C ^ n * n.factorial)
    {x : ℝ} (hx : x ∈ s) {r : ℝ≥0} (hr : 0 < r) (hsball : Metric.ball x (r : ℝ) ⊆ s)
    (hCr : C * (r : ℝ) ≤ 1 / 4) :
    HasFPowerSeriesOnBall f
      (FormalMultilinearSeries.ofScalars ℝ (fun n => iteratedDeriv n f x / (n.factorial : ℝ))) x r := by
  let c (n : ℕ) := iteratedDeriv n f x / (n.factorial : ℝ)
  let p : FormalMultilinearSeries ℝ ℝ ℝ := FormalMultilinearSeries.ofScalars ℝ c
  have hcoeff (n : ℕ) : ‖c n‖ ≤ B * C ^ n := by
    have hfact : 0 < (n.factorial : ℝ) := by positivity
    dsimp only [c]
    rw [norm_div, Real.norm_eq_abs (n.factorial : ℝ), abs_of_nonneg hfact.le]
    exact (div_le_iff₀ hfact).mpr (hbound n x hx)
  have hradius : (r : ℝ≥0∞) ≤ p.radius := by
    apply p.le_radius_of_bound B
    intro n
    dsimp only [p]
    rw [FormalMultilinearSeries.ofScalars_norm]
    calc
      _ ≤ (B * C ^ n) * (r : ℝ) ^ n := mul_le_mul_of_nonneg_right (hcoeff n) (by positivity)
      _ = B * (C * (r : ℝ)) ^ n := by rw [mul_pow]; ring
      _ ≤ B * (1 : ℝ) ^ n := mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by positivity) (hCr.trans (by norm_num)) n) hB
      _ = _ := by simp
  refine ⟨hradius, by exact_mod_cast hr, ?_⟩
  intro y hy
  have hyR : ‖y‖ < (r : ℝ) := by
    simpa only [Metric.eball_coe, Metric.mem_ball, dist_zero_right] using hy
  have hyball : x + y ∈ Metric.ball x (r : ℝ) := by
    simpa only [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left] using hyR
  have hsegment : uIcc x (x + y) ⊆ s := by
    rw [← segment_eq_uIcc]
    exact ((convex_ball x (r : ℝ)).segment_subset (Metric.mem_ball_self hr) hyball).trans
      hsball
  have hq : C * ‖y‖ ≤ 1 / 4 :=
    (mul_le_mul_of_nonneg_left hyR.le hC.le).trans hCr
  have hsum (n : ℕ) : (∑ i ∈ Finset.range (n + 1), p i (fun _ => y)) =
      taylorWithinEval f n s x (x + y) := by
    rw [taylor_within_apply]
    apply Finset.sum_congr rfl
    intro i hi
    have hfi : ContDiffAt ℝ i f x := (hf.of_le (order_le_smooth i)).contDiffAt (hs.mem_nhds hx)
    dsimp only [p]
    rw [FormalMultilinearSeries.ofScalars_apply_eq,
      iteratedDerivWithin_eq_iteratedDeriv hs.uniqueDiffOn hfi hx, add_sub_cancel_left]
    simp only [smul_eq_mul, c, div_eq_mul_inv]
    ring
  have hrest (n : ℕ) : ‖(∑ i ∈ Finset.range (n + 1), p i (fun _ => y)) - f (x + y)‖ ≤
      B * (1 / 2 : ℝ) ^ (n + 1) := by
    rw [hsum, norm_sub_rev]
    have hn : (n : ℝ) + 1 ≤ 2 ^ (n + 1) := by
      have h := nat_succ_le_two_pow (n + 1)
      rw [Nat.cast_succ] at h
      linarith
    calc
      _ ≤ B * ((n : ℝ) + 1) * (C * ‖y‖) ^ (n + 1) := by
        simpa only [add_sub_cancel_left] using taylor_error hs hf hC hbound n x (x + y) hsegment
      _ ≤ B * (2 : ℝ) ^ (n + 1) * (1 / 4 : ℝ) ^ (n + 1) := by gcongr
      _ = _ := by rw [mul_assoc, ← mul_pow]; norm_num
  have hyp : y ∈ Metric.eball 0 p.radius := Metric.eball_subset_eball hradius hy
  apply (hasSum_iff_tendsto_nat_of_summable_norm (p.summable_norm_apply hyp)).mpr
  apply (tendsto_add_atTop_iff_nat 1).mp
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have hgeom : Tendsto (fun n : ℕ => B * (1 / 2 : ℝ) ^ (n + 1)) atTop (𝓝 0) := by
    have h := (tendsto_pow_atTop_nhds_zero_of_lt_one (show 0 ≤ (1 / 2 : ℝ) by norm_num)
      (by norm_num)).const_mul B
    simpa only [mul_zero] using (tendsto_add_atTop_iff_nat 1).mpr h
  exact squeeze_zero (fun _ => norm_nonneg _) hrest hgeom

/-- Uniform factorial derivative bounds on a smooth open interval imply real analyticity there. -/
theorem analyticAt_of_factorial_bound {f : ℝ → ℝ} {s : Set ℝ} (hs : IsOpen s)
    (hf : ContDiffOn ℝ ∞ f s) {B C : ℝ} (hB : 0 ≤ B) (hC : 0 < C)
    (hbound : ∀ (n : ℕ) (t : ℝ), t ∈ s → ‖iteratedDeriv n f t‖ ≤ B * C ^ n * n.factorial)
    {x : ℝ} (hx : x ∈ s) : AnalyticAt ℝ f x := by
  obtain ⟨d, hd, hsball⟩ := Metric.isOpen_iff.mp hs x hx
  let r : ℝ≥0 := ⟨min d (1 / (4 * C)), le_min hd.le (by positivity)⟩
  have hr : 0 < r := by
    change (0 : ℝ) < min d (1 / (4 * C))
    exact lt_min hd (by positivity)
  have hrle : (r : ℝ) ≤ d := min_le_left _ _
  have hCr : C * (r : ℝ) ≤ 1 / 4 := by
    calc
      _ ≤ C * (1 / (4 * C)) := mul_le_mul_of_nonneg_left (min_le_right _ _) hC.le
      _ = _ := by field_simp [hC.ne']
  exact (hasPowerSeriesOnBall_of_factorial_bound hs hf hB hC hbound hx hr
    ((Metric.ball_subset_ball hrle).trans hsball) hCr).analyticAt

#print axioms hasPowerSeriesOnBall_of_factorial_bound
#print axioms analyticAt_of_factorial_bound

end EulerNonexistence.FactorialAnalytic
