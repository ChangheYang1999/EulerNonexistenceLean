import Mathlib
import EllipticEnergy

open Set MeasureTheory Filter Module
open scoped Topology ContDiff

namespace CriticalEuler.ChartElliptic

open EllipticEnergy

noncomputable section

/-- An area-normalized chart on a closed subrectangle contained in its open smooth domain. -/
structure AreaChart (Y : Plane → Plane) (l r : Plane) where
  domain : Set Plane
  open_domain : IsOpen domain
  contains_rect : Icc l r ⊆ domain
  smooth : ContDiffOn ℝ 2 Y domain
  injective_on : InjOn Y (Icc l r)
  determinant_one : ∀ p ∈ Icc l r, (fderiv ℝ Y p).det = 1

private theorem chart_contDiffAt {Y : Plane → Plane} {l r : Plane}
    (h : AreaChart Y l r) {p : Plane} (hp : p ∈ Icc l r) : ContDiffAt ℝ 2 Y p :=
  h.smooth.contDiffAt (h.open_domain.mem_nhds (h.contains_rect hp))

private theorem chart_image_closed {Y : Plane → Plane} {l r : Plane}
    (h : AreaChart Y l r) : IsClosed (Y '' Icc l r) :=
  (isCompact_Icc.image_of_continuousOn (h.smooth.continuousOn.mono h.contains_rect)).isClosed

/-- Bochner change of variables for the area-normalized coordinates. -/
theorem chart_change_of_variables {Y : Plane → Plane} {l r : Plane}
    (h : AreaChart Y l r) (g : Scalar) :
    (∫ q in Y '' Icc l r, g q) = ∫ p in Icc l r, g (Y p) := by
  have hderiv (p : Plane) (hp : p ∈ Icc l r) :
      HasFDerivWithinAt Y (fderiv ℝ Y p) (Icc l r) p :=
    ((chart_contDiffAt h hp).differentiableAt (by norm_num)).hasFDerivAt.hasFDerivWithinAt
  rw [integral_image_eq_integral_abs_det_fderiv_smul volume measurableSet_Icc hderiv h.injective_on]
  apply setIntegral_congr_fun measurableSet_Icc
  intro p hp
  change |(fderiv ℝ Y p).det| • g (Y p) = g (Y p)
  rw [h.determinant_one p hp]
  simp

private theorem linear_coordinates {A : Plane →L[ℝ] ℝ} (x : Plane) :
    A x = x.1 * A (1, 0) + x.2 * A (0, 1) := by
  have hx : x.1 • ((1, 0) : Plane) + x.2 • ((0, 1) : Plane) = x := by
    ext <;> simp
  calc
    A x = A (x.1 • ((1, 0) : Plane) + x.2 • ((0, 1) : Plane)) := congrArg A hx.symm
    _ = _ := by simp only [map_add, map_smul, smul_eq_mul]

private theorem chart_first_comp {Y : Plane → Plane} {u : Scalar} {p : Plane}
    (hY : DifferentiableAt ℝ Y p) (hu : DifferentiableAt ℝ u (Y p)) :
    first (u ∘ Y) p = (fderiv ℝ Y p (1, 0)).1 * first u (Y p) +
      (fderiv ℝ Y p (1, 0)).2 * second u (Y p) := by
  unfold first second
  rw [fderiv_comp p hu hY, ContinuousLinearMap.comp_apply]
  exact linear_coordinates _

private theorem chart_second_comp {Y : Plane → Plane} {u : Scalar} {p : Plane}
    (hY : DifferentiableAt ℝ Y p) (hu : DifferentiableAt ℝ u (Y p)) :
    second (u ∘ Y) p = (fderiv ℝ Y p (0, 1)).1 * first u (Y p) +
      (fderiv ℝ Y p (0, 1)).2 * second u (Y p) := by
  unfold first second
  rw [fderiv_comp p hu hY, ContinuousLinearMap.comp_apply]
  exact linear_coordinates _

private theorem chart_det_entries (A : Plane →L[ℝ] Plane) :
    A.det = (A (1, 0)).1 * (A (0, 1)).2 - (A (0, 1)).1 * (A (1, 0)).2 := by
  rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix (Basis.finTwoProd ℝ), Matrix.det_fin_two]
  simp [LinearMap.toMatrix_apply, Basis.coe_finTwoProd_repr]

/-- The physical S derivative in the chart, using its unit determinant. -/
def pullFirst (Y : Plane → Plane) (u : Scalar) (p : Plane) : ℝ :=
  (fderiv ℝ Y p (0, 1)).2 * first u p - (fderiv ℝ Y p (1, 0)).2 * second u p

/-- The physical Z derivative in the chart, using its unit determinant. -/
def pullSecond (Y : Plane → Plane) (u : Scalar) (p : Plane) : ℝ :=
  -(fderiv ℝ Y p (0, 1)).1 * first u p + (fderiv ℝ Y p (1, 0)).1 * second u p

def chartDivergence (Y : Plane → Plane) (u v : Scalar) (p : Plane) : ℝ :=
  pullFirst Y u p + pullSecond Y v p

def chartCurl (Y : Plane → Plane) (u v : Scalar) (p : Plane) : ℝ :=
  pullSecond Y u p - 2 * (Y p).1 * pullFirst Y v p

def chartOperatorSquares (Y : Plane → Plane) (u v : Scalar) (p : Plane) : ℝ :=
  chartDivergence Y u v p ^ 2 + chartCurl Y u v p ^ 2

theorem pullFirst_comp {Y : Plane → Plane} {u : Scalar} {p : Plane}
    (hY : DifferentiableAt ℝ Y p) (hu : DifferentiableAt ℝ u (Y p))
    (hdet : (fderiv ℝ Y p).det = 1) : pullFirst Y (u ∘ Y) p = first u (Y p) := by
  unfold pullFirst
  rw [chart_first_comp hY hu, chart_second_comp hY hu]
  calc
    _ = (fderiv ℝ Y p).det * first u (Y p) := by rw [chart_det_entries]; ring
    _ = _ := by rw [hdet, one_mul]

theorem pullSecond_comp {Y : Plane → Plane} {u : Scalar} {p : Plane}
    (hY : DifferentiableAt ℝ Y p) (hu : DifferentiableAt ℝ u (Y p))
    (hdet : (fderiv ℝ Y p).det = 1) : pullSecond Y (u ∘ Y) p = second u (Y p) := by
  unfold pullSecond
  rw [chart_first_comp hY hu, chart_second_comp hY hu]
  calc
    _ = (fderiv ℝ Y p).det * second u (Y p) := by rw [chart_det_entries]; ring
    _ = _ := by rw [hdet, one_mul]

theorem chartOperator_comp {Y : Plane → Plane} {u v : Scalar} {p : Plane}
    (hY : DifferentiableAt ℝ Y p) (hu : DifferentiableAt ℝ u (Y p))
    (hv : DifferentiableAt ℝ v (Y p)) (hdet : (fderiv ℝ Y p).det = 1) :
    chartOperatorSquares Y (u ∘ Y) (v ∘ Y) p = operatorSquares u v (Y p) := by
  unfold chartOperatorSquares chartDivergence chartCurl operatorSquares divergencePart curlPart
  rw [pullFirst_comp hY hu hdet, pullFirst_comp hY hv hdet,
    pullSecond_comp hY hu hdet, pullSecond_comp hY hv hdet]

private theorem linear_square_bound (A : Plane →L[ℝ] ℝ) {e : Plane} {K : ℝ}
    (he : ‖e‖ ≤ K) : (A e) ^ 2 ≤ 2 * K ^ 2 * ((A (1, 0)) ^ 2 + (A (0, 1)) ^ 2) := by
  have he₁ : |e.1| ≤ K := (by simpa only [Real.norm_eq_abs] using norm_fst_le e : |e.1| ≤ ‖e‖).trans he
  have he₂ : |e.2| ≤ K := (by simpa only [Real.norm_eq_abs] using norm_snd_le e : |e.2| ≤ ‖e‖).trans he
  have he₁' : e.1 ^ 2 ≤ K ^ 2 := by simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) he₁ 2
  have he₂' : e.2 ^ 2 ≤ K ^ 2 := by simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) he₂ 2
  rw [linear_coordinates e]
  calc
    _ ≤ 2 * ((e.1 * A (1, 0)) ^ 2 + (e.2 * A (0, 1)) ^ 2) := by
      nlinarith only [sq_nonneg (e.1 * A (1, 0) - e.2 * A (0, 1))]
    _ ≤ _ := by
      rw [mul_pow, mul_pow]
      nlinarith only [mul_le_mul_of_nonneg_right he₁' (sq_nonneg (A (1, 0))),
        mul_le_mul_of_nonneg_right he₂' (sq_nonneg (A (0, 1)))]

private theorem chart_column_norm {Y : Plane → Plane} {p : Plane} {K : ℝ} (e : Plane)
    (he : ‖e‖ = 1) (hB : ‖fderiv ℝ Y p‖ ≤ K) : ‖fderiv ℝ Y p e‖ ≤ K := by
  calc
    _ ≤ ‖fderiv ℝ Y p‖ * ‖e‖ := ContinuousLinearMap.le_opNorm _ _
    _ = ‖fderiv ℝ Y p‖ := by rw [he, mul_one]
    _ ≤ _ := hB

/-- Quantitative pointwise chain rule estimate for the two-component gradient. -/
theorem chartGradient_bound {Y : Plane → Plane} {u v : Scalar} {p : Plane} {K : ℝ}
    (hY : DifferentiableAt ℝ Y p) (hu : DifferentiableAt ℝ u (Y p))
    (hv : DifferentiableAt ℝ v (Y p)) (hB : ‖fderiv ℝ Y p‖ ≤ K) :
    gradientSquares (u ∘ Y) (v ∘ Y) p ≤ 4 * K ^ 2 * gradientSquares u v (Y p) := by
  have h₁ := chart_column_norm (1, 0) (by simp) hB
  have h₂ := chart_column_norm (0, 1) (by simp) hB
  have h₁u := linear_square_bound (fderiv ℝ u (Y p)) h₁
  have h₂u := linear_square_bound (fderiv ℝ u (Y p)) h₂
  have h₁v := linear_square_bound (fderiv ℝ v (Y p)) h₁
  have h₂v := linear_square_bound (fderiv ℝ v (Y p)) h₂
  unfold gradientSquares first second
  rw [fderiv_comp p hu hY, fderiv_comp p hv hY]
  simp only [ContinuousLinearMap.comp_apply]
  linarith only [h₁u, h₂u, h₁v, h₂v]

private theorem rect_mono_of_continuousOn {l r : Plane} {g h : Scalar}
    (hg : ContinuousOn g (Icc l r)) (hh : ContinuousOn h (Icc l r))
    (hle : ∀ p ∈ Icc l r, g p ≤ h p) :
    (∫ p in Icc l r, g p) ≤ ∫ p in Icc l r, h p := by
  apply integral_mono_ae (hg.integrableOn_compact isCompact_Icc) (hh.integrableOn_compact isCompact_Icc)
  exact (ae_restrict_iff' measurableSet_Icc).2 (Filter.Eventually.of_forall hle)

private theorem gradient_continuousAt {u v : Scalar} {p : Plane}
    (hu : ContDiffAt ℝ 2 u p) (hv : ContDiffAt ℝ 2 v p) :
    ContinuousAt (gradientSquares u v) p := by
  have hu₁ := (first_smooth hu).continuousAt
  have hu₂ := (second_smooth hu).continuousAt
  have hv₁ := (first_smooth hv).continuousAt
  have hv₂ := (second_smooth hv).continuousAt
  exact (((hu₁.pow 2).add (hu₂.pow 2)).add (hv₁.pow 2)).add (hv₂.pow 2)

private theorem extension_deriv_zero {Y : Plane → Plane} {l r : Plane} {u : Scalar}
    (h : AreaChart Y l r) (hzero : ∀ q ∉ Y '' Icc l r, u q = 0) {q : Plane}
    (hq : q ∉ Y '' Icc l r) : fderiv ℝ u q = 0 := by
  have hz : u =ᶠ[𝓝 q] (fun _ => 0) :=
    Filter.mem_of_superset ((chart_image_closed h).isOpen_compl.mem_nhds hq) (fun y hy => hzero y hy)
  rw [hz.fderiv_eq]
  exact (hasFDerivAt_const (c := (0 : ℝ)) q).fderiv

private theorem physical_integral_to_chart {Y : Plane → Plane} {l r a b : Plane}
    (h : AreaChart Y l r) (hbox : Y '' Icc l r ⊆ Icc a b) (g : Scalar)
    (hzero : ∀ q ∉ Y '' Icc l r, g q = 0) :
    (∫ q in Icc a b, g q) = ∫ p in Icc l r, g (Y p) := by
  calc
    _ = ∫ q in Y '' Icc l r, g q :=
      setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Icc hbox
        (fun q hq => hzero q hq.2)
    _ = _ := chart_change_of_variables h g

/-- The squared first-order physical coercivity estimate transported to the normalized chart.
The example relevant to the manuscript is a smooth test field obtained by extending a chart
cutoff by zero off the compact chart image. The zero trace on the containing physical box is explicit. -/
theorem chart_elliptic_energy {Y : Plane → Plane} {l r a b : Plane} {u v : Scalar}
    (h : AreaChart Y l r) (hab : a ≤ b) (hbox : Y '' Icc l r ⊆ Icc a b)
    (hu : ContDiff ℝ 2 u) (hv : ContDiff ℝ 2 v) (htrace : ZeroTrace u a b)
    (huZero : ∀ q ∉ Y '' Icc l r, u q = 0) (hvZero : ∀ q ∉ Y '' Icc l r, v q = 0)
    {m K : ℝ} (hm : 0 < m) (hma : m ≤ a.1)
    (hB : ∀ p ∈ Icc l r, ‖fderiv ℝ Y p‖ ≤ K) :
    let c := min 1 (min (4 * m ^ 2) m)
    0 < c ∧ c * (∫ p in Icc l r, gradientSquares (u ∘ Y) (v ∘ Y) p) ≤
      4 * K ^ 2 * (max (2 * b.1) 1 * (∫ p in Icc l r, chartOperatorSquares Y (u ∘ Y) (v ∘ Y) p) +
      (4 / m) * (∫ p in Icc l r, u (Y p) ^ 2)) := by
  intro c
  have hc : 0 < c := lt_min zero_lt_one (lt_min (by positivity) hm)
  have huD := hu.differentiable (by norm_num)
  have hvD := hv.differentiable (by norm_num)
  have hgrad : ContinuousOn (gradientSquares (u ∘ Y) (v ∘ Y)) (Icc l r) := by
    intro p hp
    exact (gradient_continuousAt (hu.contDiffAt.comp p (chart_contDiffAt h hp))
      (hv.contDiffAt.comp p (chart_contDiffAt h hp))).continuousWithinAt
  have hgradPhys : ContinuousOn (fun p => gradientSquares u v (Y p)) (Icc l r) := by
    intro p hp
    exact ((gradient_continuousAt hu.contDiffAt hv.contDiffAt).comp
      (chart_contDiffAt h hp).continuousAt).continuousWithinAt
  have grad_zero (q : Plane) (hq : q ∉ Y '' Icc l r) : gradientSquares u v q = 0 := by
    simp [gradientSquares, first, second, extension_deriv_zero h huZero hq,
      extension_deriv_zero h hvZero hq]
  have op_zero (q : Plane) (hq : q ∉ Y '' Icc l r) : operatorSquares u v q = 0 := by
    simp [operatorSquares, divergencePart, curlPart, first, second, extension_deriv_zero h huZero hq,
      extension_deriv_zero h hvZero hq]
  have mass_zero (q : Plane) (hq : q ∉ Y '' Icc l r) : u q ^ 2 = 0 := by simp [huZero q hq]
  have hchart_grad := rect_mono_of_continuousOn hgrad (continuousOn_const.mul hgradPhys)
    (fun p hp => chartGradient_bound ((chart_contDiffAt h hp).differentiableAt (by norm_num))
      (huD (Y p)) (hvD (Y p)) (hB p hp))
  change (∫ p in Icc l r, gradientSquares (u ∘ Y) (v ∘ Y) p) ≤
    (∫ p in Icc l r, 4 * K ^ 2 * gradientSquares u v (Y p)) at hchart_grad
  rw [integral_const_mul, ← physical_integral_to_chart h hbox (gradientSquares u v) grad_zero]
    at hchart_grad
  have hop : (∫ p in Icc l r, operatorSquares u v (Y p)) =
      ∫ p in Icc l r, chartOperatorSquares Y (u ∘ Y) (v ∘ Y) p := by
    apply setIntegral_congr_fun measurableSet_Icc
    intro p hp
    exact (chartOperator_comp ((chart_contDiffAt h hp).differentiableAt (by norm_num))
      (huD (Y p)) (hvD (Y p)) (h.determinant_one p hp)).symm
  obtain ⟨_, hphys⟩ := rectangle_elliptic_energy hu hv hab htrace hm hma
  change c * (∫ q in Icc a b, gradientSquares u v q) ≤
    max (2 * b.1) 1 * (∫ q in Icc a b, operatorSquares u v q) +
    (4 / m) * (∫ q in Icc a b, u q ^ 2) at hphys
  rw [physical_integral_to_chart h hbox (operatorSquares u v) op_zero, hop,
    physical_integral_to_chart h hbox (fun q => u q ^ 2) mass_zero] at hphys
  refine ⟨hc, ?_⟩
  exact (mul_le_mul_of_nonneg_left hchart_grad hc.le).trans (by
    rw [mul_left_comm c (4 * K ^ 2)]
    exact mul_le_mul_of_nonneg_left hphys (by positivity))

private theorem first_mul {f g : Scalar} {p : Plane}
    (hf : DifferentiableAt ℝ f p) (hg : DifferentiableAt ℝ g p) :
    first (fun x => f x * g x) p = first f p * g p + f p * first g p :=
  (hasDerivAt_first (hf.mul hg)).unique ((hasDerivAt_first hf).mul (hasDerivAt_first hg))

private theorem second_mul {f g : Scalar} {p : Plane}
    (hf : DifferentiableAt ℝ f p) (hg : DifferentiableAt ℝ g p) :
    second (fun x => f x * g x) p = second f p * g p + f p * second g p :=
  (hasDerivAt_second (hf.mul hg)).unique ((hasDerivAt_second hf).mul (hasDerivAt_second hg))

private theorem pullFirst_mul (Y : Plane → Plane) {f g : Scalar} {p : Plane}
    (hf : DifferentiableAt ℝ f p) (hg : DifferentiableAt ℝ g p) :
    pullFirst Y (fun x => f x * g x) p = f p * pullFirst Y g p + pullFirst Y f p * g p := by
  unfold pullFirst
  rw [first_mul hf hg, second_mul hf hg]
  ring

private theorem pullSecond_mul (Y : Plane → Plane) {f g : Scalar} {p : Plane}
    (hf : DifferentiableAt ℝ f p) (hg : DifferentiableAt ℝ g p) :
    pullSecond Y (fun x => f x * g x) p = f p * pullSecond Y g p + pullSecond Y f p * g p := by
  unfold pullSecond
  rw [first_mul hf hg, second_mul hf hg]
  ring

/-- The divergence commutator with multiplication by a chart cutoff. -/
def cutoffDivError (Y : Plane → Plane) (χ w₁ w₂ : Scalar) (p : Plane) : ℝ :=
  pullFirst Y χ p * w₁ p + pullSecond Y χ p * w₂ p

/-- The weighted curl commutator with multiplication by a chart cutoff. -/
def cutoffCurlError (Y : Plane → Plane) (χ w₁ w₂ : Scalar) (p : Plane) : ℝ :=
  pullSecond Y χ p * w₁ p - 2 * (Y p).1 * pullFirst Y χ p * w₂ p

def cutoffErrorSquares (Y : Plane → Plane) (χ w₁ w₂ : Scalar) (p : Plane) : ℝ :=
  cutoffDivError Y χ w₁ w₂ p ^ 2 + cutoffCurlError Y χ w₁ w₂ p ^ 2

theorem chartDivergence_cutoff {Y : Plane → Plane} {χ w₁ w₂ : Scalar} {p : Plane}
    (hχ : DifferentiableAt ℝ χ p) (h₁ : DifferentiableAt ℝ w₁ p) (h₂ : DifferentiableAt ℝ w₂ p) :
    chartDivergence Y (fun x => χ x * w₁ x) (fun x => χ x * w₂ x) p =
      χ p * chartDivergence Y w₁ w₂ p + cutoffDivError Y χ w₁ w₂ p := by
  unfold chartDivergence cutoffDivError
  rw [pullFirst_mul Y hχ h₁, pullSecond_mul Y hχ h₂]
  ring

theorem chartCurl_cutoff {Y : Plane → Plane} {χ w₁ w₂ : Scalar} {p : Plane}
    (hχ : DifferentiableAt ℝ χ p) (h₁ : DifferentiableAt ℝ w₁ p) (h₂ : DifferentiableAt ℝ w₂ p) :
    chartCurl Y (fun x => χ x * w₁ x) (fun x => χ x * w₂ x) p =
      χ p * chartCurl Y w₁ w₂ p + cutoffCurlError Y χ w₁ w₂ p := by
  unfold chartCurl cutoffCurlError
  rw [pullSecond_mul Y hχ h₁, pullFirst_mul Y hχ h₂]
  ring

/-- Pointwise cutoff estimate with the explicit first-order commutator. -/
theorem chartOperator_cutoff_bound {Y : Plane → Plane} {χ w₁ w₂ : Scalar} {p : Plane}
    (hχ : DifferentiableAt ℝ χ p) (h₁ : DifferentiableAt ℝ w₁ p) (h₂ : DifferentiableAt ℝ w₂ p) :
    chartOperatorSquares Y (fun x => χ x * w₁ x) (fun x => χ x * w₂ x) p ≤
      2 * (χ p ^ 2 * chartOperatorSquares Y w₁ w₂ p) + 2 * cutoffErrorSquares Y χ w₁ w₂ p := by
  unfold chartOperatorSquares
  rw [chartDivergence_cutoff hχ h₁ h₂, chartCurl_cutoff hχ h₁ h₂]
  unfold cutoffErrorSquares
  nlinarith only [sq_nonneg (χ p * chartDivergence Y w₁ w₂ p - cutoffDivError Y χ w₁ w₂ p),
    sq_nonneg (χ p * chartCurl Y w₁ w₂ p - cutoffCurlError Y χ w₁ w₂ p)]

/-- Only one derivative of the cutoff appears, with a local coefficient bound. -/
theorem cutoff_error_derivative_bound {Y : Plane → Plane} {χ w₁ w₂ : Scalar} {p : Plane} {K Smax : ℝ}
    (hB : ‖fderiv ℝ Y p‖ ≤ K) (hS : |(Y p).1| ≤ Smax) :
    cutoffErrorSquares Y χ w₁ w₂ p ≤
      (4 * K ^ 2 * (2 + 4 * Smax ^ 2)) *
        (first χ p ^ 2 + second χ p ^ 2) * (w₁ p ^ 2 + w₂ p ^ 2) := by
  let A := fderiv ℝ Y p (1, 0)
  let B := fderiv ℝ Y p (0, 1)
  have hAn : ‖A‖ ≤ K := chart_column_norm (1, 0) (by simp) hB
  have hBn : ‖B‖ ≤ K := chart_column_norm (0, 1) (by simp) hB
  let eS : Plane := (B.2, -A.2)
  let eZ : Plane := (-B.1, A.1)
  have hnS : ‖eS‖ ≤ K := by
    change max ‖B.2‖ ‖-A.2‖ ≤ K
    rw [norm_neg]
    exact max_le (norm_snd_le B |>.trans hBn) (norm_snd_le A |>.trans hAn)
  have hnZ : ‖eZ‖ ≤ K := by
    change max ‖-B.1‖ ‖A.1‖ ≤ K
    rw [norm_neg]
    exact max_le (norm_fst_le B |>.trans hBn) (norm_fst_le A |>.trans hAn)
  have heqS : pullFirst Y χ p = fderiv ℝ χ p eS := by
    unfold pullFirst
    rw [linear_coordinates eS]
    dsimp only [eS, A, B, first, second]
    ring
  have heqZ : pullSecond Y χ p = fderiv ℝ χ p eZ := by
    unfold pullSecond
    rw [linear_coordinates eZ]
    dsimp only [eZ, A, B, first, second]
  let Q := 2 * K ^ 2 * (first χ p ^ 2 + second χ p ^ 2)
  have hQ : 0 ≤ Q := by dsimp only [Q]; positivity
  have hSsq : pullFirst Y χ p ^ 2 ≤ Q := heqS ▸ linear_square_bound (fderiv ℝ χ p) hnS
  have hZsq : pullSecond Y χ p ^ 2 ≤ Q := heqZ ▸ linear_square_bound (fderiv ℝ χ p) hnZ
  have hsSq : (Y p).1 ^ 2 ≤ Smax ^ 2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hS 2
  have hdiv : cutoffDivError Y χ w₁ w₂ p ^ 2 ≤
      2 * (pullFirst Y χ p ^ 2 * w₁ p ^ 2 + pullSecond Y χ p ^ 2 * w₂ p ^ 2) := by
    unfold cutoffDivError
    nlinarith only [sq_nonneg (pullFirst Y χ p * w₁ p - pullSecond Y χ p * w₂ p)]
  have hcurl : cutoffCurlError Y χ w₁ w₂ p ^ 2 ≤
      2 * (pullSecond Y χ p ^ 2 * w₁ p ^ 2 + 4 * (Y p).1 ^ 2 * pullFirst Y χ p ^ 2 * w₂ p ^ 2) := by
    unfold cutoffCurlError
    nlinarith only [sq_nonneg (pullSecond Y χ p * w₁ p + 2 * (Y p).1 * pullFirst Y χ p * w₂ p)]
  have hweights : 4 * (Y p).1 ^ 2 * pullFirst Y χ p ^ 2 ≤ 4 * Smax ^ 2 * Q := by gcongr
  have h₁ := mul_le_mul_of_nonneg_right hSsq (sq_nonneg (w₁ p))
  have h₂ := mul_le_mul_of_nonneg_right hZsq (sq_nonneg (w₂ p))
  have h₃ := mul_le_mul_of_nonneg_right hZsq (sq_nonneg (w₁ p))
  have h₄ := mul_le_mul_of_nonneg_right hweights (sq_nonneg (w₂ p))
  unfold cutoffErrorSquares
  change _ ≤ (4 * K ^ 2 * (2 + 4 * Smax ^ 2)) *
    (first χ p ^ 2 + second χ p ^ 2) * (w₁ p ^ 2 + w₂ p ^ 2)
  calc
    _ ≤ 2 * Q * (2 + 4 * Smax ^ 2) * (w₁ p ^ 2 + w₂ p ^ 2) := by
      nlinarith only [hdiv, hcurl, h₁, h₂, h₃, h₄,
        show 0 ≤ Smax ^ 2 * Q * w₁ p ^ 2 by positivity, show 0 ≤ Q * w₂ p ^ 2 by positivity]
    _ = _ := by dsimp only [Q]; ring

private theorem chart_column_continuousAt {Y : Plane → Plane} {p : Plane}
    (hY : ContDiffAt ℝ 2 Y p) (e : Plane) : ContinuousAt (fun x => fderiv ℝ Y x e) p :=
  ((hY.fderiv_right (by norm_num : 1 + 1 ≤ (2 : WithTop ℕ∞))).clm_apply contDiffAt_const).continuousAt

private theorem pullFirst_continuousAt {Y : Plane → Plane} {u : Scalar} {p : Plane}
    (hY : ContDiffAt ℝ 2 Y p) (hu : ContDiffAt ℝ 2 u p) : ContinuousAt (pullFirst Y u) p :=
  (((chart_column_continuousAt hY (0, 1)).snd).mul (first_smooth hu).continuousAt).sub
    (((chart_column_continuousAt hY (1, 0)).snd).mul (second_smooth hu).continuousAt)

private theorem pullSecond_continuousAt {Y : Plane → Plane} {u : Scalar} {p : Plane}
    (hY : ContDiffAt ℝ 2 Y p) (hu : ContDiffAt ℝ 2 u p) : ContinuousAt (pullSecond Y u) p :=
  (((chart_column_continuousAt hY (0, 1)).fst).neg.mul (first_smooth hu).continuousAt).add
    (((chart_column_continuousAt hY (1, 0)).fst).mul (second_smooth hu).continuousAt)

private theorem chartOperator_continuousAt {Y : Plane → Plane} {u v : Scalar} {p : Plane}
    (hY : ContDiffAt ℝ 2 Y p) (hu : ContDiffAt ℝ 2 u p) (hv : ContDiffAt ℝ 2 v p) :
    ContinuousAt (chartOperatorSquares Y u v) p := by
  have hd : ContinuousAt (chartDivergence Y u v) p :=
    (pullFirst_continuousAt hY hu).add (pullSecond_continuousAt hY hv)
  have hc : ContinuousAt (chartCurl Y u v) p :=
    (pullSecond_continuousAt hY hu).sub
      ((continuousAt_const.mul hY.continuousAt.fst).mul (pullFirst_continuousAt hY hv))
  exact (hd.pow 2).add (hc.pow 2)

private theorem cutoffError_continuousAt {Y : Plane → Plane} {χ w₁ w₂ : Scalar} {p : Plane}
    (hY : ContDiffAt ℝ 2 Y p) (hχ : ContDiffAt ℝ 2 χ p)
    (h₁ : ContinuousAt w₁ p) (h₂ : ContinuousAt w₂ p) :
    ContinuousAt (cutoffErrorSquares Y χ w₁ w₂) p := by
  have hS := pullFirst_continuousAt hY hχ
  have hZ := pullSecond_continuousAt hY hχ
  have hd : ContinuousAt (cutoffDivError Y χ w₁ w₂) p := (hS.mul h₁).add (hZ.mul h₂)
  have hc : ContinuousAt (cutoffCurlError Y χ w₁ w₂) p :=
    (hZ.mul h₁).sub (((continuousAt_const.mul hY.continuousAt.fst).mul hS).mul h₂)
  exact (hd.pow 2).add (hc.pow 2)

/-- Apply chart coercivity to a single smooth compactly supported cutoff. The germs `cut₁`, `cut₂`
identify the chart field with the pullbacks of its smooth physical zero extensions. -/
theorem chart_cutoff_elliptic_energy {Y : Plane → Plane} {l r a b : Plane} {u v χ w₁ w₂ : Scalar}
    (h : AreaChart Y l r) (hab : a ≤ b) (hbox : Y '' Icc l r ⊆ Icc a b)
    (hu : ContDiff ℝ 2 u) (hv : ContDiff ℝ 2 v) (htrace : ZeroTrace u a b)
    (huZero : ∀ q ∉ Y '' Icc l r, u q = 0) (hvZero : ∀ q ∉ Y '' Icc l r, v q = 0)
    (hχ : ∀ p ∈ Icc l r, ContDiffAt ℝ 2 χ p)
    (hw₁ : ∀ p ∈ Icc l r, ContDiffAt ℝ 2 w₁ p) (hw₂ : ∀ p ∈ Icc l r, ContDiffAt ℝ 2 w₂ p)
    (cut₁ : ∀ p ∈ Icc l r, (u ∘ Y) =ᶠ[𝓝 p] fun x => χ x * w₁ x)
    (cut₂ : ∀ p ∈ Icc l r, (v ∘ Y) =ᶠ[𝓝 p] fun x => χ x * w₂ x)
    {m K : ℝ} (hm : 0 < m) (hma : m ≤ a.1)
    (hB : ∀ p ∈ Icc l r, ‖fderiv ℝ Y p‖ ≤ K) :
    let c := min 1 (min (4 * m ^ 2) m)
    c * (∫ p in Icc l r, gradientSquares (fun x => χ x * w₁ x) (fun x => χ x * w₂ x) p) ≤
      4 * K ^ 2 * (max (2 * b.1) 1 *
        (2 * (∫ p in Icc l r, χ p ^ 2 * chartOperatorSquares Y w₁ w₂ p) +
         2 * (∫ p in Icc l r, cutoffErrorSquares Y χ w₁ w₂ p)) +
        (4 / m) * (∫ p in Icc l r, (χ p * w₁ p) ^ 2)) := by
  intro c
  let z₁ : Scalar := fun x => χ x * w₁ x
  let z₂ : Scalar := fun x => χ x * w₂ x
  have heq {g : Scalar → Scalar → Scalar}
      (hg : ∀ p ∈ Icc l r, g (u ∘ Y) (v ∘ Y) p = g z₁ z₂ p) :
      (∫ p in Icc l r, g (u ∘ Y) (v ∘ Y) p) = ∫ p in Icc l r, g z₁ z₂ p :=
    setIntegral_congr_fun measurableSet_Icc hg
  have hgrad := heq (g := gradientSquares) (fun p hp => by
    simp only [gradientSquares, first, second, z₁, z₂, (cut₁ p hp).fderiv_eq, (cut₂ p hp).fderiv_eq])
  have hop := heq (g := chartOperatorSquares Y) (fun p hp => by
    simp only [chartOperatorSquares, chartDivergence, chartCurl, pullFirst, pullSecond, first, second, z₁, z₂,
      (cut₁ p hp).fderiv_eq, (cut₂ p hp).fderiv_eq])
  have hmass : (∫ p in Icc l r, u (Y p) ^ 2) = ∫ p in Icc l r, z₁ p ^ 2 := by
    apply setIntegral_congr_fun measurableSet_Icc
    intro p hp
    exact congrArg (fun y : ℝ => y ^ 2) (cut₁ p hp).eq_of_nhds
  obtain ⟨_, hbase⟩ := chart_elliptic_energy h hab hbox hu hv htrace huZero hvZero hm hma hB
  rw [hgrad, hop, hmass] at hbase
  have hOp : ContinuousOn (chartOperatorSquares Y z₁ z₂) (Icc l r) := by
    intro p hp
    exact (chartOperator_continuousAt (chart_contDiffAt h hp)
      ((hχ p hp).mul (hw₁ p hp)) ((hχ p hp).mul (hw₂ p hp))).continuousWithinAt
  have hBulk : ContinuousOn (fun p => χ p ^ 2 * chartOperatorSquares Y w₁ w₂ p) (Icc l r) := by
    intro p hp
    exact (((hχ p hp).continuousAt.pow 2).mul
      (chartOperator_continuousAt (chart_contDiffAt h hp) (hw₁ p hp) (hw₂ p hp))).continuousWithinAt
  have hErr : ContinuousOn (cutoffErrorSquares Y χ w₁ w₂) (Icc l r) := by
    intro p hp
    exact (cutoffError_continuousAt (chart_contDiffAt h hp) (hχ p hp)
      (hw₁ p hp).continuousAt (hw₂ p hp).continuousAt).continuousWithinAt
  have hBound := rect_mono_of_continuousOn hOp
    ((continuousOn_const.mul hBulk).add (continuousOn_const.mul hErr))
    (fun p hp => chartOperator_cutoff_bound ((hχ p hp).differentiableAt (by norm_num))
      ((hw₁ p hp).differentiableAt (by norm_num)) ((hw₂ p hp).differentiableAt (by norm_num)))
  change (∫ p in Icc l r, chartOperatorSquares Y z₁ z₂ p) ≤
    ∫ p in Icc l r, 2 * (χ p ^ 2 * chartOperatorSquares Y w₁ w₂ p) +
      2 * cutoffErrorSquares Y χ w₁ w₂ p at hBound
  rw [integral_add ((hBulk.integrableOn_compact isCompact_Icc).const_mul 2)
    ((hErr.integrableOn_compact isCompact_Icc).const_mul 2), integral_const_mul, integral_const_mul] at hBound
  refine hbase.trans ?_
  have hmax : 0 ≤ max (2 * b.1) 1 := zero_le_one.trans (le_max_right _ _)
  gcongr

#print axioms chart_change_of_variables
#print axioms chartGradient_bound
#print axioms chartOperator_comp
#print axioms chart_elliptic_energy
#print axioms chartOperator_cutoff_bound
#print axioms cutoff_error_derivative_bound
#print axioms chart_cutoff_elliptic_energy

end

end CriticalEuler.ChartElliptic
