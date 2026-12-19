import InteriorElliptic
import SmoothEnergyLimit

/-! The interior div–curl estimate at classical regularity C³, using the C¹ energy limit. -/

open Set Filter MeasureTheory
open scoped Topology ContDiff BigOperators

namespace CriticalEuler.InteriorC3

open ChartElliptic InteriorElliptic EllipticEnergy SmoothEnergyLimit

noncomputable section

private theorem chart_contDiffAt {Y : Plane → Plane} {l r : Plane}
    (h : AreaChart Y l r) {p : Plane} (hp : p ∈ Icc l r) : ContDiffAt ℝ 2 Y p :=
  h.smooth.contDiffAt (h.open_domain.mem_nhds (h.contains_rect hp))

private theorem chart_image_closed {Y : Plane → Plane} {l r : Plane}
    (h : AreaChart Y l r) : IsClosed (Y '' Icc l r) :=
  (isCompact_Icc.image_of_continuousOn (h.smooth.continuousOn.mono h.contains_rect)).isClosed

private theorem padded_subset {a b : Plane} {δ : ℝ} (hδ : 0 ≤ δ) :
    Icc (a + (δ, δ)) (b - (δ, δ)) ⊆ Icc a b := by
  intro q hq
  rcases hq with ⟨⟨h₁,h₂⟩,⟨h₃,h₄⟩⟩
  change a.1 + δ ≤ q.1 at h₁
  change a.2 + δ ≤ q.2 at h₂
  change q.1 ≤ b.1 - δ at h₃
  change q.2 ≤ b.2 - δ at h₄
  exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

private theorem first_regular {n : ℕ} {u : Scalar} {p : Plane}
    (h : ContDiffAt ℝ ((n : WithTop ℕ∞) + 1) u p) : ContDiffAt ℝ n (first u) p :=
  (h.fderiv_right le_rfl).clm_apply contDiffAt_const

private theorem second_regular {n : ℕ} {u : Scalar} {p : Plane}
    (h : ContDiffAt ℝ ((n : WithTop ℕ∞) + 1) u p) : ContDiffAt ℝ n (second u) p :=
  (h.fderiv_right le_rfl).clm_apply contDiffAt_const

private theorem D_smooth {n : ℕ} (j : Bool) {u : Scalar} {p : Plane}
    (h : ContDiffAt ℝ ((n : WithTop ℕ∞) + 1) u p) : ContDiffAt ℝ n (D j u) p := by
  cases j
  · exact first_regular h
  · exact second_regular h

private theorem column_regular {n : ℕ} {Y : Plane → Plane} {p e : Plane}
    (h : ContDiffAt ℝ ((n : WithTop ℕ∞) + 1) Y p) :
    ContDiffAt ℝ n (fun x => fderiv ℝ Y x e) p :=
  (h.fderiv_right le_rfl).clm_apply contDiffAt_const

private theorem pullFirst_regular {n : ℕ} {Y : Plane → Plane} {u : Scalar} {p : Plane}
    (hY : ContDiffAt ℝ ((n : WithTop ℕ∞) + 1) Y p)
    (hu : ContDiffAt ℝ ((n : WithTop ℕ∞) + 1) u p) : ContDiffAt ℝ n (pullFirst Y u) p :=
  ((contDiffAt_snd.comp p (column_regular hY (e := (0,1)))).mul (first_regular hu)).sub
    ((contDiffAt_snd.comp p (column_regular hY (e := (1,0)))).mul (second_regular hu))

private theorem pullSecond_regular {n : ℕ} {Y : Plane → Plane} {u : Scalar} {p : Plane}
    (hY : ContDiffAt ℝ ((n : WithTop ℕ∞) + 1) Y p)
    (hu : ContDiffAt ℝ ((n : WithTop ℕ∞) + 1) u p) : ContDiffAt ℝ n (pullSecond Y u) p :=
  ((contDiffAt_fst.comp p (column_regular hY (e := (0,1)))).neg.mul (first_regular hu)).add
    ((contDiffAt_fst.comp p (column_regular hY (e := (1,0)))).mul (second_regular hu))

private theorem operator_regular {n : ℕ} {Y : Plane → Plane} {u v : Scalar} {p : Plane}
    (hY : ContDiffAt ℝ ((n : WithTop ℕ∞) + 1) Y p)
    (hu : ContDiffAt ℝ ((n : WithTop ℕ∞) + 1) u p) (hv : ContDiffAt ℝ ((n : WithTop ℕ∞) + 1) v p) :
    ContDiffAt ℝ n (chartDivergence Y u v) p ∧ ContDiffAt ℝ n (chartCurl Y u v) p := by
  have hS : ContDiffAt ℝ n (fun x => (Y x).1) p :=
    contDiffAt_fst.comp p (hY.of_le (le_add_of_nonneg_right (zero_le_one : (0 : WithTop ℕ∞) ≤ 1)))
  exact ⟨(pullFirst_regular hY hu).add (pullSecond_regular hY hv),
    (pullSecond_regular hY hu).sub ((contDiffAt_const.mul hS).mul (pullFirst_regular hY hv))⟩

private theorem rect_mono_of_continuousOn {l r : Plane} {g h : Scalar}
    (hg : ContinuousOn g (Icc l r)) (hh : ContinuousOn h (Icc l r))
    (hle : ∀ p ∈ Icc l r, g p ≤ h p) :
    (∫ p in Icc l r, g p) ≤ ∫ p in Icc l r, h p := by
  apply integral_mono_ae (hg.integrableOn_compact isCompact_Icc) (hh.integrableOn_compact isCompact_Icc)
  exact (ae_restrict_iff' measurableSet_Icc).2 (Filter.Eventually.of_forall hle)

private theorem gradient_continuousAt {u v : Scalar} {p : Plane}
    (hu : ContDiffAt ℝ 1 u p) (hv : ContDiffAt ℝ 1 v p) :
    ContinuousAt (gradientSquares u v) p := by
  have hu₁ := (first_regular (n := 0) hu).continuousAt
  have hu₂ := (second_regular (n := 0) hu).continuousAt
  have hv₁ := (first_regular (n := 0) hv).continuousAt
  have hv₂ := (second_regular (n := 0) hv).continuousAt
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

/-- Transfer the physical C¹ estimate from a padded box to its area chart. -/
theorem chart_elliptic_energy_C1 {Y : Plane → Plane} {l r a b : Plane} {u v : Scalar}
    (h : AreaChart Y l r) (hab : a ≤ b) {δ : ℝ} (hδ : 0 < δ)
    (hpad : Y '' Icc l r ⊆ Icc (a + (δ, δ)) (b - (δ, δ)))
    (hu : ContDiff ℝ 1 u) (hv : ContDiff ℝ 1 v)
    (huZero : ∀ q ∉ Y '' Icc l r, u q = 0) (hvZero : ∀ q ∉ Y '' Icc l r, v q = 0)
    {m K : ℝ} (hm : 0 < m) (hma : m ≤ a.1)
    (hB : ∀ p ∈ Icc l r, ‖fderiv ℝ Y p‖ ≤ K) :
    let c := min 1 (min (4 * m ^ 2) m)
    0 < c ∧ c * (∫ p in Icc l r, gradientSquares (u ∘ Y) (v ∘ Y) p) ≤
      4 * K ^ 2 * (max (2 * b.1) 1 * (∫ p in Icc l r, chartOperatorSquares Y (u ∘ Y) (v ∘ Y) p) +
      (4 / m) * (∫ p in Icc l r, u (Y p) ^ 2)) := by
  intro c
  have hbox := hpad.trans (padded_subset hδ.le)
  have hsu : Function.support u ⊆ Icc (a + (δ, δ)) (b - (δ, δ)) := by
    intro q hq
    by_cases himg : q ∈ Y '' Icc l r
    · exact hpad himg
    · exact (hq (huZero q himg)).elim
  have hsv : Function.support v ⊆ Icc (a + (δ, δ)) (b - (δ, δ)) := by
    intro q hq
    by_cases himg : q ∈ Y '' Icc l r
    · exact hpad himg
    · exact (hq (hvZero q himg)).elim
  have hc : 0 < c := lt_min zero_lt_one (lt_min (by positivity) hm)
  have huD := hu.differentiable (by norm_num)
  have hvD := hv.differentiable (by norm_num)
  have hgrad : ContinuousOn (gradientSquares (u ∘ Y) (v ∘ Y)) (Icc l r) := by
    intro p hp
    exact (gradient_continuousAt (hu.contDiffAt.comp p ((chart_contDiffAt h hp).of_le (by norm_num)))
      (hv.contDiffAt.comp p ((chart_contDiffAt h hp).of_le (by norm_num)))).continuousWithinAt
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
  obtain ⟨_, hphys⟩ := rectangle_elliptic_energy_C1 hu hv hab hδ hm hma hsu hsv
  change c * (∫ q in Icc a b, gradientSquares u v q) ≤
    max (2 * b.1) 1 * (∫ q in Icc a b, operatorSquares u v q) +
    (4 / m) * (∫ q in Icc a b, u q ^ 2) at hphys
  rw [physical_integral_to_chart h hbox (operatorSquares u v) op_zero, hop,
    physical_integral_to_chart h hbox (fun q => u q ^ 2) mass_zero] at hphys
  refine ⟨hc, ?_⟩
  exact (mul_le_mul_of_nonneg_left hchart_grad hc.le).trans (by
    rw [mul_left_comm c (4 * K ^ 2)]
    exact mul_le_mul_of_nonneg_left hphys (by positivity))

private theorem chartOperator_continuousAt {Y : Plane → Plane} {u v : Scalar} {p : Plane}
    (hY : ContDiffAt ℝ 1 Y p) (hu : ContDiffAt ℝ 1 u p) (hv : ContDiffAt ℝ 1 v p) :
    ContinuousAt (chartOperatorSquares Y u v) p := by
  have h := operator_regular (n := 0) hY hu hv
  exact (h.1.continuousAt.pow 2).add (h.2.continuousAt.pow 2)

private theorem cutoffError_continuousAt {Y : Plane → Plane} {χ w₁ w₂ : Scalar} {p : Plane}
    (hY : ContDiffAt ℝ 1 Y p) (hχ : ContDiffAt ℝ 1 χ p)
    (h₁ : ContinuousAt w₁ p) (h₂ : ContinuousAt w₂ p) :
    ContinuousAt (cutoffErrorSquares Y χ w₁ w₂) p := by
  have hS := (pullFirst_regular (n := 0) hY hχ).continuousAt
  have hZ := (pullSecond_regular (n := 0) hY hχ).continuousAt
  have hd : ContinuousAt (cutoffDivError Y χ w₁ w₂) p := (hS.mul h₁).add (hZ.mul h₂)
  have hc : ContinuousAt (cutoffCurlError Y χ w₁ w₂) p :=
    (hZ.mul h₁).sub (((continuousAt_const.mul hY.continuousAt.fst).mul hS).mul h₂)
  exact (hd.pow 2).add (hc.pow 2)

/-- Apply chart coercivity to a single smooth compactly supported cutoff. The germs `cut₁`, `cut₂`
identify the chart field with the pullbacks of its smooth physical zero extensions. -/
theorem chart_cutoff_elliptic_energy_C1 {Y : Plane → Plane} {l r a b : Plane} {u v χ w₁ w₂ : Scalar}
    (h : AreaChart Y l r) (hab : a ≤ b) {δ : ℝ} (hδ : 0 < δ)
    (hpad : Y '' Icc l r ⊆ Icc (a + (δ, δ)) (b - (δ, δ)))
    (hu : ContDiff ℝ 1 u) (hv : ContDiff ℝ 1 v)
    (huZero : ∀ q ∉ Y '' Icc l r, u q = 0) (hvZero : ∀ q ∉ Y '' Icc l r, v q = 0)
    (hχ : ∀ p ∈ Icc l r, ContDiffAt ℝ 1 χ p)
    (hw₁ : ∀ p ∈ Icc l r, ContDiffAt ℝ 1 w₁ p) (hw₂ : ∀ p ∈ Icc l r, ContDiffAt ℝ 1 w₂ p)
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
  obtain ⟨_, hbase⟩ := chart_elliptic_energy_C1 h hab hδ hpad hu hv huZero hvZero hm hma hB
  rw [hgrad, hop, hmass] at hbase
  have hOp : ContinuousOn (chartOperatorSquares Y z₁ z₂) (Icc l r) := by
    intro p hp
    exact (chartOperator_continuousAt ((chart_contDiffAt h hp).of_le (by norm_num))
      ((hχ p hp).mul (hw₁ p hp)) ((hχ p hp).mul (hw₂ p hp))).continuousWithinAt
  have hBulk : ContinuousOn (fun p => χ p ^ 2 * chartOperatorSquares Y w₁ w₂ p) (Icc l r) := by
    intro p hp
    exact (((hχ p hp).continuousAt.pow 2).mul
      (chartOperator_continuousAt ((chart_contDiffAt h hp).of_le (by norm_num)) (hw₁ p hp) (hw₂ p hp))).continuousWithinAt
  have hErr : ContinuousOn (cutoffErrorSquares Y χ w₁ w₂) (Icc l r) := by
    intro p hp
    exact (cutoffError_continuousAt ((chart_contDiffAt h hp).of_le (by norm_num)) (hχ p hp)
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
private theorem jet_smooth (J : JetIndex) {u : Scalar} {p : Plane} (hu : ContDiffAt ℝ 3 u p) :
    ContDiffAt ℝ 1 (jet J u) p := by
  rcases J with _ | J
  · exact hu.of_le (by norm_num)
  · rcases J with i | ⟨i,j⟩
    · exact D_smooth i (hu.of_le (by norm_num))
    · exact D_smooth i (D_smooth (n := 2) j hu)

private theorem jet_mass_le (J : JetIndex) (u v : Scalar) (p : Plane) :
    pairSquares (jet J u) (jet J v) p ≤ H2Squares u v p :=
  Finset.single_le_sum (f := fun I => pairSquares (jet I u) (jet I v) p)
    (fun _ _ => add_nonneg (sq_nonneg _) (sq_nonneg _)) (Finset.mem_univ J)

private theorem jet_continuousAt (J : JetIndex) {u : Scalar} {p : Plane}
    (hu : ContDiffAt ℝ 2 u p) : ContinuousAt (jet J u) p := by
  rcases J with _ | J
  · exact hu.continuousAt
  · rcases J with i | ⟨i,j⟩
    · exact (D_smooth (n := 1) i hu).continuousAt
    · exact (D_smooth (n := 0) i (D_smooth (n := 1) j hu)).continuousAt

private theorem H2Squares_integrable {u v : Scalar} {l r : Plane}
    (hu : ∀ p ∈ Icc l r, ContDiffAt ℝ 2 u p) (hv : ∀ p ∈ Icc l r, ContDiffAt ℝ 2 v p) :
    IntegrableOn (H2Squares u v) (Icc l r) := by
  unfold IntegrableOn H2Squares
  apply integrable_finsetSum
  intro J _
  apply ContinuousOn.integrableOn_compact isCompact_Icc
  intro p hp
  exact (((jet_continuousAt J (hu p hp)).pow 2).add
    ((jet_continuousAt J (hv p hp)).pow 2)).continuousWithinAt

private theorem jet_gradient_continuousAt (J : JetIndex) {u v : Scalar} {p : Plane}
    (hu : ContDiffAt ℝ 3 u p) (hv : ContDiffAt ℝ 3 v p) :
    ContinuousAt (gradientSquares (jet J u) (jet J v)) p := by
  have hu' := jet_smooth J hu
  have hv' := jet_smooth J hv
  exact ((((first_regular (n := 0) hu').continuousAt.pow 2).add
    ((second_regular (n := 0) hu').continuousAt.pow 2)).add ((first_regular (n := 0) hv').continuousAt.pow 2)).add
    ((second_regular (n := 0) hv').continuousAt.pow 2)

private theorem mul_gradient_continuousAt {χ u v : Scalar} {p : Plane}
    (hχ : ContDiffAt ℝ 1 χ p) (hu : ContDiffAt ℝ 1 u p) (hv : ContDiffAt ℝ 1 v p) :
    ContinuousAt (gradientSquares (fun x => χ x * u x) (fun x => χ x * v x)) p := by
  have hu' := hχ.mul hu
  have hv' := hχ.mul hv
  exact ((((first_regular (n := 0) hu').continuousAt.pow 2).add
    ((second_regular (n := 0) hu').continuousAt.pow 2)).add ((first_regular (n := 0) hv').continuousAt.pow 2)).add
    ((second_regular (n := 0) hv').continuousAt.pow 2)

/-- A C¹ physical zero extension of a chart test field. The chart identities are germs so
that the equalities also identify derivatives along the rectangle edges. -/
structure C1Extension (Y : Plane → Plane) (l r : Plane) (u v : Scalar) where
  uPhysical : Scalar
  vPhysical : Scalar
  uSmooth : ContDiff ℝ 1 uPhysical
  vSmooth : ContDiff ℝ 1 vPhysical
  uZero : ∀ q ∉ Y '' Icc l r, uPhysical q = 0
  vZero : ∀ q ∉ Y '' Icc l r, vPhysical q = 0
  uPull : ∀ p ∈ Icc l r, (uPhysical ∘ Y) =ᶠ[𝓝 p] u
  vPull : ∀ p ∈ Icc l r, (vPhysical ∘ Y) =ᶠ[𝓝 p] v

private theorem rect_mono {a b : Plane} {f g : Scalar}
    (hf : IntegrableOn f (Icc a b)) (hg : IntegrableOn g (Icc a b))
    (hle : ∀ p ∈ Icc a b, f p ≤ g p) : (∫ p in Icc a b, f p) ≤ ∫ p in Icc a b, g p :=
  integral_mono_ae hf hg ((ae_restrict_iff' measurableSet_Icc).mpr (Eventually.of_forall hle))

private theorem rect_restrict {a b l r : Plane} {f : Scalar}
    (hf : IntegrableOn f (Icc l r)) (hn : ∀ p, 0 ≤ f p) (hsub : Icc a b ⊆ Icc l r) :
    (∫ p in Icc a b, f p) ≤ ∫ p in Icc l r, f p :=
  setIntegral_mono_set hf (Eventually.of_forall hn) (Eventually.of_forall hsub)

/-- Local squared `H³` div–curl estimate for a classical C³ chart field. `C` bounds the first
and second coefficient derivatives, `G` bounds the first cutoff derivative, and `K` bounds `DY`.
Each physical zero extension of a cutoff jet through order two is C¹, and the padded box
contains the chart image strictly inside. The cutoff loss is quadratic in `G`. -/
theorem interior_H3_squared_C3 {Y : Plane → Plane} {l r a b l' r' : Plane} {χ u v : Scalar}
    (h : AreaChart Y l r) (hab : a ≤ b) {δ : ℝ} (hδ : 0 < δ)
    (hpad : Y '' Icc l r ⊆ Icc (a + (δ, δ)) (b - (δ, δ)))
    (hsub : Icc l' r' ⊆ Icc l r)
    (hY₃ : ∀ p ∈ Icc l r, ContDiffAt ℝ 3 Y p)
    (hχ : ∀ p ∈ Icc l r, ContDiffAt ℝ 1 χ p)
    (hu : ∀ p ∈ Icc l r, ContDiffAt ℝ 3 u p) (hv : ∀ p ∈ Icc l r, ContDiffAt ℝ 3 v p)
    (hOne : ∀ p ∈ Icc l' r', χ =ᶠ[𝓝 p] (fun _ => 1))
    (hχAbs : ∀ p ∈ Icc l r, |χ p| ≤ 1)
    (extensions : ∀ J : JetIndex, C1Extension Y l r
      (fun p => χ p * jet J u p) (fun p => χ p * jet J v p))
    {m K C G : ℝ} (hm : 0 < m) (hma : m ≤ a.1)
    (hK : ∀ p ∈ Icc l r, ‖fderiv ℝ Y p‖ ≤ K)
    (hG : ∀ p ∈ Icc l r, first χ p ^ 2 + second χ p ^ 2 ≤ G ^ 2)
    (hC₁ : ∀ p ∈ Icc l r, ∀ (k : Bool) ij,
      |D k (divRow Y ij) p| ≤ C ∧ |D k (curlRow Y ij) p| ≤ C)
    (hC₂ : ∀ p ∈ Icc l r, ∀ (k j : Bool) ij,
      |D k (D j (divRow Y ij)) p| ≤ C ∧ |D k (D j (curlRow Y ij)) p| ≤ C) :
    let c := min 1 (min (4 * m ^ 2) m)
    let A := max (2 * b.1) 1
    let E := 4 * K ^ 2 * (2 + 4 * b.1 ^ 2)
    c * (∫ p in Icc l' r', H3Squares u v p) ≤
      c * (∫ p in Icc l r, H2Squares u v p) +
      28 * K ^ 2 * (A * (16 * (∫ p in Icc l r, H2Squares (chartDivergence Y u v) (chartCurl Y u v) p) +
        (384 * C ^ 2 + 2 * E * G ^ 2) * (∫ p in Icc l r, H2Squares u v p)) +
        (4 / m) * (∫ p in Icc l r, H2Squares u v p)) := by
  intro c A E
  have hbox := hpad.trans (padded_subset hδ.le)
  let UW := ∫ p in Icc l r, H2Squares u v p
  let UL := ∫ p in Icc l r, H2Squares (chartDivergence Y u v) (chartCurl Y u v) p
  let RHS := 4 * K ^ 2 * (A * (16 * UL + (384 * C ^ 2 + 2 * E * G ^ 2) * UW) + (4 / m) * UW)
  have hc : 0 ≤ c := le_of_lt (lt_min zero_lt_one (lt_min (by positivity) hm))
  have hA : 0 ≤ A := zero_le_one.trans (le_max_right _ _)
  have hE : 0 ≤ E := by dsimp only [E]; positivity
  have hu₂ (p : Plane) (hp : p ∈ Icc l r) : ContDiffAt ℝ 2 u p := (hu p hp).of_le (by norm_num)
  have hv₂ (p : Plane) (hp : p ∈ Icc l r) : ContDiffAt ℝ 2 v p := (hv p hp).of_le (by norm_num)
  have hOp p hp := operator_regular (n := 2) (hY₃ p hp) (hu p hp) (hv p hp)
  have hIW := H2Squares_integrable hu₂ hv₂
  have hIL := H2Squares_integrable (fun p hp => (hOp p hp).1) (fun p hp => (hOp p hp).2)
  have hGrad (J : JetIndex) : IntegrableOn (gradientSquares (jet J u) (jet J v)) (Icc l' r') := by
    apply ContinuousOn.integrableOn_compact isCompact_Icc
    intro p hp
    exact (jet_gradient_continuousAt J (hu p (hsub hp)) (hv p (hsub hp))).continuousWithinAt
  have hMass : IntegrableOn (pairSquares u v) (Icc l r) := by
    apply ContinuousOn.integrableOn_compact isCompact_Icc
    intro p hp
    exact (((hu p hp).continuousAt.pow 2).add ((hv p hp).continuousAt.pow 2)).continuousWithinAt
  have perJet (J : JetIndex) : c * (∫ p in Icc l' r', gradientSquares (jet J u) (jet J v) p) ≤ RHS := by
    let U := jet J u
    let V := jet J v
    let X := extensions J
    have hU (p : Plane) (hp : p ∈ Icc l r) : ContDiffAt ℝ 1 U p := jet_smooth J (hu p hp)
    have hV (p : Plane) (hp : p ∈ Icc l r) : ContDiffAt ℝ 1 V p := jet_smooth J (hv p hp)
    have hχsq (p : Plane) (hp : p ∈ Icc l r) : χ p ^ 2 ≤ 1 := by
      simpa only [sq_abs, one_pow] using pow_le_pow_left₀ (abs_nonneg _) (hχAbs p hp) 2
    have hBulkInt : IntegrableOn (fun p => χ p ^ 2 * chartOperatorSquares Y U V p) (Icc l r) := by
      apply ContinuousOn.integrableOn_compact isCompact_Icc
      intro p hp
      exact (((hχ p hp).continuousAt.pow 2).mul
        (chartOperator_continuousAt ((hY₃ p hp).of_le (by norm_num)) (hU p hp) (hV p hp))).continuousWithinAt
    have hErrInt : IntegrableOn (cutoffErrorSquares Y χ U V) (Icc l r) := by
      apply ContinuousOn.integrableOn_compact isCompact_Icc
      intro p hp
      exact (cutoffError_continuousAt ((hY₃ p hp).of_le (by norm_num)) (hχ p hp)
        (hU p hp).continuousAt (hV p hp).continuousAt).continuousWithinAt
    have hLowInt : IntegrableOn (fun p => (χ p * U p) ^ 2) (Icc l r) := by
      apply ContinuousOn.integrableOn_compact isCompact_Icc
      intro p hp
      exact (((hχ p hp).continuousAt.mul (hU p hp).continuousAt).pow 2).continuousWithinAt
    have hCutGrad : IntegrableOn (gradientSquares (fun p => χ p * U p) (fun p => χ p * V p)) (Icc l r) := by
      apply ContinuousOn.integrableOn_compact isCompact_Icc
      intro p hp
      exact (mul_gradient_continuousAt (hχ p hp) (hU p hp) (hV p hp)).continuousWithinAt
    have hIL8 : IntegrableOn (fun p => 8 * H2Squares (chartDivergence Y u v) (chartCurl Y u v) p) (Icc l r) :=
      hIL.const_mul 8
    have hIW192 : IntegrableOn (fun p => 192 * C ^ 2 * H2Squares u v p) (Icc l r) :=
      hIW.const_mul (192 * C ^ 2)
    have hbulk : (∫ p in Icc l r, χ p ^ 2 * chartOperatorSquares Y U V p) ≤
        (∫ p in Icc l r, 8 * H2Squares (chartDivergence Y u v) (chartCurl Y u v) p +
          192 * C ^ 2 * H2Squares u v p) :=
      rect_mono hBulkInt (hIL8.add hIW192) (fun p hp => by
        have hn : 0 ≤ chartOperatorSquares Y U V p := by unfold chartOperatorSquares; positivity
        have hmul := mul_le_mul_of_nonneg_right (hχsq p hp) hn
        exact (by simpa only [one_mul] using hmul : _ ≤ chartOperatorSquares Y U V p).trans
          (jet_operator_square_bound J (hY₃ p hp) (hu p hp) (hv p hp) (hC₁ p hp) (hC₂ p hp)))
    rw [integral_add hIL8 hIW192, integral_const_mul, integral_const_mul] at hbulk
    have hIWE : IntegrableOn (fun p => (E * G ^ 2) * H2Squares u v p) (Icc l r) :=
      hIW.const_mul (E * G ^ 2)
    have herr : (∫ p in Icc l r, cutoffErrorSquares Y χ U V p) ≤
        (∫ p in Icc l r, (E * G ^ 2) * H2Squares u v p) :=
      rect_mono hErrInt hIWE (fun p hp => by
        have hs := hbox (mem_image_of_mem Y hp)
        have hsAbs : |(Y p).1| ≤ b.1 := by
          rw [abs_of_pos (hm.trans_le (hma.trans hs.1.1))]
          exact hs.2.1
        calc
          _ ≤ E * (first χ p ^ 2 + second χ p ^ 2) * pairSquares U V p := cutoff_error_derivative_bound (hK p hp) hsAbs
          _ ≤ (E * G ^ 2) * pairSquares U V p :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hG p hp) hE)
              (by unfold pairSquares; positivity)
          _ ≤ _ := mul_le_mul_of_nonneg_left (jet_mass_le J u v p) (by positivity))
    rw [integral_const_mul] at herr
    have hlow := rect_mono hLowInt hIW (fun p hp => by
      have hmul := mul_le_mul_of_nonneg_right (hχsq p hp) (sq_nonneg (U p))
      have hmass := jet_mass_le J u v p
      change pairSquares U V p ≤ H2Squares u v p at hmass
      unfold pairSquares at hmass
      rw [mul_pow]
      linarith only [hmul, hmass, sq_nonneg (V p)])
    have hgradEq : (∫ p in Icc l' r', gradientSquares U V p) =
        ∫ p in Icc l' r', gradientSquares (fun x => χ x * U x) (fun x => χ x * V x) p := by
      apply setIntegral_congr_fun measurableSet_Icc
      intro p hp
      have hEq₁ : (fun x => χ x * U x) =ᶠ[𝓝 p] U := by
        filter_upwards [hOne p hp] with x hx
        simp [hx]
      have hEq₂ : (fun x => χ x * V x) =ᶠ[𝓝 p] V := by
        filter_upwards [hOne p hp] with x hx
        simp [hx]
      simp only [gradientSquares, first, second, hEq₁.fderiv_eq, hEq₂.fderiv_eq]
    have hgradLarger := rect_restrict hCutGrad (fun p => by unfold gradientSquares; positivity) hsub
    have hcut := chart_cutoff_elliptic_energy_C1 h hab hδ hpad X.uSmooth X.vSmooth X.uZero X.vZero
      hχ hU hV X.uPull X.vPull hm hma hK
    rw [hgradEq]
    apply (mul_le_mul_of_nonneg_left hgradLarger hc).trans
    apply hcut.trans
    have hb' : (∫ p in Icc l r, χ p ^ 2 * chartOperatorSquares Y U V p) ≤ 8 * UL + 192 * C ^ 2 * UW := hbulk
    have he' : (∫ p in Icc l r, cutoffErrorSquares Y χ U V p) ≤ (E * G ^ 2) * UW := herr
    have hl' : (∫ p in Icc l r, (χ p * U p) ^ 2) ≤ UW := hlow
    have htotalA := mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left hb' (by norm_num : (0:ℝ) ≤ 2))
      (mul_le_mul_of_nonneg_left he' (by norm_num : (0:ℝ) ≤ 2))) hA
    have htotalB := mul_le_mul_of_nonneg_left hl' (show 0 ≤ 4 / m by positivity)
    exact mul_le_mul_of_nonneg_left ((add_le_add htotalA htotalB).trans_eq (by ring)) (by positivity)
  have hSum : (∑ J : JetIndex, c * (∫ p in Icc l' r', gradientSquares (jet J u) (jet J v) p)) ≤ 7 * RHS := by
    calc
      _ ≤ ∑ _J : JetIndex, RHS := Finset.sum_le_sum fun J _ => perJet J
      _ = _ := by simp [JetIndex]
  rw [← Finset.mul_sum, ← integral_finsetSum Finset.univ (fun J _ => hGrad J)] at hSum
  have hMassL := rect_restrict hMass (fun p => by unfold pairSquares; positivity) hsub
  have hMassH2 := rect_mono hMass hIW (fun p _ => jet_mass_le none u v p)
  have hMassC := mul_le_mul_of_nonneg_left (hMassL.trans hMassH2) hc
  unfold H3Squares
  rw [integral_add (hMass.mono_set hsub) (integrable_finsetSum Finset.univ (fun J _ => hGrad J)), mul_add]
  change _ ≤ c * UW + _
  exact (add_le_add hMassC hSum).trans_eq (by dsimp only [RHS, UL, UW]; ring)

#print axioms chart_elliptic_energy_C1
#print axioms chart_cutoff_elliptic_energy_C1
#print axioms interior_H3_squared_C3

end
end CriticalEuler.InteriorC3
