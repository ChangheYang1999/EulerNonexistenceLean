import Mathlib
import PhysicalArea

open Set MeasureTheory
open scoped Topology ContDiff

namespace CriticalEuler.EllipticEnergy

noncomputable section

/-- It suffices that the first component of the test field has zero trace on all four edges. -/
structure ZeroTrace (u : Scalar) (a b : Plane) : Prop where
  firstLow : ∀ z ∈ Icc a.2 b.2, u (a.1, z) = 0
  firstHigh : ∀ z ∈ Icc a.2 b.2, u (b.1, z) = 0
  secondLow : ∀ s ∈ Icc a.1 b.1, u (s, a.2) = 0
  secondHigh : ∀ s ∈ Icc a.1 b.1, u (s, b.2) = 0

def divergencePart (u v : Scalar) (p : Plane) : ℝ := first u p + second v p
def curlPart (u v : Scalar) (p : Plane) : ℝ := second u p - 2 * p.1 * first v p

def weightedSquares (u v : Scalar) (p : Plane) : ℝ :=
  2 * p.1 * divergencePart u v p ^ 2 + curlPart u v p ^ 2

def diagonalSquares (u v : Scalar) (p : Plane) : ℝ :=
  2 * p.1 * first u p ^ 2 + second u p ^ 2 + 4 * p.1 ^ 2 * first v p ^ 2 +
  2 * p.1 * second v p ^ 2

def gradientSquares (u v : Scalar) (p : Plane) : ℝ :=
  first u p ^ 2 + second u p ^ 2 + first v p ^ 2 + second v p ^ 2

def operatorSquares (u v : Scalar) (p : Plane) : ℝ :=
  divergencePart u v p ^ 2 + curlPart u v p ^ 2

private def jacobianTerm (u v : Scalar) (p : Plane) : ℝ :=
  p.1 * (first u p * second v p - second u p * first v p)

private def flux₁ (u v : Scalar) (p : Plane) : ℝ := p.1 * u p * second v p
private def flux₂ (u v : Scalar) (p : Plane) : ℝ := -(p.1 * u p * first v p)

private theorem cfirst {u : Scalar} (hu : ContDiff ℝ 2 u) : ContDiff ℝ 1 (first u) :=
  contDiff_iff_contDiffAt.mpr fun _ => first_smooth hu.contDiffAt

private theorem csecond {u : Scalar} (hu : ContDiff ℝ 2 u) : ContDiff ℝ 1 (second u) :=
  contDiff_iff_contDiffAt.mpr fun _ => second_smooth hu.contDiffAt

private theorem rect_integrable {a b : Plane} {g : Scalar} (hg : Continuous g) :
    IntegrableOn g (Icc a b) := hg.continuousOn.integrableOn_compact isCompact_Icc

private theorem rect_mono {a b : Plane} {g h : Scalar} (hg : Continuous g) (hh : Continuous h)
    (hle : ∀ p ∈ Icc a b, g p ≤ h p) :
    (∫ p in Icc a b, g p) ≤ ∫ p in Icc a b, h p := by
  apply integral_mono_ae (rect_integrable hg) (rect_integrable hh)
  exact (ae_restrict_iff' measurableSet_Icc).2 (Filter.Eventually.of_forall hle)

private theorem interval_integral_zero {g : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (h : ∀ x ∈ Icc a b, g x = 0) : (∫ x in a..b, g x) = 0 := by
  calc
    _ = ∫ x in a..b, (0 : ℝ) := by
      apply intervalIntegral.integral_congr
      intro x hx
      rw [uIcc_of_le hab] at hx
      exact h x hx
    _ = 0 := by simp

private theorem flux_divergence {u v : Scalar} (hu : ContDiff ℝ 2 u)
    (hv : ContDiff ℝ 2 v) (p : Plane) :
    first (flux₁ u v) p + second (flux₂ u v) p = u p * second v p + jacobianTerm u v p := by
  have huD := hu.differentiable (by norm_num)
  have hvD := (csecond hv).differentiable one_ne_zero
  have hvD' := (cfirst hv).differentiable one_ne_zero
  have hfC : ContDiff ℝ 1 (flux₁ u v) := by
    unfold flux₁
    exact (contDiff_fst.mul (hu.of_le (by norm_num))).mul (csecond hv)
  have hgC : ContDiff ℝ 1 (flux₂ u v) := by
    unfold flux₂
    exact ((contDiff_fst.mul (hu.of_le (by norm_num))).mul (cfirst hv)).neg
  have hf : first (flux₁ u v) p =
      (1 * u p + p.1 * first u p) * second v p + p.1 * u p * first (second v) p := by
    exact (hasDerivAt_first (hfC.differentiable one_ne_zero p)).unique
      (((hasDerivAt_id p.1).mul (hasDerivAt_first (huD p))).mul (hasDerivAt_first (hvD p)))
  have hg : second (flux₂ u v) p =
      -((0 * u p + p.1 * second u p) * first v p + p.1 * u p * second (first v) p) := by
    exact (hasDerivAt_second (hgC.differentiable one_ne_zero p)).unique
      ((((hasDerivAt_const p.2 p.1).mul (hasDerivAt_second (huD p))).mul
        (hasDerivAt_second (hvD' p))).neg)
  rw [hf, hg, first_second hv.contDiffAt]
  unfold jacobianTerm
  ring

/-- The Jacobian rank-two cross term reduces to a lower-order product by the divergence theorem. -/
private theorem integral_jacobian {u v : Scalar} (hu : ContDiff ℝ 2 u)
    (hv : ContDiff ℝ 2 v) {a b : Plane} (hab : a ≤ b) (htrace : ZeroTrace u a b) :
    (∫ p in Icc a b, jacobianTerm u v p) = -(∫ p in Icc a b, u p * second v p) := by
  have hfC : ContDiff ℝ 1 (flux₁ u v) := by
    unfold flux₁
    exact (contDiff_fst.mul (hu.of_le (by norm_num))).mul (csecond hv)
  have hgC : ContDiff ℝ 1 (flux₂ u v) := by
    unfold flux₂
    exact ((contDiff_fst.mul (hu.of_le (by norm_num))).mul (cfirst hv)).neg
  have hj : Continuous (jacobianTerm u v) :=
    continuous_fst.mul (((cfirst hu).continuous.mul (csecond hv).continuous).sub
      ((csecond hu).continuous.mul (cfirst hv).continuous))
  have hp : Continuous (fun p => u p * second v p) := hu.continuous.mul (csecond hv).continuous
  have hI : IntegrableOn
      (fun p => fderiv ℝ (flux₁ u v) p (1, 0) + fderiv ℝ (flux₂ u v) p (0, 1)) (Icc a b) := by
    have heq : (fun p => fderiv ℝ (flux₁ u v) p (1, 0) + fderiv ℝ (flux₂ u v) p (0, 1)) =
        (fun p => u p * second v p + jacobianTerm u v p) := funext (flux_divergence hu hv)
    rw [heq]
    exact rect_integrable (hp.add hj)
  have hF0 : (∫ z in a.2..b.2, flux₁ u v (a.1, z)) = 0 :=
    interval_integral_zero hab.2 fun z hz => by simp [flux₁, htrace.firstLow z hz]
  have hF1 : (∫ z in a.2..b.2, flux₁ u v (b.1, z)) = 0 :=
    interval_integral_zero hab.2 fun z hz => by simp [flux₁, htrace.firstHigh z hz]
  have hG0 : (∫ s in a.1..b.1, flux₂ u v (s, a.2)) = 0 :=
    interval_integral_zero hab.1 fun s hs => by simp [flux₂, htrace.secondLow s hs]
  have hG1 : (∫ s in a.1..b.1, flux₂ u v (s, b.2)) = 0 :=
    interval_integral_zero hab.1 fun s hs => by simp [flux₂, htrace.secondHigh s hs]
  have hint := integral_divergence_prod_Icc_of_hasFDerivAt_of_le (flux₁ u v) (flux₂ u v)
    (fderiv ℝ (flux₁ u v)) (fderiv ℝ (flux₂ u v)) a b hab
    hfC.continuous.continuousOn hgC.continuous.continuousOn
    (fun p _ => (hfC.differentiable one_ne_zero p).hasFDerivAt)
    (fun p _ => (hgC.differentiable one_ne_zero p).hasFDerivAt) hI
  change (∫ p in Icc a b, first (flux₁ u v) p + second (flux₂ u v) p) = _ at hint
  simp only [flux_divergence hu hv, hF0, hF1, hG0, hG1, sub_self, add_zero] at hint
  rw [integral_add (rect_integrable hp) (rect_integrable hj)] at hint
  linarith

private theorem diagonal_continuous {u v : Scalar} (hu : ContDiff ℝ 2 u)
    (hv : ContDiff ℝ 2 v) : Continuous (diagonalSquares u v) := by
  unfold diagonalSquares
  have h₁ := (cfirst hu).continuous
  have h₂ := (csecond hu).continuous
  have h₃ := (cfirst hv).continuous
  have h₄ := (csecond hv).continuous
  exact ((((continuous_const.mul continuous_fst).mul (h₁.pow 2)).add (h₂.pow 2)).add
    ((continuous_const.mul (continuous_fst.pow 2)).mul (h₃.pow 2))).add
      ((continuous_const.mul continuous_fst).mul (h₄.pow 2))

/-- Exact weighted div/curl identity on a physical-coordinate rectangle. -/
theorem weighted_energy {u v : Scalar} (hu : ContDiff ℝ 2 u)
    (hv : ContDiff ℝ 2 v) {a b : Plane} (hab : a ≤ b) (htrace : ZeroTrace u a b) :
    (∫ p in Icc a b, weightedSquares u v p) =
      (∫ p in Icc a b, diagonalSquares u v p) - 4 * (∫ p in Icc a b, u p * second v p) := by
  have hj : Continuous (jacobianTerm u v) :=
    continuous_fst.mul (((cfirst hu).continuous.mul (csecond hv).continuous).sub
      ((csecond hu).continuous.mul (cfirst hv).continuous))
  have hpoint : weightedSquares u v = (fun p => diagonalSquares u v p + 4 * jacobianTerm u v p) := by
    funext p
    unfold weightedSquares diagonalSquares divergencePart curlPart jacobianTerm
    ring
  rw [hpoint, integral_add (rect_integrable (diagonal_continuous hu hv))
    ((rect_integrable hj).const_mul 4), integral_const_mul, integral_jacobian hu hv hab htrace]
  ring

/-- Quantitative coercive estimate on an off-axis rectangle. The coefficient of the gradient
is positive when the lower radial bound `m` is positive. -/
theorem rectangle_elliptic_energy {u v : Scalar} (hu : ContDiff ℝ 2 u)
    (hv : ContDiff ℝ 2 v) {a b : Plane} (hab : a ≤ b) (htrace : ZeroTrace u a b)
    {m : ℝ} (hm : 0 < m) (hma : m ≤ a.1) :
    let c := min 1 (min (4 * m ^ 2) m)
    0 < c ∧ c * (∫ p in Icc a b, gradientSquares u v p) ≤
      max (2 * b.1) 1 * (∫ p in Icc a b, operatorSquares u v p) +
      (4 / m) * (∫ p in Icc a b, u p ^ 2) := by
  intro c
  have hc : 0 < c := lt_min zero_lt_one (lt_min (by positivity) hm)
  have hc₁ : c ≤ 1 := min_le_left _ _
  have hcₘ : c ≤ m := (min_le_right _ _).trans (min_le_right _ _)
  have hc₄ : c ≤ 4 * m ^ 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hpoint (p : Plane) (hp : p ∈ Icc a b) :
      c * gradientSquares u v p ≤ diagonalSquares u v p -
        4 * (u p * second v p) + (4 / m) * u p ^ 2 := by
    have hs : m ≤ p.1 := hma.trans hp.1.1
    have hsSq := pow_le_pow_left₀ hm.le hs 2
    have hD₁ := mul_le_mul_of_nonneg_right (show c ≤ 2 * p.1 by linarith) (sq_nonneg (first u p))
    have hD₂ := mul_le_mul_of_nonneg_right hc₁ (sq_nonneg (second u p))
    have hD₃ := mul_le_mul_of_nonneg_right
      (show c ≤ 4 * p.1 ^ 2 by linarith) (sq_nonneg (first v p))
    have hD₄ := mul_le_mul_of_nonneg_right
      (show c ≤ 2 * p.1 - m by linarith) (sq_nonneg (second v p))
    have hYoung : 0 ≤ m * second v p ^ 2 - 4 * (u p * second v p) + (4 / m) * u p ^ 2 := by
      have heq : m * second v p ^ 2 - 4 * (u p * second v p) + (4 / m) * u p ^ 2 =
          (m * second v p - 2 * u p) ^ 2 / m := by
        field_simp [hm.ne']
        ring
      rw [heq]
      exact div_nonneg (sq_nonneg _) hm.le
    unfold gradientSquares diagonalSquares
    linarith only [hD₁, hD₂, hD₃, hD₄, hYoung]
  have hu₁ := (cfirst hu).continuous
  have hu₂ := (csecond hu).continuous
  have hv₁ := (cfirst hv).continuous
  have hv₂ := (csecond hv).continuous
  have hgrad : Continuous (gradientSquares u v) :=
    ((((hu₁.pow 2).add (hu₂.pow 2)).add (hv₁.pow 2)).add (hv₂.pow 2))
  have hdiv : Continuous (divergencePart u v) := hu₁.add hv₂
  have hcurl : Continuous (curlPart u v) := hu₂.sub ((continuous_const.mul continuous_fst).mul hv₁)
  have hweighted : Continuous (weightedSquares u v) :=
    ((continuous_const.mul continuous_fst).mul (hdiv.pow 2)).add (hcurl.pow 2)
  have hop : Continuous (operatorSquares u v) := (hdiv.pow 2).add (hcurl.pow 2)
  have hdiag := diagonal_continuous hu hv
  have hcrossterm : Continuous (fun p => 4 * (u p * second v p)) :=
    continuous_const.mul (hu.continuous.mul hv₂)
  have hmass : Continuous (fun p => u p ^ 2) := hu.continuous.pow 2
  have hgradI := rect_mono (continuous_const.mul hgrad)
    ((hdiag.sub hcrossterm).add (continuous_const.mul hmass)) hpoint
  change (∫ p in Icc a b, c * gradientSquares u v p) ≤
    (∫ p in Icc a b, (diagonalSquares u v p - 4 * (u p * second v p)) + (4 / m) * u p ^ 2) at hgradI
  rw [integral_const_mul,
    integral_add (f := fun p => diagonalSquares u v p - 4 * (u p * second v p))
      (g := fun p => (4 / m) * u p ^ 2)
      (rect_integrable (hdiag.sub hcrossterm))
      ((rect_integrable hmass).const_mul (4 / m)),
    integral_sub (f := diagonalSquares u v) (g := fun p => 4 * (u p * second v p))
      (rect_integrable hdiag) (rect_integrable hcrossterm),
    integral_const_mul, integral_const_mul] at hgradI
  have hupper (p : Plane) (hp : p ∈ Icc a b) :
      weightedSquares u v p ≤ max (2 * b.1) 1 * operatorSquares u v p := by
    have hS : 2 * p.1 ≤ max (2 * b.1) 1 := by
      exact (mul_le_mul_of_nonneg_left hp.2.1 (by positivity)).trans (le_max_left _ _)
    have h₁ := mul_le_mul_of_nonneg_right hS (sq_nonneg (divergencePart u v p))
    have h₂ := mul_le_mul_of_nonneg_right (le_max_right (2 * b.1) 1) (sq_nonneg (curlPart u v p))
    unfold weightedSquares operatorSquares
    linarith only [h₁, h₂]
  have hupperI := rect_mono hweighted (continuous_const.mul hop) hupper
  change (∫ p in Icc a b, weightedSquares u v p) ≤
    (∫ p in Icc a b, max (2 * b.1) 1 * operatorSquares u v p) at hupperI
  rw [integral_const_mul] at hupperI
  exact ⟨hc, by linarith only [hgradI, hupperI, weighted_energy hu hv hab htrace]⟩

#print axioms weighted_energy
#print axioms rectangle_elliptic_energy

end

end CriticalEuler.EllipticEnergy
