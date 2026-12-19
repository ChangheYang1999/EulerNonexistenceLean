import InteriorElliptic

/-! Directional averaging on rectangles for the H² algebra estimate. -/

open Set MeasureTheory Filter
open scoped ContDiff Topology BigOperators

namespace CriticalEuler.RectangleAlgebra

open InteriorElliptic

noncomputable section

private theorem continuous_integrable {l r : ℝ} {u : ℝ → ℝ}
    (hu : ContinuousOn u (Icc l r)) : IntegrableOn u (Icc l r) :=
  hu.integrableOn_compact isCompact_Icc

private theorem subset_integral {X : Type*} [MeasurableSpace X] {μ : Measure X} {s t : Set X} {f : X → ℝ}
    (hf : IntegrableOn f t μ) (hn : ∀ p, 0 ≤ f p) (hst : s ⊆ t) :
    (∫ p in s, f p ∂μ) ≤ ∫ p in t, f p ∂μ :=
  setIntegral_mono_set hf (Eventually.of_forall hn) (Eventually.of_forall hst)

private theorem integral_mono_on_set {X : Type*} [MeasurableSpace X] {μ : Measure X} {s : Set X}
    {f g : X → ℝ} (hs : MeasurableSet s) (hf : IntegrableOn f s μ) (hg : IntegrableOn g s μ)
    (h : ∀ p ∈ s, f p ≤ g p) : (∫ p in s, f p ∂μ) ≤ ∫ p in s, g p ∂μ :=
  integral_mono_ae hf hg ((ae_restrict_iff' hs).2 (Eventually.of_forall h))

/-- One-dimensional bound with an explicit dependence on interval length. -/
theorem interval_square_average {a b x : ℝ} (hab : a < b) (hx : x ∈ Icc a b)
    {f df : ℝ → ℝ} (hder : ∀ y ∈ Icc a b, HasDerivAt f (df y) y)
    (hc : ContinuousOn df (Icc a b)) :
    f x ^ 2 ≤ (1 + 1 / (b - a)) * (∫ y in Icc a b, f y ^ 2 + df y ^ 2) := by
  let E := ∫ y in Icc a b, f y ^ 2 + df y ^ 2
  let w := b - a
  have hw : 0 < w := sub_pos.mpr hab
  have hfc : ContinuousOn f (Icc a b) := fun y hy => (hder y hy).continuousAt.continuousWithinAt
  have hE : IntegrableOn (fun y => f y ^ 2 + df y ^ 2) (Icc a b) :=
    continuous_integrable ((hfc.pow 2).add (hc.pow 2))
  have hfi : IntegrableOn (fun y => f y ^ 2) (Icc a b) := continuous_integrable (hfc.pow 2)
  have hfiE : (∫ y in Icc a b, f y ^ 2) ≤ E :=
    integral_mono_on_set measurableSet_Icc hfi hE fun _ _ => le_add_of_nonneg_right (sq_nonneg _)
  have hdiff (t : ℝ) (ht : t ∈ Icc a b) : f x ^ 2 ≤ f t ^ 2 + E := by
    have hsub : uIcc t x ⊆ Icc a b := uIcc_subset_Icc ht hx
    have hInt : IntervalIntegrable (fun y => 2 * f y * df y) volume t x :=
      ((continuousOn_const.mul hfc).mul hc |>.mono hsub).intervalIntegrable
    have hid : (∫ y in t..x, 2 * f y * df y) = f x ^ 2 - f t ^ 2 := by
      apply intervalIntegral.integral_eq_sub_of_hasDerivAt _ hInt
      intro y hy
      exact ((hder y (hsub hy)).pow 2).congr_deriv (by ring)
    have hsub' : uIoc t x ⊆ Icc a b := uIoc_subset_uIcc.trans hsub
    have hnormInt : IntegrableOn (fun y => ‖2 * f y * df y‖) (uIoc t x) := hInt.def'.norm
    have hAbsBound : ∀ y ∈ uIoc t x, ‖2 * f y * df y‖ ≤ f y ^ 2 + df y ^ 2 := by
      intro y _
      rw [Real.norm_eq_abs, abs_le]
      constructor
      · nlinarith only [sq_nonneg (f y + df y)]
      · nlinarith only [sq_nonneg (f y - df y)]
    have hn : ‖f x ^ 2 - f t ^ 2‖ ≤ E := by
      rw [← hid]
      exact (intervalIntegral.norm_integral_le_integral_norm_uIoc).trans
        ((integral_mono_on_set measurableSet_uIoc hnormInt (hE.mono_set hsub') hAbsBound).trans
          (subset_integral hE (fun y => add_nonneg (sq_nonneg _) (sq_nonneg _)) hsub'))
    rw [Real.norm_eq_abs] at hn
    linarith [le_abs_self (f x ^ 2 - f t ^ 2)]
  have hfin : volume (Icc a b) ≠ ⊤ := by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top
  have hconst : IntegrableOn (fun _ : ℝ => E) (Icc a b) := integrableOn_const (hs := hfin)
  have havg := integral_mono_on_set measurableSet_Icc (integrableOn_const (C := f x ^ 2) (hs := hfin))
    (hfi.add hconst) hdiff
  change (∫ _ in Icc a b, f x ^ 2) ≤ ∫ t in Icc a b, f t ^ 2 + E at havg
  rw [setIntegral_const, integral_add hfi hconst, setIntegral_const] at havg
  simp only [Real.volume_real_Icc_of_le hab.le, smul_eq_mul] at havg
  have hh : w * f x ^ 2 ≤ (1 + w) * E := by
    change w * f x ^ 2 ≤ (∫ y in Icc a b, f y ^ 2) + w * E at havg
    linarith only [havg, hfiE]
  have h := (le_div_iff₀ hw).2 (by linarith only [hh] : f x ^ 2 * w ≤ (1 + w) * E)
  apply h.trans_eq
  change (1 + w) * E / w = (1 + 1 / w) * E
  (field_simp [hw.ne']; ring)

private theorem rectangle_product (l r : Plane) :
    Icc l r = Icc l.1 r.1 ×ˢ Icc l.2 r.2 := by
  ext p
  exact ⟨fun hp => ⟨⟨hp.1.1, hp.2.1⟩, ⟨hp.1.2, hp.2.2⟩⟩,
    fun hp => ⟨⟨hp.1.1, hp.2.1⟩, ⟨hp.1.2, hp.2.2⟩⟩⟩

private theorem box_integrable {l r : Plane} {f : Scalar} (hf : ContinuousOn f (Icc l r)) :
    IntegrableOn f (Icc l r) := hf.integrableOn_compact isCompact_Icc

private theorem product_integrable {l r : Plane} {f : Scalar} (hf : IntegrableOn f (Icc l r)) :
    Integrable f ((volume.restrict (Icc l.1 r.1)).prod (volume.restrict (Icc l.2 r.2))) := by
  rw [Measure.prod_restrict, ← Measure.volume_eq_prod ℝ ℝ, ← rectangle_product]
  exact hf

private theorem fubini_y {l r : Plane} {f : Scalar} (hf : IntegrableOn f (Icc l r)) :
    (∫ p in Icc l r, f p) = ∫ y in Icc l.2 r.2, ∫ x in Icc l.1 r.1, f (x,y) := by
  rw [rectangle_product, Measure.volume_eq_prod ℝ ℝ, ← Measure.prod_restrict]
  exact integral_prod_symm _ (product_integrable hf)

private theorem fubini_x {l r : Plane} {f : Scalar} (hf : IntegrableOn f (Icc l r)) :
    (∫ p in Icc l r, f p) = ∫ x in Icc l.1 r.1, ∫ y in Icc l.2 r.2, f (x,y) := by
  rw [rectangle_product, Measure.volume_eq_prod ℝ ℝ, ← Measure.prod_restrict]
  exact integral_prod _ (product_integrable hf)

private theorem first_continuous {w : Scalar} {p : Plane} (h : ContDiffAt ℝ 1 w p) :
    ContinuousAt (first w) p :=
  (show ContDiffAt ℝ 0 (first w) p from
    (h.fderiv_right (by norm_num : (0 : WithTop ℕ∞) + 1 ≤ 1)).clm_apply contDiffAt_const).continuousAt

private theorem second_continuous {w : Scalar} {p : Plane} (h : ContDiffAt ℝ 1 w p) :
    ContinuousAt (second w) p :=
  (show ContDiffAt ℝ 0 (second w) p from
    (h.fderiv_right (by norm_num : (0 : WithTop ℕ∞) + 1 ≤ 1)).clm_apply contDiffAt_const).continuousAt

/-- Squared energy with a single Cartesian derivative. -/
def directionSquares (i : Bool) (w : Scalar) (p : Plane) : ℝ := w p ^ 2 + D i w p ^ 2

private theorem direction_continuous {w : Scalar} {p : Plane} (i : Bool)
    (hw : ContDiffAt ℝ 1 w p) : ContinuousAt (directionSquares i w) p := by
  cases i
  · exact (hw.continuousAt.pow 2).add ((first_continuous hw).pow 2)
  · exact (hw.continuousAt.pow 2).add ((second_continuous hw).pow 2)

private theorem direction_integrable {l r : Plane} {w : Scalar}
    (hw : ∀ p ∈ Icc l r, ContDiffAt ℝ 1 w p) (i : Bool) :
    IntegrableOn (directionSquares i w) (Icc l r) :=
  box_integrable fun p hp => (direction_continuous i (hw p hp)).continuousWithinAt

private theorem h_slice {l r : Plane} {y : ℝ} {f : Scalar} (hy : y ∈ Icc l.2 r.2)
    (hf : ContinuousOn f (Icc l r)) : ContinuousOn (fun x => f (x,y)) (Icc l.1 r.1) := by
  apply hf.comp (continuous_id.prodMk continuous_const).continuousOn
  intro x hx
  rw [rectangle_product]
  exact ⟨hx, hy⟩

private theorem v_slice {l r : Plane} {x : ℝ} {f : Scalar} (hx : x ∈ Icc l.1 r.1)
    (hf : ContinuousOn f (Icc l r)) : ContinuousOn (fun y => f (x,y)) (Icc l.2 r.2) := by
  apply hf.comp (continuous_const.prodMk continuous_id).continuousOn
  intro y hy
  rw [rectangle_product]
  exact ⟨hx, hy⟩

private theorem horizontal_average {l r p : Plane} {w : Scalar}
    (hlr : l.1 < r.1) (hp : p ∈ Icc l r) (hw : ∀ p ∈ Icc l r, ContDiffAt ℝ 1 w p) :
    w p ^ 2 ≤ (1 + 1 / (r.1 - l.1)) *
      (∫ x in Icc l.1 r.1, directionSquares false w (x,p.2)) := by
  have hp' := hp
  rw [rectangle_product] at hp'
  have hD (x : ℝ) (hx : x ∈ Icc l.1 r.1) : HasDerivAt (fun z => w (z,p.2)) (first w (x,p.2)) x := by
    have hbox : (x,p.2) ∈ Icc l r := by rw [rectangle_product]; exact ⟨hx, hp'.2⟩
    exact hasDerivAt_first ((hw _ hbox).differentiableAt one_ne_zero)
  exact interval_square_average hlr hp'.1 hD
    (h_slice hp'.2 (fun q hq => (first_continuous (hw q hq)).continuousWithinAt))

private theorem vertical_average {l r p : Plane} {w : Scalar}
    (hlr : l.2 < r.2) (hp : p ∈ Icc l r) (hw : ∀ p ∈ Icc l r, ContDiffAt ℝ 1 w p) :
    w p ^ 2 ≤ (1 + 1 / (r.2 - l.2)) *
      (∫ y in Icc l.2 r.2, directionSquares true w (p.1,y)) := by
  have hp' := hp
  rw [rectangle_product] at hp'
  have hD (y : ℝ) (hy : y ∈ Icc l.2 r.2) : HasDerivAt (fun z => w (p.1,z)) (second w (p.1,y)) y := by
    have hbox : (p.1,y) ∈ Icc l r := by rw [rectangle_product]; exact ⟨hp'.1, hy⟩
    exact hasDerivAt_second ((hw _ hbox).differentiableAt one_ne_zero)
  exact interval_square_average hlr hp'.2 hD
    (v_slice hp'.1 (fun q hq => (second_continuous (hw q hq)).continuousWithinAt))

/-- The constant in two-dimensional directional averaging. -/
def rectangleFactor (l r : Plane) : ℝ :=
  (1 + 1 / (r.1 - l.1)) * (1 + 1 / (r.2 - l.2))

/-- A concrete two-dimensional product estimate. The two factors use complementary
first derivatives, so the result controls products of the first jets of H² fields. -/
theorem directional_product_bound {l r : Plane} {u v : Scalar}
    (h₁ : l.1 < r.1) (h₂ : l.2 < r.2)
    (hu : ∀ p ∈ Icc l r, ContDiffAt ℝ 1 u p) (hv : ∀ p ∈ Icc l r, ContDiffAt ℝ 1 v p) :
    (∫ p in Icc l r, (u p * v p) ^ 2) ≤ rectangleFactor l r *
      ((∫ p in Icc l r, directionSquares false u p) * (∫ p in Icc l r, directionSquares true v p)) := by
  let U y := ∫ x in Icc l.1 r.1, directionSquares false u (x,y)
  let V x := ∫ y in Icc l.2 r.2, directionSquares true v (x,y)
  let cx := 1 + 1 / (r.1-l.1)
  let cy := 1 + 1 / (r.2-l.2)
  have hcx : 0 ≤ cx := add_nonneg zero_le_one (one_div_nonneg.mpr (sub_nonneg.mpr h₁.le))
  have hcy : 0 ≤ cy := add_nonneg zero_le_one (one_div_nonneg.mpr (sub_nonneg.mpr h₂.le))
  have UI : IntegrableOn U (Icc l.2 r.2) := (product_integrable (direction_integrable hu false)).integral_prod_right
  have VI : IntegrableOn V (Icc l.1 r.1) := (product_integrable (direction_integrable hv true)).integral_prod_left
  have hSep : IntegrableOn (fun p => V p.1 * U p.2) (Icc l r) := by
    rw [rectangle_product, Measure.volume_eq_prod ℝ ℝ, IntegrableOn, ← Measure.prod_restrict]
    exact VI.mul_prod UI
  have hUV : IntegrableOn (fun p => (u p * v p) ^ 2) (Icc l r) := box_integrable fun p hp =>
    (((hu p hp).continuousAt.mul (hv p hp).continuousAt).pow 2).continuousWithinAt
  have h := integral_mono_on_set measurableSet_Icc hUV (hSep.const_mul (cx * cy)) (fun p hp => by
    have hs₁ : u p ^ 2 ≤ cx * U p.2 := horizontal_average h₁ hp hu
    have hs₂ : v p ^ 2 ≤ cy * V p.1 := vertical_average h₂ hp hv
    have hb := mul_le_mul hs₁ hs₂ (sq_nonneg _) ((sq_nonneg _).trans hs₁)
    rw [mul_pow]
    exact hb.trans_eq (by ring))
  change (∫ p in Icc l r, (u p * v p) ^ 2) ≤
    ∫ p in Icc l r, (cx * cy) * (V p.1 * U p.2) at h
  have hSepEq : (∫ p in Icc l r, V p.1 * U p.2) =
      (∫ x in Icc l.1 r.1, V x) * (∫ y in Icc l.2 r.2, U y) := by
    rw [rectangle_product, Measure.volume_eq_prod ℝ ℝ, setIntegral_prod_mul]
  rw [integral_const_mul, hSepEq] at h
  have hU : (∫ p in Icc l r, directionSquares false u p) = ∫ y in Icc l.2 r.2, U y :=
    fubini_y (direction_integrable hu false)
  have hV : (∫ p in Icc l r, directionSquares true v p) = ∫ x in Icc l.1 r.1, V x :=
    fubini_x (direction_integrable hv true)
  rw [hU, hV, rectangleFactor, mul_comm (∫ y in Icc l.2 r.2, U y)]
  exact h

/-- An actual pointwise H²-to-L-infinity estimate, with the mixed derivative appearing
from the second application of directional averaging. -/
theorem rectangle_sup_squared {l r p : Plane} {u : Scalar}
    (h₁ : l.1 < r.1) (h₂ : l.2 < r.2) (hp : p ∈ Icc l r)
    (hu : ∀ p ∈ Icc l r, ContDiffAt ℝ 2 u p) :
    u p ^ 2 ≤ rectangleFactor l r *
      (∫ q in Icc l r, directionSquares false u q + directionSquares false (second u) q) := by
  let cx := 1 + 1 / (r.1-l.1)
  let cy := 1 + 1 / (r.2-l.2)
  let W : Scalar := fun q => directionSquares false u q + directionSquares false (second u) q
  have hcx : 0 ≤ cx := add_nonneg zero_le_one (one_div_nonneg.mpr (sub_nonneg.mpr h₁.le))
  have hcy : 0 ≤ cy := add_nonneg zero_le_one (one_div_nonneg.mpr (sub_nonneg.mpr h₂.le))
  have hu₁ (q : Plane) (hq : q ∈ Icc l r) : ContDiffAt ℝ 1 u q := (hu q hq).of_le (by norm_num)
  have hu₂ (q : Plane) (hq : q ∈ Icc l r) : ContDiffAt ℝ 1 (second u) q := second_smooth (hu q hq)
  have hW : ContinuousOn W (Icc l r) := fun q hq =>
    ((direction_continuous false (hu₁ q hq)).add (direction_continuous false (hu₂ q hq))).continuousWithinAt
  have hWint := box_integrable hW
  have hp' := hp
  rw [rectangle_product] at hp'
  have hVcont : ContinuousOn (directionSquares true u) (Icc l r) :=
    fun q hq => (direction_continuous true (hu₁ q hq)).continuousWithinAt
  have hVint : IntegrableOn (fun y => directionSquares true u (p.1,y)) (Icc l.2 r.2) :=
    continuous_integrable (v_slice hp'.1 hVcont)
  have hRint : IntegrableOn (fun y => cx * ∫ x in Icc l.1 r.1, W (x,y)) (Icc l.2 r.2) :=
    (product_integrable hWint).integral_prod_right.const_mul cx
  have hPoint (y : ℝ) (hy : y ∈ Icc l.2 r.2) : directionSquares true u (p.1,y) ≤
      cx * ∫ x in Icc l.1 r.1, W (x,y) := by
    have hbox : (p.1,y) ∈ Icc l r := by rw [rectangle_product]; exact ⟨hp'.1, hy⟩
    have hfirst := horizontal_average h₁ hbox hu₁
    have hsecond := horizontal_average h₁ hbox hu₂
    have hInt₁ : IntegrableOn (fun x => directionSquares false u (x,y)) (Icc l.1 r.1) :=
      continuous_integrable (h_slice hy (fun q hq => (direction_continuous false (hu₁ q hq)).continuousWithinAt))
    have hInt₂ : IntegrableOn (fun x => directionSquares false (second u) (x,y)) (Icc l.1 r.1) :=
      continuous_integrable (h_slice hy (fun q hq => (direction_continuous false (hu₂ q hq)).continuousWithinAt))
    change _ ≤ cx * ∫ x in Icc l.1 r.1, directionSquares false u (x,y) + directionSquares false (second u) (x,y)
    rw [integral_add hInt₁ hInt₂, mul_add]
    exact add_le_add hfirst hsecond
  have h := integral_mono_on_set measurableSet_Icc hVint hRint hPoint
  rw [integral_const_mul, ← fubini_y hWint] at h
  calc
    _ ≤ cy * (∫ y in Icc l.2 r.2, directionSquares true u (p.1,y)) := vertical_average h₂ hp hu₁
    _ ≤ cy * (cx * (∫ q in Icc l r, W q)) := mul_le_mul_of_nonneg_left h hcy
    _ = _ := by unfold rectangleFactor; dsimp only [cx,cy,W]; ring

/-- This is the ordinary squared integer-order H² energy with ordered mixed derivatives. -/
def scalarH2Squared (l r : Plane) (u : Scalar) : ℝ :=
  ∫ p in Icc l r, ∑ J : JetIndex, jet J u p ^ 2

private theorem D_smooth_local {n : ℕ} (i : Bool) {u : Scalar} {p : Plane}
    (hu : ContDiffAt ℝ ((n : WithTop ℕ∞) + 1) u p) : ContDiffAt ℝ n (D i u) p := by
  cases i
  · exact (hu.fderiv_right le_rfl).clm_apply contDiffAt_const
  · exact (hu.fderiv_right le_rfl).clm_apply contDiffAt_const

private theorem jet_continuous (J : JetIndex) {u : Scalar} {p : Plane} (hu : ContDiffAt ℝ 2 u p) :
    ContinuousAt (jet J u) p := by
  rcases J with _ | J
  · exact hu.continuousAt
  · rcases J with i | ⟨i,j⟩
    · exact (D_smooth_local (n := 1) i hu).continuousAt
    · exact (D_smooth_local (n := 0) i (D_smooth_local (n := 1) j hu)).continuousAt

private theorem jet_integrable {l r : Plane} {u : Scalar} (J : JetIndex)
    (hu : ∀ p ∈ Icc l r, ContDiffAt ℝ 2 u p) : IntegrableOn (fun p => jet J u p ^ 2) (Icc l r) :=
  box_integrable fun p hp => ((jet_continuous J (hu p hp)).pow 2).continuousWithinAt

private theorem H2_integrable {l r : Plane} {u : Scalar} (hu : ∀ p ∈ Icc l r, ContDiffAt ℝ 2 u p) :
    IntegrableOn (fun p => ∑ J : JetIndex, jet J u p ^ 2) (Icc l r) :=
  integrable_finsetSum Finset.univ (fun J _ => jet_integrable J hu)

private theorem jet_le_sum (J : JetIndex) (u : Scalar) (p : Plane) :
    jet J u p ^ 2 ≤ ∑ I : JetIndex, jet I u p ^ 2 :=
  Finset.single_le_sum (f := fun I => jet I u p ^ 2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ J)

private theorem jet_integral_bound {l r : Plane} {u : Scalar} (J : JetIndex)
    (hu : ∀ p ∈ Icc l r, ContDiffAt ℝ 2 u p) :
    (∫ p in Icc l r, jet J u p ^ 2) ≤ scalarH2Squared l r u :=
  integral_mono_on_set measurableSet_Icc (jet_integrable J hu) (H2_integrable hu)
    (fun p _ => jet_le_sum J u p)

private theorem H2_nonneg (l r : Plane) (u : Scalar) : 0 ≤ scalarH2Squared l r u :=
  integral_nonneg fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

private theorem factor_nonneg {l r : Plane} (h₁ : l.1 < r.1) (h₂ : l.2 < r.2) :
    0 ≤ rectangleFactor l r :=
  mul_nonneg (add_nonneg zero_le_one (one_div_nonneg.mpr (sub_nonneg.mpr h₁.le)))
    (add_nonneg zero_le_one (one_div_nonneg.mpr (sub_nonneg.mpr h₂.le)))

/-- The actual H² energy controls pointwise values. -/
theorem scalarH2_sup_squared {l r p : Plane} {u : Scalar} (h₁ : l.1 < r.1) (h₂ : l.2 < r.2)
    (hp : p ∈ Icc l r) (hu : ∀ q ∈ Icc l r, ContDiffAt ℝ 2 u q) :
    u p ^ 2 ≤ 4 * rectangleFactor l r * scalarH2Squared l r u := by
  have hui q hq : ContDiffAt ℝ 1 u q := (hu q hq).of_le (by norm_num)
  have huv q hq : ContDiffAt ℝ 1 (second u) q := second_smooth (hu q hq)
  have hSInt := (direction_integrable hui false).add (direction_integrable huv false)
  have hN := integral_mono_on_set measurableSet_Icc hSInt ((H2_integrable hu).const_mul 4)
    (fun q _ => by
      have h0 := jet_le_sum none u q
      have h1 := jet_le_sum (some (.inl false)) u q
      have h2 := jet_le_sum (some (.inl true)) u q
      have h3 := jet_le_sum (some (.inr (false,true))) u q
      change u q ^ 2 ≤ _ at h0
      change first u q ^ 2 ≤ _ at h1
      change second u q ^ 2 ≤ _ at h2
      change first (second u) q ^ 2 ≤ _ at h3
      change (u q ^ 2 + first u q ^ 2) + (second u q ^ 2 + first (second u) q ^ 2) ≤ _
      linarith only [h0,h1,h2,h3])
  rw [integral_const_mul] at hN
  calc
    _ ≤ rectangleFactor l r * (∫ q in Icc l r,
        directionSquares false u q + directionSquares false (second u) q) :=
      rectangle_sup_squared h₁ h₂ hp hu
    _ ≤ rectangleFactor l r * (4 * scalarH2Squared l r u) :=
      mul_le_mul_of_nonneg_left hN (factor_nonneg h₁ h₂)
    _ = _ := by ring

private theorem zeroth_product_energy {l r : Plane} {u v : Scalar} (h₁ : l.1 < r.1) (h₂ : l.2 < r.2)
    (hu : ∀ q ∈ Icc l r, ContDiffAt ℝ 2 u q) (hv : ∀ q ∈ Icc l r, ContDiffAt ℝ 2 v q)
    (J : JetIndex) :
    (∫ p in Icc l r, (u p * jet J v p) ^ 2) ≤
      4 * rectangleFactor l r * scalarH2Squared l r u * scalarH2Squared l r v := by
  let K := 4 * rectangleFactor l r * scalarH2Squared l r u
  have hK : 0 ≤ K := mul_nonneg (mul_nonneg (by norm_num) (factor_nonneg h₁ h₂)) (H2_nonneg l r u)
  have hProdI : IntegrableOn (fun p => (u p * jet J v p) ^ 2) (Icc l r) :=
    box_integrable fun p hp => (((hu p hp).continuousAt.mul (jet_continuous J (hv p hp))).pow 2).continuousWithinAt
  have hMono := integral_mono_on_set measurableSet_Icc hProdI ((jet_integrable J hv).const_mul K)
    (fun p hp => by
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_right (scalarH2_sup_squared h₁ h₂ hp hu) (sq_nonneg _))
  change (∫ p in Icc l r, (u p * jet J v p) ^ 2) ≤ ∫ p in Icc l r, K * jet J v p ^ 2 at hMono
  rw [integral_const_mul] at hMono
  exact hMono.trans (mul_le_mul_of_nonneg_left (jet_integral_bound J hv) hK)

private theorem reverse_product_energy {l r : Plane} {u v : Scalar} (h₁ : l.1 < r.1) (h₂ : l.2 < r.2)
    (hu : ∀ q ∈ Icc l r, ContDiffAt ℝ 2 u q) (hv : ∀ q ∈ Icc l r, ContDiffAt ℝ 2 v q) (J : JetIndex) :
    (∫ p in Icc l r, (jet J u p * v p) ^ 2) ≤
      4 * rectangleFactor l r * scalarH2Squared l r u * scalarH2Squared l r v := by
  have h := zeroth_product_energy h₁ h₂ hv hu J
  simp_rw [mul_comm (v _) (jet J u _)] at h
  exact h.trans_eq (by ring)

private theorem directional_first_energy {l r : Plane} {u : Scalar} (i j : Bool)
    (hu : ∀ q ∈ Icc l r, ContDiffAt ℝ 2 u q) :
    (∫ p in Icc l r, directionSquares i (D j u) p) ≤ 2 * scalarH2Squared l r u := by
  have hu₁ q hq : ContDiffAt ℝ 1 (D j u) q := D_smooth_local j (hu q hq)
  have h := integral_mono_on_set measurableSet_Icc (direction_integrable hu₁ i) ((H2_integrable hu).const_mul 2)
    (fun p _ => by
      have h1 := jet_le_sum (some (.inl j)) u p
      have h2 := jet_le_sum (some (.inr (i,j))) u p
      change D j u p ^ 2 ≤ _ at h1
      change D i (D j u) p ^ 2 ≤ _ at h2
      change D j u p ^ 2 + D i (D j u) p ^ 2 ≤ _
      linarith only [h1,h2])
  change _ ≤ ∫ p in Icc l r, 2 * (∑ J : JetIndex, jet J u p ^ 2) at h
  simpa only [integral_const_mul, scalarH2Squared] using h

private theorem first_product_energy {l r : Plane} {u v : Scalar} (h₁ : l.1 < r.1) (h₂ : l.2 < r.2)
    (hu : ∀ q ∈ Icc l r, ContDiffAt ℝ 2 u q) (hv : ∀ q ∈ Icc l r, ContDiffAt ℝ 2 v q) (i j : Bool) :
    (∫ p in Icc l r, (D i u p * D j v p) ^ 2) ≤
      4 * rectangleFactor l r * scalarH2Squared l r u * scalarH2Squared l r v := by
  have hU q hq : ContDiffAt ℝ 1 (D i u) q := D_smooth_local i (hu q hq)
  have hV q hq : ContDiffAt ℝ 1 (D j v) q := D_smooth_local j (hv q hq)
  have h := directional_product_bound h₁ h₂ hU hV
  have hN : 0 ≤ ∫ p in Icc l r, directionSquares true (D j v) p :=
    integral_nonneg fun p => add_nonneg (sq_nonneg _) (sq_nonneg _)
  have hM := mul_le_mul (directional_first_energy false i hu) (directional_first_energy true j hv)
    hN (mul_nonneg (by norm_num) (H2_nonneg l r u))
  exact (h.trans (mul_le_mul_of_nonneg_left hM (factor_nonneg h₁ h₂))).trans_eq (by ring)

private theorem D_add_local (i : Bool) {u v : Scalar} {p : Plane}
    (hu : DifferentiableAt ℝ u p) (hv : DifferentiableAt ℝ v p) :
    D i (fun x => u x + v x) p = D i u p + D i v p := by
  cases i
  · exact (hasDerivAt_first (hu.add hv)).unique ((hasDerivAt_first hu).add (hasDerivAt_first hv))
  · exact (hasDerivAt_second (hu.add hv)).unique ((hasDerivAt_second hu).add (hasDerivAt_second hv))

private theorem D_mul_local (i : Bool) {u v : Scalar} {p : Plane}
    (hu : DifferentiableAt ℝ u p) (hv : DifferentiableAt ℝ v p) :
    D i (fun x => u x * v x) p = D i u p * v p + u p * D i v p := by
  cases i
  · exact (hasDerivAt_first (hu.mul hv)).unique ((hasDerivAt_first hu).mul (hasDerivAt_first hv))
  · exact (hasDerivAt_second (hu.mul hv)).unique ((hasDerivAt_second hu).mul (hasDerivAt_second hv))

private theorem D2_mul_local (i j : Bool) {u v : Scalar} {p : Plane}
    (hu : ContDiffAt ℝ 2 u p) (hv : ContDiffAt ℝ 2 v p) :
    D i (D j (fun x => u x * v x)) p = D i (D j u) p * v p +
      D j u p * D i v p + D i u p * D j v p + u p * D i (D j v) p := by
  have hu₁ : ContDiffAt ℝ 1 u p := hu.of_le (by norm_num)
  have hv₁ : ContDiffAt ℝ 1 v p := hv.of_le (by norm_num)
  have huD := hu₁.differentiableAt one_ne_zero
  have hvD := hv₁.differentiableAt one_ne_zero
  have huJ := (D_smooth_local (n := 1) j hu).differentiableAt one_ne_zero
  have hvJ := (D_smooth_local (n := 1) j hv).differentiableAt one_ne_zero
  have hEq : D j (fun x => u x * v x) =ᶠ[𝓝 p] (fun x => D j u x * v x + u x * D j v x) := by
    filter_upwards [hu₁.eventually (by norm_num), hv₁.eventually (by norm_num)] with x hux hvx
    exact D_mul_local j (hux.differentiableAt one_ne_zero) (hvx.differentiableAt one_ne_zero)
  have hLeft : D i (D j (fun x => u x * v x)) p = D i
      (fun x => D j u x * v x + u x * D j v x) p := by
    cases i
    · change fderiv ℝ (D j (fun x => u x * v x)) p (1,0) = _
      rw [hEq.fderiv_eq]
      rfl
    · change fderiv ℝ (D j (fun x => u x * v x)) p (0,1) = _
      rw [hEq.fderiv_eq]
      rfl
  rw [hLeft, D_add_local (u := fun x => D j u x * v x) (v := fun x => u x * D j v x)
      i (huJ.mul hvD) (huD.mul hvJ), D_mul_local i huJ hvD, D_mul_local i huD hvJ]
  ring

private theorem four_integral {l r : Plane} {f a b c d : Scalar} {B : ℝ}
    (heq : EqOn f (fun p => a p + b p + c p + d p) (Icc l r))
    (ha : ContinuousOn a (Icc l r)) (hb : ContinuousOn b (Icc l r))
    (hc : ContinuousOn c (Icc l r)) (hd : ContinuousOn d (Icc l r))
    (haB : (∫ p in Icc l r, a p ^ 2) ≤ B) (hbB : (∫ p in Icc l r, b p ^ 2) ≤ B)
    (hcB : (∫ p in Icc l r, c p ^ 2) ≤ B) (hdB : (∫ p in Icc l r, d p ^ 2) ≤ B) :
    (∫ p in Icc l r, f p ^ 2) ≤ 16 * B := by
  rw [setIntegral_congr_fun measurableSet_Icc (fun p hp => congrArg (fun z : ℝ => z ^ 2) (heq hp))]
  have hAi : IntegrableOn (fun p => a p ^ 2) (Icc l r) := box_integrable (ha.pow 2)
  have hBi : IntegrableOn (fun p => b p ^ 2) (Icc l r) := box_integrable (hb.pow 2)
  have hCi : IntegrableOn (fun p => c p ^ 2) (Icc l r) := box_integrable (hc.pow 2)
  have hDi : IntegrableOn (fun p => d p ^ 2) (Icc l r) := box_integrable (hd.pow 2)
  have h := integral_mono_on_set measurableSet_Icc (box_integrable ((((ha.add hb).add hc).add hd).pow 2))
    ((((hAi.add hBi).add hCi).add hDi).const_mul 4) (fun p _ => by
      change (a p + b p + c p + d p) ^ 2 ≤ 4 * (a p ^ 2 + b p ^ 2 + c p ^ 2 + d p ^ 2)
      nlinarith only [sq_nonneg (a p-b p), sq_nonneg (a p-c p), sq_nonneg (a p-d p),
        sq_nonneg (b p-c p), sq_nonneg (b p-d p), sq_nonneg (c p-d p)])
  change (∫ p in Icc l r, (a p + b p + c p + d p) ^ 2) ≤
    ∫ p in Icc l r, 4 * (a p ^ 2 + b p ^ 2 + c p ^ 2 + d p ^ 2) at h
  have hAB : IntegrableOn (fun p => a p ^ 2 + b p ^ 2) (Icc l r) := hAi.add hBi
  have hABC : IntegrableOn (fun p => a p ^ 2 + b p ^ 2 + c p ^ 2) (Icc l r) := hAB.add hCi
  rw [integral_const_mul, integral_add hABC hDi] at h
  change (∫ p in Icc l r, (a p + b p + c p + d p) ^ 2) ≤
    4 * ((∫ p in Icc l r, a p ^ 2 + b p ^ 2 + c p ^ 2) + ∫ p in Icc l r, d p ^ 2) at h
  rw [integral_add hAB hCi] at h
  change (∫ p in Icc l r, (a p + b p + c p + d p) ^ 2) ≤
    4 * (((∫ p in Icc l r, a p ^ 2 + b p ^ 2) + ∫ p in Icc l r, c p ^ 2) + ∫ p in Icc l r, d p ^ 2) at h
  rw [integral_add hAi hBi] at h
  linarith only [h, haB, hbB, hcB, hdB]

/-- Genuine rectangular H² algebra estimate for twice continuously differentiable fields.
It uses Lebesgue/Bochner integration and actual Fréchet derivatives. -/
theorem rectangle_H2_algebra {l r : Plane} {u v : Scalar} (h₁ : l.1 < r.1) (h₂ : l.2 < r.2)
    (hu : ∀ q ∈ Icc l r, ContDiffAt ℝ 2 u q) (hv : ∀ q ∈ Icc l r, ContDiffAt ℝ 2 v q) :
    scalarH2Squared l r (fun p => u p * v p) ≤
      448 * rectangleFactor l r * scalarH2Squared l r u * scalarH2Squared l r v := by
  let B := 4 * rectangleFactor l r * scalarH2Squared l r u * scalarH2Squared l r v
  have hB : 0 ≤ B := mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (factor_nonneg h₁ h₂))
    (H2_nonneg l r u)) (H2_nonneg l r v)
  have hZ : (∫ _p in Icc l r, (0 : ℝ) ^ 2) ≤ B := by simpa using hB
  have cu (J : JetIndex) : ContinuousOn (jet J u) (Icc l r) := fun p hp =>
    (jet_continuous J (hu p hp)).continuousWithinAt
  have cv (J : JetIndex) : ContinuousOn (jet J v) (Icc l r) := fun p hp =>
    (jet_continuous J (hv p hp)).continuousWithinAt
  have c0 : ContinuousOn (fun _p : Plane => (0 : ℝ)) (Icc l r) := continuousOn_const
  have hprod (p : Plane) (hp : p ∈ Icc l r) : ContDiffAt ℝ 2 (fun p => u p * v p) p :=
    (hu p hp).mul (hv p hp)
  have hJet (J : JetIndex) : (∫ p in Icc l r, jet J (fun p => u p * v p) p ^ 2) ≤ 16 * B := by
    rcases J with _ | J
    · exact four_integral (a := fun p => u p * v p) (b := fun _ => 0) (c := fun _ => 0) (d := fun _ => 0)
        (fun _ _ => by simp [jet]) ((cu none).mul (cv none)) c0 c0 c0
        (zeroth_product_energy h₁ h₂ hu hv none) hZ hZ hZ
    · rcases J with i | ⟨i,j⟩
      · exact four_integral (a := fun p => D i u p * v p) (b := fun p => u p * D i v p)
          (c := fun _ => 0) (d := fun _ => 0)
          (fun p hp => by simpa only [jet, add_zero] using
            (D_mul_local i ((hu p hp).differentiableAt (by norm_num)) ((hv p hp).differentiableAt (by norm_num))))
          ((cu (some (.inl i))).mul (cv none)) ((cu none).mul (cv (some (.inl i)))) c0 c0
          (reverse_product_energy h₁ h₂ hu hv (some (.inl i)))
          (zeroth_product_energy h₁ h₂ hu hv (some (.inl i))) hZ hZ
      · exact four_integral (a := fun p => D i (D j u) p * v p) (b := fun p => D j u p * D i v p)
          (c := fun p => D i u p * D j v p) (d := fun p => u p * D i (D j v) p)
          (fun p hp => D2_mul_local i j (hu p hp) (hv p hp))
          ((cu (some (.inr (i,j)))).mul (cv none)) ((cu (some (.inl j))).mul (cv (some (.inl i))))
          ((cu (some (.inl i))).mul (cv (some (.inl j)))) ((cu none).mul (cv (some (.inr (i,j)))))
          (reverse_product_energy h₁ h₂ hu hv (some (.inr (i,j))))
          (first_product_energy h₁ h₂ hu hv j i) (first_product_energy h₁ h₂ hu hv i j)
          (zeroth_product_energy h₁ h₂ hu hv (some (.inr (i,j))))
  unfold scalarH2Squared
  rw [integral_finsetSum Finset.univ (fun J _ => jet_integrable J hprod)]
  calc
    _ ≤ ∑ _J : JetIndex, 16 * B := Finset.sum_le_sum fun J _ => hJet J
    _ = _ := by simp [JetIndex, B, scalarH2Squared]; ring

/-- Unsquared norm version of the classical rectangle H² algebra estimate. -/
theorem rectangle_H2_norm_mul {l r : Plane} {u v : Scalar} (h₁ : l.1 < r.1) (h₂ : l.2 < r.2)
    (hu : ∀ q ∈ Icc l r, ContDiffAt ℝ 2 u q) (hv : ∀ q ∈ Icc l r, ContDiffAt ℝ 2 v q) :
    Real.sqrt (scalarH2Squared l r (fun p => u p * v p)) ≤
      Real.sqrt (448 * rectangleFactor l r) * Real.sqrt (scalarH2Squared l r u) *
      Real.sqrt (scalarH2Squared l r v) := by
  have h := Real.sqrt_le_sqrt (rectangle_H2_algebra h₁ h₂ hu hv)
  have hF : 0 ≤ 448 * rectangleFactor l r := mul_nonneg (by norm_num) (factor_nonneg h₁ h₂)
  rw [Real.sqrt_mul (mul_nonneg hF (H2_nonneg l r u)), Real.sqrt_mul hF] at h
  exact h

/-- The constants are uniform over rectangles whose two side lengths are bounded below. -/
theorem rectangleFactor_uniform {l r : Plane} {δ : ℝ} (hδ : 0 < δ)
    (h₁ : δ ≤ r.1 - l.1) (h₂ : δ ≤ r.2 - l.2) :
    rectangleFactor l r ≤ (1 + 1 / δ) ^ 2 := by
  have h₁p := hδ.trans_le h₁
  have h₂p := hδ.trans_le h₂
  have hu₁ := one_div_le_one_div_of_le hδ h₁
  have hu₂ := one_div_le_one_div_of_le hδ h₂
  have hh₁ : 1 + 1 / (r.1 - l.1) ≤ 1 + 1 / δ := add_le_add le_rfl hu₁
  have hh₂ : 1 + 1 / (r.2 - l.2) ≤ 1 + 1 / δ := add_le_add le_rfl hu₂
  unfold rectangleFactor
  rw [pow_two]
  exact mul_le_mul hh₁ hh₂ (by positivity) (by positivity)

#print axioms interval_square_average
#print axioms directional_product_bound
#print axioms rectangle_sup_squared
#print axioms scalarH2_sup_squared
#print axioms rectangle_H2_algebra
#print axioms rectangle_H2_norm_mul
#print axioms rectangleFactor_uniform

end
end CriticalEuler.RectangleAlgebra
