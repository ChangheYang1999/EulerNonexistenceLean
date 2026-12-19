import FlatDirichletLocalization
import RectangleNorms

/-! Rectangle L² arithmetic and the genuine local H² derivative loss. -/

open Filter Set Finset MeasureTheory
open scoped Topology ContDiff ENNReal

namespace CriticalEuler.FlatDirichletNorms

open VacuumSchrodingerGauge DirichletRectangleEnergy FlatDirichletLocalization
open RectangleAlgebra RectangleNorms InteriorElliptic

noncomputable section

def rectL2 (a b : Plane) (f : Scalar) : ℝ := Real.sqrt (∫ p in Icc a b, f p^2)

def flatH2Integrand (u : Scalar) (p : Plane) : ℝ :=
  (u p^2 + first u p^2 + second u p^2) + hessianSquares u p

private theorem rectangle_integrable {u : Scalar} {a b : Plane} (h : Continuous u) :
    IntegrableOn u (Icc a b) :=
  h.continuousOn.integrableOn_compact isCompact_Icc

private theorem rectangle_memLp {u : Scalar} {a b : Plane} (h : Continuous u) :
    MemLp u 2 (volume.restrict (Icc a b)) :=
  (memLp_two_iff_integrable_sq
    (h.continuousOn.aestronglyMeasurable measurableSet_Icc)).2 (rectangle_integrable (h.pow 2))

private theorem rectL2_norm_toLp {u : Scalar} {a b : Plane} (h : Continuous u) :
    rectL2 a b u = ‖(rectangle_memLp (a := a) (b := b) h).toLp u‖ := by
  unfold rectL2
  have hLp := rectangle_memLp (a := a) (b := b) h
  rw [← Real.sqrt_sq (norm_nonneg (hLp.toLp u))]
  congr 1
  rw [← real_inner_self_eq_norm_sq,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hLp.coeFn_toLp] with p hp
  change u p^2 = hLp.toLp u p * hLp.toLp u p
  rw [hp,sq]

theorem rectL2_nonnegative (a b : Plane) (u : Scalar) : 0 ≤ rectL2 a b u := Real.sqrt_nonneg _

theorem rectL2_sq (a b : Plane) (u : Scalar) :
    rectL2 a b u ^ 2 = ∫ p in Icc a b, u p^2 :=
  Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)

theorem rectL2_add_le {a b : Plane} {u v : Scalar} (hu : Continuous u) (hv : Continuous v) :
    rectL2 a b (u+v) ≤ rectL2 a b u + rectL2 a b v := by
  rw [rectL2_norm_toLp (hu.add hv),rectL2_norm_toLp hu,rectL2_norm_toLp hv]
  have hU := rectangle_memLp (a := a) (b := b) hu
  have hV := rectangle_memLp (a := a) (b := b) hv
  have hadd := norm_add_le (hU.toLp u) (hV.toLp v)
  rw [← MemLp.toLp_add] at hadd
  exact hadd

theorem rectL2_sum_le {ι : Type*} {a b : Plane} (s : Finset ι) {u : ι → Scalar}
    (hu : ∀ i ∈ s, Continuous (u i)) :
    rectL2 a b (∑ i ∈ s,u i) ≤ ∑ i ∈ s,rectL2 a b (u i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [rectL2]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi,Finset.sum_insert hi]
    have hC (j : ι) (hj : j ∈ s) : Continuous (u j) := hu j (mem_insert_of_mem hj)
    have hSum : (∑ j ∈ s,u j) = fun p => ∑ j ∈ s,u j p := by
      funext p
      rw [Finset.sum_apply]
    have hS : Continuous (∑ j ∈ s,u j) :=
      Finset.sum_induction u Continuous (fun _ _ => Continuous.add) continuous_const hC
    have hT := rectL2_add_le (a := a) (b := b) (hu i (mem_insert_self _ _)) hS
    exact hT.trans (add_le_add_right (ih hC) _)

theorem rectL2_mono {a b c d : Plane} {u : Scalar} (hu : Continuous u)
    (hSub : Icc a b ⊆ Icc c d) : rectL2 a b u ≤ rectL2 c d u := by
  exact Real.sqrt_le_sqrt (setIntegral_mono_set (rectangle_integrable (hu.pow 2))
    (Eventually.of_forall (fun p => sq_nonneg (u p))) (Eventually.of_forall hSub))

theorem rectL2_mul_of_abs_le {a b : Plane} {u v : Scalar} {C : ℝ}
    (hC : 0 ≤ C) (hu : Continuous u) (hv : Continuous v)
    (hBound : ∀ p ∈ Icc a b, |u p| ≤ C) :
    rectL2 a b (u*v) ≤ C*rectL2 a b v := by
  have hF : (∫ p in Icc a b, ((u*v) p)^2) ≤ C^2 * ∫ p in Icc a b, v p^2 := by
    rw [← integral_const_mul]
    apply integral_mono_ae (rectangle_integrable ((hu.mul hv).pow 2))
      ((rectangle_integrable (hv.pow 2)).const_mul _)
    apply (ae_restrict_iff' measurableSet_Icc).2
    apply Eventually.of_forall
    intro p hp
    change (u p*v p)^2 ≤ C^2*(v p)^2
    rw [mul_pow]
    have hU := pow_le_pow_left₀ (abs_nonneg _) (hBound p hp) 2
    rw [sq_abs] at hU
    exact mul_le_mul_of_nonneg_right hU (sq_nonneg _)
  unfold rectL2
  calc
    _ ≤ Real.sqrt (C^2*∫ p in Icc a b, v p^2) := Real.sqrt_le_sqrt hF
    _ = _ := by rw [Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq hC]

theorem rectL2_abs_bound {a b : Plane} {u : Scalar} {C : ℝ}
    (hC : 0 ≤ C) (hu : Continuous u) (hBound : ∀ p ∈ Icc a b, |u p| ≤ C) :
    rectL2 a b u ≤ C*rectL2 a b (fun _ => 1) := by
  have h := rectL2_mul_of_abs_le (v := fun _ => (1 : ℝ)) hC hu continuous_const hBound
  have heq : (u * fun _ => (1 : ℝ)) = u := by funext x; exact mul_one (u x)
  rwa [heq] at h

theorem flatH2_integrand_eq_jet_sum {u : Scalar} {p : Plane} (hu : ContDiffAt ℝ 2 u p) :
    flatH2Integrand u p = ∑ J : JetIndex, jet J u p^2 := by
  simp only [JetIndex,Fintype.sum_option,Fintype.sum_sum_type,Fintype.sum_bool,
    Fintype.sum_prod_type,jet,D,flatH2Integrand,hessianSquares]
  simp only [ite_true, Bool.false_eq_true, ite_false]
  rw [← first_second hu]
  ring

theorem H2_eq_flat_energy {u : Scalar} {a b : Plane} (hu : ClassicalH2 a b u) :
    H2 a b u = Real.sqrt (∫ p in Icc a b, flatH2Integrand u p) := by
  unfold H2 scalarH2Squared
  congr 1
  apply setIntegral_congr_fun measurableSet_Icc
  intro p hp
  exact (flatH2_integrand_eq_jet_sum (hu p hp)).symm

theorem flatH2_integrand_nonnegative (u : Scalar) (p : Plane) :
    0 ≤ flatH2Integrand u p := by
  unfold flatH2Integrand hessianSquares
  positivity

theorem flatH2_integrand_continuous {u : Scalar} (hu : ContDiff ℝ 2 u) :
    Continuous (flatH2Integrand u) := by
  unfold flatH2Integrand hessianSquares
  have hu₁ : ContDiff ℝ 1 (first u) := contDiff_iff_contDiffAt.mpr fun _ => first_smooth hu.contDiffAt
  have hu₂ : ContDiff ℝ 1 (second u) := contDiff_iff_contDiffAt.mpr fun _ => second_smooth hu.contDiffAt
  have hxx : Continuous (first (first u)) :=
    (hu₁.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hxy : Continuous (first (second u)) :=
    (hu₂.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hyy : Continuous (second (second u)) :=
    (hu₂.continuous_fderiv one_ne_zero).clm_apply continuous_const
  exact (((hu.continuous.pow 2).add (hu₁.continuous.pow 2)).add (hu₂.continuous.pow 2)).add
    (((hxx.pow 2).add (continuous_const.mul (hxy.pow 2))).add (hyy.pow 2))

theorem H2_mono_of_rect_subset {u : Scalar} {a b c d : Plane} (hu : ContDiff ℝ 2 u)
    (hSub : Icc a b ⊆ Icc c d) : H2 a b u ≤ H2 c d u := by
  rw [H2_eq_flat_energy (fun p _ => hu.contDiffAt),H2_eq_flat_energy (fun p _ => hu.contDiffAt)]
  exact Real.sqrt_le_sqrt (setIntegral_mono_set
    (rectangle_integrable (flatH2_integrand_continuous hu))
    (Eventually.of_forall (flatH2_integrand_nonnegative u)) (Eventually.of_forall hSub))

theorem rectL2_le_H2 {u : Scalar} {a b : Plane} (hu : ContDiff ℝ 2 u) :
    rectL2 a b u ≤ H2 a b u := by
  rw [H2_eq_flat_energy (fun p _ => hu.contDiffAt)]
  apply Real.sqrt_le_sqrt
  apply integral_mono_ae (rectangle_integrable (hu.continuous.pow 2))
    (rectangle_integrable (flatH2_integrand_continuous hu))
  exact Eventually.of_forall fun p => by
    change u p ^ 2 ≤ flatH2Integrand u p
    unfold flatH2Integrand hessianSquares
    nlinarith only [sq_nonneg (first u p),sq_nonneg (second u p),
      sq_nonneg (first (first u) p), sq_nonneg (first (second u) p),
      sq_nonneg (second (second u) p)]

/-- One tangential derivative costs only one inverse inset gap in the genuine
H² estimate at a flat Dirichlet edge. -/
theorem flat_dirichlet_first_H2 :
    ∃ C ≥ 1, ∀ {u : Scalar} {a b : Plane} {δ : ℝ},
      ContDiff ℝ 4 u → a.1 < b.1 → a.2 < b.2 → 0 < δ →
      (∀ s ∈ Icc a.1 b.1, u (s,a.2) = 0) →
      H2 (a+(δ,0)) (b-(δ,δ)) (first u) ≤
        C*rectL2 a b (cartesianLaplacian (first u)) + C*(1+δ⁻¹)*H2 a b u := by
  obtain ⟨K,hK,hEst⟩ := flat_dirichlet_inset_hessian
  let C := 2 + Real.sqrt K
  have hC : 1 ≤ C := by dsimp [C]; linarith [Real.sqrt_nonneg K]
  refine ⟨C,hC,?_⟩
  intro u a b δ hu hx hy hδ hTrace
  have hu₂ : ContDiff ℝ 2 u := hu.of_le (by norm_num)
  have hx₃ : ContDiff ℝ 3 (first u) := by
    unfold first
    exact (hu.fderiv_right (by norm_num : (3 : WithTop ℕ∞)+1 ≤ 4)).clm_apply contDiff_const
  let w := first u
  let G : Scalar := fun p => w p^2+first w p^2+second w p^2
  let W : Scalar := fun p => first w p^2+second w p^2
  let R := Icc a b
  let S := flatHalfInset a b δ
  let E : ℝ := ∫ p in R, flatH2Integrand u p
  let L : ℝ := rectL2 a b (cartesianLaplacian w)
  have hE : E ≥ 0 := integral_nonneg (flatH2_integrand_nonnegative u)
  have hGrid : H2 a b u = Real.sqrt E := H2_eq_flat_energy (fun _ _ => hu₂.contDiffAt)
  have hx₁ : ContDiff ℝ 1 u := hu.of_le (by norm_num)
  have hWall (x : ℝ) (hx' : x ∈ Icc a.1 b.1) : w (x,a.2) = 0 :=
    first_zero_of_horizontal_trace hx₁ hx hx' hTrace
  have hRel := hEst hx₃ hx hy hδ hWall
  change (∫ p in S, hessianSquares w p) ≤ 2*(∫ p in R, cartesianLaplacian w p^2) +
    K/δ^2*(∫ p in R,W p) at hRel
  rw [← rectL2_sq] at hRel
  have hW1 : ContDiff ℝ 2 (first w) := first_contDiff_two hx₃
  have hW2 : ContDiff ℝ 2 (second w) := second_contDiff_two hx₃
  have hWC : Continuous W := (hW1.continuous.pow 2).add (hW2.continuous.pow 2)
  have hGC : Continuous G := ((hx₃.continuous.pow 2).add (hW1.continuous.pow 2)).add (hW2.continuous.pow 2)
  have hA (p : Plane) : G p ≤ flatH2Integrand u p := by
    change first u p^2 + first (first u) p^2 + second (first u) p^2 ≤ _
    rw [← first_second (hu₂.contDiffAt (x := p))]
    unfold flatH2Integrand hessianSquares
    nlinarith only [sq_nonneg (u p),sq_nonneg (second u p),
      sq_nonneg (first (second u) p),sq_nonneg (second (second u) p)]
  have hB (p : Plane) : W p ≤ flatH2Integrand u p := by
    have h := hA p
    dsimp only [G] at h
    dsimp only [W]
    linarith only [h,sq_nonneg (w p)]
  have hW : (∫ p in R, W p) ≤ E :=
    integral_mono_ae (rectangle_integrable hWC)
      (rectangle_integrable (flatH2_integrand_continuous hu₂)) (Eventually.of_forall hB)
  have hSub : S ⊆ R := by
    intro p hp
    have hLow := hp.1.2
    change a.2+(0:ℝ) ≤ p.2 at hLow
    exact ⟨⟨(le_add_of_nonneg_right hδ.le).trans hp.1.1,by simpa only [add_zero] using hLow⟩,
      ⟨hp.2.1.trans (sub_le_self _ hδ.le),hp.2.2.trans (sub_le_self _ hδ.le)⟩⟩
  have hG : (∫ p in S,G p) ≤ E := by
    calc
      _ ≤ ∫ p in R, G p := setIntegral_mono_set (rectangle_integrable hGC)
        (Eventually.of_forall (fun p => by dsimp [G]; positivity)) (Eventually.of_forall hSub)
      _ ≤ _ := integral_mono_ae (rectangle_integrable hGC)
        (rectangle_integrable (flatH2_integrand_continuous hu₂)) (Eventually.of_forall hA)
  have hw₂ : ContDiff ℝ 2 w := hx₃.of_le (by norm_num)
  have hHessC : Continuous (hessianSquares w) := by
    have h := (flatH2_integrand_continuous hw₂).sub hGC
    convert h using 1
    funext p
    dsimp [flatH2Integrand,G]
    ring
  have hBound :
      (∫ p in S, flatH2Integrand w p) ≤ 2*L^2+(1+K/δ^2)*E := by
    change (∫ p in S, G p + hessianSquares w p) ≤ _
    have hInt₁ : IntegrableOn G S := rectangle_integrable hGC
    have hInt₂ : IntegrableOn (hessianSquares w) S := rectangle_integrable hHessC
    rw [integral_add hInt₁ hInt₂]
    have hRel' : (∫ p in S, hessianSquares w p) ≤ 2*L^2+(K/δ^2)*E :=
      hRel.trans (add_le_add_right (mul_le_mul_of_nonneg_left hW
        (by positivity : 0 ≤ K/δ^2)) (2*L^2))
    dsimp [L] at hRel' ⊢
    linarith only [hRel',hG]
  have hL : 0 ≤ L := rectL2_nonnegative ..
  have hR : Real.sqrt (1+K/δ^2) ≤ 1+Real.sqrt K*δ⁻¹ := by
    apply (sq_le_sq₀ (Real.sqrt_nonneg _) (by positivity)).mp
    rw [Real.sq_sqrt (by positivity)]
    have hEq : (Real.sqrt K*δ⁻¹)^2 = K/δ^2 := by
      rw [mul_pow, Real.sq_sqrt hK.le,inv_pow,div_eq_mul_inv]
    nlinarith only [hEq,mul_nonneg (Real.sqrt_nonneg K) (inv_nonneg.mpr hδ.le)]
  rw [H2_eq_flat_energy (fun _ _ => hw₂.contDiffAt),hGrid]
  change Real.sqrt (∫ p in S, flatH2Integrand w p) ≤ C*L+C*(1+δ⁻¹)*Real.sqrt E
  apply (Real.sqrt_le_sqrt hBound).trans
  apply (sq_le_sq₀ (Real.sqrt_nonneg _) (by positivity)).mp
  rw [Real.sq_sqrt (by positivity)]
  have hC₂ : 2 ≤ C^2 := by dsimp [C]; nlinarith [Real.sqrt_nonneg K]
  have hC₃ : 1 + Real.sqrt K*δ⁻¹ ≤ C*(1+δ⁻¹) := by
    dsimp [C]
    nlinarith only [Real.sqrt_nonneg K,inv_nonneg.mpr hδ.le]
  have hCoeff := (pow_le_pow_left₀ (Real.sqrt_nonneg _) (hR.trans hC₃) 2)
  rw [Real.sq_sqrt (by positivity)] at hCoeff
  have hC₂' := mul_le_mul_of_nonneg_right hC₂ (sq_nonneg L)
  have hC₃' := mul_le_mul_of_nonneg_right hCoeff hE
  have hX : 2*L^2 ≤ (C*L)^2 := by rw [mul_pow]; exact hC₂'
  have hY : (1+K/δ^2)*E ≤ (C*(1+δ⁻¹)*Real.sqrt E)^2 := by
    rw [mul_pow,Real.sq_sqrt hE]
    exact hC₃'
  calc
    _ ≤ (C*L)^2 + (C*(1+δ⁻¹)*Real.sqrt E)^2 := add_le_add hX hY
    _ ≤ _ := by
      nlinarith only [mul_nonneg (by positivity : 0 ≤ C*L)
        (by positivity : 0 ≤ C*(1+δ⁻¹)*Real.sqrt E)]

end

end CriticalEuler.FlatDirichletNorms

#print axioms CriticalEuler.FlatDirichletNorms.flat_dirichlet_first_H2
#print axioms CriticalEuler.FlatDirichletNorms.rectL2_sum_le
