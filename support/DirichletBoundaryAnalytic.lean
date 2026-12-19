import DirichletMixedNorms
import DirichletTangentialFactorial
import AnalyticUniformFactorial
import OneSidedFactorialExtension
import Mathlib.Analysis.Calculus.BumpFunction.Basic

/-! A local one-sided analytic extension for an actual flat analytic Dirichlet equation. -/

open Set Filter MeasureTheory
open scoped ContDiff Topology BigOperators

namespace CriticalEuler.DirichletBoundaryAnalytic

open AnalyticClosure InteriorElliptic RectangleNorms RectangleAlgebra
open VacuumSchrodingerGauge DirichletRectangleEnergy FlatDirichletNorms DirichletTangentialPDE
open DirichletMixedPDE DirichletMixedNorms DirichletTangentialFactorial AnalyticUniformFactorial

noncomputable section

private theorem H2_sq_of_mixed {u : Scalar} {a b : Plane} {M : ℝ}
    (hu : ContDiff ℝ ∞ u) (i j : ℕ) (hM : 0 ≤ M)
    (hJ : ∀ k l, k+l ≤ 2 → rectL2 a b (mixed (i+k) (j+l) u) ≤ M) :
    scalarH2Squared a b (mixed i j u) ≤ 7*M^2 := by
  let v := mixed i j u
  have hv : ContDiff ℝ ∞ v := mixed_contDiff hu i j
  have h₂ : ContDiff ℝ 2 v := hv.of_le (WithTop.coe_le_coe.mpr le_top)
  have hInt : (∫ p in Icc a b, flatH2Integrand v p) = scalarH2Squared a b v := by
    unfold scalarH2Squared
    exact setIntegral_congr_fun measurableSet_Icc (fun p _ => flatH2_integrand_eq_jet_sum h₂.contDiffAt)
  rw [← hInt]
  have hE : flatH2Integrand v = fun p =>
      mixed i j u p ^ 2 + mixed (i+1) j u p ^ 2 + mixed i (j+1) u p ^ 2 +
      (mixed (i+2) j u p ^ 2 + 2 * mixed (i+1) (j+1) u p ^ 2 + mixed i (j+2) u p ^ 2) := by
    funext p
    unfold flatH2Integrand hessianSquares
    dsimp only [v]
    simp only [first_mixed hu, second_mixed hu, Nat.add_assoc]
  have hC (m n : ℕ) : Integrable (fun p => mixed m n u p ^ 2)
      (volume.restrict (Icc a b)) :=
    ((mixed_contDiff hu m n).continuous.pow 2).continuousOn.integrableOn_compact isCompact_Icc
  have hEqs : (∫ p in Icc a b, flatH2Integrand v p) =
      rectL2 a b (mixed i j u)^2 + rectL2 a b (mixed (i+1) j u)^2 +
        rectL2 a b (mixed i (j+1) u)^2 +
        (rectL2 a b (mixed (i+2) j u)^2 +
          2 * rectL2 a b (mixed (i+1) (j+1) u)^2 + rectL2 a b (mixed i (j+2) u)^2) := by
    rw [hE]
    simp only [rectL2_sq]
    let A : Scalar := fun p => mixed i j u p ^ 2
    let B : Scalar := fun p => mixed (i+1) j u p ^ 2
    let C : Scalar := fun p => mixed i (j+1) u p ^ 2
    let D : Scalar := fun p => mixed (i+2) j u p ^ 2
    let E : Scalar := fun p => 2 * mixed (i+1) (j+1) u p ^ 2
    let F : Scalar := fun p => mixed i (j+2) u p ^ 2
    have hAi : Integrable A (volume.restrict (Icc a b)) := hC i j
    have hBi : Integrable B (volume.restrict (Icc a b)) := hC (i+1) j
    have hCi : Integrable C (volume.restrict (Icc a b)) := hC i (j+1)
    have hDi : Integrable D (volume.restrict (Icc a b)) := hC (i+2) j
    have hEi : Integrable E (volume.restrict (Icc a b)) := (hC (i+1) (j+1)).const_mul 2
    have hFi : Integrable F (volume.restrict (Icc a b)) := hC i (j+2)
    have intAdd (f g : Scalar) (hf : IntegrableOn f (Icc a b) volume)
        (hg : IntegrableOn g (Icc a b) volume) :
        (∫ p in Icc a b, (f+g) p) = (∫ p in Icc a b, f p) + ∫ p in Icc a b, g p :=
      integral_add hf hg
    change (∫ p in Icc a b, ((A+B+C)+(D+E+F)) p) = _
    rw [intAdd _ _ ((hAi.add hBi).add hCi) ((hDi.add hEi).add hFi),
      intAdd _ _ (hAi.add hBi) hCi, intAdd _ _ hAi hBi,
      intAdd _ _ (hDi.add hEi) hFi, intAdd _ _ hDi hEi]
    dsimp only [A,B,C,D,E,F]
    rw [integral_const_mul]
  rw [hEqs]
  have hEach (k l : ℕ) (hk : k+l ≤ 2) :
      rectL2 a b (mixed (i+k) (j+l) u)^2 ≤ M^2 :=
    pow_le_pow_left₀ (rectL2_nonnegative ..) (hJ k l hk) 2
  have h0 := hEach 0 0 (by omega)
  have h1 := hEach 1 0 (by omega)
  have h2 := hEach 0 1 (by omega)
  have h3 := hEach 2 0 (by omega)
  have h4 := hEach 1 1 (by omega)
  have h5 := hEach 0 2 (by omega)
  simp only [Nat.add_zero] at h0 h1 h2 h3 h4 h5
  linarith only [h0,h1,h2,h3,h4,h5]

private theorem succ_le_two_pow (n : ℕ) : (n : ℝ)+1 ≤ 2^n := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    push_cast
    rw [pow_succ]
    linarith only [ih, show 0 ≤ (n : ℝ) by positivity]

private theorem factorial_add_two_bound (n : ℕ) : ((n+2).factorial : ℝ) ≤ 2*4^n*n.factorial := by
  rw [show n+2 = (n+1)+1 by omega,Nat.factorial_succ,Nat.factorial_succ]
  push_cast
  have h1 := succ_le_two_pow n
  have h2 := succ_le_two_pow (n+1)
  rw [pow_succ] at h2
  push_cast at h2
  rw [← mul_assoc]
  calc
    _ ≤ (2^n*2)*(2^n)*(n.factorial : ℝ) :=
      mul_le_mul_of_nonneg_right (mul_le_mul h2 h1 (by positivity) (by positivity)) (by positivity)
    _ = 2*(4:ℝ)^n*n.factorial := by rw [show (4:ℝ) = 2*2 by norm_num,mul_pow]; ring

/-- Moving from actual mixed L² estimates to pointwise Fréchet estimates
uses the fixed-rectangle H² embedding with just two extra derivatives. -/
theorem fderiv_factorial_of_mixed_rectL2 {u : Scalar} {a b : Plane} {Q B : ℝ}
    (hu : ContDiff ℝ ∞ u) (hx : a.1 < b.1) (hy : a.2 < b.2)
    (hQ : 0 ≤ Q) (hB : 1 ≤ B)
    (hL2 : ∀ i j, rectL2 a b (mixed i j u) ≤ Q*B^(i+j)*(i+j).factorial) :
    ∃ M ≥ 0, ∃ C > 0, ∀ n p, p ∈ Icc a b →
      ‖iteratedFDeriv ℝ n u p‖ ≤ M*C^n*n.factorial := by
  let K := Real.sqrt (28*rectangleFactor a b)
  have hF : 0 ≤ rectangleFactor a b := by
    unfold rectangleFactor
    exact mul_nonneg (add_nonneg zero_le_one (one_div_nonneg.mpr (sub_nonneg.mpr hx.le)))
      (add_nonneg zero_le_one (one_div_nonneg.mpr (sub_nonneg.mpr hy.le)))
  have hK : 0 ≤ K := Real.sqrt_nonneg _
  have hKSq : K^2 = 28*rectangleFactor a b := Real.sq_sqrt (by positivity)
  refine ⟨K*(2*Q*B^2),by positivity,8*B,by linarith,?_⟩
  intro n p hp
  have hAxis (w : Fin n → Bool) :
      ‖iteratedFDeriv ℝ n u p (fun k => CartesianJetNorm.axis (w k))‖ ≤
        K*(2*Q*B^2)*(4*B)^n*n.factorial := by
    have hEq : iteratedFDeriv ℝ n u p (fun k => CartesianJetNorm.axis (w k)) = _ :=
      CartesianJetNorm.iteratedFDeriv_axes_eq_word isOpen_univ hu.contDiffOn n w (mem_univ p)
    rw [hEq]
    obtain ⟨i,j,hlen,hWord⟩ := word_eq_mixed hu (List.ofFn w)
    rw [List.length_ofFn] at hlen
    rw [hWord, Real.norm_eq_abs]
    let L := Q*B^(n+2)*(n+2).factorial
    have hL : 0 ≤ L := by dsimp [L]; positivity
    have hJ (k l : ℕ) (hk : k+l ≤ 2) :
        rectL2 a b (mixed (i+k) (j+l) u) ≤ L := by
      apply (hL2 _ _).trans
      have hd : i+k+(j+l) ≤ n+2 := by omega
      exact mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hB hd) hQ)
        (by exact_mod_cast Nat.factorial_le hd) (by positivity) (by positivity)
    have hI := H2_sq_of_mixed hu i j hL hJ
    have hS := scalarH2_sup_squared hx hy hp (fun q _ =>
      ((mixed_contDiff hu i j).of_le (WithTop.coe_le_coe.mpr le_top)).contDiffAt (x := q))
    have hSq : |mixed i j u p|^2 ≤ (K*L)^2 := by
      rw [sq_abs,mul_pow,hKSq]
      exact hS.trans ((mul_le_mul_of_nonneg_left hI (by positivity) :
        4*rectangleFactor a b*scalarH2Squared a b (mixed i j u) ≤
          4*rectangleFactor a b*(7*L^2)).trans_eq (by ring))
    have hKL : 0 ≤ K*L := mul_nonneg hK hL
    have hAbs : |mixed i j u p| ≤ K*L := (sq_le_sq₀ (abs_nonneg _) hKL).mp hSq
    apply hAbs.trans
    dsimp only [L]
    calc
      _ ≤ K*(Q*B^(n+2)*(2*4^n*n.factorial)) := by
        gcongr
        exact factorial_add_two_bound n
      _ = _ := by rw [pow_add,mul_pow]; ring
  calc
    _ ≤ (2 : ℝ)^n*(K*(2*Q*B^2)*(4*B)^n*n.factorial) :=
      CartesianJetNorm.opNorm_le_two_pow_of_axis_evaluations (A := iteratedFDeriv ℝ n u p)
        (by positivity) hAxis
    _ = K*(2*Q*B^2)*(8*B)^n*n.factorial := by
      have hPow : (8:ℝ)^n = (2:ℝ)^n*4^n := by rw [← mul_pow]; norm_num
      rw [mul_pow, mul_pow, hPow]
      ring


/-- A smooth local germ on an open neighborhood has a globally smooth
representative, obtained with a bump supported in that neighborhood. -/
theorem smooth_representative_near {U : Set Plane} {f : Scalar} {p : Plane}
    (hU : IsOpen U) (hp : p ∈ U) (hf : ContDiffOn ℝ ∞ f U) :
    ∃ F : Scalar, ContDiff ℝ ∞ F ∧ F =ᶠ[𝓝 p] f := by
  obtain ⟨r,hr,hR⟩ := Metric.isOpen_iff.mp hU p hp
  let χ : ContDiffBump p := ⟨r/4,r/2,by positivity,by linarith⟩
  let F : Scalar := χ * f
  refine ⟨F,contDiff_iff_contDiffAt.mpr (fun q => ?_),?_⟩
  · by_cases hq : q ∈ U
    · exact χ.contDiffAt.mul (hf.contDiffAt (hU.mem_nhds hq))
    have hq' : q ∈ (Metric.closedBall p (r/2))ᶜ := by
      intro hqR
      exact hq (hR ((Metric.closedBall_subset_ball (by linarith)) hqR))
    have hE : F =ᶠ[𝓝 q] (0 : Scalar) := by
      filter_upwards [Metric.isClosed_closedBall.isOpen_compl.mem_nhds hq'] with z hz
      have hχ : χ z = 0 := χ.zero_of_le_dist (le_of_not_ge hz)
      simp [F,hχ]
    exact (contDiff_const (c := (0 : ℝ))).contDiffAt.congr_of_eventuallyEq hE
  · filter_upwards [χ.eventuallyEq_one] with q hq
    simp [F,hq]

/-- A smooth solution with analytic coefficients and homogeneous flat-edge
Dirichlet trace has a real analytic extension from the upper half plane. -/
theorem schrodinger_analytic_across_flat_edge
    {u V g : Scalar} {U : Set Plane} (hU : IsOpen U) (h0 : (0 : Plane) ∈ U)
    (hu : ContDiffOn ℝ ∞ u U) (hV : AnalyticAt ℝ V 0) (hg : AnalyticAt ℝ g 0)
    (hTrace : ∀ᶠ x : ℝ in 𝓝 0, u (x,0) = 0)
    (hEq : ∀ᶠ p : Plane in 𝓝 0, 0 ≤ p.2 → cartesianLaplacian u p = V p*u p+g p) :
    ∃ F : Scalar, AnalyticAt ℝ F 0 ∧
      ∀ᶠ p : Plane in 𝓝 0, 0 ≤ p.2 → F p = u p := by
  obtain ⟨u',hu',hue⟩ := smooth_representative_near hU h0 hu
  obtain ⟨V',hV',hVe⟩ := smooth_representative_near (isOpen_analyticAt ℝ V) hV
    (fun _ h => h.contDiffAt.contDiffWithinAt)
  obtain ⟨g',hg',hge⟩ := smooth_representative_near (isOpen_analyticAt ℝ g) hg
    (fun _ h => h.contDiffAt.contDiffWithinAt)
  have hV'A : AnalyticAt ℝ V' 0 := hV.congr hVe.symm
  have hg'A : AnalyticAt ℝ g' 0 := hg.congr hge.symm
  obtain ⟨dV,hdV,PV,hPV,hVB⟩ := exists_uniform_factorial hV'A
  obtain ⟨dg,hdg,Pg,hPg,hgB⟩ := exists_uniform_factorial hg'A
  let P := max PV Pg
  let A := max dV⁻¹ dg⁻¹
  have hP : 0 ≤ P := hPV.trans (le_max_left _ _)
  have hA : 0 ≤ A := (inv_nonneg.mpr hdV.le).trans (le_max_left _ _)
  have hL (f F : Scalar) (h : F =ᶠ[𝓝 (0 : Plane)] f) :
      cartesianLaplacian F =ᶠ[𝓝 (0 : Plane)] cartesianLaplacian f := by
    unfold cartesianLaplacian first second
    have hN : ∀ᶠ q : Plane in 𝓝 0, F =ᶠ[𝓝 q] f := h.eventually_nhds
    have h1 : ∀ᶠ q : Plane in 𝓝 0, fderiv ℝ F q = fderiv ℝ f q :=
      hN.mono (fun _ he => he.fderiv_eq (𝕜 := ℝ))
    have hx : (fun p : Plane => fderiv ℝ F p (1,0)) =ᶠ[𝓝 0] (fun p => fderiv ℝ f p (1,0)) :=
      h1.mono (fun p hp => DFunLike.congr_fun hp _)
    have hy : (fun p : Plane => fderiv ℝ F p (0,1)) =ᶠ[𝓝 0] (fun p => fderiv ℝ f p (0,1)) :=
      h1.mono (fun p hp => DFunLike.congr_fun hp _)
    filter_upwards [hx.eventually_nhds,hy.eventually_nhds] with p hx' hy'
    have hx'' : (fun p : Plane => fderiv ℝ F p (1,0)) =ᶠ[𝓝 p] (fun p => fderiv ℝ f p (1,0)) := hx'
    have hy'' : (fun p : Plane => fderiv ℝ F p (0,1)) =ᶠ[𝓝 p] (fun p => fderiv ℝ f p (0,1)) := hy'
    rw [hx''.fderiv_eq,hy''.fderiv_eq]
  have hEq' : ∀ᶠ p : Plane in 𝓝 0, 0 ≤ p.2 →
      cartesianLaplacian u' p = V' p*u' p+g' p := by
    filter_upwards [hEq,hue,hVe,hge,hL u u' hue] with p hp hu₀ hv₀ hg₀ hl hy
    rw [hu₀,hv₀,hg₀,hl,hp hy]
  have hC : ContinuousAt (fun x : ℝ => (x,(0 : ℝ))) 0 :=
    (continuous_id.prodMk continuous_const).continuousAt
  have ht' : ∀ᶠ x : ℝ in 𝓝 0, u' (x,0) = 0 := by
    have ht := hC.tendsto.eventually hue
    filter_upwards [ht,hTrace] with x he hx
    exact he.trans hx
  obtain ⟨e,he,hE⟩ := Metric.mem_nhds_iff.mp hEq'
  obtain ⟨t,ht,hT⟩ := Metric.mem_nhds_iff.mp ht'
  let d := min (min dV dg) (min e t) / 4
  have hd : 0 < d := div_pos (lt_min (lt_min hdV hdg) (lt_min he ht)) (by norm_num)
  have hdV' : d ≤ dV := by
    have hm := (min_le_left (min dV dg) (min e t)).trans (min_le_left dV dg)
    dsimp [d] at hd ⊢
    linarith
  have hdg' : d ≤ dg := by
    have hm := (min_le_left (min dV dg) (min e t)).trans (min_le_right dV dg)
    dsimp [d] at hd ⊢
    linarith
  have hde : 2*d < e := by
    have hm := (min_le_right (min dV dg) (min e t)).trans (min_le_left e t)
    dsimp [d] at hd ⊢
    linarith
  have hdt : d < t := by
    have hm := (min_le_right (min dV dg) (min e t)).trans (min_le_right e t)
    dsimp [d] at hd ⊢
    linarith
  let a : Plane := (-d,0)
  let b : Plane := (d,d)
  let a' : Plane := a+(d/2,0)
  let b' : Plane := b-(d/2,d/2)
  have hBox : Icc a b ⊆ Metric.closedBall (0 : Plane) d := by
    intro p hp
    rw [Metric.mem_closedBall,dist_zero_right,Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs,max_le_iff]
    exact ⟨abs_le.mpr ⟨hp.1.1,hp.2.1⟩,abs_le.mpr ⟨(neg_nonpos.mpr hd.le).trans hp.1.2,hp.2.2⟩⟩
  have hEqBox : EqOn (cartesianLaplacian u') (V'*u'+g')
      (Ioo (-2*d) (2*d) ×ˢ Icc a.2 b.2) := by
    intro p hp
    have hp₂ : 0 ≤ p.2 := hp.2.1
    have hpB : p ∈ Metric.ball (0 : Plane) e := by
      rw [Metric.mem_ball,dist_zero_right,Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs,max_lt_iff]
      exact ⟨abs_lt.mpr ⟨by linarith only [hp.1.1,hde],by linarith only [hp.1.2,hde]⟩,
        abs_lt.mpr ⟨by linarith only [hp₂,he],by
          have hh : p.2 ≤ d := hp.2.2; linarith⟩⟩
    exact hE hpB hp₂
  have hTraceBox (x : ℝ) (hx : x ∈ Icc a.1 b.1) : u' (x,a.2) = 0 := by
    apply hT
    rw [Metric.mem_ball,dist_zero_right,Real.norm_eq_abs]
    exact (abs_le.mpr hx).trans_lt hdt
  have hBound (i j : ℕ) (p : Plane) (hp : p ∈ Icc a b) :
      |mixed i j V' p| ≤ P*A^(i+j)*(i+j).factorial ∧
      |mixed i j g' p| ≤ P*A^(i+j)*(i+j).factorial := by
    constructor
    · apply (abs_mixed_le_fderiv hV' i j p).trans
      apply (hVB _ p ((Metric.closedBall_subset_closedBall hdV') (hBox hp))).trans
      gcongr <;> first | exact le_max_left _ _ | positivity
    · apply (abs_mixed_le_fderiv hg' i j p).trans
      apply (hgB _ p ((Metric.closedBall_subset_closedBall hdg') (hBox hp))).trans
      gcongr <;> first | exact le_max_right _ _ | positivity
  have hl : -2*d < a.1 := by change -2*d < -d; linarith
  have hr : b.1 < 2*d := by change d < 2*d; linarith
  have ha'b'₁ : a'.1 < b'.1 := by change -d+d/2 < d-d/2; linarith
  have ha'b'₂ : a'.2 < b'.2 := by change 0+0 < d-d/2; linarith
  have ha'₂ : a'.2 = a.2 := by simp [a',a,Prod.add_def]
  obtain ⟨Q,hQ,B,hB,hTan⟩ := schrodinger_tangential_H2_factorial hu' hV' hg'
    (show 0 < d/2 by positivity) ha'b'₁ (show a.2 < b.2 - d/2 by change 0 < d - d/2; linarith)
    hl hr hP hA hTraceBox hEqBox
    (fun n p hp => by simpa only [mixed_zero,Nat.add_zero] using hBound n 0 p hp)
  have hSub : Icc a' b' ⊆ Icc a b := by
    intro p hp
    have h1 : -d+d/2 ≤ p.1 := hp.1.1
    have h2 : p.1 ≤ d-d/2 := hp.2.1
    have h3 : p.2 ≤ d-d/2 := hp.2.2
    exact ⟨⟨by change -d ≤ p.1; linarith,by simpa only [ha'₂] using hp.1.2⟩,
      ⟨by change p.1 ≤ d; linarith,by change p.2 ≤ d; linarith⟩⟩
  have hEqSmall : EqOn (cartesianLaplacian u') (V'*u'+g')
      (Ioo (-2*d) (2*d) ×ˢ Icc a'.2 b'.2) := by
    apply hEqBox.mono
    intro p hp
    have h := hp.2.2
    change p.2 ≤ d-d/2 at h
    exact ⟨hp.1,⟨by simpa only [ha'₂] using hp.2.1,by change p.2 ≤ d; linarith⟩⟩
  obtain ⟨Q',hQ',B',hB',hL2⟩ := mixed_rectL2_factorial hu' hV' hg'
    (show -2*d < a'.1 by change -2*d < -d+d/2; linarith)
    (show b'.1 < 2*d by change d-d/2 < 2*d; linarith)
    ha'b'₂ hP hA hQ hB hEqSmall
    (fun i j p hp => hBound i j p (hSub hp)) hTan
  obtain ⟨M,hM,C,hC,hFact⟩ :=
    fderiv_factorial_of_mixed_rectL2 hu' ha'b'₁ ha'b'₂ hQ'.le hB' hL2
  have hzero : (0 : Plane) ∈ Icc a' b' := by
    refine ⟨⟨?_,by norm_num [a',a]⟩,⟨?_,?_⟩⟩
    · change -d+d/2 ≤ 0; linarith
    · change 0 ≤ d-d/2; linarith
    · change 0 ≤ d-d/2; linarith
  obtain ⟨ρ,hρ,F,hFA,hFE⟩ :=
    EulerNonexistence.OneSidedFactorialExtension.exists_analytic_extension_of_convex_factorial
      isOpen_univ hu'.contDiffOn (convex_Icc _ _) (subset_univ _) hM hC hFact hzero
  refine ⟨F,hFA 0 (Metric.mem_ball_self hρ),?_⟩
  filter_upwards [hue,Metric.ball_mem_nhds (0 : Plane) hρ,
    Metric.ball_mem_nhds (0 : Plane) (show 0 < d/2 by positivity)] with p hpu hpr hpd hp₂
  have hp' : p ∈ Icc a' b' := by
    rw [Metric.mem_ball,dist_zero_right,Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs,max_lt_iff] at hpd
    have h1 := abs_lt.mp hpd.1
    have h2 := abs_lt.mp hpd.2
    exact ⟨⟨by change -d+d/2 ≤ p.1; linarith,by simpa only [ha'₂,a] using hp₂⟩,
      ⟨by change p.1 ≤ d-d/2; linarith,by change p.2 ≤ d-d/2; linarith⟩⟩
  exact (hFE ⟨hp',hpr⟩).trans hpu


/-- Near a horizontal edge, continuous data that agree on the open upper
side also agree on the closed upper side. -/
theorem eventually_closed_upper_eq {f g : Scalar}
    (hF : ∀ᶠ p : Plane in 𝓝 0, ContinuousAt f p)
    (hG : ∀ᶠ p : Plane in 𝓝 0, ContinuousAt g p)
    (hEq : ∀ᶠ p : Plane in 𝓝 0, 0 < p.2 → f p = g p) :
    ∀ᶠ p : Plane in 𝓝 0, 0 ≤ p.2 → f p = g p := by
  obtain ⟨d,hd,hD⟩ := Metric.mem_nhds_iff.mp hEq
  filter_upwards [hF,hG,Metric.ball_mem_nhds (0 : Plane) hd] with p hf hg hp hp₂
  obtain hp₂ | hp₂ := hp₂.lt_or_eq
  · exact hD hp hp₂
  let L : ℝ → Plane := fun t => (p.1,t)
  have hL₀ : L 0 = p := by exact Prod.ext rfl hp₂
  have hL : Tendsto L (𝓝 0) (𝓝 p) := by
    rw [← hL₀]
    exact (continuous_const.prodMk continuous_id).continuousAt
  have hWithin : NeBot (𝓝[Set.Ioi (0 : ℝ)] 0) := by
    rw [← mem_closure_iff_nhdsWithin_neBot]
    rw [closure_Ioi]
    exact Set.mem_Ici.mpr (le_refl (0 : ℝ))
  have hN : ∀ᶠ t : ℝ in 𝓝 0, L t ∈ Metric.ball (0 : Plane) d :=
    hL.eventually (Metric.isOpen_ball.mem_nhds hp)
  have hE : f ∘ L =ᶠ[𝓝[Set.Ioi (0 : ℝ)] 0] g ∘ L :=
    eventually_nhdsWithin_iff.mpr (hN.mono (fun t ht ht₀ => hD ht ht₀))
  exact tendsto_nhds_unique_of_eventuallyEq
    (hf.tendsto.comp (hL.mono_left nhdsWithin_le_nhds))
    (hg.tendsto.comp (hL.mono_left nhdsWithin_le_nhds)) hE

/-- The vacuum PDE may be supplied on the open half side. Its agreement
at the edge follows from the ambient smoothness, before the analytic step. -/
theorem schrodinger_analytic_from_open_half
    {u V g : Scalar} {U : Set Plane} (hU : IsOpen U) (h0 : (0 : Plane) ∈ U)
    (hu : ContDiffOn ℝ ∞ u U) (hV : AnalyticAt ℝ V 0) (hg : AnalyticAt ℝ g 0)
    (hTrace : ∀ᶠ x : ℝ in 𝓝 0, u (x,0) = 0)
    (hEq : ∀ᶠ p : Plane in 𝓝 0, 0 < p.2 → cartesianLaplacian u p = V p*u p+g p) :
    ∃ F : Scalar, AnalyticAt ℝ F 0 ∧
      ∀ᶠ p : Plane in 𝓝 0, 0 ≤ p.2 → F p = u p := by
  apply schrodinger_analytic_across_flat_edge hU h0 hu hV hg hTrace
  apply eventually_closed_upper_eq _ _ hEq
  · have hu' : ContDiffOn ℝ 2 u U := hu.of_le (WithTop.coe_le_coe.mpr le_top)
    filter_upwards [hU.mem_nhds h0] with p hp
    have huLocal := hu'.contDiffAt (hU.mem_nhds hp)
    have hF := first_smooth huLocal
    have hS := second_smooth huLocal
    have hxx : ContinuousAt (first (first u)) p :=
      (hF.continuousAt_fderiv one_ne_zero).clm_apply continuousAt_const
    have hyy : ContinuousAt (second (second u)) p :=
      (hS.continuousAt_fderiv one_ne_zero).clm_apply continuousAt_const
    exact hxx.add hyy
  · filter_upwards [hU.mem_nhds h0,hV.eventually_analyticAt,hg.eventually_analyticAt]
      with p hp hVp hgp
    exact (hVp.continuousAt.mul ((hu.continuousOn p hp).continuousAt (hU.mem_nhds hp))).add
      hgp.continuousAt

end

end CriticalEuler.DirichletBoundaryAnalytic

#print axioms CriticalEuler.DirichletBoundaryAnalytic.fderiv_factorial_of_mixed_rectL2

#print axioms CriticalEuler.DirichletBoundaryAnalytic.schrodinger_analytic_across_flat_edge

#print axioms CriticalEuler.DirichletBoundaryAnalytic.schrodinger_analytic_from_open_half
