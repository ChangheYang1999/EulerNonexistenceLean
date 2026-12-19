import AnalyticClosure
import FlatDirichletNorms

/-! The differentiated planar Schrödinger equation and its actual flat-edge H² bound. -/

open Filter Set Finset MeasureTheory
open scoped Topology ContDiff

namespace CriticalEuler.DirichletTangentialPDE

open AnalyticClosure RectangleNorms RectangleAlgebra
open VacuumSchrodingerGauge DirichletRectangleEnergy FlatDirichletNorms

noncomputable section

theorem first_contDiff_infty {u : Scalar} (hu : ContDiff ℝ ∞ u) :
    ContDiff ℝ ∞ (first u) := by
  unfold first
  exact (hu.fderiv_right (by simp : (∞ : WithTop ℕ∞)+1 ≤ ∞)).clm_apply contDiff_const

theorem second_contDiff_infty {u : Scalar} (hu : ContDiff ℝ ∞ u) :
    ContDiff ℝ ∞ (second u) := by
  unfold second
  exact (hu.fderiv_right (by simp : (∞ : WithTop ℕ∞)+1 ≤ ∞)).clm_apply contDiff_const

private theorem first_rawNormal_at {n : ℕ} {u : Scalar} {p : Plane}
    (h : DifferentiableAt ℝ (rawNormal n u) p) :
    first (rawNormal n u) p = rawNormal (n+1) u p := by
  rw [rawNormal,iteratedDeriv_succ]
  exact (hasDerivAt_first h).deriv.symm

theorem rawNormal_contDiff_infty {u : Scalar} (hu : ContDiff ℝ ∞ u) (n : ℕ) :
    ContDiff ℝ ∞ (rawNormal n u) := by
  induction n with
  | zero =>
    have h : rawNormal 0 u = u := by funext p; simp [rawNormal]
    exact h.symm ▸ hu
  | succ n ih =>
    have h : first (rawNormal n u) = rawNormal (n+1) u := by
      funext p
      exact first_rawNormal_at (ih.differentiable (by simp) p)
    exact h ▸ first_contDiff_infty ih

theorem first_rawNormal {u : Scalar} (hu : ContDiff ℝ ∞ u) (n : ℕ) :
    first (rawNormal n u) = rawNormal (n+1) u := by
  funext p
  exact first_rawNormal_at ((rawNormal_contDiff_infty hu n).differentiable (by simp) p)

theorem rawNormal_zero_horizontal_trace {u : Scalar} (hu : ContDiff ℝ ∞ u)
    {l r t : ℝ} (hlr : l < r) (hTrace : ∀ x ∈ Icc l r, u (x,t) = 0) :
    ∀ n, ∀ x ∈ Icc l r, rawNormal n u (x,t) = 0 := by
  intro n
  induction n with
  | zero => simpa only [rawNormal,iteratedDeriv_zero] using hTrace
  | succ n ih =>
    rw [← first_rawNormal hu]
    exact fun x hx => first_zero_of_horizontal_trace
      ((rawNormal_contDiff_infty hu n).of_le (WithTop.coe_le_coe.mpr le_top)) hlr hx ih

private theorem cartesianLaplacian_contDiff_infty {u : Scalar} (hu : ContDiff ℝ ∞ u) :
    ContDiff ℝ ∞ (cartesianLaplacian u) :=
  (first_contDiff_infty (first_contDiff_infty hu)).add
    (second_contDiff_infty (second_contDiff_infty hu))

private theorem cartesianLaplacian_first {u : Scalar} (hu : ContDiff ℝ ∞ u) :
    cartesianLaplacian (first u) = first (cartesianLaplacian u) := by
  have hA := first_contDiff_infty (first_contDiff_infty hu)
  have hB := second_contDiff_infty (second_contDiff_infty hu)
  have he : second (first u) = first (second u) := by
    funext p
    exact (first_second ((hu.of_le (WithTop.coe_le_coe.mpr le_top : (2 : WithTop ℕ∞) ≤ ∞)).contDiffAt)).symm
  funext p
  have hAd := hA.differentiable (by simp) p
  have hBd := hB.differentiable (by simp) p
  have hSum : first (cartesianLaplacian u) p =
      first (first (first u)) p+first (second (second u)) p :=
    (hasDerivAt_first (hAd.add hBd)).unique
      ((hasDerivAt_first hAd).add (hasDerivAt_first hBd))
  rw [hSum]
  change first (first (first u)) p+second (second (first u)) p = _
  rw [he]
  have h₂ : ContDiffAt ℝ 2 (second u) p :=
    ((second_contDiff_infty hu).of_le (WithTop.coe_le_coe.mpr le_top)).contDiffAt
  rw [first_second h₂]

theorem cartesianLaplacian_rawNormal {u : Scalar} (hu : ContDiff ℝ ∞ u) (n : ℕ) :
    cartesianLaplacian (rawNormal n u) = rawNormal n (cartesianLaplacian u) := by
  induction n with
  | zero =>
    have hz (v : Scalar) : rawNormal 0 v = v := by funext p; simp [rawNormal]
    rw [hz,hz]
  | succ n ih =>
    rw [← first_rawNormal hu,cartesianLaplacian_first (rawNormal_contDiff_infty hu n),
      ih,first_rawNormal (cartesianLaplacian_contDiff_infty hu)]

private theorem rawNormal_product_sum {u v w : Scalar} (hu : ContDiff ℝ ∞ u)
    (hv : ContDiff ℝ ∞ v) (hw : ContDiff ℝ ∞ w) (n : ℕ) (p : Plane) :
    rawNormal n (u*v+w) p =
      (∑ j ∈ range (n+1), (n.choose j : ℝ)*rawNormal j u p*rawNormal (n-j) v p) +
        rawNormal n w p := by
  let L : ℝ → Plane := fun x => (x,p.2)
  have hL : ContDiff ℝ (n : ℕ) L := contDiff_id.prodMk contDiff_const
  have hU : ContDiffAt ℝ (n : ℕ) (u ∘ L) p.1 :=
    (((hu.of_le (WithTop.coe_le_coe.mpr le_top : (n : WithTop ℕ∞) ≤ ∞)).comp hL)).contDiffAt
  have hV : ContDiffAt ℝ (n : ℕ) (v ∘ L) p.1 :=
    (((hv.of_le (WithTop.coe_le_coe.mpr le_top : (n : WithTop ℕ∞) ≤ ∞)).comp hL)).contDiffAt
  have hW : ContDiffAt ℝ (n : ℕ) (w ∘ L) p.1 :=
    (((hw.of_le (WithTop.coe_le_coe.mpr le_top : (n : WithTop ℕ∞) ≤ ∞)).comp hL)).contDiffAt
  change iteratedDeriv n ((fun x => (u ∘ L) x * (v ∘ L) x) + (w ∘ L)) p.1 = _
  rw [iteratedDeriv_add (hU.mul hV) hW]
  change iteratedDeriv n ((u ∘ L)*(v ∘ L)) p.1 + iteratedDeriv n (w ∘ L) p.1 = _
  rw [iteratedDeriv_mul hU hV]
  rfl

/-- The full differentiated PDE on a closed half rectangle, including the
flat edge. The identities use tangential germs inside a wider horizontal strip. -/
theorem tangential_schrodinger_equation
    {u V g : Scalar} {a b : Plane} {l r : ℝ}
    (hu : ContDiff ℝ ∞ u) (hV : ContDiff ℝ ∞ V) (hg : ContDiff ℝ ∞ g)
    (hl : l < a.1) (hr : b.1 < r)
    (hEq : EqOn (cartesianLaplacian u) (V*u+g) (Ioo l r ×ˢ Icc a.2 b.2))
    (n : ℕ) :
    EqOn (cartesianLaplacian (rawNormal n u))
      (fun p => (∑ j ∈ range (n+1), (n.choose j : ℝ)*rawNormal j V p*rawNormal (n-j) u p) +
        rawNormal n g p) (Icc a b) := by
  intro p hp
  have hp' : p.1 ∈ Ioo l r := ⟨hl.trans_le hp.1.1,hp.2.1.trans_lt hr⟩
  have hP : (fun x => cartesianLaplacian u (x,p.2)) =ᶠ[𝓝 p.1]
      (fun x => (V*u+g) (x,p.2)) := by
    filter_upwards [isOpen_Ioo.mem_nhds hp'] with x hx
    exact hEq ⟨hx,⟨hp.1.2,hp.2.2⟩⟩
  rw [cartesianLaplacian_rawNormal hu]
  change iteratedDeriv n (fun x => cartesianLaplacian u (x,p.2)) p.1 = _
  rw [hP.iteratedDeriv_eq n]
  exact rawNormal_product_sum hV hu hg n p

private theorem rectL2_congr {u v : Scalar} {a b : Plane} (h : EqOn u v (Icc a b)) :
    rectL2 a b u = rectL2 a b v := by
  unfold rectL2
  congr 1
  exact setIntegral_congr_fun measurableSet_Icc (fun p hp => by rw [h hp])

private theorem rectL2_first_le_H2 {u : Scalar} {a b : Plane} (hu : ContDiff ℝ ∞ u) :
    rectL2 a b (first u) ≤ H2 a b u := by
  have h₂ : ContDiff ℝ 2 u := hu.of_le (WithTop.coe_le_coe.mpr le_top)
  rw [H2_eq_flat_energy (fun p _ => h₂.contDiffAt)]
  apply Real.sqrt_le_sqrt
  apply integral_mono_ae (((first_contDiff_infty hu).continuous.pow 2).continuousOn.integrableOn_compact isCompact_Icc)
    ((flatH2_integrand_continuous h₂).continuousOn.integrableOn_compact isCompact_Icc)
  exact Eventually.of_forall fun p => by
    change first u p ^ 2 ≤ flatH2Integrand u p
    unfold flatH2Integrand hessianSquares
    nlinarith only [sq_nonneg (u p),sq_nonneg (second u p),sq_nonneg (first (first u) p),
      sq_nonneg (first (second u) p),sq_nonneg (second (second u) p)]

/-- The genuine half-edge recurrence before weighting by the inset and the
factorial. The zeroth coefficient term is controlled by the preceding H²
norm because the current derivative is tangential. -/
theorem schrodinger_tangential_H2_step :
    ∃ C ≥ 1, ∀ {u V g : Scalar} {a b : Plane} {l r δ P A : ℝ},
      ContDiff ℝ ∞ u → ContDiff ℝ ∞ V → ContDiff ℝ ∞ g →
      a.1 < b.1 → a.2 < b.2 → l < a.1 → b.1 < r → 0 < δ → 0 ≤ P → 0 ≤ A →
      (∀ x ∈ Icc a.1 b.1, u (x,a.2) = 0) →
      EqOn (cartesianLaplacian u) (V*u+g) (Ioo l r ×ˢ Icc a.2 b.2) →
      (∀ j p, p ∈ Icc a b → |rawNormal j V p| ≤ P*A^j*j.factorial) →
      ∀ n ≥ 1, H2 (a+(δ,0)) (b-(δ,δ)) (rawNormal n u) ≤
        C*(rectL2 a b (rawNormal n g) +
          (1+δ⁻¹+P)*H2 a b (rawNormal (n-1) u) +
          P*(∑ j ∈ Finset.Ico 1 (n+1), (n.choose j : ℝ)*A^j*j.factorial*
            H2 a b (rawNormal (n-j) u))) := by
  obtain ⟨C,hC,hEst⟩ := flat_dirichlet_first_H2
  refine ⟨C,hC,?_⟩
  intro u V g a b l r δ P A hu hV hg hx hy hl hr hδ hP hA hTrace hPDE hVBound n hn
  have hPrev := rawNormal_contDiff_infty hu (n-1)
  have hNext : first (rawNormal (n-1) u) = rawNormal n u := by
    rw [first_rawNormal hu,Nat.sub_add_cancel hn]
  have hBound := hEst (hPrev.of_le (WithTop.coe_le_coe.mpr le_top : (4 : WithTop ℕ∞) ≤ ∞))
    hx hy hδ (rawNormal_zero_horizontal_trace hu hx hTrace (n-1))
  rw [hNext] at hBound
  let F (j : ℕ) : Scalar := fun p => (n.choose j : ℝ)*rawNormal j V p*rawNormal (n-j) u p
  let S := Finset.Ico 1 (n+1)
  have hRange : range (n+1) = insert 0 S := by
    ext i
    dsimp only [S]
    simp only [Finset.mem_range,Finset.mem_insert,Finset.mem_Ico]
    omega
  have hSumEq : EqOn (cartesianLaplacian (rawNormal n u))
      (F 0 + (∑ j ∈ S,F j) + rawNormal n g) (Icc a b) := by
    intro p hp
    have h := tangential_schrodinger_equation hu hV hg hl hr hPDE n hp
    change cartesianLaplacian (rawNormal n u) p =
      (∑ j ∈ range (n+1),F j p)+rawNormal n g p at h
    rw [hRange,sum_insert (by simp [S])] at h
    simpa only [Pi.add_apply,Finset.sum_apply] using h
  have hFc (j : ℕ) : Continuous (F j) :=
    ((continuous_const.mul (rawNormal_contDiff_infty hV j).continuous).mul
      (rawNormal_contDiff_infty hu (n-j)).continuous)
  have hGc := (rawNormal_contDiff_infty hg n).continuous
  have hSeries : Continuous (∑ j ∈ S,F j) := by
    have hSum : (∑ j ∈ S,F j) = fun p => ∑ j ∈ S,F j p := by
      funext p
      rw [Finset.sum_apply]
    rw [hSum]
    exact continuous_finsetSum S (fun j _ => hFc j)
  have hSumL2 : rectL2 a b (cartesianLaplacian (rawNormal n u)) ≤
      rectL2 a b (rawNormal n g) + rectL2 a b (F 0) + ∑ j ∈ S,rectL2 a b (F j) := by
    rw [rectL2_congr hSumEq]
    have h₁ := rectL2_add_le (a := a) (b := b) ((hFc 0).add hSeries) hGc
    have h₂ := rectL2_add_le (a := a) (b := b) (hFc 0) hSeries
    have h₃ := rectL2_sum_le (a := a) (b := b) S (fun j _ => hFc j)
    linarith only [h₁,h₂,h₃]
  have hF0 : rectL2 a b (F 0) ≤ P*H2 a b (rawNormal (n-1) u) := by
    have hV0 (p : Plane) (hp : p ∈ Icc a b) : |V p| ≤ P := by
      simpa [rawNormal] using hVBound 0 p hp
    have hF : F 0 = V*rawNormal n u := by funext p; simp [F,rawNormal]
    rw [hF,← hNext]
    exact (rectL2_mul_of_abs_le hP hV.continuous
      (first_contDiff_infty hPrev).continuous hV0).trans
      (mul_le_mul_of_nonneg_left (rectL2_first_le_H2 hPrev) hP)
  have hFi (j : ℕ) : rectL2 a b (F j) ≤
      ((n.choose j : ℝ)*P*A^j*j.factorial)*H2 a b (rawNormal (n-j) u) := by
    let G : Scalar := fun p => (n.choose j : ℝ)*rawNormal j V p
    have hG : Continuous G :=
      continuous_const.mul (rawNormal_contDiff_infty hV j).continuous
    have hGbound (p : Plane) (hp : p ∈ Icc a b) :
        |G p| ≤ (n.choose j : ℝ)*P*A^j*j.factorial := by
      change |(n.choose j : ℝ)*rawNormal j V p| ≤ _
      rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ (n.choose j : ℝ))]
      calc
        _ ≤ (n.choose j : ℝ)*(P*A^j*j.factorial) :=
          mul_le_mul_of_nonneg_left (hVBound j p hp) (by positivity)
        _ = _ := by ring
    have hw := rawNormal_contDiff_infty hu (n-j)
    exact (rectL2_mul_of_abs_le (by positivity) hG hw.continuous hGbound).trans
      (mul_le_mul_of_nonneg_left
        (rectL2_le_H2 (hw.of_le (WithTop.coe_le_coe.mpr le_top))) (by positivity))
  have hFiSum : (∑ j ∈ S,rectL2 a b (F j)) ≤
      P*(∑ j ∈ S, (n.choose j : ℝ)*A^j*j.factorial*H2 a b (rawNormal (n-j) u)) := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro j _
    exact (hFi j).trans_eq (by ring)
  have hS₁ := add_le_add (add_le_add_right hF0 (rectL2 a b (rawNormal n g))) hFiSum
  have hS₂ := mul_le_mul_of_nonneg_left (hSumL2.trans hS₁) (zero_le_one.trans hC)
  dsimp only [S] at hS₂
  refine hBound.trans ?_
  nlinarith only [hS₂]

end

end CriticalEuler.DirichletTangentialPDE

#print axioms CriticalEuler.DirichletTangentialPDE.tangential_schrodinger_equation
#print axioms CriticalEuler.DirichletTangentialPDE.schrodinger_tangential_H2_step
