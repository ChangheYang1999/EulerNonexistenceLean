import DirichletRectangleEnergy
import RectangleCutoff

/-! Localize the genuine flat-edge H² bound using a first-order cutoff. -/

open Filter Set Function MeasureTheory
open scoped ContDiff Topology

namespace CriticalEuler.FlatDirichletLocalization

open EllipticEnergy VacuumSchrodingerGauge DirichletRectangleEnergy RectangleCutoff

noncomputable section

def planarCurl (u v : Scalar) (p : Plane) : ℝ := second u p-first v p

def flatHalfInset (a b : Plane) (δ : ℝ) : Set Plane := Icc (a + (δ,0)) (b - (δ,δ))

private theorem first_mul {u v : Scalar} {p : Plane}
    (hu : DifferentiableAt ℝ u p) (hv : DifferentiableAt ℝ v p) :
    first (u*v) p = first u p*v p + u p*first v p :=
  (hasDerivAt_first (hu.mul hv)).unique ((hasDerivAt_first hu).mul (hasDerivAt_first hv))

private theorem second_mul {u v : Scalar} {p : Plane}
    (hu : DifferentiableAt ℝ u p) (hv : DifferentiableAt ℝ v p) :
    second (u*v) p = second u p*v p + u p*second v p :=
  (hasDerivAt_second (hu.mul hv)).unique ((hasDerivAt_second hu).mul (hasDerivAt_second hv))

private theorem integrable_rectangle {u : Scalar} (hu : Continuous u) {a b : Plane} :
    IntegrableOn u (Icc a b) := hu.continuousOn.integrableOn_compact isCompact_Icc

/-- The exact Euclidean div-curl identity uses zero trace of only the
tangential component. In particular the other component is free on the wall. -/
theorem flat_divCurl_rectangle_energy
    {u v : Scalar} (hu : ContDiff ℝ 2 u) (hv : ContDiff ℝ 2 v)
    {a b : Plane} (hab : a ≤ b) (hTrace : ZeroTrace u a b) :
    (∫ p in Icc a b, gradientSquares u v p) =
      ∫ p in Icc a b, divergencePart u v p^2 + planarCurl u v p^2 := by
  let F : Scalar := u * second v
  let G : Scalar := -(u * first v)
  let J : Scalar := fun p => first u p*second v p-second u p*first v p
  have hu₁ : ContDiff ℝ 1 (first u) :=
    contDiff_iff_contDiffAt.mpr fun _ => first_smooth hu.contDiffAt
  have hu₂ : ContDiff ℝ 1 (second u) :=
    contDiff_iff_contDiffAt.mpr fun _ => second_smooth hu.contDiffAt
  have hv₁ : ContDiff ℝ 1 (first v) :=
    contDiff_iff_contDiffAt.mpr fun _ => first_smooth hv.contDiffAt
  have hv₂ : ContDiff ℝ 1 (second v) :=
    contDiff_iff_contDiffAt.mpr fun _ => second_smooth hv.contDiffAt
  have hu' : ContDiff ℝ 1 u := hu.of_le (by norm_num)
  have hF : ContDiff ℝ 1 F := hu'.mul hv₂
  have hG : ContDiff ℝ 1 G := (hu'.mul hv₁).neg
  have hDiv (p : Plane) : first F p + second G p = J p := by
    have hD₁ := first_mul (hu'.differentiable one_ne_zero p)
      (hv₂.differentiable one_ne_zero p)
    have hNeg : second G p = -(second u p*first v p+u p*second (first v) p) := by
      have he := ((hasDerivAt_second (hu'.differentiable one_ne_zero p)).mul
        (hasDerivAt_second (hv₁.differentiable one_ne_zero p))).neg
      exact (hasDerivAt_second (hG.differentiable one_ne_zero p)).unique he
    change first (u*second v) p + second G p = _
    rw [hD₁,hNeg,first_second hv.contDiffAt]
    dsimp [J]
    ring
  have hJC : Continuous J :=
    (hu₁.continuous.mul hv₂.continuous).sub (hu₂.continuous.mul hv₁.continuous)
  have hI : IntegrableOn (fun p => first F p + second G p) (Icc a b) := by
    simp only [hDiv]
    exact integrable_rectangle hJC
  have hFTrace (c : ℝ) (hU : ∀ z ∈ Icc a.2 b.2, u (c,z) = 0) :
      (∫ z in a.2..b.2, F (c,z)) = 0 := by
    rw [← intervalIntegral.integral_zero (a := a.2) (b := b.2) (E := ℝ)]
    apply intervalIntegral.integral_congr
    intro z hz
    rw [uIcc_of_le hab.2] at hz
    simp [F,hU z hz]
  have hGTrace (c : ℝ) (hU : ∀ x ∈ Icc a.1 b.1, u (x,c) = 0) :
      (∫ x in a.1..b.1, G (x,c)) = 0 := by
    rw [← intervalIntegral.integral_zero (a := a.1) (b := b.1) (E := ℝ)]
    apply intervalIntegral.integral_congr
    intro x hx
    rw [uIcc_of_le hab.1] at hx
    simp [G,hU x hx]
  have hJacZero := integral_divergence_prod_Icc_of_hasFDerivAt_of_le F G
    (fderiv ℝ F) (fderiv ℝ G) a b hab hF.continuous.continuousOn hG.continuous.continuousOn
    (fun p _ => (hF.differentiable one_ne_zero p).hasFDerivAt)
    (fun p _ => (hG.differentiable one_ne_zero p).hasFDerivAt) hI
  change (∫ p in Icc a b, first F p + second G p) = _ at hJacZero
  simp only [hDiv,hFTrace _ hTrace.firstLow,hFTrace _ hTrace.firstHigh,
    hGTrace _ hTrace.secondLow,hGTrace _ hTrace.secondHigh,sub_self,add_zero] at hJacZero
  have hGradientCont : Continuous (gradientSquares u v) :=
    (((hu₁.continuous.pow 2).add (hu₂.continuous.pow 2)).add
      (hv₁.continuous.pow 2)).add (hv₂.continuous.pow 2)
  have hPoint : (fun p => divergencePart u v p^2+planarCurl u v p^2) =
        fun p => gradientSquares u v p+2*J p := by
    funext p
    unfold divergencePart planarCurl gradientSquares J
    ring
  rw [hPoint,integral_add (integrable_rectangle hGradientCont) ((integrable_rectangle hJC).const_mul 2),
    integral_const_mul,hJacZero,mul_zero,add_zero]

/-- A true flat-edge estimate, retaining the whole bottom of the smaller
rectangle and costing only an inverse inset gap on first derivatives. -/
theorem flat_dirichlet_inset_hessian :
    ∃ C > 0, ∀ {u : Scalar} {a b : Plane} {δ : ℝ},
      ContDiff ℝ 3 u → a.1 < b.1 → a.2 < b.2 → 0 < δ →
      (∀ x ∈ Icc a.1 b.1, u (x,a.2) = 0) →
      (∫ p in flatHalfInset a b δ, hessianSquares u p) ≤
        2*(∫ p in Icc a b, cartesianLaplacian u p ^2) +
          (C/δ^2)*(∫ p in Icc a b, first u p^2+second u p^2) := by
  obtain ⟨K,hK,hCut⟩ := exists_rectangle_inset_cutoff
  refine ⟨2*K,by positivity,?_⟩
  intro u a b δ hu hx hy hδ hWall
  let a₁ : Plane := (a.1,a.2-δ)
  obtain ⟨χ,hχ,hVal,hSupp,hOne,hDχ⟩ := hCut a₁ b δ hδ
  let U := χ*first u
  let V := χ*second u
  have hu₁ : ContDiff ℝ 2 (first u) := first_contDiff_two hu
  have hu₂ : ContDiff ℝ 2 (second u) := second_contDiff_two hu
  have hχ₂ : ContDiff ℝ 2 χ := hχ.of_le (WithTop.coe_le_coe.mpr le_top)
  have hU : ContDiff ℝ 2 U := hχ₂.mul hu₁
  have hV : ContDiff ℝ 2 V := hχ₂.mul hu₂
  have hUTrace : ZeroTrace U a b := by
    constructor
    · intro y _
      have h0 : χ (a.1,y) = 0 := by
        by_contra hn
        have h := (hSupp hn).1.1
        change a.1+δ/4 ≤ a.1 at h
        linarith
      simp [U,h0]
    · intro y _
      have h0 : χ (b.1,y) = 0 := by
        by_contra hn
        have h := (hSupp hn).2.1
        change b.1 ≤ b.1-δ/4 at h
        linarith
      simp [U,h0]
    · intro x hx'
      have h0 := first_zero_of_horizontal_trace (hu.of_le (by norm_num)) hx hx' hWall
      simp [U,h0]
    · intro x _
      have h0 : χ (x,b.2) = 0 := by
        by_contra hn
        have h := (hSupp hn).2.2
        change b.2 ≤ b.2-δ/4 at h
        linarith
      simp [U,h0]
  have hContA : Continuous (gradientSquares U V) := by
    unfold gradientSquares
    have hU₁ := contDiff_iff_contDiffAt.mpr (fun p => first_smooth (hU.contDiffAt (x := p)))
    have hU₂ := contDiff_iff_contDiffAt.mpr (fun p => second_smooth (hU.contDiffAt (x := p)))
    have hV₁ := contDiff_iff_contDiffAt.mpr (fun p => first_smooth (hV.contDiffAt (x := p)))
    have hV₂ := contDiff_iff_contDiffAt.mpr (fun p => second_smooth (hV.contDiffAt (x := p)))
    exact (((hU₁.continuous.pow 2).add (hU₂.continuous.pow 2)).add
      (hV₁.continuous.pow 2)).add (hV₂.continuous.pow 2)
  have hInner (p : Plane) (hp : p ∈ flatHalfInset a b δ) : hessianSquares u p = gradientSquares U V p := by
    have hp' : p ∈ Icc (a₁+(δ,δ)) (b-(δ,δ)) := by
      refine ⟨⟨hp.1.1,?_⟩,hp.2⟩
      change a.2-δ+δ ≤ p.2
      simpa using hp.1.2
    have hχ' := hOne p hp'
    have hUEq : U =ᶠ[𝓝 p] first u := by
      filter_upwards [hχ'] with q hq
      simp [U,show χ q = 1 from hq]
    have hVEq : V =ᶠ[𝓝 p] second u := by
      filter_upwards [hχ'] with q hq
      simp [V,show χ q = 1 from hq]
    have hm := first_second ((hu.of_le (by norm_num : (2 : WithTop ℕ∞) ≤ 3)).contDiffAt (x := p))
    unfold hessianSquares gradientSquares
    simp only [first,second] at hm ⊢
    rw [hUEq.fderiv_eq,hVEq.fderiv_eq]
    change first (first u) p^2+2*first (second u) p^2+second (second u) p^2 =
      first (first u) p^2+second (first u) p^2+first (second u) p^2+second (second u) p^2
    rw [← first_second ((hu.of_le (by norm_num : (2 : WithTop ℕ∞) ≤ 3)).contDiffAt (x := p))]
    ring
  have hSub : flatHalfInset a b δ ⊆ Icc a b := by
    intro p hp
    exact ⟨⟨(le_add_of_nonneg_right hδ.le).trans hp.1.1,
      by
        have h := hp.1.2
        change a.2 + (0 : ℝ) ≤ p.2 at h
        simpa only [add_zero] using h⟩,
      ⟨hp.2.1.trans (sub_le_self _ hδ.le),hp.2.2.trans (sub_le_self _ hδ.le)⟩⟩
  have hPoint (p : Plane) :
      divergencePart U V p^2+planarCurl U V p^2 ≤
        2*(cartesianLaplacian u p)^2+(2*K/δ^2)*(first u p^2+second u p^2) := by
    have hχD := hχ₂.differentiable (by norm_num) p
    have h1 := hu₁.differentiable (by norm_num) p
    have h2 := hu₂.differentiable (by norm_num) p
    have hm := first_second ((hu.of_le (by norm_num : (2 : WithTop ℕ∞) ≤ 3)).contDiffAt (x := p))
    let L := cartesianLaplacian u p
    let dx := first χ p
    let dy := second χ p
    let x := first u p
    let y := second u p
    have hDiv : divergencePart U V p = χ p*L+(dx*x+dy*y) := by
      unfold divergencePart U V
      rw [first_mul hχD h1,second_mul hχD h2]
      dsimp [L,cartesianLaplacian,dx,dy,x,y]
      ring
    have hCurl : planarCurl U V p = dy*x-dx*y := by
      unfold planarCurl U V
      rw [second_mul hχD h1,first_mul hχD h2,hm]
      dsimp [dx,dy,x,y]
      ring
    rw [hDiv,hCurl]
    have hLap : (χ p*L)^2 ≤ L^2 := by
      rw [mul_pow]
      have hh := pow_le_pow_left₀ (hVal p).1 (hVal p).2 2
      have h := mul_le_mul_of_nonneg_right hh (sq_nonneg L)
      simpa only [one_pow,one_mul] using h
    have hGrad : (dx^2+dy^2)*(x^2+y^2) ≤ (K/δ^2)*(x^2+y^2) :=
      mul_le_mul_of_nonneg_right (hDχ p) (add_nonneg (sq_nonneg _) (sq_nonneg _))
    calc
      _ ≤ 2*(χ p*L)^2+2*((dx*x+dy*y)^2+(dy*x-dx*y)^2) := by
        nlinarith only [sq_nonneg (χ p*L-(dx*x+dy*y)),sq_nonneg (dy*x-dx*y)]
      _ = 2*(χ p*L)^2+2*((dx^2+dy^2)*(x^2+y^2)) := by ring
      _ ≤ 2*L^2+2*((K/δ^2)*(x^2+y^2)) :=
        add_le_add (mul_le_mul_of_nonneg_left hLap (by norm_num))
          (mul_le_mul_of_nonneg_left hGrad (by norm_num))
      _ = _ := by
        change 2*L^2+2*((K/δ^2)*(x^2+y^2)) = 2*L^2+(2*K/δ^2)*(x^2+y^2)
        ring
  have hLapCont : Continuous (cartesianLaplacian u) :=
    (contDiff_iff_contDiffAt.mpr (fun p => first_smooth (hu₁.contDiffAt (x := p)))).continuous.add
      (contDiff_iff_contDiffAt.mpr (fun p => second_smooth (hu₂.contDiffAt (x := p)))).continuous
  have hGradCont : Continuous (fun p => first u p^2+second u p^2) :=
    (hu₁.continuous.pow 2).add (hu₂.continuous.pow 2)
  have hOpCont : Continuous (fun p => divergencePart U V p^2+planarCurl U V p^2) := by
    unfold divergencePart planarCurl
    have hU₁ := contDiff_iff_contDiffAt.mpr (fun p => first_smooth (hU.contDiffAt (x := p)))
    have hU₂ := contDiff_iff_contDiffAt.mpr (fun p => second_smooth (hU.contDiffAt (x := p)))
    have hV₁ := contDiff_iff_contDiffAt.mpr (fun p => first_smooth (hV.contDiffAt (x := p)))
    have hV₂ := contDiff_iff_contDiffAt.mpr (fun p => second_smooth (hV.contDiffAt (x := p)))
    exact ((hU₁.continuous.add hV₂.continuous).pow 2).add
      ((hU₂.continuous.sub hV₁.continuous).pow 2)
  calc
    _ = ∫ p in flatHalfInset a b δ, gradientSquares U V p :=
      setIntegral_congr_fun measurableSet_Icc hInner
    _ ≤ ∫ p in Icc a b, gradientSquares U V p :=
      setIntegral_mono_set (integrable_rectangle hContA)
        (Eventually.of_forall (fun p => by unfold gradientSquares; positivity)) (Eventually.of_forall hSub)
    _ = ∫ p in Icc a b, divergencePart U V p^2+planarCurl U V p^2 :=
      flat_divCurl_rectangle_energy hU hV ⟨hx.le,hy.le⟩ hUTrace
    _ ≤ ∫ p in Icc a b,
        2*(cartesianLaplacian u p)^2+(2*K/δ^2)*(first u p^2+second u p^2) :=
      integral_mono_ae (integrable_rectangle hOpCont)
        (((integrable_rectangle (hLapCont.pow 2)).const_mul 2).add
          ((integrable_rectangle hGradCont).const_mul (2*K/δ^2)))
        (Eventually.of_forall hPoint)
    _ = _ := by
      have hL : IntegrableOn (fun p => 2 * cartesianLaplacian u p ^ 2) (Icc a b) :=
        (integrable_rectangle (hLapCont.pow 2)).const_mul 2
      have hG : IntegrableOn (fun p => (2 * K / δ ^ 2) * (first u p ^ 2 + second u p ^ 2)) (Icc a b) :=
        (integrable_rectangle hGradCont).const_mul (2 * K / δ ^ 2)
      rw [integral_add hL hG, integral_const_mul, integral_const_mul]

end

end CriticalEuler.FlatDirichletLocalization

#print axioms CriticalEuler.FlatDirichletLocalization.flat_divCurl_rectangle_energy
#print axioms CriticalEuler.FlatDirichletLocalization.flat_dirichlet_inset_hessian
