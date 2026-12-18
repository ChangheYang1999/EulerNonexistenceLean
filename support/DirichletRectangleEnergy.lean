import EllipticEnergy
import VacuumSchrodingerGauge

/-! The planar H² identity on a rectangle with genuine zero Dirichlet trace. -/

open Filter Set MeasureTheory
open scoped Topology ContDiff

namespace CriticalEuler.DirichletRectangleEnergy

open EllipticEnergy VacuumSchrodingerGauge

noncomputable section

def hessianSquares (u : Scalar) (p : Plane) : ℝ :=
  first (first u) p ^ 2 + 2*first (second u) p ^ 2 + second (second u) p ^ 2

theorem first_contDiff_two {u : Scalar} (hu : ContDiff ℝ 3 u) :
    ContDiff ℝ 2 (first u) := by
  unfold first
  exact (hu.fderiv_right (by norm_num : (2 : WithTop ℕ∞)+1 ≤ 3)).clm_apply contDiff_const

theorem second_contDiff_two {u : Scalar} (hu : ContDiff ℝ 3 u) :
    ContDiff ℝ 2 (second u) := by
  unfold second
  exact (hu.fderiv_right (by norm_num : (2 : WithTop ℕ∞)+1 ≤ 3)).clm_apply contDiff_const

theorem first_zero_of_horizontal_trace {u : Scalar} (hu : ContDiff ℝ 1 u)
    {l r t s : ℝ} (hlr : l < r) (hs : s ∈ Icc l r)
    (hTrace : ∀ x ∈ Icc l r, u (x,t) = 0) :
    first u (s,t) = 0 := by
  let f : ℝ → ℝ := fun x => u (x,t)
  have hf : HasDerivAt f (first u (s,t)) s :=
    hasDerivAt_first (hu.differentiable one_ne_zero (s,t))
  have hNear : f =ᶠ[𝓝[Icc l r] s] (fun _ => (0 : ℝ)) := by
    filter_upwards [eventually_mem_nhdsWithin] with x hx
    exact hTrace x hx
  rw [← hf.hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc hlr s hs),
    hNear.derivWithin_eq_of_mem hs]
  simp

private theorem second_zero_of_vertical_trace {u : Scalar} (hu : ContDiff ℝ 1 u)
    {l r t s : ℝ} (hlr : l < r) (hs : s ∈ Icc l r)
    (hTrace : ∀ x ∈ Icc l r, u (t,x) = 0) :
    second u (t,s) = 0 := by
  let f : ℝ → ℝ := fun x => u (t,x)
  have hf : HasDerivAt f (second u (t,s)) s :=
    hasDerivAt_second (hu.differentiable one_ne_zero (t,s))
  have hNear : f =ᶠ[𝓝[Icc l r] s] (fun _ => (0 : ℝ)) := by
    filter_upwards [eventually_mem_nhdsWithin] with x hx
    exact hTrace x hx
  rw [← hf.hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc hlr s hs),
    hNear.derivWithin_eq_of_mem hs]
  simp

/-- The boundary flux in the mixed Hessian identity vanishes under the
Dirichlet condition. The normal derivative may be nonzero on the flat edge. -/
theorem mixed_hessian_integral_eq {u : Scalar} (hu : ContDiff ℝ 3 u)
    {a b : Plane} (hx : a.1 < b.1) (hy : a.2 < b.2) (hTrace : ZeroTrace u a b) :
    (∫ p in Icc a b, first (first u) p * second (second u) p) =
      ∫ p in Icc a b, (first (second u) p)^2 := by
  let u₁ := first u
  let u₂ := second u
  let u₁₁ := first u₁
  let u₁₂ := first u₂
  let u₂₂ := second u₂
  let F : Scalar := u₁ * u₂₂
  let G : Scalar := -(u₁ * u₁₂)
  have hu₁ : ContDiff ℝ 2 u₁ := first_contDiff_two hu
  have hu₂ : ContDiff ℝ 2 u₂ := second_contDiff_two hu
  have hu₁₁ : ContDiff ℝ 1 u₁₁ :=
    contDiff_iff_contDiffAt.mpr fun _ => first_smooth hu₁.contDiffAt
  have hu₁₂ : ContDiff ℝ 1 u₁₂ :=
    contDiff_iff_contDiffAt.mpr fun _ => first_smooth hu₂.contDiffAt
  have hu₂₂ : ContDiff ℝ 1 u₂₂ :=
    contDiff_iff_contDiffAt.mpr fun _ => second_smooth hu₂.contDiffAt
  have hu₁' : ContDiff ℝ 1 u₁ := hu₁.of_le (by norm_num)
  have hu₂' : ContDiff ℝ 1 u₂ := hu₂.of_le (by norm_num)
  have hu' : ContDiff ℝ 1 u := hu.of_le (by norm_num)
  have hF : ContDiff ℝ 1 F := hu₁'.mul hu₂₂
  have hG : ContDiff ℝ 1 G := (hu₁'.mul hu₁₂).neg
  have hDiv (p : Plane) : first F p + second G p = u₁₁ p*u₂₂ p-u₁₂ p^2 := by
    have hF₁ : first F p = u₁₁ p*u₂₂ p + u₁ p*first u₂₂ p :=
      (hasDerivAt_first (hF.differentiable one_ne_zero p)).unique
        ((hasDerivAt_first (hu₁'.differentiable one_ne_zero p)).mul
          (hasDerivAt_first (hu₂₂.differentiable one_ne_zero p)))
    have hG₂ : second G p = -(second u₁ p*u₁₂ p + u₁ p*second u₁₂ p) :=
      (hasDerivAt_second (hG.differentiable one_ne_zero p)).unique
        (((hasDerivAt_second (hu₁'.differentiable one_ne_zero p)).mul
          (hasDerivAt_second (hu₁₂.differentiable one_ne_zero p))).neg)
    have hm : first u₂₂ p = second u₁₂ p := first_second hu₂.contDiffAt
    have hCross : second u₁ p = u₁₂ p := (first_second (hu.of_le (by norm_num)).contDiffAt).symm
    rw [hF₁,hG₂,hm,hCross]
    ring
  have hI1 : IntegrableOn (u₁₁*u₂₂) (Icc a b) :=
    (hu₁₁.continuous.mul hu₂₂.continuous).continuousOn.integrableOn_compact isCompact_Icc
  have hI2 : IntegrableOn (fun p => (u₁₂ p)^2) (Icc a b) :=
    (hu₁₂.continuous.pow 2).continuousOn.integrableOn_compact isCompact_Icc
  have hI : IntegrableOn (fun p => first F p + second G p) (Icc a b) := by
    simp only [hDiv]
    exact hI1.sub hI2
  have hTraceF (c : ℝ) (hU : ∀ z ∈ Icc a.2 b.2, u (c,z) = 0) :
      (∫ z in a.2..b.2, F (c,z)) = 0 := by
    have hD (z : ℝ) (hz : z ∈ Icc a.2 b.2) : u₂ (c,z) = 0 :=
      second_zero_of_vertical_trace hu' hy hz hU
    have hE (z : ℝ) (hz : z ∈ Icc a.2 b.2) : u₂₂ (c,z) = 0 :=
      second_zero_of_vertical_trace hu₂' hy hz hD
    have hEq : (∫ z in a.2..b.2, F (c,z)) = ∫ z in a.2..b.2, (0 : ℝ) := by
      apply intervalIntegral.integral_congr
      intro z hz
      rw [uIcc_of_le hy.le] at hz
      simp [F,hE z hz]
    rw [hEq,intervalIntegral.integral_zero]
  have hTraceG (c : ℝ) (hU : ∀ x ∈ Icc a.1 b.1, u (x,c) = 0) :
      (∫ x in a.1..b.1, G (x,c)) = 0 := by
    have hD (x : ℝ) (hx' : x ∈ Icc a.1 b.1) : u₁ (x,c) = 0 :=
      first_zero_of_horizontal_trace hu' hx hx' hU
    have hEq : (∫ x in a.1..b.1, G (x,c)) = ∫ x in a.1..b.1, (0 : ℝ) := by
      apply intervalIntegral.integral_congr
      intro x hx'
      rw [uIcc_of_le hx.le] at hx'
      simp [G,hD x hx']
    rw [hEq,intervalIntegral.integral_zero]
  have hDivInt := integral_divergence_prod_Icc_of_hasFDerivAt_of_le F G
    (fderiv ℝ F) (fderiv ℝ G) a b ⟨hx.le,hy.le⟩
    hF.continuous.continuousOn hG.continuous.continuousOn
    (fun p _ => (hF.differentiable one_ne_zero p).hasFDerivAt)
    (fun p _ => (hG.differentiable one_ne_zero p).hasFDerivAt) hI
  change (∫ p in Icc a b, first F p + second G p) = _ at hDivInt
  rw [hTraceF _ hTrace.firstLow,hTraceF _ hTrace.firstHigh,
    hTraceG _ hTrace.secondLow,hTraceG _ hTrace.secondHigh] at hDivInt
  simp only [hDiv,sub_self,add_zero] at hDivInt
  change (∫ p in Icc a b, (u₁₁*u₂₂) p - u₁₂ p^2) = 0 at hDivInt
  rw [integral_sub hI1 hI2] at hDivInt
  exact sub_eq_zero.mp hDivInt

/-- The exact zero-Dirichlet planar H² energy equality on a half-rectangle. -/
theorem rectangle_dirichlet_hessian_energy {u : Scalar} (hu : ContDiff ℝ 3 u)
    {a b : Plane} (hx : a.1 < b.1) (hy : a.2 < b.2) (hTrace : ZeroTrace u a b) :
    (∫ p in Icc a b, hessianSquares u p) =
      ∫ p in Icc a b, (cartesianLaplacian u p)^2 := by
  let X := first (first u)
  let M := first (second u)
  let Y := second (second u)
  have hX : Continuous X :=
    (contDiff_iff_contDiffAt.mpr (fun p => first_smooth ((first_contDiff_two hu).contDiffAt (x := p)))).continuous
  have hM : Continuous M :=
    (contDiff_iff_contDiffAt.mpr (fun p => first_smooth ((second_contDiff_two hu).contDiffAt (x := p)))).continuous
  have hY : Continuous Y :=
    (contDiff_iff_contDiffAt.mpr (fun p => second_smooth ((second_contDiff_two hu).contDiffAt (x := p)))).continuous
  have hA : IntegrableOn (fun p => (X p)^2+(Y p)^2) (Icc a b) :=
    ((hX.pow 2).add (hY.pow 2)).continuousOn.integrableOn_compact isCompact_Icc
  have hB : IntegrableOn (fun p => (M p)^2) (Icc a b) :=
    (hM.pow 2).continuousOn.integrableOn_compact isCompact_Icc
  have hC : IntegrableOn (fun p => X p*Y p) (Icc a b) :=
    (hX.mul hY).continuousOn.integrableOn_compact isCompact_Icc
  have hEq := mixed_hessian_integral_eq hu hx hy hTrace
  have hL : hessianSquares u = fun p => ((X p)^2+(Y p)^2) + 2*(M p)^2 := by
    funext p
    dsimp [hessianSquares,X,Y,M]
    ring
  have hR : (fun p => (cartesianLaplacian u p)^2) =
      fun p => ((X p)^2+(Y p)^2) + 2*(X p*Y p) := by
    funext p
    dsimp [cartesianLaplacian,X,Y]
    ring
  rw [hL,hR,integral_add hA (hB.const_mul 2),integral_add hA (hC.const_mul 2),
    integral_const_mul,integral_const_mul]
  rw [hEq]

end

end CriticalEuler.DirichletRectangleEnergy

#print axioms CriticalEuler.DirichletRectangleEnergy.mixed_hessian_integral_eq
#print axioms CriticalEuler.DirichletRectangleEnergy.rectangle_dirichlet_hessian_energy
