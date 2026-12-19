import CoefficientPathRegularity
import FundamentalDependence
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

open Set Filter MeasureTheory
open scoped Topology ContDiff Interval

namespace EulerNonexistence.ScalarFlowUpgrade

open CoefficientPathRegularity FundamentalDependence

variable {T : Type*} [TopologicalSpace T] [CompactSpace T]

/-- A pointwise scalar derivative that is continuous in the sup norm
is the actual derivative into the continuous-path space. -/
theorem hasDerivAt_of_pointwise_path
    {F G : ℝ → C(T,ℝ)} {s : Set ℝ} (hs : IsOpen s)
    (hG : ContinuousOn G s)
    (hPoint : ∀ p ∈ s, ∀ t, HasDerivAt (fun q => F q t) (G p t) p) :
    ∀ p ∈ s, HasDerivAt F (G p) p := by
  let S : ℝ →L[ℝ] ℝ →L[ℝ] ℝ := (ContinuousLinearMap.lsmul ℝ ℝ).flip
  let D (p : ℝ) := ContinuousLinearMap.compLeftContinuous ℝ T S (G p)
  have hD : ContinuousOn D s := (ContinuousLinearMap.compLeftContinuous ℝ T S).continuous.comp_continuousOn hG
  have hd (p : ℝ) (t : T) : D p t = ContinuousLinearMap.toSpanSingleton ℝ (G p t) := rfl
  intro p hp
  have h := hasFDerivAt_path_of_pointwise hs hp hD (fun q hq t => by
    rw [hd]
    exact (hPoint q hq t).hasFDerivAt)
  convert h.hasDerivAt using 1
  ext t
  simp only [pathwiseOperator_apply, hd, ContinuousLinearMap.toSpanSingleton_apply, one_smul]

/-- Superposition by a fixed scalar function on the continuous path. -/
def superpose (g : C(ℝ,ℝ)) (P : C(T,ℝ)) : C(T,ℝ) :=
  g.comp P

omit [CompactSpace T] in
@[simp] theorem superpose_apply (g : C(ℝ,ℝ)) (P : C(T,ℝ)) (t : T) :
    superpose g P t = g (P t) :=
  rfl

/-- Finite parameter smoothness is preserved by smooth scalar
superposition on the compact set of times. -/
theorem superpose_contDiffOn
    {s : Set ℝ} (hs : IsOpen s) {r : ℕ} {F : ℝ → C(T,ℝ)} {g : C(ℝ,ℝ)}
    (hF : ContDiffOn ℝ (r : WithTop ENat) F s)
    (hg : ContDiff ℝ (r : WithTop ENat) g) :
    ContDiffOn ℝ (r : WithTop ENat) (fun p => superpose g (F p)) s := by
  induction r generalizing F g with
  | zero =>
    exact contDiffOn_zero.mpr ((ContinuousMap.continuous_postcomp g).comp_continuousOn hF.continuousOn)
  | succ r ih =>
    have hle : (r : WithTop ENat) ≤ ((r + 1 : ℕ) : WithTop ENat) := by
      exact_mod_cast Nat.le_succ r
    have h1 : (1 : WithTop ENat) ≤ ((r + 1 : ℕ) : WithTop ENat) := by
      exact_mod_cast Nat.succ_pos r
    let F' := deriv F
    have hF' : ContDiffOn ℝ (r : WithTop ENat) F' s :=
      hF.deriv_of_isOpen hs (by exact_mod_cast le_rfl)
    have hg' : ContDiff ℝ (r : WithTop ENat) (deriv g) :=
      (show ContDiff ℝ ((r : WithTop ENat) + 1) (g : ℝ → ℝ) by exact_mod_cast hg).deriv'
    let g' : C(ℝ,ℝ) := ⟨deriv g,hg'.continuous⟩
    let P (p : ℝ) : C(T,ℝ) := superpose g' (F p) * F' p
    have hP : ContDiffOn ℝ (r : WithTop ENat) P s :=
      (ih (hF.of_le hle) (g := g') hg').mul hF'
    have hD (p : ℝ) (hp : p ∈ s) (t : T) :
        HasDerivAt (fun q => superpose g (F q) t) (P p t) p := by
      have hEval := (ContinuousMap.evalCLM (R := ℝ) (M := ℝ) t).hasFDerivAt.comp_hasDerivAt p
        (((hF.contDiffAt (hs.mem_nhds hp)).of_le h1).differentiableAt one_ne_zero).hasDerivAt
      have hHg := ((hg.of_le h1).differentiable one_ne_zero (F p t)).hasDerivAt
      simpa only [Function.comp_def, P, F', g', superpose_apply, mul_apply,
        ContinuousMap.evalCLM_apply, ContinuousMap.coe_mk, smul_eq_mul, mul_comm] using
        hHg.scomp p hEval
    have hExact := hasDerivAt_of_pointwise_path hs hP.continuousOn hD
    rw [Nat.cast_succ, contDiffOn_succ_iff_deriv_of_isOpen hs]
    exact ⟨fun p hp => (hExact p hp).differentiableAt.differentiableWithinAt, by simp,
      hP.congr fun p hp => (hExact p hp).deriv⟩

/-- A scalar path family with the exact derivative relation
`h(L(g(F)))` is smooth in its initial parameter to every finite order.
The linear operator may be the actual Volterra integral. -/
theorem path_smooth_of_first_derivative
    {s : Set ℝ} (hs : IsOpen s) {F : ℝ → C(T,ℝ)} {g h : C(ℝ,ℝ)}
    (L : C(T,ℝ) →L[ℝ] C(T,ℝ)) (hF0 : ContinuousOn F s)
    (hg : ContDiff ℝ ∞ g) (hh : ContDiff ℝ ∞ h)
    (hD : ∀ p ∈ s, ∀ t, HasDerivAt (fun q => F q t)
      (superpose h (L (superpose g (F p))) t) p) :
    ∀ r : ℕ, ContDiffOn ℝ (r : WithTop ENat) F s := by
  intro r
  induction r with
  | zero => exact contDiffOn_zero.mpr hF0
  | succ r ih =>
    have hle : (r : WithTop ENat) ≤ ∞ := WithTop.coe_le_coe.mpr le_top
    have hC := superpose_contDiffOn hs ih (hg.of_le hle)
    have hInt := L.contDiff.comp_contDiffOn hC
    have hP := superpose_contDiffOn hs hInt (hh.of_le hle)
    have hExact := hasDerivAt_of_pointwise_path hs hP.continuousOn hD
    rw [Nat.cast_succ, contDiffOn_succ_iff_deriv_of_isOpen hs]
    exact ⟨fun p hp => (hExact p hp).differentiableAt.differentiableWithinAt, by simp,
      hP.congr fun p hp => (hExact p hp).deriv⟩

/-- For the exact exponential first-variation formula of a scalar
flow, the continuous-path family is smooth to every finite order
in its initial label on any fixed finite time horizon. -/
theorem scalar_flow_finite_path_smooth
    {U : ℝ} (hU : 0 ≤ U) {s : Set ℝ} (hs : IsOpen s)
    {F : ℝ → C(Icc (0 : ℝ) U,ℝ)} {g : ℝ → ℝ}
    (hF0 : ContinuousOn F s) (hg : ContDiff ℝ ∞ g)
    (hD : ∀ p ∈ s, ∀ t : Icc (0 : ℝ) U,
      HasDerivAt (fun q => F q t) (Real.exp (∫ v in 0..(t : ℝ), g (extendPath hU (F p) v))) p) :
    ∀ r : ℕ, ContDiffOn ℝ (r : WithTop ENat) F s := by
  let gC : C(ℝ,ℝ) := ⟨g,hg.continuous⟩
  let eC : C(ℝ,ℝ) := ⟨Real.exp,Real.continuous_exp⟩
  let L := volterra (R := ℝ) hU (1 : C(Icc (0 : ℝ) U,ℝ))
  apply path_smooth_of_first_derivative hs (g := gC) (h := eC) L hF0 hg Real.contDiff_exp
  intro p hp t
  have hEq : superpose eC (L (superpose gC (F p))) t =
      Real.exp (∫ v in 0..(t : ℝ), g (extendPath hU (F p) v)) := by
    simp only [superpose_apply, L, volterra_apply]
    change Real.exp _ = Real.exp _
    congr 1
    apply intervalIntegral.integral_congr
    intro v hv
    simp [extendPath, gC]
  rw [hEq]
  exact hD p hp t


/-- Bundle the actual scalar flow without assuming spatial regularity
beyond the first variation formula and joint continuity. -/
theorem actual_scalar_flow_has_smooth_finite_path
    {U : ℝ} (hU : 0 ≤ U) {s : Set ℝ} (hs : IsOpen s)
    {φ : ℝ → ℝ → ℝ} {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g)
    (hCont : ContinuousOn (fun p : ℝ × ℝ => φ p.2 p.1) (s ×ˢ Icc 0 U))
    (hD : ∀ p ∈ s, ∀ u ∈ Icc 0 U,
      HasDerivAt (φ u) (Real.exp (∫ v in 0..u, g (φ v p))) p) :
    ∃ F : ℝ → C(Icc (0 : ℝ) U,ℝ),
      (∀ r : ℕ, ContDiffOn ℝ (r : WithTop ENat) F s) ∧
      ∀ p ∈ s, ∀ u : Icc (0 : ℝ) U, F p u = φ u p := by
  classical
  have hTime (p : ℝ) (hp : p ∈ s) : Continuous (fun u : Icc (0 : ℝ) U => φ u p) := by
    have hC : Continuous (fun u : Icc (0 : ℝ) U => (p,(u : ℝ))) :=
      continuous_const.prodMk continuous_subtypeVal
    exact continuousOn_univ.mp (hCont.comp hC.continuousOn (fun u _ => ⟨hp,u.2⟩))
  let F (p : ℝ) : C(Icc (0 : ℝ) U,ℝ) :=
    if hp : p ∈ s then ⟨fun u => φ u p, hTime p hp⟩ else 0
  have hF (p : ℝ) (hp : p ∈ s) (u : Icc (0 : ℝ) U) : F p u = φ u p := by
    simp only [F, dite_eq_left hp, ContinuousMap.coe_mk]
  have hF0 : ContinuousOn F s := by
    apply ContinuousMap.continuousOn_of_continuousOn_uncurry F
    have hC : Continuous (fun z : ℝ × Icc (0 : ℝ) U => (z.1,(z.2 : ℝ))) :=
      continuous_fst.prodMk (continuous_subtypeVal.comp continuous_snd)
    exact (hCont.comp (s := s ×ˢ univ) hC.continuousOn (fun z hz => ⟨hz.1,z.2.2⟩)).congr
      (fun z hz => hF z.1 hz.1 z.2)
  refine ⟨F, scalar_flow_finite_path_smooth hU hs hF0 hg ?_, hF⟩
  intro p hp u
  have hGerm : (fun q => F q u) =ᶠ[𝓝 p] φ u := by
    filter_upwards [hs.mem_nhds hp] with q hq
    exact hF q hq u
  have hIntegral :
      (∫ v in 0..(u : ℝ), g (extendPath hU (F p) v)) = ∫ v in 0..(u : ℝ), g (φ v p) := by
    apply intervalIntegral.integral_congr
    intro v hv
    rw [uIcc_of_le u.2.1] at hv
    have hV : v ∈ Icc 0 U := ⟨hv.1,hv.2.trans u.2.2⟩
    change g (F p (projIcc 0 U hU v)) = g (φ v p)
    rw [projIcc_of_mem hU hV, hF p hp]
  rw [hIntegral]
  exact (hD p hp u u.2).congr_of_eventuallyEq hGerm


/-- Finite smoothness of the scalar coefficients suffices to obtain
one higher order of initial-label derivatives of the actual path. -/
theorem path_contDiff_of_first_derivative
    {s : Set ℝ} (hs : IsOpen s) {F : ℝ → C(T,ℝ)} {g h : C(ℝ,ℝ)} {N : ℕ}
    (L : C(T,ℝ) →L[ℝ] C(T,ℝ)) (hF0 : ContinuousOn F s)
    (hg : ContDiff ℝ (N : WithTop ENat) g) (hh : ContDiff ℝ (N : WithTop ENat) h)
    (hD : ∀ p ∈ s, ∀ t, HasDerivAt (fun q => F q t)
      (superpose h (L (superpose g (F p))) t) p) :
    ∀ r ≤ N+1, ContDiffOn ℝ (r : WithTop ENat) F s := by
  intro r
  induction r with
  | zero => intro _; exact contDiffOn_zero.mpr hF0
  | succ r ih =>
    intro hr
    have hle : (r : WithTop ENat) ≤ (N : WithTop ENat) := by
      exact_mod_cast Nat.le_of_succ_le_succ hr
    have hC := superpose_contDiffOn hs (ih ((Nat.le_succ r).trans hr)) (hg.of_le hle)
    have hInt := L.contDiff.comp_contDiffOn hC
    have hP := superpose_contDiffOn hs hInt (hh.of_le hle)
    have hExact := hasDerivAt_of_pointwise_path hs hP.continuousOn hD
    rw [Nat.cast_succ, contDiffOn_succ_iff_deriv_of_isOpen hs]
    exact ⟨fun p hp => (hExact p hp).differentiableAt.differentiableWithinAt, by simp,
      hP.congr fun p hp => (hExact p hp).deriv⟩

/-- The finite-order version of the scalar exponential variation
bootstrap. For a vector field (f), take (g=-f') for backward time. -/
theorem scalar_flow_finite_path_contDiff
    {U : ℝ} (hU : 0 ≤ U) {s : Set ℝ} (hs : IsOpen s)
    {F : ℝ → C(Icc (0 : ℝ) U,ℝ)} {g : ℝ → ℝ} {N : ℕ}
    (hF0 : ContinuousOn F s) (hg : ContDiff ℝ (N : WithTop ENat) g)
    (hD : ∀ p ∈ s, ∀ t : Icc (0 : ℝ) U,
      HasDerivAt (fun q => F q t) (Real.exp (∫ v in 0..(t : ℝ), g (extendPath hU (F p) v))) p) :
    ContDiffOn ℝ ((N+1 : ℕ) : WithTop ENat) F s := by
  let gC : C(ℝ,ℝ) := ⟨g,hg.continuous⟩
  let eC : C(ℝ,ℝ) := ⟨Real.exp,Real.continuous_exp⟩
  let L := volterra (R := ℝ) hU (1 : C(Icc (0 : ℝ) U,ℝ))
  apply path_contDiff_of_first_derivative hs (g := gC) (h := eC) L hF0 hg Real.contDiff_exp _ _ le_rfl
  intro p hp t
  have hEq : superpose eC (L (superpose gC (F p))) t =
      Real.exp (∫ v in 0..(t : ℝ), g (extendPath hU (F p) v)) := by
    simp only [superpose_apply, L, volterra_apply]
    change Real.exp _ = Real.exp _
    congr 1
    apply intervalIntegral.integral_congr
    intro v hv
    simp [extendPath, gC]
  rw [hEq]
  exact hD p hp t

/-- Construct a finite-order initial-label path for the actual scalar flow
from its first variation formula and joint continuity. -/
theorem actual_scalar_flow_has_contDiff_finite_path
    {U : ℝ} (hU : 0 ≤ U) {s : Set ℝ} (hs : IsOpen s)
    {φ : ℝ → ℝ → ℝ} {g : ℝ → ℝ} {N : ℕ} (hg : ContDiff ℝ (N : WithTop ENat) g)
    (hCont : ContinuousOn (fun p : ℝ × ℝ => φ p.2 p.1) (s ×ˢ Icc 0 U))
    (hD : ∀ p ∈ s, ∀ u ∈ Icc 0 U,
      HasDerivAt (φ u) (Real.exp (∫ v in 0..u, g (φ v p))) p) :
    ∃ F : ℝ → C(Icc (0 : ℝ) U,ℝ),
      ContDiffOn ℝ ((N+1 : ℕ) : WithTop ENat) F s ∧
      ∀ p ∈ s, ∀ u : Icc (0 : ℝ) U, F p u = φ u p := by
  classical
  have hTime (p : ℝ) (hp : p ∈ s) : Continuous (fun u : Icc (0 : ℝ) U => φ u p) := by
    have hC : Continuous (fun u : Icc (0 : ℝ) U => (p,(u : ℝ))) :=
      continuous_const.prodMk continuous_subtypeVal
    exact continuousOn_univ.mp (hCont.comp hC.continuousOn (fun u _ => ⟨hp,u.2⟩))
  let F (p : ℝ) : C(Icc (0 : ℝ) U,ℝ) :=
    if hp : p ∈ s then ⟨fun u => φ u p, hTime p hp⟩ else 0
  have hF (p : ℝ) (hp : p ∈ s) (u : Icc (0 : ℝ) U) : F p u = φ u p := by
    simp only [F, dite_eq_left hp, ContinuousMap.coe_mk]
  have hF0 : ContinuousOn F s := by
    apply ContinuousMap.continuousOn_of_continuousOn_uncurry F
    have hC : Continuous (fun z : ℝ × Icc (0 : ℝ) U => (z.1,(z.2 : ℝ))) :=
      continuous_fst.prodMk (continuous_subtypeVal.comp continuous_snd)
    exact (hCont.comp (s := s ×ˢ univ) hC.continuousOn (fun z hz => ⟨hz.1,z.2.2⟩)).congr
      (fun z hz => hF z.1 hz.1 z.2)
  refine ⟨F, scalar_flow_finite_path_contDiff hU hs hF0 hg ?_, hF⟩
  intro p hp u
  have hGerm : (fun q => F q u) =ᶠ[𝓝 p] φ u := by
    filter_upwards [hs.mem_nhds hp] with q hq
    exact hF q hq u
  have hIntegral :
      (∫ v in 0..(u : ℝ), g (extendPath hU (F p) v)) = ∫ v in 0..(u : ℝ), g (φ v p) := by
    apply intervalIntegral.integral_congr
    intro v hv
    rw [uIcc_of_le u.2.1] at hv
    have hV : v ∈ Icc 0 U := ⟨hv.1,hv.2.trans u.2.2⟩
    change g (F p (projIcc 0 U hU v)) = g (φ v p)
    rw [projIcc_of_mem hU hV, hF p hp]
  rw [hIntegral]
  exact (hD p hp u u.2).congr_of_eventuallyEq hGerm

end EulerNonexistence.ScalarFlowUpgrade
