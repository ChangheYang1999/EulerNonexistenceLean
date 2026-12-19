import VacuumSchrodingerGauge
import ConformalLaplacian
import RealAnalyticInlet
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic

/-! The actual analytic wall and physical trace reduce to zero Dirichlet data on a straight edge. -/

open Complex Filter Function Set InnerProductSpace Laplacian
open scoped Topology ContDiff

namespace CriticalEuler.VacuumWallConformal

open VacuumSchrodingerGauge ConformalLaplacian RealAnalyticInlet HolomorphicFlowContinuation

noncomputable section

set_option backward.isDefEq.respectTransparency false

theorem analyticAt_real_power {x a : ℝ} (hx : 0 < x) :
    AnalyticAt ℝ (fun t : ℝ => t ^ a) x := by
  let R : ℝ → ℝ := fun t => Real.log t * a
  have hR : AnalyticAt ℝ R x := (analyticAt_log hx).mul analyticAt_const
  have hE : AnalyticAt ℝ Real.exp (R x) := analyticAt_rexp
  have h := hE.comp (f := R) hR
  have hPos : ∀ᶠ t : ℝ in 𝓝 x, 0 < t := Ioi_mem_nhds hx
  exact h.congr (hPos.mono (fun t ht => (Real.rpow_def_of_pos ht a).symm))

/-- Positive physical radius is an analytic function of the area coordinate. -/
theorem physical_area_to_radial_analyticAt {p : Plane} (hp : 0 < p.1) :
    AnalyticAt ℝ physical p := by
  have hF : AnalyticAt ℝ (fun q : Plane => (2 : ℝ)*q.1) p :=
    analyticAt_const.mul analyticAt_fst
  have hPow : AnalyticAt ℝ (fun t : ℝ => t ^ (1/2 : ℝ)) ((2 : ℝ)*p.1) :=
    analyticAt_real_power (mul_pos two_pos hp)
  have hR := hPow.comp (f := fun q : Plane => (2 : ℝ)*q.1) hF
  have h : AnalyticAt ℝ (fun q : Plane => radius q.1) p := by
    have hEq : (fun q : Plane => radius q.1) = (fun t : ℝ => t ^ (1/2 : ℝ)) ∘ (fun q : Plane => (2 : ℝ) * q.1) := by
      funext q
      simp [radius, Real.sqrt_eq_rpow]
    rw [hEq]
    exact hR
  exact h.prod analyticAt_snd

/-- An analytic regular plane wall is the image of the real axis under an
actual locally invertible holomorphic map. -/
theorem holomorphic_wall_coordinate
    {γ : ℝ → Plane} (hγ : AnalyticAt ℝ γ 0) (hReg : deriv γ 0 ≠ 0) :
    ∃ F E : ℂ → ℂ,
      AnalyticAt ℂ F 0 ∧ deriv F 0 ≠ 0 ∧ AnalyticAt ℂ E (F 0) ∧
      (E ∘ F =ᶠ[𝓝 0] id) ∧ (F ∘ E =ᶠ[𝓝 (F 0)] id) ∧
      (∀ᶠ t : ℝ in 𝓝 0, F (t : ℂ) = Complex.equivRealProdCLM.symm (γ t)) := by
  let Y : Plane → Plane := fun p => γ p.2
  have hY : AnalyticAt ℝ (fun t => Y (0,t)) 0 := hγ
  have hSlice := sliceGerm_of_real_analytic_trace hY
  obtain ⟨G,hG,hGreal⟩ := hSlice
  let C : (ℂ × ℂ) →L[ℂ] ℂ :=
    ContinuousLinearMap.fst ℂ ℂ ℂ + I • ContinuousLinearMap.snd ℂ ℂ ℂ
  let F := C ∘ G
  have hF : AnalyticAt ℂ F 0 := (C.analyticAt _).comp hG
  have hEq : ∀ᶠ t : ℝ in 𝓝 0, F (t : ℂ) = Complex.equivRealProdCLM.symm (γ t) := by
    filter_upwards [hGreal] with t ht
    change G (t : ℂ) = realPair (γ t) at ht
    change C (G (t : ℂ)) = _
    rw [ht,Complex.equivRealProdCLM_symm_apply]
    change (γ t).1 + I*(γ t).2 = (γ t).1 + (γ t).2*I
    ring
  have hD : deriv F 0 = Complex.equivRealProdCLM.symm (deriv γ 0) := by
    have hReal : HasDerivAt ((↑) : ℝ → ℂ) 1 0 := Complex.ofRealCLM.hasFDerivAt.hasDerivAt
    have hG₁ : HasDerivAt (fun t : ℝ => F (t : ℂ)) (deriv F 0) 0 := by
      have hFc : HasDerivAt F (deriv F 0) ((0 : ℝ) : ℂ) := by
        simpa only [Complex.ofReal_zero] using hF.differentiableAt.hasDerivAt
      have h := HasDerivAt.scomp (g₁ := F) (h := ((↑) : ℝ → ℂ)) (0 : ℝ) hFc hReal
      rw [one_smul] at h
      exact h
    have hG₂ : HasDerivAt (fun t : ℝ => Complex.equivRealProdCLM.symm (γ t))
        (Complex.equivRealProdCLM.symm (deriv γ 0)) 0 :=
      Complex.equivRealProdCLM.symm.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt
        0 hγ.differentiableAt.hasDerivAt
    exact hG₁.unique (hG₂.congr_of_eventuallyEq hEq)
  have hNZ : deriv F 0 ≠ 0 := by
    rw [hD]
    intro hz
    apply hReg
    exact Complex.equivRealProdCLM.symm.injective (hz.trans (map_zero _).symm)
  let E := hF.hasStrictDerivAt.localInverse F (deriv F 0) 0 hNZ
  exact ⟨F,E,hF,hNZ,hF.analyticAt_localInverse hNZ,
    hF.hasStrictDerivAt.eventually_left_inverse hNZ,hF.hasStrictDerivAt.eventually_right_inverse hNZ,hEq⟩

/-- For the physical invariant wall, the conjugated Dirichlet trace is still analytic. -/
theorem gauge_wall_trace_analytic
    {ψ : Scalar} {γ : ℝ → Plane} (hγ : AnalyticAt ℝ γ 0)
    (hPos : 0 < (γ 0).1) (hD : AnalyticAt ℝ (fun t => stream ψ (γ t)) 0) :
    AnalyticAt ℝ (fun t => vacuumGauge ψ (physical (γ t))) 0 := by
  let R := fun t => (physical (γ t)).1
  have hP := (physical_area_to_radial_analyticAt hPos).comp hγ
  have hR : AnalyticAt ℝ R 0 := analyticAt_fst.comp hP
  have hRpos : 0 < R 0 := radius_pos hPos
  have hSqrt : AnalyticAt ℝ (fun t => Real.sqrt (R t)) 0 := by
    have hEq : (fun t => Real.sqrt (R t)) = (fun t : ℝ => t ^ (1/2 : ℝ)) ∘ R := by
      funext t
      exact Real.sqrt_eq_rpow (R t)
    rw [hEq]
    exact (analyticAt_real_power (a := 1/2) hRpos).comp hR
  have hQ := hD.div hSqrt (Real.sqrt_pos.2 hRpos).ne'
  have hSide : ∀ᶠ t : ℝ in 𝓝 0, 0 < (γ t).1 :=
    continuousAt_const.eventually_lt (continuous_fst.continuousAt.comp hγ.continuousAt) hPos
  refine hQ.congr (hSide.mono fun t ht => ?_)
  have hRad : 0 < (physical (γ t)).1 := radius_pos ht
  have h := stream_eq_sqrt_mul_vacuumGauge (psi := ψ) hRad
  have hS : ((physical (γ t)).1 ^ 2 / 2,(physical (γ t)).2) = γ t := by
    apply Prod.ext
    · change radius (γ t).1 ^ 2 / 2 = (γ t).1
      rw [radius_sq ht]
      ring
    · rfl
  rw [hS] at h
  change stream ψ (γ t) / Real.sqrt ((physical (γ t)).1) = _
  rw [h,mul_div_cancel_left₀ _ (Real.sqrt_pos.2 hRad).ne']

theorem laplacian_realPair_eq_cartesian {u : Scalar} {z : ℂ}
    (hu : ContDiffAt ℝ 2 u (Complex.equivRealProdCLM z)) :
    (Δ (u ∘ Complex.equivRealProdCLM)) z = cartesianLaplacian u (Complex.equivRealProdCLM z) := by
  let E := Complex.equivRealProdCLM
  have hI := E.iteratedFDerivWithin_comp_right u uniqueDiffOn_univ
    (mem_univ (E z)) 2
  have hC : iteratedFDeriv ℝ 2 (u ∘ E) z =
      (iteratedFDeriv ℝ 2 u (E z)).compContinuousLinearMap (fun _ => (E : ℂ →L[ℝ] Plane)) := by
    simpa only [preimage_univ,iteratedFDerivWithin_univ] using hI
  have hF : ContDiffAt ℝ 1 (fderiv ℝ u) (E z) := hu.fderiv_right (by norm_num)
  have hD₁ : fderiv ℝ (first u) (E z) =
      (ContinuousLinearMap.apply ℝ ℝ ((1,0) : Plane)).comp (fderiv ℝ (fderiv ℝ u) (E z)) :=
    ((ContinuousLinearMap.apply ℝ ℝ ((1,0) : Plane)).hasFDerivAt.comp (E z)
      (hF.differentiableAt one_ne_zero).hasFDerivAt).fderiv
  have hD₂ : fderiv ℝ (second u) (E z) =
      (ContinuousLinearMap.apply ℝ ℝ ((0,1) : Plane)).comp (fderiv ℝ (fderiv ℝ u) (E z)) :=
    ((ContinuousLinearMap.apply ℝ ℝ ((0,1) : Plane)).hasFDerivAt.comp (E z)
      (hF.differentiableAt one_ne_zero).hasFDerivAt).fderiv
  change (Δ (u ∘ E)) z = _
  rw [laplacian_eq_iteratedFDeriv_complexPlane]
  change iteratedFDeriv ℝ 2 (u ∘ E) z ![1,1] +
    iteratedFDeriv ℝ 2 (u ∘ E) z ![I,I] =
      fderiv ℝ (first u) (E z) (1,0) + fderiv ℝ (second u) (E z) (0,1)
  rw [hC,hD₁,hD₂]
  simp only [ContinuousMultilinearMap.compContinuousLinearMap_apply,
    iteratedFDeriv_two_apply,Fin.isValue,Matrix.cons_val_zero,Matrix.cons_val_one,
    Matrix.cons_val_fin_one,ContinuousLinearMap.comp_apply,ContinuousLinearMap.apply_apply]
  rfl

/-- Applying the real Laplacian preserves analyticity on a planar germ. -/
theorem laplacian_analyticAt {g : ℂ → ℝ} {p : ℂ} (hg : AnalyticAt ℝ g p) :
    AnalyticAt ℝ (Δ g) p := by
  have hD := hg.fderiv.fderiv
  have h (d : ℂ) : AnalyticAt ℝ (fun z => fderiv ℝ (fderiv ℝ g) z d d) p := by
    let L := ContinuousLinearMap.apply ℝ (ℂ →L[ℝ] ℝ) d
    let M := ContinuousLinearMap.apply ℝ ℝ d
    let K := M.comp L
    change AnalyticAt ℝ (K ∘ fderiv ℝ (fderiv ℝ g)) p
    exact (K.analyticAt (fderiv ℝ (fderiv ℝ g) p)).comp hD
  have hEq : (Δ g) = (fun z => fderiv ℝ (fderiv ℝ g) z 1 1) + (fun z => fderiv ℝ (fderiv ℝ g) z I I) := by
    funext z
    rw [laplacian_eq_iteratedFDeriv_complexPlane]
    simp only [iteratedFDeriv_two_apply,Fin.isValue,Matrix.cons_val_zero,
      Matrix.cons_val_one,Matrix.cons_val_fin_one,Pi.add_apply]
  rw [hEq]
  exact (h 1).add (h I)

theorem analytic_flat_edge_source {a g : ℂ → ℝ} {p : ℂ}
    (ha : AnalyticAt ℝ a p) (hg : AnalyticAt ℝ g p) :
    AnalyticAt ℝ (fun z => a z * g z - (Δ g) z) p :=
  (ha.mul hg).sub (laplacian_analyticAt hg)

/-- In actual conformal coordinates the vacuum equation with subtracted
analytic trace is exactly a Laplace equation with analytic zeroth order term. -/
theorem actual_vacuum_schrodinger_in_conformal_chart
    {ψ : Scalar} {F : ℂ → ℂ} {g : ℂ → ℝ} {p : ℂ}
    (hF : AnalyticAt ℂ F p) (hg : AnalyticAt ℝ g p)
    (hPos : 0 < (F p).re) (hψ : ContDiffAt ℝ 2 ψ (Complex.equivRealProdCLM (F p)))
    (hVac : axisymmetricLaplacian ψ (Complex.equivRealProdCLM (F p)) = 0) :
    let u := vacuumGauge ψ ∘ Complex.equivRealProdCLM
    let V : ℂ → ℝ := fun z => 3/(4*z.re^2)
    let a : ℂ → ℝ := fun z => normSq (deriv F z)*V (F z)
    let w := u ∘ F - g
    (Δ w) p = a p * w p + (a p*g p-(Δ g) p) ∧ AnalyticAt ℝ a p := by
  intro u V a w
  let q := Complex.equivRealProdCLM (F p)
  have hRad : ContDiffAt ℝ 2 (radialWeight (3/2)) q :=
    (Real.contDiffAt_rpow_const_of_ne (p := 3/2) hPos.ne').comp q contDiffAt_fst
  have hS : ContDiffAt ℝ 2 (vacuumGauge ψ) q := hRad.mul hψ
  have he : ContDiffAt ℝ 2 (Complex.equivRealProdCLM : ℂ → Plane) (F p) :=
    Complex.equivRealProdCLM.contDiff.contDiffAt
  have hu : ContDiffAt ℝ 2 u (F p) :=
    hS.comp (f := (Complex.equivRealProdCLM : ℂ → Plane)) (F p) he
  have hΔ : (Δ u) (F p) = V (F p)*u (F p) := by
    change (Δ (vacuumGauge ψ ∘ Complex.equivRealProdCLM)) (F p) = _
    rw [laplacian_realPair_eq_cartesian hS]
    exact vacuumGauge_solves_schrodinger hPos hψ hVac
  have hV : AnalyticAt ℝ V (F p) := by
    have hD : AnalyticAt ℝ (fun z : ℂ => 4*z.re^2) (F p) :=
      analyticAt_const.mul ((Complex.reCLM.analyticAt _).pow 2)
    exact analyticAt_const.div hD (mul_pos (by norm_num : (0 : ℝ) < 4) (pow_pos hPos 2)).ne'
  exact laplacian_zero_edge_reduction hF hu hΔ hg hV

/-- A regular analytic physical wall supplies an actual holomorphic straight
edge and an analytic extension of the conjugated trace that vanishes after subtraction. -/
theorem vacuum_wall_zero_dirichlet_reduction
    {ψ : Scalar} {γ : ℝ → Plane} (hγ : AnalyticAt ℝ γ 0)
    (hReg : deriv (physical ∘ γ) 0 ≠ 0) (hPos : 0 < (γ 0).1)
    (hTrace : AnalyticAt ℝ (fun t => stream ψ (γ t)) 0) :
    ∃ F E : ℂ → ℂ, ∃ g : ℂ → ℝ,
      AnalyticAt ℂ F 0 ∧ deriv F 0 ≠ 0 ∧ AnalyticAt ℂ E (F 0) ∧
      (E ∘ F =ᶠ[𝓝 0] id) ∧ (F ∘ E =ᶠ[𝓝 (F 0)] id) ∧
      AnalyticAt ℝ g 0 ∧
      (∀ᶠ t : ℝ in 𝓝 0, Complex.equivRealProdCLM (F (t : ℂ)) = physical (γ t)) ∧
      ∀ᶠ t : ℝ in 𝓝 0,
        vacuumGauge ψ (Complex.equivRealProdCLM (F (t : ℂ))) - g (t : ℂ) = 0 := by
  have hRad := (physical_area_to_radial_analyticAt hPos).comp hγ
  obtain ⟨F,E,hF,hF₁,hE,hL,hR,hEq⟩ := holomorphic_wall_coordinate hRad hReg
  let T := fun t => vacuumGauge ψ (physical (γ t))
  let g := T ∘ Complex.reCLM
  have hT : AnalyticAt ℝ T 0 := gauge_wall_trace_analytic hγ hPos hTrace
  have hG : AnalyticAt ℝ g (0 : ℂ) := by
    have hT' : AnalyticAt ℝ T (Complex.reCLM (0 : ℂ)) := hT
    exact hT'.comp (Complex.reCLM.analyticAt 0)
  have hEΓ : ∀ᶠ t : ℝ in 𝓝 0,
      Complex.equivRealProdCLM (F (t : ℂ)) = physical (γ t) := by
    filter_upwards [hEq] with t ht
    rw [ht,Complex.equivRealProdCLM.apply_symm_apply]
    rfl
  refine ⟨F,E,g,hF,hF₁,hE,hL,hR,hG,hEΓ,?_⟩
  filter_upwards [hEΓ] with t ht
  rw [ht]
  change T t - T t = 0
  exact sub_self _

end

end CriticalEuler.VacuumWallConformal

#print axioms CriticalEuler.VacuumWallConformal.holomorphic_wall_coordinate
#print axioms CriticalEuler.VacuumWallConformal.analytic_flat_edge_source
#print axioms CriticalEuler.VacuumWallConformal.actual_vacuum_schrodinger_in_conformal_chart
#print axioms CriticalEuler.VacuumWallConformal.vacuum_wall_zero_dirichlet_reduction
