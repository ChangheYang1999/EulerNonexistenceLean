import AnalyticWallTrace
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic

/-! Construct the analytic transverse inlet with constant physical flux. -/

open Filter Metric Set
open scoped Topology

namespace CriticalEuler.AnalyticInletFlux

noncomputable section

def planeDet (w z : Plane) : ℝ := w.1 * z.2 - w.2 * z.1

private theorem integral_analytic_germ {g : ℝ → ℝ} (hg : AnalyticAt ℝ g 0) :
    let P := fun u : ℝ => ∫ s in (0 : ℝ)..u, g s
    AnalyticAt ℝ P 0 ∧ ∀ᶠ u in 𝓝 0, HasDerivAt P (g u) u := by
  dsimp only
  obtain ⟨r,hr,hBall⟩ := Metric.mem_nhds_iff.mp hg.eventually_analyticAt
  have hContinuous : ContinuousOn g (ball 0 r) :=
    fun u hu => (hBall hu).continuousAt.continuousWithinAt
  have hDeriv (u : ℝ) (hu : u ∈ ball 0 r) :
      HasDerivAt (fun v : ℝ => ∫ s in (0 : ℝ)..v, g s) (g u) u := by
    apply intervalIntegral.integral_hasDerivAt_right
    · exact (hContinuous.mono ((convex_ball _ _).ordConnected.uIcc_subset (mem_ball_self hr)
        hu)).intervalIntegrable
    · exact hContinuous.stronglyMeasurableAtFilter isOpen_ball _ hu
    · exact (hBall hu).continuousAt
  have hBallNear : ∀ᶠ u in 𝓝 (0 : ℝ), u ∈ ball 0 r := ball_mem_nhds 0 hr
  have hNear := hBallNear.mono hDeriv
  exact ⟨AnalyticWallTrace.analyticAt_of_eventually_hasDerivAt hg hNear,hNear⟩

/-- In an analytic physical drift, a transverse line through the inlet station
has an analytic parametrization with constant area flux and the prescribed tangent. -/
theorem analytic_constant_flux_entrance {B : Plane → Plane} {p w : Plane}
    (hB : AnalyticAt ℝ B p) (hFlux : planeDet w (B p) ≠ 0) :
    ∃ γ : ℝ → Plane, γ 0 = p ∧ HasDerivAt γ w 0 ∧
      AnalyticAt ℝ γ 0 ∧
      ∀ᶠ v in 𝓝 0, planeDet (deriv γ v) (B (γ v)) = planeDet w (B p) := by
  let ℓ : ℝ → Plane := fun u => p + u • w
  have hℓ₀ : ℓ 0 = p := by simp [ℓ]
  have hℓ : AnalyticAt ℝ ℓ 0 := analyticAt_const.add (analyticAt_id.smul analyticAt_const)
  have hB₀ : AnalyticAt ℝ B (ℓ 0) := hℓ₀.symm ▸ hB
  have hBl := hB₀.comp hℓ
  let k : ℝ → ℝ := fun u => planeDet w (B (ℓ u))
  have hB₁ := ((ContinuousLinearMap.fst ℝ ℝ ℝ).analyticAt _).comp hBl
  have hB₂ := ((ContinuousLinearMap.snd ℝ ℝ ℝ).analyticAt _).comp hBl
  have hka : AnalyticAt ℝ k 0 :=
    (analyticAt_const.mul hB₂).sub (analyticAt_const.mul hB₁)
  have hk₀ : k 0 = planeDet w (B p) := congrArg (fun z => planeDet w (B z)) hℓ₀
  have hk : k 0 ≠ 0 := hk₀ ▸ hFlux
  let g : ℝ → ℝ := fun u => k u / k 0
  let a : ℝ → ℝ := fun u => ∫ s in (0 : ℝ)..u, g s
  have hg : AnalyticAt ℝ g 0 := hka.div analyticAt_const hk
  obtain ⟨ha,haD⟩ := integral_analytic_germ hg
  have ha₀ : a 0 = 0 := by simp [a]
  have hg₀ : g 0 = 1 := div_self hk
  have haD₀ : HasDerivAt a 1 0 := hg₀ ▸ haD.self_of_nhds
  have haD₁ : deriv a 0 = 1 := haD₀.deriv
  have hanz : deriv a 0 ≠ 0 := haD₁ ▸ one_ne_zero
  let ρ : ℝ → ℝ := ha.hasStrictDerivAt.localInverse a (deriv a 0) 0 hanz
  have hρA : AnalyticAt ℝ ρ 0 := ha₀ ▸ ha.analyticAt_localInverse hanz
  have hLeft : (ρ ∘ a) =ᶠ[𝓝 (0 : ℝ)] id :=
    ha.hasStrictDerivAt.eventually_left_inverse hanz
  have hρ₀ : ρ 0 = 0 := by
    have h₀ : ρ (a 0) = 0 := hLeft.eq_of_nhds
    rw [ha₀] at h₀
    exact h₀
  have hρD₀ : HasDerivAt ρ 1 0 := by
    have hD : HasDerivAt ρ (deriv a 0)⁻¹ (a 0) :=
      (ha.hasStrictDerivAt.to_localInverse hanz).hasDerivAt
    simpa only [haD₁,inv_one,ha₀] using hD
  have hInv : (a ∘ ρ) =ᶠ[𝓝 (0 : ℝ)] id := by
    rw [← ha₀]
    exact ha.hasStrictDerivAt.eventually_right_inverse hanz
  have hNear : ∀ᶠ v in 𝓝 0, HasDerivAt a (g (ρ v)) (ρ v) := by
    have hCont : Tendsto ρ (𝓝 0) (𝓝 (ρ 0)) := hρA.continuousAt
    rw [hρ₀] at hCont
    exact hCont.eventually haD
  let γ : ℝ → Plane := ℓ ∘ ρ
  have hγ₀ : γ 0 = p := (congrArg ℓ hρ₀).trans hℓ₀
  have hγD₀ : HasDerivAt γ w 0 := by
    change HasDerivAt (fun v => p + ρ v • w) w 0
    simpa only [one_smul] using (hρD₀.smul_const w).const_add p
  have hℓ' : AnalyticAt ℝ ℓ (ρ 0) := hρ₀.symm ▸ hℓ
  have hγA : AnalyticAt ℝ γ 0 := hℓ'.comp hρA
  refine ⟨γ,hγ₀,hγD₀,hγA,?_⟩
  filter_upwards [hInv.eventuallyEq_nhds,hNear,hρA.eventually_analyticAt] with v hv hvD hvA
  have hvρ : HasDerivAt ρ (deriv ρ v) v := hvA.differentiableAt.hasDerivAt
  have hvEq : g (ρ v) * deriv ρ v = 1 :=
    (hvD.comp v hvρ).unique ((hasDerivAt_id v).congr_of_eventuallyEq hv)
  have hγD : deriv γ v = deriv ρ v • w := (hvρ.smul_const w).const_add p |>.deriv
  have hc : deriv ρ v * k (ρ v) = k 0 := by
    dsimp [g] at hvEq
    field_simp [hk] at hvEq
    linear_combination hvEq
  rw [hγD,← hk₀,← hc]
  dsimp [planeDet,k,γ,Function.comp_apply,Prod.smul_def]
  ring

end

end CriticalEuler.AnalyticInletFlux

#print axioms CriticalEuler.AnalyticInletFlux.analytic_constant_flux_entrance
