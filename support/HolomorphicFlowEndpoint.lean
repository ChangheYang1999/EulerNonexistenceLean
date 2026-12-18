import JointAnalyticFlow
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.TangentCone.Real

/-! Endpoint evaluation of the joint holomorphic trajectory and matching real trajectories. -/

open Complex Filter Metric Set MeasureTheory
open scoped Topology Interval

namespace CriticalEuler.HolomorphicFlowEndpoint

open JointAnalyticFlow

noncomputable section

set_option backward.isDefEq.respectTransparency false

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

private theorem scaled_real_mem_uIcc (τ : ℝ) (s : UnitTime) : τ * (s : ℝ) ∈ uIcc 0 τ := by
  by_cases hτ : 0 ≤ τ
  · rw [uIcc_of_le hτ]
    exact ⟨mul_nonneg hτ s.2.1, (mul_le_mul_of_nonneg_left s.2.2 hτ).trans_eq (mul_one _)⟩
  · have hτ' := le_of_not_ge hτ
    rw [uIcc_of_ge hτ']
    have h := mul_le_mul_of_nonpos_left s.2.2 hτ'
    rw [mul_one] at h
    exact ⟨h,mul_nonpos_of_nonpos_of_nonneg hτ' s.2.1⟩

private theorem real_trajectory_scaled_solution {B : E → E} {y : ℝ → E} {x : E} {τ : ℝ}
    (h₀ : y 0 = x)
    (hDeriv : ∀ t ∈ uIcc 0 τ, HasDerivAt y (B (y t)) t)
    (hB : ContinuousOn (B ∘ y) (uIcc 0 τ)) :
    let w : Paths E := ⟨fun s => y (τ * (s : ℝ)),
      ((show ContinuousOn y (uIcc 0 τ) from fun t ht => (hDeriv t ht).continuousAt.continuousWithinAt).comp_continuous
        (continuous_const.mul continuous_subtype_val) (scaled_real_mem_uIcc τ))⟩
    IsScaledSolution B (τ : ℂ) x w := by
  intro w t
  have hScale (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) :
      HasDerivAt (fun u : ℝ => y (τ * u)) ((τ : ℂ) • B (y (τ * s))) s := by
    have hlin : HasDerivAt (fun s : ℝ => τ * s) τ s := by simpa using (hasDerivAt_id s).const_mul τ
    have hy := (hDeriv _ (scaled_real_mem_uIcc τ ⟨s,hs⟩)).scomp s hlin
    simpa only [Function.comp_apply, Complex.coe_smul] using hy
  have hS : ContinuousOn (fun s : ℝ => (τ : ℂ) • B (y (τ * s))) (Icc (0 : ℝ) 1) :=
    (hB.comp (continuous_const.mul continuous_id).continuousOn
      (fun s hs => scaled_real_mem_uIcc τ ⟨s,hs⟩)).const_smul (τ : ℂ)
  have hInt := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun u hu => hScale u (uIcc_subset_Icc (left_mem_Icc.mpr zero_le_one) t.2 hu))
    ((hS.mono (uIcc_subset_Icc (left_mem_Icc.mpr zero_le_one) t.2)).intervalIntegrable)
  rw [mul_zero, h₀, intervalIntegral.integral_smul] at hInt
  have heq : (∫ u in (0 : ℝ)..(t : ℝ), B (extendPath w u)) =
      ∫ u in (0 : ℝ)..(t : ℝ), B (y (τ * u)) := by
    apply intervalIntegral.integral_congr
    intro u hu
    have hu' := uIcc_subset_Icc (left_mem_Icc.mpr zero_le_one) t.2 hu
    simp [extendPath, Set.projIcc_of_mem _ hu', w]
  change y (τ * (t : ℝ)) = x + (τ : ℂ) • ∫ u in (0 : ℝ)..(t : ℝ), B (extendPath w u)
  rw [heq, hInt]
  abel

/-- The joint holomorphic exponential map agrees, for small real time and nearby
initial state, with an existing classical trajectory staying in the local ball. -/
theorem local_joint_holomorphic_flow_matches_real {B : E → E} {x₀ : E} (hB : AnalyticAt ℂ B x₀) :
    ∃ (G : ℂ × E → E) (r : ℝ), 0 < r ∧ AnalyticAt ℂ G (0,x₀) ∧ G (0,x₀) = x₀ ∧
      ∀ᶠ p : ℝ × E in 𝓝 (0,x₀), ∀ y : ℝ → E,
        y 0 = p.2 →
        (∀ t ∈ uIcc 0 p.1, HasDerivAt y (B (y t)) t) →
        (∀ t ∈ uIcc 0 p.1, dist (y t) x₀ < r) →
        G ((p.1 : ℂ),p.2) = y p.1 := by
  obtain ⟨A,r₀,hr₀,hA,hA₀,hProperty⟩ := local_joint_holomorphic_scaled_paths hB
  obtain ⟨r₁,hr₁,hs⟩ := Metric.mem_nhds_iff.mp hB.eventually_analyticAt
  let G : ℂ × E → E := fun z => A z finish
  let r := min r₀ r₁
  have hr : 0 < r := lt_min hr₀ hr₁
  let L : Paths E →L[ℂ] E := ContinuousMap.evalCLM (R := ℂ) finish
  have hG : AnalyticAt ℂ G (0,x₀) := by
    change AnalyticAt ℂ (L ∘ A) (0,x₀)
    exact (L.analyticAt _).comp hA
  have hG₀ : G (0,x₀) = x₀ := congrArg (fun w : Paths E => w finish) hA₀
  refine ⟨G,r,hr,hG,hG₀,?_⟩
  have hM : ContinuousAt (fun p : ℝ × E => ((p.1 : ℂ),p.2)) (0,x₀) :=
    (Complex.continuous_ofReal.comp continuous_fst).prodMk continuous_snd |>.continuousAt
  have hM' : Tendsto (fun p : ℝ × E => ((p.1 : ℂ),p.2)) (𝓝 (0,x₀)) (𝓝 (0,x₀)) := by
    simpa using hM.tendsto
  filter_upwards [hM'.eventually hProperty] with p hp
  intro y hy₀ hDeriv hBound
  have hY : ContinuousOn y (uIcc 0 p.1) :=
    fun t ht => (hDeriv t ht).continuousAt.continuousWithinAt
  have hBCont : ContinuousOn (B ∘ y) (uIcc 0 p.1) :=
    (show ContinuousOn B (ball x₀ r₁) from fun t ht => (hs ht).continuousAt.continuousWithinAt).comp
      hY (fun t ht => (hBound t ht).trans_le (min_le_right _ _))
  let w : Paths E := ⟨fun s => y (p.1 * (s : ℝ)),
    hY.comp_continuous (continuous_const.mul continuous_subtype_val) (scaled_real_mem_uIcc p.1)⟩
  have hw : IsScaledSolution B (p.1 : ℂ) p.2 w :=
    real_trajectory_scaled_solution hy₀ hDeriv hBCont
  have hDist : dist w (ContinuousMap.const UnitTime x₀) < r₀ := by
    rw [dist_eq_norm]
    apply (ContinuousMap.norm_lt_iff _ hr₀).mpr
    intro t
    change ‖y (p.1 * (t : ℝ)) - x₀‖ < r₀
    rw [← dist_eq_norm]
    exact (hBound _ (scaled_real_mem_uIcc p.1 t)).trans_le (min_le_left _ _)
  have h := hp.2.2.2 w hDist hw
  have he := congrArg (fun w : Paths E => w finish) h.symm
  simpa [G,w,finish] using he

end

end CriticalEuler.HolomorphicFlowEndpoint

#print axioms CriticalEuler.HolomorphicFlowEndpoint.local_joint_holomorphic_flow_matches_real
