import PlaneComplexification
import PhysicalArea
import Mathlib.Analysis.Complex.HasPrimitives

/-! Analytic Dirichlet data of the stream function on an actual invariant wall. -/

open Complex Filter Function Metric Set
open scoped Topology ContDiff

namespace CriticalEuler.AnalyticWallTrace

open PlaneComplexification HolomorphicFlowContinuation

noncomputable section

set_option backward.isDefEq.respectTransparency false

/-- A real function whose actual derivative is analytic near a point is analytic there. -/
theorem analyticAt_of_eventually_hasDerivAt {f g : ℝ → ℝ} {x : ℝ}
    (hg : AnalyticAt ℝ g x) (hf : ∀ᶠ t in 𝓝 x, HasDerivAt f (g t) t) :
    AnalyticAt ℝ f x := by
  let L := ContinuousLinearMap.snd ℝ ℝ ℝ
  have hg₂ : AnalyticAt ℝ (fun p : ℝ × ℝ => g p.2) (0,x) := by
    change AnalyticAt ℝ (g ∘ L) (0,x)
    exact hg.comp (f := L) (L.analyticAt (0,x))
  have hGerm : HasSliceGerm (fun p : ℝ × ℝ => (g p.2 : ℂ)) 0 x :=
    (scalar_holomorphic_germ_of_real_analytic hg₂).slice
  obtain ⟨G,hG,hEq⟩ := hGerm
  obtain ⟨r₁,hr₁,hGnear⟩ := Metric.mem_nhds_iff.mp hG.eventually_analyticAt
  obtain ⟨r₂,hr₂,hrEq⟩ := Metric.mem_nhds_iff.mp hEq
  obtain ⟨r₃,hr₃,hrDeriv⟩ := Metric.mem_nhds_iff.mp hf
  let r := min r₁ (min r₂ r₃)
  have hr : 0 < r := lt_min hr₁ (lt_min hr₂ hr₃)
  have hGRegion : AnalyticOnNhd ℂ G (ball (x : ℂ) r) :=
    fun z hz => hGnear (ball_subset_ball (min_le_left _ _) hz)
  obtain ⟨A,hA₀,hA⟩ := hGRegion.differentiableOn.isExactOn_ball.with_val_at (x : ℂ) (f x : ℂ)
  let R : ℝ → ℝ := fun t => (A (t : ℂ)).re
  have hR (t : ℝ) (ht : t ∈ ball x r) : HasDerivAt R (g t) t := by
    have htC : (t : ℂ) ∈ ball (x : ℂ) r := by
      simpa only [Metric.mem_ball,Complex.isometry_ofReal.dist_eq] using ht
    have htEq : G (t : ℂ) = (g t : ℂ) :=
      hrEq (ball_subset_ball ((min_le_right _ _).trans (min_le_left _ _)) ht)
    have hOfReal : HasDerivAt ((↑) : ℝ → ℂ) (1 : ℂ) t :=
      Complex.ofRealCLM.hasFDerivAt.hasDerivAt
    have hA' := (hA _ htC).scomp t hOfReal
    have hReal := Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hA'
    have hval := hReal.congr_deriv (show _ = g t by simp [htEq])
    convert hval using 1
    rfl
  have hF (t : ℝ) (ht : t ∈ ball x r) : HasDerivAt f (g t) t :=
    hrDeriv (ball_subset_ball ((min_le_right _ _).trans (min_le_right _ _)) ht)
  have hD : EqOn f R (ball x r) := by
    apply isOpen_ball.eqOn_of_deriv_eq (convex_ball _ _).isPreconnected
    · exact fun t ht => (hF t ht).differentiableAt.differentiableWithinAt
    · exact fun t ht => (hR t ht).differentiableAt.differentiableWithinAt
    · exact fun t ht => (hF t ht).deriv.trans (hR t ht).deriv.symm
    · exact mem_ball_self hr
    · simp [R,hA₀]
  have hDA : DifferentiableOn ℂ A (ball (x : ℂ) r) :=
    fun z hz => (hA z hz).differentiableAt.differentiableWithinAt
  have hAA : AnalyticAt ℂ A (x : ℂ) := (hDA.analyticOnNhd isOpen_ball) _ (mem_ball_self hr)
  have hAR : AnalyticAt ℝ A (x : ℂ) := hAA.restrictScalars
  have hRAn : AnalyticAt ℝ R x := by
    change AnalyticAt ℝ (Complex.reCLM ∘ A ∘ Complex.ofRealCLM) x
    exact (Complex.reCLM.analyticAt _).comp
      (hAR.comp (f := Complex.ofRealCLM) (Complex.ofRealCLM.analyticAt x))
  have hNear : ∀ᶠ t in 𝓝 x, t ∈ ball x r := ball_mem_nhds _ hr
  exact hRAn.congr (hNear.mono (fun t ht => (hD ht).symm))

/-- Invariance cancels the velocity contribution to the differential of the
stream trace. The resulting Dirichlet trace on the analytic wall is analytic. -/
theorem invariant_wall_stream_trace_analytic {ψ : Scalar} {γ : ℝ → Plane} {x : ℝ}
    (hγ : AnalyticAt ℝ γ x)
    (hSmooth : ∀ᶠ t in 𝓝 x, DifferentiableAt ℝ (stream ψ) (γ t))
    (hInvariant : ∀ᶠ t in 𝓝 x,
      drift₁ ψ (γ t) * (deriv γ t).2 - drift₂ ψ (γ t) * (deriv γ t).1 = 0) :
    AnalyticAt ℝ (fun t => stream ψ (γ t)) x := by
  let L₁ := ContinuousLinearMap.fst ℝ ℝ ℝ
  let L₂ := ContinuousLinearMap.snd ℝ ℝ ℝ
  let g : ℝ → ℝ := fun t => (γ t).1 * (deriv γ t).2 - (γ t).2 / 2 * (deriv γ t).1
  have hγ₁ : AnalyticAt ℝ (fun t => (γ t).1) x := (L₁.analyticAt _).comp hγ
  have hγ₂ : AnalyticAt ℝ (fun t => (γ t).2) x := (L₂.analyticAt _).comp hγ
  have hγd₁ : AnalyticAt ℝ (fun t => (deriv γ t).1) x := (L₁.analyticAt _).comp hγ.deriv
  have hγd₂ : AnalyticAt ℝ (fun t => (deriv γ t).2) x := (L₂.analyticAt _).comp hγ.deriv
  have hg : AnalyticAt ℝ g x := (hγ₁.mul hγd₂).sub ((hγ₂.div_const (c := (2 : ℝ))).mul hγd₁)
  apply analyticAt_of_eventually_hasDerivAt hg
  filter_upwards [hγ.eventually_analyticAt,hSmooth,hInvariant] with t ht hs hi
  have hd : HasDerivAt (fun s => stream ψ (γ s))
      (fderiv ℝ (stream ψ) (γ t) (deriv γ t)) t :=
    hs.hasFDerivAt.comp_hasDerivAt t (ht.differentiableAt.hasDerivAt)
  apply hd.congr_deriv
  let v := deriv γ t
  have hComponents : fderiv ℝ (stream ψ) (γ t) v =
      v.1 * first (stream ψ) (γ t) + v.2 * second (stream ψ) (γ t) := by
    have hv : v = v.1 • ((1,0) : Plane) + v.2 • ((0,1) : Plane) := by
      ext <;> simp [Prod.smul_def]
    calc
      _ = fderiv ℝ (stream ψ) (γ t) (v.1 • ((1,0) : Plane) + v.2 • ((0,1) : Plane)) :=
        congrArg (fderiv ℝ (stream ψ) (γ t)) hv
      _ = _ := by rw [map_add,map_smul,map_smul]; rfl
  change fderiv ℝ (stream ψ) (γ t) v = g t
  rw [hComponents]
  dsimp [g,v]
  unfold drift₁ drift₂ at hi
  nlinarith only [hi]

end

end CriticalEuler.AnalyticWallTrace

#print axioms CriticalEuler.AnalyticWallTrace.analyticAt_of_eventually_hasDerivAt
#print axioms CriticalEuler.AnalyticWallTrace.invariant_wall_stream_trace_analytic
