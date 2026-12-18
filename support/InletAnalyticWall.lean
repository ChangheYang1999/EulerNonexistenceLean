import InletSectionCoordinates
import AnalyticWallTrace
import OffAxisChartEquations

/-! The repaired transverse result supplies the physical invariant wall of the vacuum inlet. -/

open Filter Function Metric Set
open scoped Topology ContDiff

namespace CriticalEuler.InletAnalyticWall

open Flow InletSectionCoordinates AnalyticInletFlux
open OffAxisChartEquations AnalyticWallTrace

noncomputable section

/-- In an actual unit-area chart, the true stationary center speed makes the
analytic transverse section an invariant, regular physical wall. -/
theorem inlet_analytic_fiber_is_invariant
    {Y B : Plane → Plane} {f : ℝ → ℝ}
    (hY : ContDiffAt ℝ 2 Y (0,0)) (hArea : (fderiv ℝ Y (0,0)).det = 1)
    (hf₀ : f 0 = 0) (hDf₀ : deriv f 0 = 0)
    (hTransport : ∀ᶠ b : ℝ in 𝓝 0,
      fderiv ℝ Y (b,0) ((3/2-deriv f 0)*b,f 0) = B (Y (b,0)))
    (hAnalytic : AnalyticAt ℝ (fun b => Y (b,0)) 0) :
    let γ := fun b => Y (b,0)
    AnalyticAt ℝ γ 0 ∧ deriv γ 0 ≠ 0 ∧
      ∀ᶠ b : ℝ in 𝓝 0, B (γ b) = ((3/2 : ℝ)*b) • deriv γ b := by
  intro γ
  have hLine : Tendsto (fun b : ℝ => (b,(0 : ℝ))) (𝓝 0) (𝓝 ((0,0) : Plane)) :=
    (continuous_id.prodMk continuous_const).continuousAt
  have hYNear := hLine.eventually (hY.eventually (by norm_num))
  have hDer (b : ℝ) (hb : ContDiffAt ℝ 2 Y (b,0)) :
      deriv γ b = fderiv ℝ Y (b,0) xBasis := by
    have h := ((hb.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt b
      ((hasFDerivAt_prodMk_left (𝕜 := ℝ) b (0 : ℝ)).hasDerivAt)).deriv
    exact h
  refine ⟨hAnalytic,?_,?_⟩
  · rw [hDer 0 hY]
    intro hZero
    have hDet := determinant_entries (fderiv ℝ Y ((0,0) : Plane))
    rw [hZero,hArea] at hDet
    simp at hDet
  · filter_upwards [hTransport,hYNear] with b hb hYb
    rw [hf₀,hDf₀,sub_zero] at hb
    rw [← hb,hDer b hYb,← map_smul]
    congr 1
    simp [xBasis,Prod.smul_def]

/-- The invariant inlet fiber has the actual analytic Dirichlet stream trace
needed in the elliptic boundary continuation step. -/
theorem physical_inlet_wall_stream_trace
    {ψ : Scalar} {γ : ℝ → Plane}
    (hγ : AnalyticAt ℝ γ 0)
    (hSmooth : ∀ᶠ b in 𝓝 0, DifferentiableAt ℝ (stream ψ) (γ b))
    (hInv : ∀ᶠ b : ℝ in 𝓝 0,
      physicalAreaDrift ψ (γ b) = ((3/2 : ℝ)*b) • deriv γ b) :
    AnalyticAt ℝ (fun b => stream ψ (γ b)) 0 := by
  apply invariant_wall_stream_trace_analytic hγ hSmooth
  filter_upwards [hInv] with b hb
  change planeDet (physicalAreaDrift ψ (γ b)) (deriv γ b) = 0
  rw [hb]
  simp [planeDet,Prod.smul_def]
  ring

/-- Nonzero incoming center drift rules out every physical stationary point
in that part of the normalized chart. -/
theorem inlet_no_stationary_at_nonzero_center_speed
    {Y B : Plane → Plane} {f : ℝ → ℝ} {p : Plane} (hf : f p.2 ≠ 0)
    (hArea : (fderiv ℝ Y p).det = 1)
    (hTransport : fderiv ℝ Y p ((3/2-deriv f p.2)*p.1,f p.2) = B (Y p)) :
    B (Y p) ≠ 0 := by
  intro hZero
  have hDet := planeDet_map (fderiv ℝ Y p) xBasis
    (((3/2-deriv f p.2)*p.1,f p.2) : Plane)
  rw [hArea,hTransport,hZero] at hDet
  apply hf
  simpa [planeDet,xBasis] using hDet.symm

/-- A smooth change of plane coordinates which fixes the wall and has positive
normal derivative maps the right side to the incoming side near the wall. -/
theorem second_positive_on_right_of_wall
    {H : Plane → Plane} (hH : ContDiffAt ℝ 1 H (0,0))
    (hWall : ∀ᶠ y : ℝ in 𝓝 0, (H (0,y)).2 = 0)
    (hNormal : 0 < (fderiv ℝ H (0,0) xBasis).2) :
    ∀ᶠ p in 𝓝[{q : Plane | 0 < q.1}] ((0,0) : Plane), 0 < (H p).2 := by
  let L := ContinuousLinearMap.snd ℝ ℝ ℝ
  have hDf := hH.continuousAt_fderiv (by norm_num)
  have hD₁ : ContinuousAt (fun p : Plane => (fderiv ℝ H p xBasis).2) (0,0) :=
    L.continuous.continuousAt.comp
      ((ContinuousLinearMap.apply ℝ Plane xBasis).continuous.continuousAt.comp hDf)
  have hNear := (hH.eventually (by norm_num)).and (continuousAt_const.eventually_lt hD₁ hNormal)
  obtain ⟨r,hr,hBall⟩ := Metric.mem_nhds_iff.mp hNear
  obtain ⟨s,hs,hAxis⟩ := Metric.mem_nhds_iff.mp hWall
  let d := min r s
  have hd : 0 < d := lt_min hr hs
  have hNball : ∀ᶠ p in 𝓝[{q : Plane | 0 < q.1}] ((0,0) : Plane),
      p ∈ ball ((0,0) : Plane) d :=
    mem_nhdsWithin_of_mem_nhds (ball_mem_nhds _ hd)
  filter_upwards [hNball,eventually_mem_nhdsWithin] with p hp hp₁
  have hpNorm : |p.1| < d ∧ |p.2| < d := by
    change max (dist p.1 0) (dist p.2 0) < d at hp
    simpa only [Real.dist_eq,sub_zero,max_lt_iff] using hp
  have hY : p.2 ∈ ball (0 : ℝ) s := by
    change dist p.2 0 < s
    simpa only [Real.dist_eq,sub_zero] using hpNorm.2.trans_le (min_le_right r s)
  have hOpen : ∀ x ∈ Ioo (-d) d, (x,p.2) ∈ ball ((0,0) : Plane) r := by
    intro x hx
    change max (dist x 0) (dist p.2 0) < r
    have hDist : |x| < d := abs_lt.mpr hx
    rw [max_lt_iff,Real.dist_eq,Real.dist_eq,sub_zero,sub_zero]
    exact ⟨hDist.trans_le (min_le_left r s),hpNorm.2.trans_le (min_le_left r s)⟩
  let g : ℝ → ℝ := fun x => (H (x,p.2)).2
  have hDer (x : ℝ) (hx : x ∈ Ioo (-d) d) :
      HasDerivAt g (fderiv ℝ H (x,p.2) xBasis).2 x := by
    have hC : ContDiffAt ℝ 1 H (x,p.2) := (hBall (hOpen x hx)).1
    have hLine : HasDerivAt (fun z : ℝ => (z,p.2)) xBasis x :=
      (hasFDerivAt_prodMk_left (𝕜 := ℝ) x p.2).hasDerivAt
    have hD := (hC.differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt x hLine
    have h := L.hasFDerivAt.comp_hasDerivAt x hD
    exact h
  have hInc : StrictMonoOn g (Ioo (-d) d) := by
    apply strictMonoOn_of_deriv_pos (convex_Ioo _ _)
      (fun x hx => (hDer x hx).continuousAt.continuousWithinAt)
    intro x hx
    have hx' : x ∈ Ioo (-d) d := interior_subset hx
    rw [(hDer x hx').deriv]
    exact (hBall (hOpen x hx')).2
  have h0 : (0 : ℝ) ∈ Ioo (-d) d := ⟨neg_lt_zero.mpr hd,hd⟩
  have hp₁' : p.1 ∈ Ioo (-d) d := abs_lt.mp hpNorm.1
  have hlt := hInc h0 hp₁' (show 0 < p.1 from hp₁)
  have hG₀ : g 0 = 0 := hAxis hY
  rw [hG₀] at hlt
  exact hlt

end

end CriticalEuler.InletAnalyticWall

#print axioms CriticalEuler.InletAnalyticWall.inlet_analytic_fiber_is_invariant
#print axioms CriticalEuler.InletAnalyticWall.physical_inlet_wall_stream_trace
#print axioms CriticalEuler.InletAnalyticWall.inlet_no_stationary_at_nonzero_center_speed
#print axioms CriticalEuler.InletAnalyticWall.second_positive_on_right_of_wall
