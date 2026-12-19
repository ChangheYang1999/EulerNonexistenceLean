import PhysicalDirichletAnalytic
import StationaryWallRecenter

/-! The physical analytic Dirichlet comparison on the actual chart fiber. -/

open Filter Set Function
open scoped ContDiff Topology

namespace CriticalEuler.VacuumWallDirichletComparison

open Flow StationaryWallRecenter PhysicalDirichletCoordinates PhysicalDirichletAnalytic
open OffAxisChartEquations

noncomputable section

theorem physical_areaFromRadial {p : Plane} (hp : 0 < p.1) :
    physical (areaFromRadial p) = p := by
  apply Prod.ext
  · change Real.sqrt (2*(p.1^2/2)) = p.1
    rw [show 2*(p.1^2/2) = p.1^2 by ring,Real.sqrt_sq hp.le]
  · rfl

/-- The open physical region corresponding to an off-axis area region
inherits the actual ambient smoothness of the stream profile. -/
theorem physical_profile_region {ψ : Scalar} {W : Set Plane}
    (hW : IsOpen W) (hψ : ∀ q ∈ W, 0 < q.1 ∧ ContDiffAt ℝ ∞ ψ (physical q)) :
    ∃ Ω : Set Plane, IsOpen Ω ∧ MapsTo physical W Ω ∧ ContDiffOn ℝ ∞ ψ Ω := by
  let Ω := areaFromRadial ⁻¹' W ∩ {p : Plane | 0 < p.1}
  have hA : Continuous areaFromRadial := by
    unfold areaFromRadial
    exact ((continuous_fst.pow 2).div_const 2).prodMk continuous_snd
  refine ⟨Ω,(hW.preimage hA).inter (isOpen_lt continuous_const continuous_fst),?_,?_⟩
  · intro q hq
    have hPos := (hψ q hq).1
    exact ⟨by change areaFromRadial (physical q) ∈ W; rwa [areaFromRadial_physical hPos],
      radius_pos hPos⟩
  · intro p hp
    have hpw : areaFromRadial p ∈ W := hp.1
    have hpp : 0 < p.1 := hp.2
    have h := (hψ _ hpw).2
    rw [physical_areaFromRadial hpp] at h
    exact h.contDiffWithinAt

/-- The analytic Dirichlet comparison on a signed stationary-chart side,
with the vacuum supplied by the actual Poisson equation and zero vorticity. -/
theorem physical_vacuum_wall_stream_comparison
    {ψ omega : Scalar} {Y : Plane → Plane} {W : Set Plane} {a e : ℝ} (he : e*e = 1)
    (hY : ContDiffAt ℝ 2 Y (0,a)) (hArea : (fderiv ℝ Y (0,a)).det = 1)
    (hW : IsOpen W) (hYW : Y (0,a) ∈ W)
    (hψ : ∀ q ∈ W, 0 < q.1 ∧ ContDiffAt ℝ ∞ ψ (physical q))
    (hPoisson : ∀ q ∈ W, -axisymmetricLaplacian ψ (physical q) = area omega q)
    (hγ : AnalyticAt ℝ (fun t => Y (t,a)) 0)
    (hTrace : AnalyticAt ℝ (fun t => stream ψ (Y (t,a))) 0)
    (hZero : ∀ᶠ p in 𝓝[fiberSide a e] ((0,a) : Plane), area omega (Y p) = 0) :
    ∃ Pext : Scalar, AnalyticAt ℝ Pext (Y (0,a)) ∧
      ∀ᶠ p in 𝓝[fiberSide a e] ((0,a) : Plane), stream ψ =ᶠ[𝓝 (Y p)] Pext := by
  let p₀ : Plane := (0,a)
  let X : Plane → Plane := fun p => Y (p+p₀)
  let L : Plane → Plane := fun p => p+p₀
  let M : Plane → Plane := fun p => p-p₀
  have hL : ContDiffAt ℝ 2 L (0,0) := contDiffAt_id.add contDiffAt_const
  have hL₀ : L (0,0) = p₀ := zero_add _
  have hLT : Tendsto L (𝓝 ((0,0) : Plane)) (𝓝 p₀) := by
    rw [← hL₀]
    exact hL.continuousAt
  have hY' : ContDiffAt ℝ 2 Y (L (0,0)) := by rw [hL₀]; exact hY
  have hX : ContDiffAt ℝ 2 X (0,0) := hY'.comp (0,0) hL
  have hX₀ : X (0,0) = Y p₀ := congrArg Y hL₀
  have hLD : HasFDerivAt L (ContinuousLinearMap.id ℝ Plane) (0,0) :=
    (hasFDerivAt_id ((0,0) : Plane)).add_const p₀
  have hXD : fderiv ℝ X (0,0) = fderiv ℝ Y p₀ := by
    have hd : HasFDerivAt Y (fderiv ℝ Y p₀) (L (0,0)) :=
      hL₀.symm ▸ (hY.differentiableAt (by norm_num)).hasFDerivAt
    change fderiv ℝ (Y ∘ L) (0,0) = _
    rw [(hd.comp (0,0) hLD).fderiv,ContinuousLinearMap.comp_id]
  have hXD' : (fderiv ℝ X (0,0)).det = 1 := hXD.symm ▸ hArea
  have hXγ (t : ℝ) : X (t,0) = Y (t,a) := by simp [X,p₀,Prod.add_def]
  have hXA : AnalyticAt ℝ (fun t => X (t,0)) 0 := by simpa only [hXγ] using hγ
  have hXT : AnalyticAt ℝ (fun t => stream ψ (X (t,0))) 0 := by
    simpa only [hXγ] using hTrace
  obtain ⟨Ω,hΩ,hΩM,hψΩ⟩ := physical_profile_region hW hψ
  have hWnear : ∀ᶠ p : Plane in 𝓝 p₀, Y p ∈ W := hY.continuousAt.eventually (hW.mem_nhds hYW)
  have hVac : ∀ᶠ p : Plane in 𝓝 p₀, p ∈ fiberSide a e →
      axisymmetricLaplacian ψ (physical (Y p)) = 0 := by
    filter_upwards [hWnear,eventually_nhdsWithin_iff.mp hZero] with p hp hz hs
    have h := hPoisson _ hp
    rw [hz hs,neg_eq_zero] at h
    exact h
  have hVacX : ∀ᶠ p : Plane in 𝓝 (0,0), 0 < e*p.2 →
      axisymmetricLaplacian ψ (physical (X p)) = 0 := by
    filter_upwards [hLT.eventually hVac] with p hp hpSide
    apply hp
    change 0 < e*((p.2+a)-a)
    rwa [add_sub_cancel_right]
  obtain ⟨P,hPA,hPE⟩ := physical_stream_analytic_extension_centered he hX hXD'
    (show 0 < (X (0,0)).1 by rw [hX₀]; exact (hψ _ hYW).1) hXA hXT hΩ
    (show physical (X (0,0)) ∈ Ω by rw [hX₀]; exact hΩM hYW) hψΩ hVacX
  refine ⟨P,by rwa [hX₀] at hPA,eventually_nhdsWithin_iff.mpr ?_⟩
  have hMT : Tendsto M (𝓝 p₀) (𝓝 ((0,0) : Plane)) := by
    have H : ContinuousAt M p₀ := continuous_id.continuousAt.sub continuousAt_const
    simpa only [ContinuousAt,M,sub_self,Prod.mk_zero_zero] using H
  filter_upwards [hMT.eventually hPE] with p hp hs
  have hs' : 0 < e*(M p).2 := hs
  have hI : X (M p) = Y p := by
    change Y ((p-p₀)+p₀) = _
    rw [sub_add_cancel]
  simpa only [hI] using hp hs'

/-- The analytic stream comparison gives an analytic comparison for the
actual area drift on the same side, by local equality of derivatives. -/
theorem physical_drift_comparison_from_stream
    {ψ P : Scalar} {Z : Plane → Plane} {p : Plane} {side : Set Plane}
    (hP : AnalyticAt ℝ P (Z p))
    (hEq : ∀ᶠ q in 𝓝[side] p, stream ψ =ᶠ[𝓝 (Z q)] P) :
    ∃ C : Plane → Plane, AnalyticAt ℝ C (Z p) ∧
      ∀ᶠ q in 𝓝[side] p, physicalAreaDrift ψ (Z q) = C (Z q) := by
  let C : Plane → Plane := fun q => (q.1-second P q,q.2/2+first P q)
  have hFan : AnalyticAt ℝ (fderiv ℝ P) (Z p) := hP.fderiv
  have hS : AnalyticAt ℝ (second P) (Z p) :=
    ((ContinuousLinearMap.apply ℝ ℝ zBasis).analyticAt _).comp hFan
  have hF : AnalyticAt ℝ (first P) (Z p) :=
    ((ContinuousLinearMap.apply ℝ ℝ xBasis).analyticAt _).comp hFan
  have hH : AnalyticAt ℝ (fun q : Plane => q.2/2) (Z p) :=
    analyticAt_snd.div analyticAt_const two_ne_zero
  refine ⟨C,(analyticAt_fst.sub hS).prod (hH.add hF),?_⟩
  filter_upwards [hEq] with q hq
  have hd := hq.fderiv_eq (𝕜 := ℝ)
  change ((Z q).1-second (stream ψ) (Z q),(Z q).2/2+first (stream ψ) (Z q)) = _
  unfold C first second
  rw [hd]

end

end CriticalEuler.VacuumWallDirichletComparison

#print axioms CriticalEuler.VacuumWallDirichletComparison.physical_vacuum_wall_stream_comparison
#print axioms CriticalEuler.VacuumWallDirichletComparison.physical_drift_comparison_from_stream
