import PhysicalDirichletCoordinates
import DirichletBoundaryAnalytic

/-! One-sided real analytic extension of the true physical stream at a stationary analytic wall. -/

open Filter Set Function Complex Laplacian
open scoped Topology ContDiff

namespace CriticalEuler.PhysicalDirichletAnalytic

open Flow VacuumSchrodingerGauge VacuumWallConformal PhysicalDirichletCoordinates
open DirichletBoundaryAnalytic OffAxisChartEquations

noncomputable section

set_option backward.isDefEq.respectTransparency false

private theorem potential_analytic {F : ℂ → ℂ} {z : ℂ}
    (hF : AnalyticAt ℂ F z) (hPos : 0 < (F z).re) :
    AnalyticAt ℝ (fun w => normSq (deriv F w) * (3/(4*(F w).re^2))) z := by
  have hF' : AnalyticAt ℝ F z := hF.restrictScalars
  have hDF : AnalyticAt ℝ (deriv F) z := hF.deriv.restrictScalars
  have hRF : AnalyticAt ℝ (fun w => (F w).re) z :=
    (Complex.reCLM.analyticAt _).comp hF'
  have hR : AnalyticAt ℝ (fun w => (deriv F w).re) z :=
    (Complex.reCLM.analyticAt _).comp hDF
  have hI : AnalyticAt ℝ (fun w => (deriv F w).im) z :=
    (Complex.imCLM.analyticAt _).comp hDF
  have hSq : AnalyticAt ℝ (fun w => normSq (deriv F w)) z := by
    have hEq : (fun w => normSq (deriv F w)) =
        (fun w => (deriv F w).re ^ 2 + (deriv F w).im ^ 2) := by
      funext w; rw [Complex.normSq_apply]; ring
    rw [hEq]
    exact (hR.pow 2).add (hI.pow 2)
  have hDen : AnalyticAt ℝ (fun w => 4*(F w).re^2) z := analyticAt_const.mul (hRF.pow 2)
  exact hSq.mul (analyticAt_const.div hDen (mul_ne_zero (by norm_num : (4 : ℝ) ≠ 0) (pow_ne_zero 2 hPos.ne')))

set_option maxHeartbeats 2000000 in
/-- With the actual vacuum PDE and analytic Dirichlet trace, the physical
stream has an analytic continuation across the regular chart wall, agreeing
on an open neighborhood of every sufficiently near point on the vacuum side. -/
theorem physical_stream_analytic_extension_centered
    {ψ : Scalar} {Y : Plane → Plane} {Ω : Set Plane} {e : ℝ} (he : e*e = 1)
    (hY : ContDiffAt ℝ 2 Y (0,0)) (hArea : (fderiv ℝ Y (0,0)).det = 1)
    (hPos : 0 < (Y (0,0)).1) (hγ : AnalyticAt ℝ (fun t => Y (t,0)) 0)
    (hTrace : AnalyticAt ℝ (fun t => stream ψ (Y (t,0))) 0)
    (hΩ : IsOpen Ω) (hΩ₀ : physical (Y (0,0)) ∈ Ω) (hψ : ContDiffOn ℝ ∞ ψ Ω)
    (hVac : ∀ᶠ p : Plane in 𝓝 (0,0), 0 < e*p.2 →
      axisymmetricLaplacian ψ (physical (Y p)) = 0) :
    ∃ Pext : Scalar, AnalyticAt ℝ Pext (Y (0,0)) ∧
      ∀ᶠ p : Plane in 𝓝 (0,0), 0 < e*p.2 → stream ψ =ᶠ[𝓝 (Y p)] Pext := by
  obtain ⟨F,E,g,hF,hE,hF₀,hE₀,hFE,hg,hAxis,hSign,hVacF⟩ :=
    oriented_vacuum_wall_coordinate he hY hArea hPos hγ hTrace hVac
  let q₀ := Y (0,0)
  let D : Plane → Plane := ξ ∘ E ∘ ξ.symm ∘ physical
  let H : Plane → Plane := ξ ∘ F ∘ ξ.symm
  let uC : ℂ → ℝ := vacuumGauge ψ ∘ ξ ∘ F - g
  let VC : ℂ → ℝ := fun z => normSq (deriv F z)*(3/(4*(F z).re^2))
  let GC : ℂ → ℝ := fun z => VC z*g z - (Δ g) z
  let u : Scalar := uC ∘ ξ.symm
  let V : Scalar := VC ∘ ξ.symm
  let G : Scalar := GC ∘ ξ.symm
  have hFpos : 0 < (F 0).re := by
    rw [hF₀]
    change 0 < radius q₀.1
    exact radius_pos hPos
  have hVC : AnalyticAt ℝ VC 0 := potential_analytic hF hFpos
  have hGC : AnalyticAt ℝ GC 0 := analytic_flat_edge_source hVC hg
  have hV : AnalyticAt ℝ V 0 := by
    apply AnalyticAt.comp _ (ξ.symm.analyticAt _)
    simpa only [map_zero] using hVC
  have hG : AnalyticAt ℝ G 0 := by
    apply AnalyticAt.comp _ (ξ.symm.analyticAt _)
    simpa only [map_zero] using hGC
  have hH₀ : H 0 = physical q₀ := by
    simp only [H,Function.comp_apply,map_zero,hF₀,ξ.apply_symm_apply,q₀]
  have hH : AnalyticAt ℝ H 0 := by
    have hF' : AnalyticAt ℝ F (ξ.symm (0 : Plane)) := by
      simpa only [map_zero] using hF.restrictScalars (𝕜 := ℝ)
    exact (ξ.analyticAt _).comp (hF'.comp (ξ.symm.analyticAt 0))
  have hξT : Tendsto ξ.symm (𝓝 (0 : Plane)) (𝓝 (0 : ℂ)) := by
    simpa only [ContinuousAt,map_zero] using (ξ.symm.continuous.continuousAt (x := (0 : Plane)))
  have hFnear : ∀ᶠ p : Plane in 𝓝 0, AnalyticAt ℂ F (ξ.symm p) :=
    hξT.eventually hF.eventually_analyticAt
  have hGnear : ∀ᶠ p : Plane in 𝓝 0, AnalyticAt ℝ g (ξ.symm p) :=
    hξT.eventually hg.eventually_analyticAt
  have hPosnear : ∀ᶠ p : Plane in 𝓝 0, 0 < (H p).1 :=
    continuousAt_const.eventually_lt (continuous_fst.continuousAt.comp hH.continuousAt)
      (by rw [hH₀]; exact radius_pos hPos)
  have hΩnear : ∀ᶠ p : Plane in 𝓝 0, H p ∈ Ω := by
    apply hH.continuousAt.eventually
    rw [hH₀]
    exact hΩ.mem_nhds hΩ₀
  obtain ⟨U,hUS,hU,hU0⟩ := eventually_nhds_iff.mp
    (hFnear.and (hGnear.and (hPosnear.and hΩnear)))
  have hUCond (p : Plane) (hp : p ∈ U) :
      AnalyticAt ℂ F (ξ.symm p) ∧ AnalyticAt ℝ g (ξ.symm p) ∧ 0 < (H p).1 ∧ H p ∈ Ω :=
    hUS p hp
  have hu : ContDiffOn ℝ ∞ u U := by
    intro p hp
    obtain ⟨hFp,hgp,hpPos,hpΩ⟩ := hUCond p hp
    have hFp' : AnalyticAt ℝ F (ξ.symm p) := hFp.restrictScalars
    have hHH : AnalyticAt ℝ H p := (ξ.analyticAt _).comp (hFp'.comp (ξ.symm.analyticAt _))
    have hR : AnalyticAt ℝ (radialWeight (3/2)) (H p) :=
      (analyticAt_real_power (a := 3/2) hpPos).comp analyticAt_fst
    have hψp := hψ.contDiffAt (hΩ.mem_nhds hpΩ)
    have hGauge : ContDiffAt ℝ ∞ (vacuumGauge ψ) (H p) := hR.contDiffAt.mul hψp
    exact ((hGauge.comp p hHH.contDiffAt).sub
      ((hgp.comp (ξ.symm.analyticAt p)).contDiffAt)).contDiffWithinAt
  have hTraceU : ∀ᶠ t : ℝ in 𝓝 0, u (t,0) = 0 := by
    simpa only [u,uC,Function.comp_apply,Pi.sub_apply,ξ,(show ∀ t : ℝ,
      Complex.equivRealProdCLM.symm (t,0) = (t : ℂ) from by intro t; rfl)] using hAxis
  have hPDE : ∀ᶠ p : Plane in 𝓝 0, 0 < p.2 → cartesianLaplacian u p = V p*u p+G p := by
    filter_upwards [hξT.eventually hVacF,hU.mem_nhds hU0] with p hVac hp h₂
    obtain ⟨hFp,hgp,hpPos,hpΩ⟩ := hUCond p hp
    have hψp : ContDiffAt ℝ 2 ψ (H p) :=
      (hψ.contDiffAt (hΩ.mem_nhds hpΩ)).of_le (WithTop.coe_le_coe.mpr le_top)
    have hUC : u ∘ ξ = uC := by
      funext z
      change uC (ξ.symm (ξ z)) = _
      rw [ξ.symm_apply_apply]
    have hUp : ContDiffAt ℝ 2 u (ξ (ξ.symm p)) := by
      rw [ξ.apply_symm_apply]
      exact (hu.contDiffAt (hU.mem_nhds hp)).of_le (WithTop.coe_le_coe.mpr le_top)
    have hΔ := (laplacian_realPair_eq_cartesian hUp)
    rw [hUC,ξ.apply_symm_apply] at hΔ
    rw [← hΔ]
    have hpVac : axisymmetricLaplacian ψ (ξ (F (ξ.symm p))) = 0 := hVac h₂
    exact (actual_vacuum_schrodinger_in_conformal_chart hFp hgp hpPos hψp hpVac).1
  obtain ⟨Fext,hFext,hExt⟩ := schrodinger_analytic_from_open_half hU hU0 hu hV hG hTraceU hPDE
  have hP : AnalyticAt ℝ physical q₀ := physical_area_to_radial_analyticAt hPos
  have hP0 : (ξ.symm ∘ physical) q₀ = F 0 := hF₀.symm
  have hD0 : D q₀ = 0 := by
    change ξ (E ((ξ.symm ∘ physical) q₀)) = _
    rw [hP0,hE₀,map_zero]
  have hDA : AnalyticAt ℝ D q₀ := by
    have hEA : AnalyticAt ℝ E ((ξ.symm ∘ physical) q₀) := by
      rw [hP0]
      exact hE.restrictScalars
    exact (ξ.analyticAt _).comp (hEA.comp ((ξ.symm.analyticAt _).comp hP))
  let R : Scalar := fun q => Real.sqrt (physical q).1
  let Pext : Scalar := R * (Fext ∘ D + g ∘ ξ.symm ∘ D)
  have hSqrt : AnalyticAt ℝ R q₀ := by
    have hr : AnalyticAt ℝ (fun t : ℝ => Real.sqrt t) (physical q₀).1 := by
      have hEq : (fun t : ℝ => Real.sqrt t) = (fun t : ℝ => t ^ (1 / 2 : ℝ)) := by
        funext t; exact Real.sqrt_eq_rpow t
      rw [hEq]
      change AnalyticAt ℝ (fun t : ℝ => t ^ (1 / 2 : ℝ)) (radius (Y (0, 0)).1)
      exact analyticAt_real_power (a := 1/2) (radius_pos hPos)
    have hRad : AnalyticAt ℝ (fun q : Plane => (physical q).1) q₀ :=
      (analyticAt_fst (p := physical q₀)).comp (f := physical) hP
    exact hr.comp (f := fun q : Plane => (physical q).1) hRad
  have hExtA : AnalyticAt ℝ (Fext ∘ D) q₀ := by
    apply AnalyticAt.comp _ hDA
    rwa [hD0]
  have hgD : AnalyticAt ℝ (g ∘ ξ.symm ∘ D) q₀ := by
    apply AnalyticAt.comp _ ((ξ.symm.analyticAt _).comp hDA)
    simpa only [Function.comp_apply,hD0,map_zero] using hg
  have hAnalytic : AnalyticAt ℝ Pext q₀ := hSqrt.mul (hExtA.add hgD)
  refine ⟨Pext,hAnalytic,?_⟩
  have hDT : Tendsto D (𝓝 q₀) (𝓝 0) := by
    have h := hDA.continuousAt
    rwa [ContinuousAt,hD0] at h
  have hPhysT : Tendsto (ξ.symm ∘ physical) (𝓝 q₀) (𝓝 (F 0)) := by
    rw [← hP0]
    exact ξ.symm.continuous.continuousAt.comp hP.continuousAt
  have hNearEq : ∀ᶠ q : Plane in 𝓝 q₀, 0 < (D q).2 → stream ψ q = Pext q := by
    have hPos' := continuousAt_const.eventually_lt continuous_fst.continuousAt hPos
    filter_upwards [hDT.eventually hExt,hFE.comp_tendsto hPhysT,hPos'] with q hf hInv hq hqD
    have hFq := hf hqD.le
    have hK : H (D q) = physical q := by
      change ξ (F (ξ.symm (ξ (E ((ξ.symm ∘ physical) q))))) = _
      rw [ξ.symm_apply_apply]
      change F (E ((ξ.symm ∘ physical) q)) = (ξ.symm ∘ physical) q at hInv
      rw [hInv]
      exact ξ.apply_symm_apply _
    have hQ : Fext (D q) + g (ξ.symm (D q)) = vacuumGauge ψ (physical q) := by
      rw [hFq]
      change vacuumGauge ψ (H (D q)) - _ + _ = _
      rw [hK,sub_add_cancel]
    have hGauge := stream_eq_sqrt_mul_vacuumGauge (psi := ψ) (p := physical q) (radius_pos hq)
    change stream ψ (areaFromRadial (physical q)) =
      Real.sqrt (physical q).1*vacuumGauge ψ (physical q) at hGauge
    rw [areaFromRadial_physical hq] at hGauge
    change stream ψ q = Real.sqrt (physical q).1 * (Fext (D q)+g (ξ.symm (D q)))
    rw [hQ]
    exact hGauge
  have hYt : Tendsto Y (𝓝 ((0,0) : Plane)) (𝓝 q₀) := hY.continuousAt
  have hN : ∀ᶠ q : Plane in 𝓝 q₀, ∀ᶠ v : Plane in 𝓝 q,
      0 < (D v).2 → stream ψ v = Pext v := hNearEq.eventually_nhds
  filter_upwards [hYt.eventually hN, hYt.eventually hDA.eventually_analyticAt, hSign]
    with p hNear hDp hp hp₀
  have hpD : 0 < (D (Y p)).2 := hp.mpr hp₀
  have hDpos := continuousAt_const.eventually_lt
    (continuous_snd.continuousAt.comp hDp.continuousAt) hpD
  filter_upwards [hNear,hDpos] with q hq hqD
  exact hq hqD

end

end CriticalEuler.PhysicalDirichletAnalytic

#print axioms CriticalEuler.PhysicalDirichletAnalytic.physical_stream_analytic_extension_centered
