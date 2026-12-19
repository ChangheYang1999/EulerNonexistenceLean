import DirichletWallSide
import VacuumWallConformal

/-! Actual signed conformal coordinates for a vacuum side of the stationary wall. -/

open Filter Set Function Complex
open scoped Topology ContDiff

namespace CriticalEuler.PhysicalDirichletCoordinates

open Flow VacuumSchrodingerGauge VacuumWallConformal DirichletWallSide

noncomputable section

set_option backward.isDefEq.respectTransparency false

abbrev ξ : ℂ ≃L[ℝ] Plane := Complex.equivRealProdCLM

/-- The inverse of positive area coordinates in radial variables. -/
def areaFromRadial (p : Plane) : Plane := (p.1^2/2,p.2)

theorem areaFromRadial_analyticAt (p : Plane) : AnalyticAt ℝ areaFromRadial p := by
  have h : AnalyticAt ℝ (fun q : Plane => q.1^2/2) p :=
    (analyticAt_fst.pow 2).div analyticAt_const (by exact two_ne_zero)
  exact h.prod analyticAt_snd

theorem areaFromRadial_physical {p : Plane} (hp : 0 < p.1) :
    areaFromRadial (physical p) = p := by
  apply Prod.ext
  · change radius p.1^2/2 = p.1
    rw [radius_sq hp]
    ring
  · rfl

/-- On the required side of an actual smooth area chart, the vacuum PDE
passes to the upper half of a regular holomorphic coordinate. -/
theorem oriented_vacuum_wall_coordinate
    {ψ : Scalar} {Y : Plane → Plane} {e : ℝ} (he : e*e = 1)
    (hY : ContDiffAt ℝ 2 Y (0,0)) (hArea : (fderiv ℝ Y (0,0)).det = 1)
    (hPos : 0 < (Y (0,0)).1) (hγ : AnalyticAt ℝ (fun t => Y (t,0)) 0)
    (hTrace : AnalyticAt ℝ (fun t => stream ψ (Y (t,0))) 0)
    (hVac : ∀ᶠ p : Plane in 𝓝 (0,0), 0 < e*p.2 →
      axisymmetricLaplacian ψ (physical (Y p)) = 0) :
    ∃ F E : ℂ → ℂ, ∃ g : ℂ → ℝ,
      AnalyticAt ℂ F 0 ∧ AnalyticAt ℂ E (F 0) ∧ (F 0 = ξ.symm (physical (Y (0,0)))) ∧
      E (F 0) = 0 ∧ (F ∘ E =ᶠ[𝓝 (F 0)] id) ∧ AnalyticAt ℝ g 0 ∧
      (∀ᶠ t : ℝ in 𝓝 0, vacuumGauge ψ (ξ (F (t : ℂ))) - g (t : ℂ) = 0) ∧
      (∀ᶠ p : Plane in 𝓝 (0,0), 0 < (E (ξ.symm (physical (Y p)))).im ↔ 0 < e*p.2) ∧
      (∀ᶠ z : ℂ in 𝓝 0, 0 < z.im → axisymmetricLaplacian ψ (ξ (F z)) = 0) := by
  let p₀ : Plane := (0,0)
  let γ : ℝ → Plane := fun t => Y (t,0)
  let P : Plane → ℂ := ξ.symm ∘ physical
  have hP : AnalyticAt ℝ P (Y p₀) :=
    (ξ.symm.analyticAt _).comp (physical_area_to_radial_analyticAt hPos)
  obtain ⟨A,hA⟩ := chart_linear_equiv hY hArea
  have hLine : HasDerivAt (fun t : ℝ => (t,(0 : ℝ))) xBasis 0 :=
    (hasFDerivAt_prodMk_left (𝕜 := ℝ) (0 : ℝ) (0 : ℝ)).hasDerivAt
  have hγD : HasDerivAt γ (A xBasis) 0 :=
    hA.hasFDerivAt.comp_hasDerivAt (f := fun t : ℝ => (t,(0 : ℝ))) 0 hLine
  have hAx : A xBasis ≠ 0 := by
    intro hx
    have h := A.injective (hx.trans A.map_zero.symm)
    exact one_ne_zero (congrArg Prod.fst h)
  have hΓ : AnalyticAt ℝ (physical ∘ γ) 0 :=
    (physical_area_to_radial_analyticAt (p := γ 0) hPos).comp (f := γ) hγ
  have hGleft : areaFromRadial ∘ (physical ∘ γ) =ᶠ[𝓝 0] γ := by
    have hc := continuousAt_const.eventually_lt
      (continuous_fst.continuousAt.comp hγ.continuousAt) hPos
    filter_upwards [hc] with t ht
    exact areaFromRadial_physical ht
  have hReg : deriv (physical ∘ γ) 0 ≠ 0 := by
    intro hZero
    have hD := (areaFromRadial_analyticAt ((physical ∘ γ) 0)).differentiableAt.hasFDerivAt
      |>.comp_hasDerivAt 0 hΓ.differentiableAt.hasDerivAt
    have hx := hD.unique (hγD.congr_of_eventuallyEq hGleft)
    rw [hZero, map_zero] at hx
    exact hAx hx.symm
  obtain ⟨F,E,g,hF,_,hE,hL,hR,hg,hAxis,hZero⟩ :=
    vacuum_wall_zero_dirichlet_reduction hγ hReg hPos hTrace
  have hF₀ : F 0 = P (Y p₀) := by
    have H : (fun t : ℝ => ξ (F (t : ℂ))) =ᶠ[𝓝 0] (physical ∘ γ) := hAxis
    apply ξ.injective
    simpa only [P, γ, p₀, Complex.ofReal_zero, Function.comp_apply, ξ.apply_symm_apply] using H.eq_of_nhds
  have hE₀ : E (F 0) = 0 := hL.eq_of_nhds
  let B := hY.localInverse hA.hasFDerivAt (by norm_num : (2 : WithTop ℕ∞) ≠ 0)
  have hB : ContDiffAt ℝ 2 B (Y p₀) := hY.to_localInverse hA.hasFDerivAt (by norm_num)
  have hBY : B ∘ Y =ᶠ[𝓝 p₀] id := hA.eventually_left_inverse
  let T : Plane → Plane := ξ ∘ E ∘ P ∘ Y
  let R : Plane → Plane := B ∘ areaFromRadial ∘ ξ ∘ F ∘ ξ.symm
  have hT₀ : T p₀ = 0 := by
    change ξ (E (P (Y p₀))) = 0
    rw [← hF₀,hE₀,map_zero]
  have hTD : ContDiffAt ℝ 2 T p₀ := by
    have hE' : AnalyticAt ℝ E (P (Y p₀)) := by rw [← hF₀]; exact hE.restrictScalars
    have hT₁ : ContDiffAt ℝ 2 (E ∘ P ∘ Y) p₀ :=
      hE'.contDiffAt.comp p₀ (hP.contDiffAt.comp p₀ hY)
    exact ξ.contDiff.contDiffAt.comp p₀ hT₁
  have hR₀ : (areaFromRadial ∘ ξ ∘ F ∘ ξ.symm) (T p₀) = Y p₀ := by
    rw [hT₀]
    simp only [Function.comp_apply,map_zero,hF₀]
    change areaFromRadial (ξ (ξ.symm (physical (Y p₀)) )) = _
    rw [ξ.apply_symm_apply]
    exact areaFromRadial_physical hPos
  have hRD : ContDiffAt ℝ 2 R (T p₀) := by
    have hJ : AnalyticAt ℝ (areaFromRadial ∘ ξ ∘ F ∘ ξ.symm) (T p₀) := by
      rw [hT₀]
      have hF' : AnalyticAt ℝ F (ξ.symm (0 : Plane)) := by simpa only [map_zero] using hF.restrictScalars (𝕜 := ℝ)
      exact (areaFromRadial_analyticAt _).comp
        ((ξ.analyticAt _).comp (hF'.comp (ξ.symm.analyticAt _)))
    exact (hR₀.symm ▸ hB).comp (T p₀) hJ.contDiffAt
  have hPT : Tendsto (P ∘ Y) (𝓝 p₀) (𝓝 (F 0)) := by
    rw [hF₀]
    exact hP.continuousAt.comp hY.continuousAt
  have hRT : R ∘ T =ᶠ[𝓝 p₀] id := by
    have hYpos := continuousAt_const.eventually_lt
      (continuous_fst.continuousAt.comp hY.continuousAt) hPos
    filter_upwards [hR.comp_tendsto hPT,hBY,hYpos] with p hp hBp hpPos
    change B (areaFromRadial (ξ (F (ξ.symm (ξ (E (P (Y p)))))))) = p
    rw [ξ.symm_apply_apply]
    change F (E (P (Y p))) = P (Y p) at hp
    rw [hp]
    change B (areaFromRadial (ξ (ξ.symm (physical (Y p))))) = p
    rw [ξ.apply_symm_apply,areaFromRadial_physical hpPos]
    exact hBp
  have hTreal : ∀ᶠ t : ℝ in 𝓝 0, T (t,0) = (t,0) := by
    filter_upwards [hAxis, hL.comp_tendsto Complex.continuous_ofReal.continuousAt] with t hΓt hLt
    have h : F (t : ℂ) = P (Y (t,0)) := by
      apply ξ.injective
      change ξ (F (t : ℂ)) = ξ (ξ.symm (physical (Y (t,0))))
      rwa [ξ.apply_symm_apply]
    change ξ (E (P (Y (t,0)))) = (t,0)
    rw [← h]
    change E (F (t : ℂ)) = (t : ℂ) at hLt
    rw [hLt]
    rfl
  obtain ⟨_,hTm,ε,hε,hSides⟩ := straight_wall_coordinate_sides hTD hRD hRT hTreal he
  have hNearVac : ∀ᶠ q : Plane in 𝓝 0, 0 < ε*q.2 →
      axisymmetricLaplacian ψ (ξ (F (ξ.symm q))) = 0 := by
    change ∀ᶠ q : Plane in 𝓝 ((0,0) : Plane), 0 < ε*q.2 →
      axisymmetricLaplacian ψ (ξ (F (ξ.symm q))) = 0
    rw [← hTm]
    change ∀ᶠ p : Plane in 𝓝 p₀, 0 < ε*(T p).2 →
      axisymmetricLaplacian ψ (ξ (F (ξ.symm (T p)))) = 0
    filter_upwards [hVac,hSides,hR.comp_tendsto hPT] with p hp hs hr hs₀
    change F (E (P (Y p))) = P (Y p) at hr
    change axisymmetricLaplacian ψ (ξ (F (ξ.symm (ξ (E (P (Y p))))))) = 0
    rw [ξ.symm_apply_apply,hr]
    change axisymmetricLaplacian ψ (ξ (ξ.symm (physical (Y p)))) = 0
    rw [ξ.apply_symm_apply]
    exact hp (hs.mp hs₀)
  let S : ℂ → ℂ := fun z => (ε : ℂ)*z
  have hS₀ : S 0 = 0 := mul_zero _
  have hSS (z : ℂ) : S (S z) = z := by
    have hC : (ε : ℂ)*(ε : ℂ) = 1 := by exact_mod_cast hε
    change (ε : ℂ)*((ε : ℂ)*z) = z
    rw [← mul_assoc,hC,one_mul]
  have hSA (z : ℂ) : AnalyticAt ℂ S z :=
    analyticAt_const.mul analyticAt_id
  let F' := F ∘ S
  let E' := S ∘ E
  let g' := g ∘ S
  have hF'₀ : F' 0 = F 0 := by simp only [F',Function.comp_apply,hS₀]
  have hF' : AnalyticAt ℂ F' 0 := (hS₀.symm ▸ hF).comp (hSA 0)
  have hE' : AnalyticAt ℂ E' (F' 0) := by
    rw [hF'₀]
    exact (hSA _).comp hE
  have hg' : AnalyticAt ℝ g' 0 := (hS₀.symm ▸ hg).comp ((hSA 0).restrictScalars (𝕜 := ℝ))
  have hSide' (z : ℂ) : (S z).im = ε*z.im := by simp [S,Complex.mul_im]
  refine ⟨F',E',g',hF',hE',hF'₀.trans hF₀,?_,?_,hg',?_,?_,?_⟩
  · rw [hF'₀]
    change S (E (F 0)) = 0
    rw [hE₀,hS₀]
  · rw [hF'₀]
    filter_upwards [hR] with z hz
    change F (S (S (E z))) = z
    rwa [hSS]
  · have hReal : Tendsto (fun t : ℝ => ε*t) (𝓝 0) (𝓝 0) := by
      have H : ContinuousAt (fun t : ℝ => ε*t) 0 := continuous_const.mul continuous_id |>.continuousAt
      simpa only [ContinuousAt,mul_zero] using H
    filter_upwards [hReal.eventually hZero] with t ht
    change vacuumGauge ψ (ξ (F (S (t : ℂ)))) - g (S (t : ℂ)) = 0
    simpa only [S,Complex.ofReal_mul] using ht
  · filter_upwards [hSides] with p hp
    change 0 < (S (E (P (Y p)))).im ↔ _
    rw [hSide']
    exact hp
  · have hST : Tendsto (ξ ∘ S) (𝓝 0) (𝓝 0) := by
      have H := ξ.continuous.continuousAt.comp ((hSA 0).continuousAt)
      simpa only [ContinuousAt,Function.comp_apply,hS₀,map_zero] using H
    filter_upwards [hST.eventually hNearVac] with z hz hz₀
    change _ = 0
    have hSign : 0 < ε*(ξ (S z)).2 := by
      change 0 < ε*(S z).im
      rw [hSide',← mul_assoc,hε,one_mul]
      exact hz₀
    simpa only [F', Function.comp_apply, ξ.symm_apply_apply] using hz hSign

end

end CriticalEuler.PhysicalDirichletCoordinates

#print axioms CriticalEuler.PhysicalDirichletCoordinates.oriented_vacuum_wall_coordinate
