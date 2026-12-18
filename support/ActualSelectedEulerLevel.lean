import RegularStationaryArc
import SelectedCapLevels
import PhaseDivergence
import Global
import ActualHalfDiskEnergy

/-! The actual Euler stationary foot on an arbitrary positive regular level. -/

open Set Filter Function
open scoped ContDiff Topology

namespace CriticalEuler.ActualSelectedEulerLevel

open ArcEndpoints CapLevels HalfDiskFlux LevelStationaryFoot OffAxisChartEquations
open RegularStationaryArc Phase

private theorem two_le_infinity : (2 : WithTop ENat) ≤ ∞ :=
  WithTop.coe_le_coe.mpr le_top

/-- A positive regular Sard value yields the actual smooth physical level
arc through the chosen point, with a regular stationary foot and a true
local stationary arc through that foot. -/
theorem actual_euler_regular_arc_on_disk
    {U ψ : Scalar} {L c : ℝ} (hL : 0 < L) (hc : 0 < c)
    (hU : ContDiff ℝ ∞ U) (hψ : ContDiff ℝ ∞ ψ)
    (hSwirl : ∀ p ∈ areaHalfDiskInterior L, physicalTransport ψ U (physical p) +
      (1-2*second ψ (physical p))*U (physical p) = 0)
    (hOut : StrictlyOutward ψ L)
    (hReg : ∀ p ∈ diskLevel U L c, fderiv ℝ (angularMomentumSq U) p ≠ 0)
    (hCurved : ∀ z ∈ Ioo (-L) L, angularMomentumSq U (curvedBoundary L z) = c →
      deriv (angularMomentumSq U ∘ curvedBoundary L) z ≠ 0)
    {p₁ : Plane} (hp₁ : p₁ ∈ areaHalfDiskInterior L) (hq₁ : angularMomentumSq U p₁ = c) :
    let q := angularMomentumSq U
    let a := levelFactor (drift₁ ψ) (drift₂ ψ) q
    ∃ arc : SmoothLevelArc U a L c p₁ ∞,
      arc.left < 0 ∧ 0 < arc.right ∧ physicalAreaDrift ψ (arc.curve 0) = 0 ∧
      (∀ p ∈ connectedComponentIn (diskLevel U L c) p₁, physicalAreaDrift ψ p = 0 → p = arc.curve 0) ∧
      (∃ e : OpenPartialHomeomorph Plane Plane, ∃ O : Set Plane, IsOpen O ∧ arc.curve 0 ∈ O ∧
        O ⊆ areaHalfDiskInterior L ∩ e.source ∧ (e : Plane → Plane) = (fun x => (q x,a x)) ∧
        e (arc.curve 0) = (c,0) ∧ ContDiffAt ℝ ∞ e.symm (c,0) ∧
        ∀ x ∈ O, physicalAreaDrift ψ x = 0 ↔ (e x).2 = 0) ∧
      ∀ t ∈ Icc arc.left arc.right, ∀ γ : ℝ → Plane,
        ContDiffAt ℝ ∞ γ t → γ t = arc.curve t →
        (∀ᶠ s in 𝓝 t, q (γ s) = c ∧ a (γ s) = s) →
        physicalAreaDrift ψ (arc.curve t) = ((3/2 : ℝ)*t) • deriv γ t := by
  intro q a
  let V := areaHalfDiskInterior L
  let K := diskLevel U L c
  have hUC : ContinuousOn U (physical '' areaHalfDisk L) := hU.continuous.continuousOn
  have hPos (x : Plane) (hx : x ∈ K) : 0 < x.1 := by
    have hn : 0 ≤ x.1 := hx.1.1
    by_contra! h
    have hx0 : x.1 = 0 := le_antisymm h hn
    have hh : q x = c := hx.2
    simp [q,angularMomentumSq,hx0] at hh
    linarith
  have hQ (x : Plane) (hx : 0 < x.1) : ContDiffAt ℝ ∞ q x :=
    angularMomentumSq_contDiffAt_off_axis hx hU.contDiffAt
  have hPsi (x : Plane) (hx : 0 < x.1) : ContDiffAt ℝ ∞ (physicalAreaDrift ψ) x :=
    physicalAreaDrift_contDiffAt hx hψ.contDiffAt
  have hB₁ (x : Plane) (hx : 0 < x.1) : ContDiffAt ℝ ∞ (drift₁ ψ) x := (hPsi x hx).fst
  have hB₂ (x : Plane) (hx : 0 < x.1) : ContDiffAt ℝ ∞ (drift₂ ψ) x := (hPsi x hx).snd
  have hTan (x : Plane) (hx : x ∈ V) :
      drift₁ ψ x*first q x+drift₂ ψ x*second q x = 0 :=
    angular_momentum_conserved hx.1
      (hU.differentiable (by simp) _) (hψ.differentiable (by simp) _) (hSwirl x hx)
  have hDiv (x : Plane) (hx : x ∈ V) : first (drift₁ ψ) x+second (drift₂ ψ) x = 3/2 :=
    area_divergence hx.1 (hψ.contDiffAt.of_le two_le_infinity)
  have hClosedTan (x : Plane) (hx : x ∈ K) :
      drift₁ ψ x*first q x+drift₂ ψ x*second q x = 0 := by
    let G := fun x => drift₁ ψ x*first q x+drift₂ ψ x*second q x
    have hCl : x ∈ closure V := off_axis_closure_disk_interior hx.1 (hPos x hx)
    haveI : (𝓝[V] x).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hCl
    have hxQ : ContDiffAt ℝ 2 q x := (hQ x (hPos x hx)).of_le two_le_infinity
    have hG : ContinuousAt G x :=
      ((hB₁ x (hPos x hx)).continuousAt.mul (first_smooth hxQ).continuousAt).add
      ((hB₂ x (hPos x hx)).continuousAt.mul (second_smooth hxQ).continuousAt)
    have hZero : G =ᶠ[𝓝[V] x] (fun _ => (0 : ℝ)) :=
      (eventually_mem_nhdsWithin (s := V)).mono hTan
    exact tendsto_nhds_unique hG.continuousWithinAt (tendsto_const_nhds.congr' hZero.symm)
  have hKReg (x : Plane) (hx : x ∈ K) : fderiv ℝ q x ≠ 0 := hReg x hx
  have hA (x : Plane) (hx : x ∈ K) : ContDiffAt ℝ ∞ a x :=
    smooth_factor (hQ x (hPos x hx)) (hB₁ x (hPos x hx)) (hB₂ x (hPos x hx))
      (regular_gradient_square_ne_zero (hKReg x hx))
  have hAId (x : Plane) (hx : x ∈ K) :
      fderiv ℝ a x (-second q x,first q x) = 3/2 := by
    have h := factor_determinant_up_to_curved_boundary hx.1 (hPos x hx) (fun x _ hp => hQ x hp)
      (fun x _ hp => hB₁ x hp) (fun x _ hp => hB₂ x hp) hTan hDiv
      (regular_gradient_square_ne_zero (hKReg x hx))
    rw [apply_planar_functional]
    change (-second q x)*first a x+first q x*second a x = _
    change first q x*second a x-second q x*first a x = _ at h
    linarith
  have hOut' (z : ℝ) (hz : z ∈ Ioo (-L) L) : let x := curvedBoundary L z
      0 < fderiv ℝ diskRadiusSq x (drift₁ ψ x,drift₂ ψ x) := by
    let x := curvedBoundary L z
    have hp : 0 < x.1 := curvedBoundary_first_pos hz
    have hR : radiusSquared (physical x) = L^2 := by
      change (radius x.1)^2+x.2^2 = L^2
      rw [radius_sq hp]
      dsimp [x,curvedBoundary,halfWidth]
      ring
    change 0 < fderiv ℝ diskRadiusSq x (drift₁ ψ x,drift₂ ψ x)
    rw [(diskRadiusSq_hasFDerivAt x).fderiv]
    change 0 < 2*drift₁ ψ x+(2*x.2)*drift₂ ψ x
    rw [show (2*x.2)*drift₂ ψ x = 2*x.2*drift₂ ψ x by rfl,
      area_outward_derivative hp hL (hψ.differentiable (by simp) _)]
    exact mul_pos (by positivity) (hOut _ (radius_pos hp) hR)
  have hpK : p₁ ∈ K := ⟨⟨hp₁.1.le,hp₁.2.le⟩,hq₁⟩
  obtain ⟨arc⟩ := smoothLevelArc_by_levelFactor hL hc hUC
    (fun _ _ _ => hU.contDiffAt) (fun x _ h => hB₁ x h) (fun x _ h => hB₂ x h)
    hTan hDiv hKReg (fun z hz he => hCurved z hz he.2) hpK
  let C := connectedComponentIn K p₁
  have hSub : C ⊆ K := connectedComponentIn_subset _ _
  obtain ⟨hl,hr,h0I,⟨pTrue,hTStat,hTOnly⟩⟩ := unique_stationary_foot_of_arc (by simp) arc
    (fun x hx => (hQ x (hPos x (hSub hx))).differentiableAt (by simp))
    (fun x hx => (hA x (hSub hx)).differentiableAt (by simp))
    (fun x hx => hClosedTan x (hSub hx)) (fun x hx => hKReg x (hSub hx))
    (fun x hx => hAId x (hSub hx)) hOut'
  have h0 : arc.curve 0 ∈ K := by
    apply hSub
    change arc.curve 0 ∈ connectedComponentIn (diskLevel U L c) p₁
    rw [← arc.image]
    exact mem_image_of_mem _ ⟨hl.le,hr.le⟩
  have ha0 : a (arc.curve 0) = 0 := arc.coordinate _ ⟨hl.le,hr.le⟩
  have hB0 := (factor_zero_iff_stationary (regular_gradient_square_ne_zero (hKReg _ h0))
    (hTan _ h0I)).mp ha0
  have hStat0 : physicalAreaDrift ψ (arc.curve 0) = 0 := Prod.ext hB0.1 hB0.2
  have hFoot0 : arc.curve 0 ∈ connectedComponentIn (diskLevel U L c) p₁ := by
    rw [← arc.image]
    exact mem_image_of_mem _ ⟨hl.le,hr.le⟩
  have hUnique (x : Plane) (hx : x ∈ connectedComponentIn (diskLevel U L c) p₁)
      (hStat : physicalAreaDrift ψ x = 0) : x = arc.curve 0 :=
    (hTOnly x ⟨hx,hStat⟩).trans (hTOnly _ ⟨hFoot0,hStat0⟩).symm
  refine ⟨arc,hl,hr,hStat0,hUnique,?_,?_⟩
  · obtain ⟨e,O,hO,hp,hSub,heq,he₀,hs,hS⟩ := stationary_arc_at_regular_foot
      (ActualHalfDiskEnergy.interior_open L) h0I (hQ _ h0I.1) (hB₁ _ h0I.1) (hB₂ _ h0I.1)
      hTan (hDiv _ h0I) (hKReg _ h0) hB0
    rw [show q (arc.curve 0) = c from h0.2] at he₀ hs
    exact ⟨e,O,hO,hp,hSub,heq,he₀,hs,hS⟩
  · intro t ht γ hγ hEq hP
    have htK : arc.curve t ∈ K := by
      apply hSub
      change arc.curve t ∈ connectedComponentIn (diskLevel U L c) p₁
      rw [← arc.image]
      exact mem_image_of_mem _ ht
    exact (arc_germ_velocity_and_drift (by simp) arc ht hγ hEq hP
      ((hQ _ (hPos _ htK)).differentiableAt (by simp))
      ((hA _ htK).differentiableAt (by simp)) (hClosedTan _ htK) (hKReg _ htK) (hAId _ htK)).2

/-- A positive regular Sard value yields the actual smooth physical level
arc through the chosen point, with a regular stationary foot and a true
local stationary arc through that foot. -/
theorem actual_euler_regular_arc_through_point
    {U ψ : Scalar} {L c : ℝ} (hL : 0 < L) (hc : 0 < c)
    (hU : ContDiff ℝ ∞ U) (hψ : ContDiff ℝ ∞ ψ)
    (hSwirl : ∀ p ∈ areaHalfDiskInterior L, physicalTransport ψ U (physical p) +
      (1-2*second ψ (physical p))*U (physical p) = 0)
    (hOut : StrictlyOutward ψ L)
    (hReg : ∀ p, 0 < p.1 → angularMomentumSq U p = c →
      fderiv ℝ (angularMomentumSq U) p ≠ 0)
    (hCurved : ∀ z ∈ Ioo (-L) L, angularMomentumSq U (curvedBoundary L z) = c →
      deriv (angularMomentumSq U ∘ curvedBoundary L) z ≠ 0)
    {p₁ : Plane} (hp₁ : p₁ ∈ areaHalfDiskInterior L) (hq₁ : angularMomentumSq U p₁ = c) :
    let q := angularMomentumSq U
    let a := levelFactor (drift₁ ψ) (drift₂ ψ) q
    ∃ arc : SmoothLevelArc U a L c p₁ ∞,
      arc.left < 0 ∧ 0 < arc.right ∧ physicalAreaDrift ψ (arc.curve 0) = 0 ∧
      (∃ e : OpenPartialHomeomorph Plane Plane, ∃ O : Set Plane, IsOpen O ∧ arc.curve 0 ∈ O ∧
        O ⊆ areaHalfDiskInterior L ∩ e.source ∧ (e : Plane → Plane) = (fun x => (q x,a x)) ∧
        e (arc.curve 0) = (c,0) ∧ ContDiffAt ℝ ∞ e.symm (c,0) ∧
        ∀ x ∈ O, physicalAreaDrift ψ x = 0 ↔ (e x).2 = 0) ∧
      ∀ t ∈ Icc arc.left arc.right, ∀ γ : ℝ → Plane,
        ContDiffAt ℝ ∞ γ t → γ t = arc.curve t →
        (∀ᶠ s in 𝓝 t, q (γ s) = c ∧ a (γ s) = s) →
        physicalAreaDrift ψ (arc.curve t) = ((3/2 : ℝ)*t) • deriv γ t := by
  dsimp only
  obtain ⟨arc,hl,hr,hStat,_,hChart,hDrift⟩ := actual_euler_regular_arc_on_disk hL hc hU hψ hSwirl hOut
    (fun p hp => hReg p (by
      by_contra! hn
      have he : p.1 = 0 := le_antisymm hn hp.1.1
      have h := hp.2
      simp [angularMomentumSq,he] at h
      linarith) hp.2)
    hCurved hp₁ hq₁
  exact ⟨arc,hl,hr,hStat,hChart,hDrift⟩

end CriticalEuler.ActualSelectedEulerLevel

