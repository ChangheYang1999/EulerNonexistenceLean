import ActualSelectedEulerLevel
import CapConstruction
import CapTraceTopology
import WindingCapExtension
import ActualHalfDiskEnergy

/-! The fully physical level cap, its unique boundary stationary foot and its flow. -/

open Set Filter Function MeasureTheory Topology
open scoped ContDiff Topology ENNReal

namespace CriticalEuler.ActualEulerCap

open ArcEndpoints ActualSelectedEulerLevel CapConstruction CapTraceTopology CapLevels HalfDiskFlux ComplementSides
open ActualCapTransport OffAxisChartEquations Phase WindingCapExtension WindingConfinement

/-- Outwardness on the physical circle is strict outwardness in area coordinates. -/
theorem area_outward_of_physical_outward {ψ : Scalar} {L : ℝ} (hL : 0 < L)
    (hψ : ContDiff ℝ ∞ ψ) (hOut : StrictlyOutward ψ L)
    {x : Plane} (hx : 0 < x.1) (hRadius : diskRadiusSq x = L^2) :
    0 < fderiv ℝ diskRadiusSq x (physicalAreaDrift ψ x) := by
  have hr : radiusSquared (physical x) = L^2 := by
    change (radius x.1)^2+x.2^2 = L^2
    rw [radius_sq hx]
    exact hRadius
  rw [(diskRadiusSq_hasFDerivAt x).fderiv]
  change 0 < 2*drift₁ ψ x+(2*x.2)*drift₂ ψ x
  rw [area_outward_derivative hx hL (hψ.differentiable (by simp) _)]
  exact mul_pos (by positivity) (hOut _ (radius_pos hx) hr)

/-- Physical half-disk equations hold at the physical point corresponding
to any interior point of the area-coordinate disk. -/
theorem physical_equations_on_area_interior {U omega ψ : Scalar} {L : ℝ}
    (hEq : CriticalEquationsOn U omega ψ {x | 0 < x.1 ∧ radiusSquared x < L^2})
    {p : Plane} (hp : p ∈ areaHalfDiskInterior L) :
    physicalTransport ψ U (physical p)+(1-2*second ψ (physical p))*U (physical p) = 0 ∧
    physicalTransport ψ omega (physical p)+(3/2)*omega (physical p) = second (U^2) (physical p) ∧
    -axisymmetricLaplacian ψ (physical p) = omega (physical p) := by
  apply hEq
  refine ⟨radius_pos hp.1,?_⟩
  change (radius p.1)^2+p.2^2 < L^2
  rw [radius_sq hp.1]
  exact hp.2

/-- Momentum conservation in actual area coordinates, as a differential. -/
theorem physical_momentum_transport_area
    {U ψ : Scalar} (hU : ContDiff ℝ ∞ U) (hψ : ContDiff ℝ ∞ ψ)
    {p : Plane} (hp : 0 < p.1)
    (hSwirl : physicalTransport ψ U (physical p)+(1-2*second ψ (physical p))*U (physical p) = 0) :
    fderiv ℝ (angularMomentumSq U) p (physicalAreaDrift ψ p) = 0 := by
  have h := angular_momentum_conserved hp (hU.differentiable (by simp) _)
    (hψ.differentiable (by simp) _) hSwirl
  rw [apply_planar_functional]
  change drift₁ ψ p * first (angularMomentumSq U) p + drift₂ ψ p * second (angularMomentumSq U) p = 0
  exact h

structure EulerCap (U ψ : Scalar) (L : ℝ) where
  domain : Set Plane
  level : ℝ
  level_point : Plane
  level_left : ℝ
  level_right : ℝ
  lower_radius : ℝ
  foot : Plane
  positive_level : 0 < level
  positive_lower_radius : 0 < lower_radius
  open_domain : IsOpen domain
  connected_domain : IsConnected domain
  domain_interior : domain ⊆ areaHalfDiskInterior L
  domain_finite : volume domain ≠ ⊤
  closure_strip : closure domain ⊆ parabolicStrip lower_radius (L^2)
  frontier_eq : frontier domain = connectedComponentIn (diskLevel U L level) level_point ∪
    curvedBoundary L '' uIcc level_left level_right
  exterior_side : ∃ E : Set Plane, IsOpen E ∧ Disjoint domain E ∧
    (frontier domain)ᶜ = domain ∪ E ∧ frontier domain ⊆ closure E
  foot_frontier : foot ∈ frontier domain
  foot_stationary : physicalAreaDrift ψ foot = 0
  only_boundary_stationary : ∀ p ∈ frontier domain, physicalAreaDrift ψ p = 0 → p = foot
  foot_chart : ∃ e : OpenPartialHomeomorph Plane Plane, ∃ O : Set Plane,
    IsOpen O ∧ foot ∈ O ∧ O ⊆ areaHalfDiskInterior L ∩ e.source ∧
    (e : Plane → Plane) = (fun x => (angularMomentumSq U x,
      levelFactor (drift₁ ψ) (drift₂ ψ) (angularMomentumSq U) x)) ∧
    e foot = (level,0) ∧ ContDiffAt ℝ ∞ e.symm (level,0) ∧
    ∀ x ∈ O, physicalAreaDrift ψ x = 0 ↔ (e x).2 = 0
  flow : SmoothCapFlow (physicalAreaDrift ψ) domain
  flow_germ_strip : ∀ p ∈ parabolicStrip lower_radius (L^2),
    flow.field =ᶠ[𝓝 p] physicalAreaDrift ψ

/-- A nonzero physical swirl gives the genuine off-axis cap and its
smooth extension agreeing with the actual field throughout the compact
region that can contain the later winding domains. -/
theorem exists_actual_euler_cap
    {U ψ : Scalar} {L : ℝ} (hL : 0 < L)
    (hU : ContDiff ℝ ∞ U) (hψ : ContDiff ℝ ∞ ψ)
    (hSwirl : ∀ p ∈ areaHalfDiskInterior L,
      physicalTransport ψ U (physical p)+(1-2*second ψ (physical p))*U (physical p) = 0)
    (hOut : StrictlyOutward ψ L)
    {p₀ : Plane} (hp₀ : p₀ ∈ areaHalfDiskInterior L) (hU₀ : U (physical p₀) ≠ 0) :
    Nonempty (EulerCap U ψ L) := by
  let q := angularMomentumSq U
  let B := physicalAreaDrift ψ
  have hUPos : 0 < q p₀ := by
    have hS := hp₀.1
    have hV : area U p₀ ≠ 0 := hU₀
    unfold q angularMomentumSq
    positivity
  obtain ⟨δ₀,c,hδ₀,hc,_,⟨p,hp,hpI⟩,hReg₀,_,hCurved₀⟩ :=
    exists_positive_compact_regular_diskLevel hL hU.continuous.continuousOn
      (fun x _ _ => hU.contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top)) hp₀ hUPos
  have hReg (x : Plane) (hx : x ∈ diskLevel U L c) : fderiv ℝ q x ≠ 0 := (hReg₀ x hx).2
  have hCurved (z : ℝ) (hz : z ∈ Ioo (-L) L) (hqz : q (curvedBoundary L z) = c) :
      deriv (q ∘ curvedBoundary L) z ≠ 0 := by
    have hzK : curvedBoundary L z ∈ diskLevel U L c :=
      ⟨curvedBoundary_mem_halfDisk (Ioo_subset_Icc_self hz),hqz⟩
    have hQz : DifferentiableAt ℝ q (curvedBoundary L z) :=
      (angularMomentumSq_contDiffAt_off_axis (curvedBoundary_first_pos hz)
        (hU.contDiffAt (x := physical (curvedBoundary L z)) : ContDiffAt ℝ ∞ U _)).differentiableAt (by simp)
    have he := hCurved₀ z hz hzK
    rw [level_tangent_boundary_derivative hQz] at he
    exact (mul_ne_zero_iff.mp he).2
  obtain ⟨arc,hl,hr,hStat,hOnly,hRoot,_⟩ :=
    actual_euler_regular_arc_on_disk hL hc hU hψ hSwirl hOut hReg hCurved hpI hp.2
  let xFoot := arc.curve 0
  let V : Set Plane := {x | 0 < x.1}
  have hB (x : Plane) (hx : x ∈ V) : ContDiffAt ℝ ∞ B x :=
    physicalAreaDrift_contDiffAt hx hψ.contDiffAt
  have hBC : ContDiffOn ℝ ∞ B V := fun x hx => (hB x hx).contDiffWithinAt
  have hQ (x : Plane) (hx : 0 < x.1) : ContDiffAt ℝ ∞ q x :=
    angularMomentumSq_contDiffAt_off_axis hx hU.contDiffAt
  have hQD (x : Plane) (hx : x ∈ areaHalfDiskInterior L) : DifferentiableAt ℝ q x :=
    (hQ x hx.1).differentiableAt (by simp)
  have hT (x : Plane) (hx : x ∈ areaHalfDiskInterior L) : fderiv ℝ q x (B x) = 0 :=
    physical_momentum_transport_area hU hψ hx.1 (hSwirl x hx)
  have hR (x : Plane) (hx : 0 < x.1) (hr : diskRadiusSq x = L^2) :
      0 < fderiv ℝ diskRadiusSq x (B x) := area_outward_of_physical_outward hL hψ hOut hx hr
  obtain ⟨zl,hzl,zr,hzr,hLeft,hRight,_,A,J,δ,hδ,_,hJ,⟨x₀,hx₀,hAComp⟩,hA,hAn,hAc,hSub,
    hClosure,hAI,_,hAFin,Φ,hΦ,_,hStay⟩ :=
    exists_backward_invariant_level_cap (by simp) arc (hBC.of_le (by simp)) hR hQD hT
  let K := connectedComponentIn (diskLevel U L c) p
  have hK (x : Plane) (hx : x ∈ K) : x ∈ diskLevel U L c := connectedComponentIn_subset _ _ hx
  have hLQ : q (curvedBoundary L zl) = c := by
    rw [← hLeft]
    have h : arc.curve arc.left ∈ connectedComponentIn (diskLevel U L c) p := by
      rw [← arc.image]
      exact mem_image_of_mem _ ⟨le_rfl,arc.nondegenerate.le⟩
    exact (hK _ h).2
  have hRQ : q (curvedBoundary L zr) = c := by
    rw [← hRight]
    have h : arc.curve arc.right ∈ connectedComponentIn (diskLevel U L c) p := by
      rw [← arc.image]
      exact mem_image_of_mem _ ⟨arc.nondegenerate.le,le_rfl⟩
    exact (hK _ h).2
  have hX₀ : x₀ ∉ K ∪ curvedBoundary L '' uIcc zl zr := hJ ▸ hx₀
  have hAConnected : IsConnected A := by
    refine ⟨hAn,?_⟩
    rw [hAComp]
    exact isPreconnected_connectedComponentIn
  have hFront : frontier A = K ∪ curvedBoundary L '' uIcc zl zr := by
    rw [hAComp,hJ]
    exact level_cap_frontier_eq_trace arc hzl hzr hLeft hRight
      (fun x hx => (hQ x ((show 0 < δ₀ from hδ₀).trans (hReg₀ x (hK x hx)).1)).of_le (by simp))
      (fun x hx => hReg x (hK x hx)) (hCurved zl hzl hLQ) (hCurved zr hzr hRQ) hX₀
  have hExterior : ∃ E : Set Plane, IsOpen E ∧ Disjoint A E ∧
      (frontier A)ᶜ = A ∪ E ∧ frontier A ⊆ closure E := by
    let trace := K ∪ curvedBoundary L '' uIcc zl zr
    have hTrace : frontier A = trace := hFront
    have hC : Continuous (curvedBoundary L) := by unfold curvedBoundary halfWidth; fun_prop
    have hMeet : (K ∩ curvedBoundary L '' uIcc zl zr).Nonempty := by
      have hLeftK : arc.curve arc.left ∈ connectedComponentIn (diskLevel U L c) p := by
        rw [← arc.image]
        exact mem_image_of_mem _ ⟨le_rfl,arc.nondegenerate.le⟩
      exact ⟨curvedBoundary L zl,hLeft ▸ hLeftK,mem_image_of_mem _ left_mem_uIcc⟩
    have hTraceConn : IsConnected trace :=
      ⟨⟨_,Or.inl hMeet.some_mem.1⟩,IsPreconnected.union' hMeet isPreconnected_connectedComponentIn
        ((convex_uIcc _ _).isPreconnected.image _ hC.continuousOn)⟩
    have hTraceClosed : IsClosed trace := hTrace ▸ isClosed_frontier
    have hLocal := level_cap_has_local_sides arc hzl hzr hLeft hRight
      (fun x hx => (hQ x (hδ₀.trans (hReg₀ x (hK x hx)).1)).of_le (by simp))
      (fun x hx => hReg x (hK x hx)) (hCurved zl hzl hLQ) (hCurved zr hzr hRQ)
    let z : Plane := (-1,0)
    have hzA : z ∉ A := fun hz => by have hh := (hAI hz).1; norm_num [z] at hh
    have hzT : z ∉ trace := by
      intro hz
      have hh := (hClosure (frontier_subset_closure (hTrace.symm ▸ hz))).2
      dsimp [z] at hh
      linarith
    have hA' : A = connectedComponentIn traceᶜ x₀ := by rw [hAComp,hJ]
    let E := connectedComponentIn traceᶜ z
    obtain ⟨hOE,hD,hUnion,hCl⟩ := two_complementary_sides_of_distinct_components hTraceClosed
      hTraceConn hLocal hX₀ hzT (hA' ▸ hzA)
    exact ⟨E,hOE,hA'.symm ▸ hD,hTrace.symm ▸ (hA'.symm ▸ hUnion),hTrace.symm ▸ hCl⟩
  have hXK : xFoot ∈ K := by
    change arc.curve 0 ∈ connectedComponentIn (diskLevel U L c) p
    rw [← arc.image]
    exact mem_image_of_mem _ ⟨hl.le,hr.le⟩
  have hFoot : xFoot ∈ frontier A := hFront.symm ▸ Or.inl hXK
  have hUnique (x : Plane) (hx : x ∈ frontier A) (hS : B x = 0) : x = xFoot := by
    rw [hFront] at hx
    rcases hx with hx | ⟨z,hz,rfl⟩
    · exact hOnly x hx hS
    · have hz' : z ∈ Ioo (-L) L := (convex_Ioo (-L) L).ordConnected.uIcc_subset hzl hzr hz
      have hRad : diskRadiusSq (curvedBoundary L z) = L^2 := by
        unfold diskRadiusSq curvedBoundary halfWidth
        ring
      have hh := hR _ (curvedBoundary_first_pos hz') hRad
      rw [hS,map_zero] at hh
      exact (lt_irrefl _ hh).elim
  have hCStrip : closure A ⊆ parabolicStrip δ (L^2) := fun x hx => ⟨(hClosure hx).2,(hClosure hx).1.2⟩
  have hV : IsOpen V := isOpen_lt continuous_const continuous_fst
  obtain ⟨F,hF⟩ := exists_smooth_cap_flow_with_compact_germ hV (parabolicStrip_isCompact δ (L^2))
    hAn hCStrip (fun x hx => hδ.trans_le hx.1) hBC (fun x hx => ⟨Φ x,hΦ x,hStay x hx⟩)
  exact ⟨⟨A,c,p,zl,zr,δ,xFoot,hc,hδ,hA,hAConnected,hAI,hAFin.ne,hCStrip,hFront,hExterior,hFoot,
    hStat,hUnique,hRoot,F,hF⟩⟩

end CriticalEuler.ActualEulerCap
