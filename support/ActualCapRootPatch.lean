import ActualEulerCap
import BoundaryStationaryRoot

/-! Apply the genuine one-sided stationary chart to the physical Euler cap root. -/

open Set Filter Function Topology
open scoped ContDiff

namespace CriticalEuler.ActualCapRootPatch

open Flow ActualEulerCap BoundaryStationaryRoot CompactIntervalPatches
open CapLevels HalfDiskFlux CapTraceTopology OffAxisChartEquations
open WindingConfinement ActualCapTransport

private def shiftFirst (c : ℝ) : Plane ≃ₜ Plane where
  toFun := fun p ↦ (p.1 - c, p.2)
  invFun := fun p ↦ (p.1 + c, p.2)
  left_inv := by intro p; exact Prod.ext (by ring) rfl
  right_inv := by intro p; exact Prod.ext (by ring) rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- Recover the true one-sided stationary interval at the level foot of the actual cap,
using the actual transverse chart and the two open cap sides. -/
theorem actual_euler_cap_root_stationary_patch
    {U ψ : Plane → ℝ} {L : ℝ} (hU : ContDiff ℝ ∞ U) (C : EulerCap U ψ L) :
    let M := closure (C.domain ∩ {p | StationaryArcAt (physicalAreaDrift ψ) p})
    ∃ hpM : C.foot ∈ M, ∃ (J : AmbientIntervalChart M ⟨C.foot,hpM⟩) (ε : ℝ),
      0 < ε ∧ J.coord = Ico 0 ε ∧ J.curve 0 = C.foot := by
  obtain ⟨E,hE,hDis,hCover,hEnd⟩ := C.exterior_side
  have hEFoot := hEnd C.foot_frontier
  let q := angularMomentumSq U
  let α := levelFactor (drift₁ ψ) (drift₂ ψ) q
  obtain ⟨e,O,hO,hFO,hOS,hFn,hFoot,hInv,hStat⟩ := C.foot_chart
  let X := e.trans (shiftFirst C.level).toOpenPartialHomeomorph
  have hXS : X.source = e.source := by
    rw [OpenPartialHomeomorph.trans_source]
    change e.source ∩ e ⁻¹' (univ : Set Plane) = e.source
    simp
  have hpX : C.foot ∈ X.source := hXS.symm ▸ (hOS hFO).2
  have hX (p : Plane) : X p = (q p - C.level, α p) := by
    change (shiftFirst C.level) (e p) = _
    rw [hFn]
    rfl
  have hXp : X C.foot = 0 := by
    change (shiftFirst C.level) (e C.foot) = 0
    rw [hFoot]
    exact Prod.ext (sub_self _) rfl
  have hInv₀ : ContDiffAt ℝ 1 X.symm (0 : Plane) := by
    let T := fun y : Plane ↦ (y.1 + C.level,y.2)
    have hTm : ContDiffAt ℝ 1 T (0 : Plane) := by unfold T; fun_prop
    have hT0 : T 0 = (C.level,0) := Prod.ext (zero_add _) rfl
    change ContDiffAt ℝ 1 (e.symm ∘ T) (0 : Plane)
    exact (hT0.symm ▸ hInv.of_le (by simp)).comp (0 : Plane) hTm
  let V := {u : Plane | ContDiffAt ℝ 1 X.symm u}
  have hV : V ∈ 𝓝 (0 : Plane) := hInv₀.eventually (by norm_num)
  have hCx : ContinuousAt X C.foot :=
    (X.continuousOn C.foot hpX).continuousAt (X.open_source.mem_nhds hpX)
  have hNv : X ⁻¹' V ∈ 𝓝 C.foot := by
    apply hCx.tendsto.eventually
    rwa [hXp]
  let N := O ∩ X ⁻¹' V
  obtain ⟨X', ε, hε, hpX', hN, hXT, hEq⟩ :=
    restrict_chart_to_square X hpX hXp (inter_mem (hO.mem_nhds hFO) hNv)
  have hXp' : X' C.foot = 0 := (hEq _).trans hXp
  have hO' : X'.source ⊆ O := fun p hp ↦ (hN hp).1
  have hX'S : X'.source ⊆ X.source := fun p hp ↦ hXS.symm ▸ (hOS (hO' hp)).2
  have hT (u : Plane) (hu : u ∈ X'.target) : X'.symm u = X.symm u := by
    have hS : X'.symm u ∈ X.source := hX'S (X'.map_target hu)
    have he : X (X'.symm u) = u := (hEq _).symm.trans (X'.right_inv hu)
    calc
      X'.symm u = X.symm (X (X'.symm u)) := (X.left_inv hS).symm
      _ = X.symm u := congrArg X.symm he
  have hInv' (u : Plane) (hu : u ∈ X'.target) : ContDiffAt ℝ 1 X'.symm u := by
    have hVal : X (X'.symm u) = u := (hEq _).symm.trans (X'.right_inv hu)
    have hIn : ContDiffAt ℝ 1 X.symm u :=
      hVal ▸ (show X (X'.symm u) ∈ V from (hN (X'.map_target hu)).2)
    exact hIn.congr_of_eventuallyEq (Filter.mem_of_superset (X'.open_target.mem_nhds hu)
      (fun v hv ↦ hT v hv))
  have hClosed (p : Plane) (hp : p ∈ O) : diskRadiusSq p < L ^ 2 := (hOS hp).1.2
  have hCurveOff (p : Plane) (hp : p ∈ O) : p ∉ curvedBoundary L '' uIcc C.level_left C.level_right := by
    rintro ⟨z,_,rfl⟩
    have hRad : diskRadiusSq (curvedBoundary L z) = L ^ 2 := by
      simp only [diskRadiusSq, curvedBoundary, halfWidth]
      ring
    exact (lt_irrefl _) (hRad ▸ hClosed (curvedBoundary L z) hp)
  have hFootLevel : C.foot ∈ connectedComponentIn (diskLevel U L C.level) C.level_point :=
    ((C.frontier_eq ▸ C.foot_frontier) :
      C.foot ∈ connectedComponentIn (diskLevel U L C.level) C.level_point ∪
        curvedBoundary L '' uIcc C.level_left C.level_right).resolve_right (hCurveOff _ hFO)
  have hQ (p : Plane) (_ : p ∈ X'.source) : (X' p).1 = 0 ↔ q p = C.level := by
    rw [hEq, hX]
    exact sub_eq_zero
  have hSecond (p : Plane) (hp : p ∈ X'.source) :
      (X' p).2 ∈ Ioo (-ε) ε ↔ diskRadiusSq p ≤ L ^ 2 := by
    have hY := X'.map_source hp
    rw [hXT] at hY
    exact ⟨fun _ ↦ (hClosed _ (hO' hp)).le, fun _ ↦ hY.2⟩
  have hLev := level_component_of_vertical_fiber X' hpX' hXp' hFootLevel hXT hε
    (convex_Ioo (-ε) ε) ⟨neg_lt_zero.mpr hε,hε⟩ subset_rfl
    (fun p hp ↦ (hOS (hO' hp)).1.1) hQ hSecond
  have hF (p : Plane) (hp : p ∈ X'.source) : p ∈ frontier C.domain ↔ (X' p).1 = 0 := by
    rw [C.frontier_eq]
    constructor
    · intro h
      exact ((hLev p hp).mp (h.resolve_right (hCurveOff _ (hO' hp)))).1
    · intro h
      have ht := X'.map_source hp
      rw [hXT] at ht
      exact Or.inl ((hLev p hp).mpr ⟨h,ht.2⟩)
  have hB (p : Plane) (hp : p ∈ X'.source) : physicalAreaDrift ψ p = 0 ↔ (X' p).2 = 0 := by
    rw [hEq,hX]
    rw [hStat p (hO' hp),hFn]
  have hFwd (p : Plane) (hp : p ∈ X'.source) :
      DifferentiableAt ℝ (fun x ↦ (X' x).1) p := by
    have hFn' : (fun x ↦ (X' x).1) = fun x ↦ q x - C.level :=
      funext fun x ↦ by rw [hEq,hX]
    rw [hFn']
    exact ((angularMomentumSq_contDiffAt_off_axis (hOS (hO' hp)).1.1 hU.contDiffAt).differentiableAt
      (by simp)).sub_const _
  obtain ⟨hpM,J,hJ,hJ0⟩ := ambient_stationary_half_patch_at_cap_root C.open_domain hE hDis hCover.symm
    X' hpX' hXp' (frontier_subset_closure C.foot_frontier) hEFoot hε hXT hF hB hFwd hInv'
  exact ⟨hpM,J,ε,hε,hJ,hJ0⟩

/-- The closed genuine stationary trace is compact, remains stationary, and meets the
actual cap frontier at its unique root foot. -/
theorem actual_euler_cap_stationary_trace_compact
    {U ψ : Plane → ℝ} {L : ℝ} (hU : ContDiff ℝ ∞ U) (hψ : ContDiff ℝ ∞ ψ)
    (C : EulerCap U ψ L) :
    let M := closure (C.domain ∩ {x | StationaryArcAt (physicalAreaDrift ψ) x})
    IsCompact M ∧ M ⊆ closure C.domain ∧
      (∀ x ∈ M, physicalAreaDrift ψ x = 0) ∧ M ∩ frontier C.domain = {C.foot} := by
  let B := physicalAreaDrift ψ
  let S := C.domain ∩ {x | StationaryArcAt B x}
  let M := closure S
  have hSub : M ⊆ closure C.domain := closure_mono inter_subset_left
  have hM : IsCompact M :=
    (parabolicStrip_isCompact C.lower_radius (L ^ 2)).of_isClosed_subset isClosed_closure
      (hSub.trans C.closure_strip)
  have hStat (x : Plane) (hx : x ∈ M) : B x = 0 := by
    have hp := (C.positive_lower_radius.trans_le (C.closure_strip (hSub hx)).1)
    have hBC : ContinuousAt B x := (physicalAreaDrift_contDiffAt hp hψ.contDiffAt).continuousAt
    have hh : B x ∈ closure ({0} : Set Plane) := hBC.continuousWithinAt.mem_closure hx (by
      intro p hp
      obtain ⟨e,O,_,hpO,_,hZero,_,hStation⟩ := hp.2
      exact (hStation p hpO).mpr hZero)
    rwa [isClosed_singleton.closure_eq] at hh
  obtain ⟨hFoot,_,_,_,_,_⟩ := actual_euler_cap_root_stationary_patch hU C
  refine ⟨hM,hSub,hStat,?_⟩
  ext x
  constructor
  · rintro ⟨hx,hS⟩
    exact mem_singleton_iff.mpr (C.only_boundary_stationary x hS (hStat x hx))
  · rintro (rfl : x = C.foot)
    exact ⟨hFoot,C.foot_frontier⟩

end CriticalEuler.ActualCapRootPatch

#print axioms CriticalEuler.ActualCapRootPatch.actual_euler_cap_root_stationary_patch
#print axioms CriticalEuler.ActualCapRootPatch.actual_euler_cap_stationary_trace_compact
