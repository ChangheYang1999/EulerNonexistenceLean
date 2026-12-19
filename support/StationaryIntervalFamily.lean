import CompactPlanarArcParametrization
import StationaryCycleExclusion
import StationaryComponents

/-! Positive divergence leaves only the genuine embedded stationary intervals. -/

open Set Topology Function
open scoped ContDiff

namespace CriticalEuler.CompactIntervalPatches

open Flow CapWinding WindingDomain CapGeometry ActualCapTransport StationaryCycleExclusion WindingConfinement

/-- Every visit at a strict interior parameter of the component trace is unique. -/
theorem ComponentParametrization.unique_at_interior {K : Set Plane} {x : K}
    (P : ComponentParametrization K x) {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) (P.pieces : ℝ))
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) (P.pieces : ℝ)) (hEq : P.curve t = P.curve u) :
    t = u := by
  rcases lt_trichotomy t u with hlt | he | hgt
  · exact (hu.2.ne (P.only_terminal_repetition t ht u (Ioo_subset_Icc_self hu) hlt hEq).2).elim
  · exact he
  · exact (hu.1.ne' (P.only_terminal_repetition u (Ioo_subset_Icc_self hu) t ht hgt hEq.symm).1).elim

/-- Restrict the exact jointly constructed component parametrization to a
physical contour segment, represented in complex coordinates. -/
noncomputable def ComponentParametrization.restrictSegment {K : Set Plane} {x : K}
    (P : ComponentParametrization K x) {lo hi : ℝ}
    (hLo : 0 ≤ lo) (hHi : hi ≤ (P.pieces : ℝ)) (hStrict : lo < hi) : Segment where
  lo := lo
  hi := hi
  strict := hStrict
  path := fun t => toComplex (P.curve t)
  rate := fun t => toComplex (P.velocity t)
  continuous := toComplex.continuous.comp_continuousOn (P.continuous.mono (Icc_subset_Icc hLo hHi))
  rate_continuous := toComplex.continuous.comp_continuousOn
    (P.velocity_continuous.mono (Icc_subset_Icc hLo hHi))
  diff := fun t ht =>
    (toComplex : Plane →L[ℝ] ℂ).hasFDerivAt.comp_hasDerivAt t
      (P.derivative t ⟨hLo.trans_lt ht.1,ht.2.trans_le hHi⟩)

/-- Positive divergence rules out the closed-loop alternative of the actual
compact stationary component. -/
theorem ComponentParametrization.stationary_endpoint_distinct {K A : Set Plane} {x : K}
    {B : Plane → Plane} (F : SmoothCapFlow B A) (P : ComponentParametrization K x)
    {c d : ℝ} (hK : K ⊆ parabolicStrip c d)
    (hGerm : ∀ y ∈ parabolicStrip c d, F.field =ᶠ[𝓝 y] B)
    (hDiv : ∀ y ∈ parabolicStrip c d, Flow.divergence (fderiv ℝ B y) = 3/2)
    (hStat : ∀ y ∈ K, B y = 0) :
    P.curve 0 ≠ P.curve (P.pieces : ℝ) := by
  intro hClose
  have hN : (1 : ℝ) ≤ (P.pieces : ℝ) := by exact_mod_cast P.positive
  let S := P.restrictSegment (lo := 0) (hi := 1/2)
    le_rfl (by linarith) (by norm_num)
  let T := P.restrictSegment (lo := 1/2) (hi := (P.pieces : ℝ))
    (by norm_num) le_rfl (by linarith)
  let J : ClosedPair := ⟨S,T,rfl,congrArg toComplex hClose.symm⟩
  have hJ : J.trace = (fun t => toComplex (P.curve t)) '' Icc (0 : ℝ) (P.pieces : ℝ) := by
    change (fun t => toComplex (P.curve t)) '' Icc (0 : ℝ) (1/2) ∪
        (fun t => toComplex (P.curve t)) '' Icc (1/2 : ℝ) (P.pieces : ℝ) = _
    rw [← image_union,Icc_union_Icc_eq_Icc (by norm_num) (by linarith)]
  have hMem {y : Plane} (hy : toComplex y ∈ J.trace) : y ∈ K := by
    rw [hJ] at hy
    obtain ⟨t,ht,he⟩ := hy
    have hP : y ∈ P.curve '' Icc (0 : ℝ) (P.pieces : ℝ) :=
      ⟨t,ht,toComplex.injective he⟩
    rw [P.trace] at hP
    obtain ⟨q,_,rfl⟩ := hP
    exact q.2
  have hu : (3/4 : ℝ) ∈ Ioo (0 : ℝ) (P.pieces : ℝ) := ⟨by norm_num,by linarith⟩
  have hOnce (t : ℝ) (ht : t ∈ Icc J.second.lo J.second.hi)
      (he : J.second.path t = J.second.path (3/4)) : t = 3/4 := by
    change t ∈ Icc (1/2 : ℝ) (P.pieces : ℝ) at ht
    exact P.unique_at_interior hu ⟨by linarith [ht.1],ht.2⟩ (toComplex.injective he)
  have hAway : J.second.path (3/4) ∉ J.first.trace := by
    rintro ⟨t,ht,he⟩
    change t ∈ Icc (0 : ℝ) (1/2) at ht
    have hEq := P.unique_at_interior hu ⟨ht.1,by linarith [ht.2]⟩ (toComplex.injective he)
    linarith [ht.2]
  have hVel : P.velocity (3/4) ≠ 0 := by
    apply P.regular ⟨0,P.positive⟩
    norm_num
  have hReg : J.second.rate (3/4) ≠ 0 := by
    intro h
    apply hVel
    apply toComplex.injective
    rw [map_zero]
    exact h
  exact no_stationary_cycle_of_regular_closed_pair F J
    (fun _ hy => hK (hMem hy)) hGerm hDiv (fun y hy => hStat y (hMem hy))
    (show (3/4 : ℝ) ∈ Ioo (1/2 : ℝ) (P.pieces : ℝ) from ⟨by norm_num,hu.2⟩)
    hAway hOnce hReg

/-- A stationary component inside the divergence region is a compact embedded
interval, with regular velocity throughout the interior of every original piece. -/
theorem ComponentParametrization.stationary_trace_injective {K A : Set Plane} {x : K}
    {B : Plane → Plane} (F : SmoothCapFlow B A) (P : ComponentParametrization K x)
    {c d : ℝ} (hK : K ⊆ parabolicStrip c d)
    (hGerm : ∀ y ∈ parabolicStrip c d, F.field =ᶠ[𝓝 y] B)
    (hDiv : ∀ y ∈ parabolicStrip c d, Flow.divergence (fderiv ℝ B y) = 3/2)
    (hStat : ∀ y ∈ K, B y = 0) :
    InjOn P.curve (Icc (0 : ℝ) (P.pieces : ℝ)) := by
  rcases P.injective_interval_or_simple_loop with h | ⟨h,_⟩
  · exact h
  · exact (P.stationary_endpoint_distinct F hK hGerm hDiv hStat h).elim

/-- An explicit family indexed by the actual topological components. -/
structure EmbeddedStationaryFamily (K : Set Plane) where
  representative : ConnectedComponents K → K
  represents : ∀ c, ConnectedComponents.mk (representative c) = c
  param : ∀ c, ComponentParametrization K (representative c)
  embedded : ∀ c, InjOn (param c).curve (Icc (0 : ℝ) ((param c).pieces : ℝ))

theorem EmbeddedStationaryFamily.trace_membership {K : Set Plane}
    (F : EmbeddedStationaryFamily K) (c : ConnectedComponents K) (x : K) :
    x.1 ∈ (F.param c).curve '' Icc (0 : ℝ) ((F.param c).pieces : ℝ) ↔
      ConnectedComponents.mk x = c := by
  have hEq : ConnectedComponents.mk x = c ↔
      (x : ConnectedComponents K) = (F.representative c : ConnectedComponents K) := by
    rw [F.represents c]
  rw [(F.param c).trace,hEq,ConnectedComponents.coe_eq_coe']
  constructor
  · rintro ⟨y,hy,h⟩
    have he : y=x := Subtype.ext h
    rwa [← he]
  · intro hx
    exact mem_image_of_mem _ hx

/-- In particular the unique interval meeting a prescribed cap foot is the
one indexed by that foot's actual connected component. -/
theorem EmbeddedStationaryFamily.unique_interval_through {K : Set Plane}
    (F : EmbeddedStationaryFamily K) (p : K) :
    ∃! c : ConnectedComponents K,
      p.1 ∈ (F.param c).curve '' Icc (0 : ℝ) ((F.param c).pieces : ℝ) := by
  refine ⟨ConnectedComponents.mk p, (F.trace_membership _ _).mpr rfl,fun c hc => ?_⟩
  exact ((F.trace_membership _ _).mp hc).symm

/-- Finite family of genuine compact stationary arcs from the local charts
and exact physical positive-divergence input. -/
theorem exists_finite_embedded_stationary_family {K A : Set Plane}
    {B : Plane → Plane} (F : SmoothCapFlow B A) (hCompact : IsCompact K)
    (hLocal : ∀ x : K, Nonempty (AmbientIntervalChart K x))
    {c d : ℝ} (hK : K ⊆ parabolicStrip c d)
    (hGerm : ∀ y ∈ parabolicStrip c d, F.field =ᶠ[𝓝 y] B)
    (hDiv : ∀ y ∈ parabolicStrip c d, Flow.divergence (fderiv ℝ B y) = 3/2)
    (hStat : ∀ y ∈ K, B y = 0) :
    Finite (ConnectedComponents K) ∧ Nonempty (EmbeddedStationaryFamily K) := by
  classical
  have hFin : Finite (ConnectedComponents K) := by
    apply StationaryComponents.compact_trace_has_finite_components hCompact
    intro x hx
    obtain ⟨J⟩ := hLocal ⟨x,hx⟩
    exact ⟨J.window,J.coord,J.curve,J.window_open,J.center_in_window,J.coord_convex,
      continuousOn_iff_continuous_domRestrict.mpr J.embedded.continuous,J.trace_eq⟩
  let representative (c : ConnectedComponents K) := (ConnectedComponents.surjective_coe c).choose
  have hRep (c : ConnectedComponents K) : ConnectedComponents.mk (representative c) = c :=
    (ConnectedComponents.surjective_coe c).choose_spec
  let param (c : ConnectedComponents K) :=
    (compact_planar_component_parametrized hCompact hLocal (representative c)).some
  exact ⟨hFin,⟨⟨representative,hRep,param,fun _ =>
    ComponentParametrization.stationary_trace_injective F _ hK hGerm hDiv hStat⟩⟩⟩

end CriticalEuler.CompactIntervalPatches
