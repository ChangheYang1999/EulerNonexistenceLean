import CapBoundaryCircle

/-! Finiteness of the stationary arc components from local interval descriptions, with the
physical cap boundary exclusion for the closure of any interior stationary arcs. -/

open Set Topology

namespace CriticalEuler.StationaryComponents

open HalfDiskFlux CapLevels CapBoundaryCircle

/-- Compactness and one open preconnected neighborhood at every point force finitely many
connected components. A full local connectedness basis is unnecessary. -/
theorem finite_components_of_preconnected_neighborhoods
    {X : Type*} [TopologicalSpace X] [CompactSpace X]
    (hChart : ∀ x : X, ∃ W : Set X, IsOpen W ∧ x ∈ W ∧ IsPreconnected W) :
    Finite (ConnectedComponents X) := by
  have hOpen (x : X) : IsOpen (connectedComponent x) := by
    rw [isOpen_iff_mem_nhds]
    intro y hy
    obtain ⟨W, hW, hyW, hConn⟩ := hChart y
    have hYW : W ⊆ connectedComponent y := hConn.subset_connectedComponent hyW
    have hEq : connectedComponent x = connectedComponent y := connectedComponent_eq hy
    rw [hEq]
    exact Filter.mem_of_superset (hW.mem_nhds hyW) hYW
  letI : DiscreteTopology (ConnectedComponents X) := ConnectedComponents.discreteTopology_iff.mpr hOpen
  exact finite_of_compact_of_discrete

/-- Local embedded interval charts, including half-interval charts, provide the connected
neighborhoods needed to turn compactness into a finite count of components. The local
parametrizations can use any convex real interval. -/
theorem compact_trace_has_finite_components
    {K : Set Plane} (hK : IsCompact K)
    (hChart : ∀ x ∈ K, ∃ (W : Set Plane) (I : Set ℝ) (γ : ℝ → Plane),
      IsOpen W ∧ x ∈ W ∧ Convex ℝ I ∧ ContinuousOn γ I ∧ γ '' I = K ∩ W) :
    Finite (ConnectedComponents K) := by
  letI : CompactSpace K := isCompact_iff_compactSpace.mp hK
  apply finite_components_of_preconnected_neighborhoods
  intro x
  obtain ⟨W, I, γ, hW, hxW, hI, hC, hImage⟩ := hChart x x.2
  let V : Set K := (Subtype.val : K → Plane) ⁻¹' W
  refine ⟨V, hW.preimage continuous_subtype_val, hxW, ?_⟩
  apply IsInducing.subtypeVal.isPreconnected_image.mp
  have hEq : (Subtype.val : K → Plane) '' V = K ∩ W := by
    ext p
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨x.2, hx⟩
    · rintro ⟨hpK, hpW⟩
      exact ⟨⟨p, hpK⟩, hpW, rfl⟩
  rw [hEq, ← hImage]
  exact hI.isPreconnected.image _ hC

/-- The closure of the actual interior stationary set stays stationary. On the frontier of
an off-axis level cap, it can only meet the level arc's unique stationary point. -/
theorem stationary_trace_touches_frontier_only_at_level_foot
    {U : Scalar} {B : Plane → Plane} {L c zₗ zᵣ δ : ℝ} {p₀ x₀ p : Plane} {M : Set Plane}
    (hδ : 0 < δ)
    (hJclosed : IsClosed (connectedComponentIn (diskLevel U L c) p₀ ∪ curvedBoundary L '' uIcc zₗ zᵣ))
    (hJ : connectedComponentIn (diskLevel U L c) p₀ ∪ curvedBoundary L '' uIcc zₗ zᵣ ⊆
      areaHalfDisk L ∩ {p | δ ≤ p.1})
    (hx₀ : x₀ ∉ connectedComponentIn (diskLevel U L c) p₀ ∪ curvedBoundary L '' uIcc zₗ zᵣ)
    (hBound : Bornology.IsBounded (connectedComponentIn
      (connectedComponentIn (diskLevel U L c) p₀ ∪ curvedBoundary L '' uIcc zₗ zᵣ)ᶜ x₀))
    (hM : M ⊆ connectedComponentIn
      (connectedComponentIn (diskLevel U L c) p₀ ∪ curvedBoundary L '' uIcc zₗ zᵣ)ᶜ x₀)
    (hStationary : ∀ x ∈ M, B x = 0)
    (hB : ContinuousOn B {x : Plane | 0 < x.1})
    (hOut : ∀ x : Plane, 0 < x.1 → diskRadiusSq x = L ^ 2 →
      0 < fderiv ℝ diskRadiusSq x (B x))
    (hOnly : ∀ x ∈ connectedComponentIn (diskLevel U L c) p₀, B x = 0 → x = p) :
    let J := connectedComponentIn (diskLevel U L c) p₀ ∪ curvedBoundary L '' uIcc zₗ zᵣ
    let A := connectedComponentIn Jᶜ x₀
    IsCompact (closure M) ∧ (∀ x ∈ closure M, B x = 0) ∧
      closure M ∩ frontier A ⊆ {p} := by
  let J := connectedComponentIn (diskLevel U L c) p₀ ∪ curvedBoundary L '' uIcc zₗ zᵣ
  let A := connectedComponentIn Jᶜ x₀
  obtain ⟨_, _, _, hClosure, hFront⟩ := bounded_component_confined_by_trace hJclosed hδ hJ hx₀ hBound
  have hMA : closure M ⊆ closure A := closure_mono hM
  have hAxis (x : Plane) (hx : x ∈ closure A) : 0 < x.1 := hδ.trans_le (hClosure hx).2
  have hContinuous : ContinuousOn B (closure A) := hB.mono hAxis
  have hZeroClosed : IsClosed (closure A ∩ B ⁻¹' {0}) :=
    hContinuous.preimage_isClosed_of_isClosed isClosed_closure isClosed_singleton
  have hZeroSub : closure M ⊆ closure A ∩ B ⁻¹' {0} :=
    closure_minimal (fun x hx ↦ ⟨subset_closure (hM hx), hStationary x hx⟩) hZeroClosed
  have hCompactA : IsCompact (closure A) :=
    (halfDisk_isCompact L).of_isClosed_subset isClosed_closure (fun x hx ↦ (hClosure hx).1)
  refine ⟨hCompactA.of_isClosed_subset isClosed_closure hMA, fun x hx ↦ (hZeroSub hx).2, ?_⟩
  intro x hx
  have hBx : B x = 0 := (hZeroSub hx.1).2
  rcases hFront hx.2 with hLevel | ⟨z, hz, hzEq⟩
  · exact hOnly x hLevel hBx
  · have hRadius : diskRadiusSq x = L ^ 2 := by
      rw [← hzEq]
      unfold diskRadiusSq curvedBoundary halfWidth
      ring
    have hPositive := hOut x (hAxis x (hMA hx.1)) hRadius
    rw [hBx, map_zero] at hPositive
    exact (lt_irrefl _ hPositive).elim

/-- A connected stationary component that does not contain the only possible boundary foot
lies entirely in the open cap. -/
theorem component_without_foot_is_interior
    {A K : Set Plane} {p x₀ : Plane} (hA : IsOpen A) (hK : K ⊆ closure A)
    (hFront : K ∩ frontier A ⊆ {p}) (hNoFoot : p ∉ connectedComponentIn K x₀) :
    connectedComponentIn K x₀ ⊆ A := by
  intro x hx
  have hxK : x ∈ K := connectedComponentIn_subset K x₀ hx
  by_contra hxA
  have hxF : x ∈ frontier A := by
    rw [frontier, hA.interior_eq]
    exact ⟨hK hxK, hxA⟩
  have hxEq : x = p := hFront ⟨hxK, hxF⟩
  exact hNoFoot (hxEq ▸ hx)

end CriticalEuler.StationaryComponents

#print axioms CriticalEuler.StationaryComponents.finite_components_of_preconnected_neighborhoods
#print axioms CriticalEuler.StationaryComponents.compact_trace_has_finite_components
#print axioms CriticalEuler.StationaryComponents.stationary_trace_touches_frontier_only_at_level_foot
#print axioms CriticalEuler.StationaryComponents.component_without_foot_is_interior
