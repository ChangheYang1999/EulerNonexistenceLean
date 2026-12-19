import IntervalVertexWedges
import DegreeTwoGraph

/-! An actual finite incidence graph for a geometric interval decomposition. -/

open Set Topology SimpleGraph

namespace CriticalEuler.CompactIntervalPatches

variable {X : Type*} [TopologicalSpace X]

/-- The distinct connected open subarcs of a trace after its vertices are removed. -/
def geometricEdges (V : Set X) : Set (Set X) :=
  {E | ∃ x ∉ V, E = connectedComponentIn Vᶜ x}

abbrev ArcNode (V : Set X) := V ⊕ geometricEdges V

/-- A simple incidence graph. An edge-node is the barycenter of a geometric edge,
joined to its two vertices. No choice of parametrization enters adjacency. -/
def incidenceGraph (V : Set X) : SimpleGraph (ArcNode V) where
  Adj a b := match a,b with
    | .inl v,.inr E => v.1 ∈ closure E.1
    | .inr E,.inl v => v.1 ∈ closure E.1
    | _,_ => False
  symm := ⟨by rintro (a | a) (b | b) <;> exact id⟩
  loopless := ⟨by rintro (a | a) h <;> exact h⟩

def footprint {V : Set X} (a : ArcNode V) : Set X :=
  match a with
    | .inl v => {v.1}
    | .inr E => closure E.1

/-- Exact graph endpoint data derived from a finite geometric patch cover. -/
theorem geometric_edge_endpoints {ι : Type*} [Finite ι] [T2Space X]
    (P : ι → IntervalPatch X) (hCover : ∀ x : X, ∃ i : ι, x ∈ (P i).trace) :
    (geometricEdges (patchVertices P)).Finite ∧
      ∀ E : geometricEdges (patchVertices P),
        ∃ a b : patchVertices P, a ≠ b ∧ closure E.1 \ E.1 = {a.1,b.1} := by
  obtain ⟨hFin,hE⟩ := finite_geometric_edges P hCover
  refine ⟨hFin,?_⟩
  intro E
  obtain ⟨x,hx,hComp⟩ := E.2
  obtain ⟨i,I,hO,_,hBoundary⟩ := hE x hx
  let a : patchVertices P := ⟨(P i).curve I.left,I.left_vertex⟩
  let b : patchVertices P := ⟨(P i).curve I.right,I.right_vertex⟩
  refine ⟨a,b,fun h => I.left_ne_right_vertex (congrArg Subtype.val h),?_⟩
  rw [hComp,hO,hBoundary]

theorem geometric_edge_subset_compl {V : Set X} (E : geometricEdges V) : E.1 ⊆ Vᶜ := by
  obtain ⟨x,_,h⟩ := E.2
  rw [h]
  exact connectedComponentIn_subset _ _

theorem geometric_edge_overlap {V : Set X} {E F : geometricEdges V} {x : X}
    (hE : x ∈ E.1) (hF : x ∈ F.1) : E = F := by
  apply Subtype.ext
  obtain ⟨p,_,hp⟩ := E.2
  obtain ⟨q,_,hq⟩ := F.2
  exact hp.trans ((connectedComponentIn_eq (hp ▸ hE)).trans
    ((connectedComponentIn_eq (hq ▸ hF)).symm.trans hq.symm))

variable [T2Space X]

omit [T2Space X] in
/-- Adjacent graph nodes have intersecting footprints. -/
theorem adjacent_footprints_nonempty {V : Set X} {a b : ArcNode V}
    (h : (incidenceGraph V).Adj a b) : (footprint a ∩ footprint b).Nonempty := by
  rcases a with a | a <;> rcases b with b | b
  · exact (show False from h).elim
  · exact ⟨a.1,rfl,h⟩
  · exact ⟨b.1,h,rfl⟩
  · exact (show False from h).elim

/-- Two footprint pieces intersect only within a single graph component. -/
theorem reachable_of_overlapping_footprints {V : Set X}
    (hEnd : ∀ E : geometricEdges V, ∃ a b : V, a ≠ b ∧ closure E.1 \ E.1 = {a.1,b.1})
    {a b : ArcNode V} (h : (footprint a ∩ footprint b).Nonempty) :
    (incidenceGraph V).Reachable a b := by
  obtain ⟨x,hxA,hxB⟩ := h
  rcases a with a | a <;> rcases b with b | b
  · have hA : x = a.1 := hxA
    have hB : x = b.1 := hxB
    have he : a = b := Subtype.ext (hA.symm.trans hB)
    subst b
    exact Reachable.refl _
  · have hA : x = a.1 := hxA
    have h : a.1 ∈ closure b.1 := by
      change x ∈ closure b.1 at hxB
      simpa only [hA] using hxB
    exact Adj.reachable (show (incidenceGraph V).Adj (.inl a) (.inr b) from h)
  · have hB : x = b.1 := hxB
    have h : b.1 ∈ closure a.1 := by
      change x ∈ closure a.1 at hxA
      simpa only [hB] using hxA
    exact Adj.reachable (show (incidenceGraph V).Adj (.inr a) (.inl b) from h)
  · by_cases hxV : x ∈ V
    · let q : V := ⟨x,hxV⟩
      have hA : (incidenceGraph V).Adj (.inr a) (.inl q) := hxA
      have hB : (incidenceGraph V).Adj (.inl q) (.inr b) := hxB
      exact hA.reachable.trans hB.reachable
    · have hMem (E : geometricEdges V) (hxE : x ∈ closure E.1) : x ∈ E.1 := by
        by_contra hNot
        obtain ⟨u,v,_,hBd⟩ := hEnd E
        have hh : x ∈ closure E.1 \ E.1 := ⟨hxE,hNot⟩
        rw [hBd] at hh
        rcases hh with h | h
        · exact hxV (h.symm ▸ u.2)
        · exact hxV (h.symm ▸ v.2)
      have he : a = b := geometric_edge_overlap (hMem a hxA) (hMem b hxB)
      subst b
      exact Reachable.refl _

omit [T2Space X] in
/-- Every point belongs to a vertex or to a geometric edge of the trace. -/
theorem footprint_covers (V : Set X) (x : X) : ∃ a : ArcNode V, x ∈ footprint a := by
  by_cases hx : x ∈ V
  · exact ⟨.inl ⟨x,hx⟩,rfl⟩
  · let E : geometricEdges V := ⟨connectedComponentIn Vᶜ x,x,hx,rfl⟩
    exact ⟨.inr E,subset_closure (mem_connectedComponentIn hx)⟩

omit [T2Space X] in
theorem footprint_preconnected {V : Set X} (a : ArcNode V) : IsPreconnected (footprint a) := by
  rcases a with v | E
  · exact isPreconnected_singleton
  · obtain ⟨x,hx,hE⟩ := E.2
    change IsPreconnected (closure E.1)
    rw [hE]
    exact isPreconnected_connectedComponentIn.closure

theorem footprint_closed {V : Set X} (a : ArcNode V) : IsClosed (footprint a) := by
  rcases a with v | E
  · exact isClosed_singleton
  · exact isClosed_closure

def realizedComponent {V : Set X} (C : (incidenceGraph V).ConnectedComponent) : Set X :=
  ⋃ a : C.supp, footprint a.1

/-- Geometric realization of a component of the finite graph agrees with the
actual topological connected component of every point of its node footprints. -/
theorem realizedComponent_eq_topological_component {V : Set X} (hV : V.Finite)
    (hE : (geometricEdges V).Finite)
    (hEnd : ∀ E : geometricEdges V, ∃ a b : V, a ≠ b ∧ closure E.1 \ E.1 = {a.1,b.1})
    {a : ArcNode V} {x : X} (hx : x ∈ footprint a) :
    realizedComponent ((incidenceGraph V).connectedComponentMk a) = connectedComponent x := by
  letI : Finite V := hV.to_subtype
  letI : Finite (geometricEdges V) := hE.to_subtype
  let G := incidenceGraph V
  let C := G.connectedComponentMk a
  let S := realizedComponent C
  have hAux {p q : ArcNode V} (hP : footprint p ⊆ connectedComponent x)
      (hpq : G.Adj p q) : footprint q ⊆ connectedComponent x := by
    obtain ⟨y,hyP,hyQ⟩ := adjacent_footprints_nonempty hpq
    have hEq : connectedComponent x = connectedComponent y := connectedComponent_eq (hP hyP)
    rw [hEq]
    exact (footprint_preconnected q).subset_connectedComponent hyQ
  have hWalk {p q : ArcNode V} (w : G.Walk p q) :
      footprint p ⊆ connectedComponent x → footprint q ⊆ connectedComponent x := by
    induction w with
    | nil => exact id
    | cons h _ ih => exact fun hP => ih (hAux hP h)
  have hSub : S ⊆ connectedComponent x := by
    intro y hy
    obtain ⟨b,hyB⟩ := mem_iUnion.mp hy
    have hComp : G.connectedComponentMk b.1 = G.connectedComponentMk a := b.2
    have hReach : G.Reachable a b.1 := ConnectedComponent.exact hComp.symm
    obtain ⟨w⟩ := hReach
    exact hWalk w ((footprint_preconnected a).subset_connectedComponent hx) hyB
  have hCS : IsClosed S := isClosed_iUnion_of_finite fun b => footprint_closed b.1
  have hCompl : Sᶜ =
      ⋃ b : {b : ArcNode V | b ∉ C.supp}, footprint b.1 := by
    ext y
    constructor
    · intro hy
      obtain ⟨b,hyB⟩ := footprint_covers V y
      have hn : b ∉ C.supp := fun hb => hy (mem_iUnion.mpr ⟨⟨b,hb⟩,hyB⟩)
      exact mem_iUnion.mpr ⟨⟨b,hn⟩,hyB⟩
    · intro hy hyS
      obtain ⟨b,hyB⟩ := mem_iUnion.mp hy
      obtain ⟨c,hyC⟩ := mem_iUnion.mp hyS
      have hReach : G.Reachable b.1 c.1 :=
        reachable_of_overlapping_footprints hEnd ⟨y,hyB,hyC⟩
      exact b.2 ((ConnectedComponent.sound hReach).trans c.2)
  have hOS : IsOpen S := by
    rw [← isClosed_compl_iff,hCompl]
    exact isClosed_iUnion_of_finite fun b => footprint_closed b.1
  have hxS : x ∈ S := mem_iUnion.mpr ⟨⟨a,rfl⟩,hx⟩
  exact le_antisymm hSub (IsClopen.connectedComponent_subset ⟨hCS,hOS⟩ hxS)

/-- All vertices and all barycenters of the actual graph have valence at most two. -/
theorem incidence_graph_at_most_two {V : Set X} (hV : V.Finite)
    (hEnd : ∀ E : geometricEdges V, ∃ a b : V, a ≠ b ∧ closure E.1 \ E.1 = {a.1,b.1})
    (hLocal : ∀ x : X, ∃ (I : Set ℝ) (γ : ℝ → X), Convex ℝ I ∧ I.Nontrivial ∧
      IsOpenEmbedding (fun t : I => γ t.1) ∧ x ∈ γ '' I) :
    DegreeTwoGraph.AtMostTwoNeighbors (incidenceGraph V) := by
  intro z a b c
  rcases z with z | z <;> rcases a with a | a <;> rcases b with b | b <;> rcases c with c | c <;>
    first
    | exact fun h _ _ _ _ _ => (show False from h).elim
    | exact fun _ h _ _ _ _ => (show False from h).elim
    | exact fun _ _ h _ _ _ => (show False from h).elim
    | skip
  · intro h₁ h₂ h₃ n₁ n₂ n₃
    obtain ⟨_,C,D,hM⟩ := incident_edges_nonempty_and_at_most_two hLocal hV z.2
    have hIn (E : geometricEdges V) (hz : z.1 ∈ closure E.1) : E.1 ∈ incidentEdges V z.1 := by
      obtain ⟨x,hx,he⟩ := E.2
      exact ⟨x,hx,he,hz⟩
    have hA := hM (hIn a h₁)
    have hB := hM (hIn b h₂)
    have hC := hM (hIn c h₃)
    simp only [mem_insert_iff,mem_singleton_iff] at hA hB hC
    rcases hA with ha | ha <;> rcases hB with hb | hb <;> rcases hC with hc | hc <;>
      first
      | exact n₁ (congrArg Sum.inr (Subtype.ext (ha.trans hb.symm)))
      | exact n₂ (congrArg Sum.inr (Subtype.ext (ha.trans hc.symm)))
      | exact n₃ (congrArg Sum.inr (Subtype.ext (hb.trans hc.symm)))
  · intro h₁ h₂ h₃ n₁ n₂ n₃
    obtain ⟨p,q,_,hBd⟩ := hEnd z
    have hIn (x : V) (hx : x.1 ∈ closure z.1) : x.1 ∈ ({p.1,q.1} : Set X) := by
      rw [← hBd]
      exact ⟨hx,fun hi => geometric_edge_subset_compl z hi x.2⟩
    have hA := hIn a h₁
    have hB := hIn b h₂
    have hC := hIn c h₃
    simp only [mem_insert_iff,mem_singleton_iff] at hA hB hC
    rcases hA with ha | ha <;> rcases hB with hb | hb <;> rcases hC with hc | hc <;>
      first
      | exact n₁ (congrArg Sum.inl (Subtype.ext (ha.trans hb.symm)))
      | exact n₂ (congrArg Sum.inl (Subtype.ext (ha.trans hc.symm)))
      | exact n₃ (congrArg Sum.inl (Subtype.ext (hb.trans hc.symm)))

/-- The actual finite incidence graph supplies a spanning path on each
geometric component, with at most the one closing edge. -/
theorem realized_component_has_spanning_path {V : Set X} (hV : V.Finite)
    (hE : (geometricEdges V).Finite)
    (hEnd : ∀ E : geometricEdges V, ∃ a b : V, a ≠ b ∧ closure E.1 \ E.1 = {a.1,b.1})
    (hLocal : ∀ x : X, ∃ (I : Set ℝ) (γ : ℝ → X), Convex ℝ I ∧ I.Nontrivial ∧
      IsOpenEmbedding (fun t : I => γ t.1) ∧ x ∈ γ '' I)
    (C : (incidenceGraph V).ConnectedComponent) :
    ∃ (u v : C.supp) (p : C.toSimpleGraph.Walk u v), p.IsPath ∧
      (∀ w, w ∈ p.support) ∧
      (∀ i j : ℕ, i < j → j ≤ p.length → C.toSimpleGraph.Adj (p.getVert i) (p.getVert j) →
        j = i+1 ∨ (i = 0 ∧ j = p.length)) ∧
      (realizedComponent C = ⋃ (i : Fin (p.length+1)), footprint (p.getVert i).1) := by
  letI : Finite V := hV.to_subtype
  letI : Finite (geometricEdges V) := hE.to_subtype
  have hDegree := incidence_graph_at_most_two hV hEnd hLocal
  have hDegree' : DegreeTwoGraph.AtMostTwoNeighbors C.toSimpleGraph := by
    intro z a b c h₁ h₂ h₃ n₁ n₂ n₃
    exact hDegree z.1 a.1 b.1 c.1 h₁ h₂ h₃
      (fun h => n₁ (Subtype.ext h)) (fun h => n₂ (Subtype.ext h)) (fun h => n₃ (Subtype.ext h))
  obtain ⟨u,v,p,hP,hSpan,hMax⟩ :=
    DegreeTwoGraph.connected_degree_two_spanning_path hDegree' C.connected_toSimpleGraph
  refine ⟨u,v,p,hP,hSpan,hMax,?_⟩
  unfold realizedComponent
  ext x
  constructor
  · intro hx
    obtain ⟨w,hxW⟩ := mem_iUnion.mp hx
    obtain ⟨i,hi,hiP⟩ := Walk.mem_support_iff_exists_getVert.mp (hSpan w)
    exact mem_iUnion.mpr ⟨⟨i,by omega⟩,hi.symm ▸ hxW⟩
  · intro hx
    obtain ⟨i,hxi⟩ := mem_iUnion.mp hx
    exact mem_iUnion.mpr ⟨p.getVert i,hxi⟩

end CriticalEuler.CompactIntervalPatches
