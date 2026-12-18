import CapBoundaryCircle

/-! Local two-sided collars propagate the frontier of a complementary component around
an entire connected closed trace. -/

open Set Filter Topology

namespace CriticalEuler.ComplementSides

open CapBoundaryCircle

structure LocalSides {X : Type*} [TopologicalSpace X] (J : Set X) (p : X) where
  neighborhood : Set X
  upper : Set X
  lower : Set X
  open_neighborhood : IsOpen neighborhood
  mem_neighborhood : p ∈ neighborhood
  cover : neighborhood ∩ Jᶜ = upper ∪ lower
  upper_connected : IsPreconnected upper
  lower_connected : IsPreconnected lower
  upper_nonempty : upper.Nonempty
  lower_nonempty : lower.Nonempty
  trace_in_upper_closure : J ∩ neighborhood ⊆ closure upper
  trace_in_lower_closure : J ∩ neighborhood ⊆ closure lower

/-- If the local trace is straightened to the horizontal diameter of a rectangle, its two
complementary half-rectangles give the required connected sides and closure inclusions. -/
noncomputable def LocalSides.of_flattened_trace {J : Set Plane} {p : Plane}
    (e : OpenPartialHomeomorph Plane Plane) (hp : p ∈ e.source)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hTarget : e.target = Ioo (-a) a ×ˢ Ioo (-b) b)
    (hLine : ∀ x ∈ e.source, x ∈ J ↔ (e x).2 = 0) :
    LocalSides J p := by
  let T := e.target
  let U := Ioo (-a) a ×ˢ Ioo 0 b
  let V := Ioo (-a) a ×ˢ Ioo (-b) 0
  have ha' : -a < 0 := neg_lt_zero.mpr ha
  have hb' : -b < 0 := neg_lt_zero.mpr hb
  have hUT : U ⊆ T := by
    intro y hy
    rw [show T = _ from hTarget]
    exact ⟨hy.1, hb'.trans hy.2.1, hy.2.2⟩
  have hVT : V ⊆ T := by
    intro y hy
    rw [show T = _ from hTarget]
    exact ⟨hy.1, hy.2.1, hy.2.2.trans hb⟩
  have hC : ContinuousOn e.symm T := e.symm.continuousOn
  have hU : IsPreconnected U := ((convex_Ioo _ _).prod (convex_Ioo _ _)).isPreconnected
  have hV : IsPreconnected V := ((convex_Ioo _ _).prod (convex_Ioo _ _)).isPreconnected
  have hUn : U.Nonempty := ⟨(0, b / 2), ⟨ha', ha⟩, by dsimp; linarith, by dsimp; linarith⟩
  have hVn : V.Nonempty := ⟨(0, -b / 2), ⟨ha', ha⟩, by dsimp; linarith, by dsimp; linarith⟩
  refine ⟨e.source, e.symm '' U, e.symm '' V, e.open_source, hp, ?_,
    hU.image _ (hC.mono hUT), hV.image _ (hC.mono hVT), hUn.image _, hVn.image _, ?_, ?_⟩
  · ext x
    constructor
    · intro hx
      have hxt := e.map_source hx.1
      change e x ∈ e.target at hxt
      rw [hTarget] at hxt
      have hne : (e x).2 ≠ 0 := (hLine x hx.1).not.mp hx.2
      rcases lt_or_gt_of_ne hne with h | h
      · exact Or.inr ⟨e x, ⟨hxt.1, hxt.2.1, h⟩, e.left_inv hx.1⟩
      · exact Or.inl ⟨e x, ⟨hxt.1, h, hxt.2.2⟩, e.left_inv hx.1⟩
    · rintro (⟨y, hy, rfl⟩ | ⟨y, hy, rfl⟩)
      · have hY := hUT hy
        have hSource := e.map_target hY
        refine ⟨hSource, ?_⟩
        rw [mem_compl_iff, hLine _ hSource, e.right_inv hY]
        exact hy.2.1.ne'
      · have hY := hVT hy
        have hSource := e.map_target hY
        refine ⟨hSource, ?_⟩
        rw [mem_compl_iff, hLine _ hSource, e.right_inv hY]
        exact hy.2.2.ne
  · intro x hx
    have hxt := e.map_source hx.2
    have ht' : e x ∈ Ioo (-a) a ×ˢ Ioo (-b) b := hTarget ▸ hxt
    have hz := (hLine x hx.2).mp hx.1
    have hc : e x ∈ closure U := by
      rw [show U = _ from rfl, closure_prod_eq, closure_Ioo hb.ne]
      refine ⟨subset_closure ht'.1, ?_⟩
      rw [hz]
      exact ⟨le_rfl, hb.le⟩
    have hCont := (hC (e x) hxt).mono hUT
    exact e.left_inv hx.2 ▸ hCont.mem_closure_image hc
  · intro x hx
    have hxt := e.map_source hx.2
    have ht' : e x ∈ Ioo (-a) a ×ˢ Ioo (-b) b := hTarget ▸ hxt
    have hz := (hLine x hx.2).mp hx.1
    have hc : e x ∈ closure V := by
      rw [show V = _ from rfl, closure_prod_eq, closure_Ioo hb'.ne]
      refine ⟨subset_closure ht'.1, ?_⟩
      rw [hz]
      exact ⟨hb'.le, le_rfl⟩
    have hCont := (hC (e x) hxt).mono hVT
    exact e.left_inv hx.2 ▸ hCont.mem_closure_image hc

/-- A component touching a local two-sided collar contains one of its sides, hence its
frontier covers the entire trace inside that collar. -/
theorem frontier_contains_local_trace
    {X : Type*} [TopologicalSpace X] [LocallyConnectedSpace X] {J : Set X} (hJ : IsClosed J)
    {x p : X} (side : LocalSides J p) (hp : p ∈ frontier (connectedComponentIn Jᶜ x)) :
    J ∩ side.neighborhood ⊆ frontier (connectedComponentIn Jᶜ x) := by
  let A := connectedComponentIn Jᶜ x
  have hAJ : A ⊆ Jᶜ := connectedComponentIn_subset Jᶜ x
  have hOpen : IsOpen A := hJ.isOpen_compl.connectedComponentIn
  have hP : p ∈ closure A := hp.1
  obtain ⟨q, hqW, hqA⟩ := mem_closure_iff.mp hP _ side.open_neighborhood side.mem_neighborhood
  have hqSide : q ∈ side.upper ∪ side.lower := side.cover ▸ ⟨hqW, hAJ hqA⟩
  have hClaim {S : Set X} (hS : IsPreconnected S) (hSq : q ∈ S)
      (hSout : S ⊆ Jᶜ) (hIncl : J ∩ side.neighborhood ⊆ closure S) :
      J ∩ side.neighborhood ⊆ frontier A := by
    have hScomp : S ⊆ connectedComponentIn Jᶜ q := hS.subset_connectedComponentIn hSq hSout
    have hEq : A = connectedComponentIn Jᶜ q := connectedComponentIn_eq hqA
    have hScomp' : S ⊆ A := by rw [hEq]; exact hScomp
    intro y hy
    rw [frontier, hOpen.interior_eq]
    exact ⟨closure_mono hScomp' (hIncl hy), fun h ↦ hAJ h hy.1⟩
  rcases hqSide with h | h
  · exact hClaim side.upper_connected h
      (fun y hy ↦ (show y ∈ side.neighborhood ∩ Jᶜ from side.cover.symm ▸ Or.inl hy).2)
      side.trace_in_upper_closure
  · exact hClaim side.lower_connected h
      (fun y hy ↦ (show y ∈ side.neighborhood ∩ Jᶜ from side.cover.symm ▸ Or.inr hy).2)
      side.trace_in_lower_closure

/-- A connected closed trace with two-sided local collars is the entire frontier of each
of its complementary components. This reduces the frontier equality to local geometry. -/
theorem frontier_eq_trace_of_local_sides
    {X : Type*} [TopologicalSpace X] [LocallyConnectedSpace X] [PreconnectedSpace X]
    {J : Set X} (hJ : IsClosed J) (hConn : IsConnected J)
    (hSide : ∀ p ∈ J, Nonempty (LocalSides J p)) {x : X} (hx : x ∉ J) :
    frontier (connectedComponentIn Jᶜ x) = J := by
  let A := connectedComponentIn Jᶜ x
  have hFront : frontier A ⊆ J := frontier_component_complement_subset hJ x
  have hAn : A.Nonempty := ⟨x, mem_connectedComponentIn hx⟩
  obtain ⟨y, hyJ⟩ := hConn.nonempty
  have hAnti : A ≠ univ := by
    intro he
    have hyA : y ∈ A := he.symm ▸ mem_univ _
    exact connectedComponentIn_subset Jᶜ x hyA hyJ
  obtain ⟨z, hz⟩ := nonempty_frontier_iff.mpr ⟨hAn, hAnti⟩
  let F : Set J := (Subtype.val : J → X) ⁻¹' frontier A
  have hF : IsClopen F := by
    constructor
    · exact isClosed_frontier.preimage continuous_subtype_val
    · rw [isOpen_iff_mem_nhds]
      intro v hv
      obtain ⟨side⟩ := hSide v v.2
      refine Filter.mem_of_superset
        ((side.open_neighborhood.preimage continuous_subtype_val).mem_nhds side.mem_neighborhood) ?_
      intro q hq
      exact frontier_contains_local_trace hJ side hv ⟨q.2, hq⟩
  have hSpace : PreconnectedSpace J := isPreconnected_iff_preconnectedSpace.mp hConn.isPreconnected
  letI := hSpace
  have hAll := hF.eq_univ (show F.Nonempty from ⟨⟨z, hFront hz⟩, hz⟩)
  apply Subset.antisymm hFront
  intro v hv
  exact (show (⟨v, hv⟩ : J) ∈ F from hAll ▸ mem_univ _)

/-- The same local hypotheses bound the number of complementary components by two. -/
theorem at_most_two_complementary_components_of_local_sides
    {X : Type*} [TopologicalSpace X] [LocallyConnectedSpace X] [PreconnectedSpace X]
    {J : Set X} (hJ : IsClosed J) (hConn : IsConnected J)
    (hSide : ∀ p ∈ J, Nonempty (LocalSides J p)) :
    ∃ x₁ ∉ J, ∃ x₂ ∉ J, ∀ x ∉ J,
      connectedComponentIn Jᶜ x = connectedComponentIn Jᶜ x₁ ∨
      connectedComponentIn Jᶜ x = connectedComponentIn Jᶜ x₂ := by
  obtain ⟨p, hp⟩ := hConn.nonempty
  obtain ⟨side⟩ := hSide p hp
  obtain ⟨x₁, hx₁⟩ := side.upper_nonempty
  obtain ⟨x₂, hx₂⟩ := side.lower_nonempty
  have hU : side.upper ⊆ side.neighborhood ∩ Jᶜ := fun y hy ↦ side.cover.symm ▸ Or.inl hy
  have hL : side.lower ⊆ side.neighborhood ∩ Jᶜ := fun y hy ↦ side.cover.symm ▸ Or.inr hy
  refine ⟨x₁, (hU hx₁).2, x₂, (hL hx₂).2, ?_⟩
  intro x hx
  let A := connectedComponentIn Jᶜ x
  have hf : frontier A = J := frontier_eq_trace_of_local_sides hJ hConn hSide hx
  have hP : p ∈ closure A := frontier_subset_closure (hf.symm ▸ hp)
  obtain ⟨q, hqW, hqA⟩ := mem_closure_iff.mp hP _ side.open_neighborhood side.mem_neighborhood
  have hqS : q ∈ side.upper ∪ side.lower := side.cover ▸
    ⟨hqW, (connectedComponentIn_subset Jᶜ x hqA)⟩
  rcases hqS with h | h
  · apply Or.inl
    exact (connectedComponentIn_eq hqA).trans (connectedComponentIn_eq
      (side.upper_connected.subset_connectedComponentIn hx₁ (fun _ hy ↦ (hU hy).2) h)).symm
  · apply Or.inr
    exact (connectedComponentIn_eq hqA).trans (connectedComponentIn_eq
      (side.lower_connected.subset_connectedComponentIn hx₂ (fun _ hy ↦ (hL hy).2) h)).symm

/-- A connected trace with two-sided collars and two distinguished
different complementary components has exactly those open sides. -/
theorem two_complementary_sides_of_distinct_components
    {X : Type*} [TopologicalSpace X] [LocallyConnectedSpace X] [PreconnectedSpace X]
    {J : Set X} (hJ : IsClosed J) (hJc : IsConnected J)
    (hLoc : ∀ p ∈ J, Nonempty (LocalSides J p))
    {x z : X} (hx : x ∉ J) (hz : z ∉ J)
    (hNe : z ∉ connectedComponentIn Jᶜ x) :
    let A := connectedComponentIn Jᶜ x
    let E := connectedComponentIn Jᶜ z
    IsOpen E ∧ Disjoint A E ∧ Jᶜ = A ∪ E ∧ J ⊆ closure E := by
  intro A E
  have hXZ : A ≠ E := by
    intro h
    apply hNe
    change z ∈ A
    rw [h]
    exact mem_connectedComponentIn hz
  obtain ⟨u,hu,v,hv,hTwo⟩ := at_most_two_complementary_components_of_local_sides hJ hJc hLoc
  have hCase (w : X) (hw : w ∉ J) :
      connectedComponentIn Jᶜ w = A ∨ connectedComponentIn Jᶜ w = E := by
    have hX := hTwo x hx
    have hZ := hTwo z hz
    change A = _ ∨ A = _ at hX
    change E = _ ∨ E = _ at hZ
    rcases hX with hX | hX <;> rcases hZ with hZ | hZ
    · exact (hXZ (hX.trans hZ.symm)).elim
    · exact (hTwo w hw).imp (fun h => h.trans hX.symm) (fun h => h.trans hZ.symm)
    · exact (hTwo w hw).elim (fun h => Or.inr (h.trans hZ.symm)) (fun h => Or.inl (h.trans hX.symm))
    · exact (hXZ (hX.trans hZ.symm)).elim
  refine ⟨hJ.isOpen_compl.connectedComponentIn,?_,?_,?_⟩
  · apply Set.disjoint_left.mpr
    intro w hwA hwE
    exact hXZ ((connectedComponentIn_eq hwA).trans (connectedComponentIn_eq hwE).symm)
  · apply Subset.antisymm
    · intro w hw
      rcases hCase w hw with h | h
      · exact Or.inl (h ▸ mem_connectedComponentIn hw)
      · exact Or.inr (h ▸ mem_connectedComponentIn hw)
    · exact union_subset (connectedComponentIn_subset _ _) (connectedComponentIn_subset _ _)
  · rw [← frontier_eq_trace_of_local_sides hJ hJc hLoc hz]
    exact frontier_subset_closure

end CriticalEuler.ComplementSides

#print axioms CriticalEuler.ComplementSides.LocalSides.of_flattened_trace
#print axioms CriticalEuler.ComplementSides.frontier_contains_local_trace
#print axioms CriticalEuler.ComplementSides.frontier_eq_trace_of_local_sides
#print axioms CriticalEuler.ComplementSides.at_most_two_complementary_components_of_local_sides
