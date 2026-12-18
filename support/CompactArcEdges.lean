import CompactIntervalPatches

/-! The finite geometric edges of a compact interval space. -/

open Set Filter Topology

namespace CriticalEuler.CompactIntervalPatches

variable {X : Type*} [TopologicalSpace X] [T2Space X]

private theorem compact_subarc_closed (P : IntervalPatch X) {a b : ℝ}
    (hs : Icc a b ⊆ Icc P.left P.right) :
    IsClosed (P.curve '' Icc a b) :=
  (isCompact_Icc.image_of_continuousOn (P.continuousOn.mono hs)).isClosed

/-- Any genuine open subarc of a compact patch is ambient open in the traced space. -/
theorem IntervalPatch.subarc_open (P : IntervalPatch X) {a b : ℝ}
    (ha : P.left ≤ a) (hb : b ≤ P.right) (hab : a < b) :
    IsOpen (P.curve '' Ioo a b) := by
  have hLeft : Icc P.left a ⊆ Icc P.left P.right :=
    Icc_subset_Icc le_rfl (hab.le.trans hb)
  have hRight : Icc b P.right ⊆ Icc P.left P.right :=
    Icc_subset_Icc (ha.trans hab.le) le_rfl
  have hEq : P.curve '' Ioo a b =
      P.curve '' Ioo P.left P.right \ (P.curve '' Icc P.left a ∪ P.curve '' Icc b P.right) := by
    ext x
    constructor
    · rintro ⟨s,hs,rfl⟩
      have hss : s ∈ Ioo P.left P.right := ⟨ha.trans_lt hs.1,hs.2.trans_le hb⟩
      refine ⟨mem_image_of_mem _ hss,?_⟩
      rintro (⟨t,ht,he⟩ | ⟨t,ht,he⟩)
      · have hEq := P.injOn (hLeft ht) (Ioo_subset_Icc_self hss) he
        exact hs.1.not_ge (hEq ▸ ht.2)
      · have hEq := P.injOn (hRight ht) (Ioo_subset_Icc_self hss) he
        exact hs.2.not_ge (hEq ▸ ht.1)
    · rintro ⟨⟨s,hs,rfl⟩,hNo⟩
      have hLow : a < s := by
        by_contra! h
        exact hNo (Or.inl (mem_image_of_mem _ ⟨hs.1.le,h⟩))
      have hHi : s < b := by
        by_contra! h
        exact hNo (Or.inr (mem_image_of_mem _ ⟨h,hs.2.le⟩))
      exact mem_image_of_mem _ ⟨hLow,hHi⟩
  rw [hEq]
  exact P.interior_open.sdiff ((compact_subarc_closed P hLeft).union
    (compact_subarc_closed P hRight))

/-- A glued edge retains its actual open and closed subarc in an original patch. -/
structure IntervalEdge (P : IntervalPatch X) (V : Set X) where
  left : ℝ
  right : ℝ
  ordered : left < right
  lower : P.left ≤ left
  upper : right ≤ P.right
  left_vertex : P.curve left ∈ V
  right_vertex : P.curve right ∈ V
  no_internal_vertex : ∀ t ∈ Ioo left right, P.curve t ∉ V

variable {P : IntervalPatch X} {V : Set X}

def IntervalEdge.openTrace (E : IntervalEdge P V) : Set X := P.curve '' Ioo E.left E.right

def IntervalEdge.closedTrace (E : IntervalEdge P V) : Set X := P.curve '' Icc E.left E.right

omit [T2Space X] in
private theorem IntervalEdge.coordinate_subset (E : IntervalEdge P V) :
    Icc E.left E.right ⊆ Icc P.left P.right := Icc_subset_Icc E.lower E.upper

omit [T2Space X] in
theorem IntervalEdge.left_ne_right_vertex (E : IntervalEdge P V) :
    P.curve E.left ≠ P.curve E.right :=
  fun h => E.ordered.ne (P.injOn (E.coordinate_subset ⟨le_rfl,E.ordered.le⟩)
    (E.coordinate_subset ⟨E.ordered.le,le_rfl⟩) h)

theorem IntervalEdge.open_trace_isOpen (E : IntervalEdge P V) : IsOpen E.openTrace :=
  P.subarc_open E.lower E.upper E.ordered

theorem IntervalEdge.closed_trace_isClosed (E : IntervalEdge P V) : IsClosed E.closedTrace :=
  compact_subarc_closed P E.coordinate_subset

omit [T2Space X] in
theorem IntervalEdge.open_trace_preconnected (E : IntervalEdge P V) : IsPreconnected E.openTrace :=
  isPreconnected_Ioo.image _ (P.continuousOn.mono (Ioo_subset_Icc_self.trans E.coordinate_subset))

omit [T2Space X] in
theorem IntervalEdge.open_trace_subset_compl (E : IntervalEdge P V) : E.openTrace ⊆ Vᶜ := by
  rintro x ⟨t,ht,rfl⟩
  exact E.no_internal_vertex t ht

omit [T2Space X] in
theorem IntervalEdge.closed_eq_open_union_vertices (E : IntervalEdge P V) :
    E.closedTrace = E.openTrace ∪ {P.curve E.left,P.curve E.right} := by
  ext x
  constructor
  · rintro ⟨t,ht,rfl⟩
    rcases eq_or_lt_of_le ht.1 with hl | hl
    · exact Or.inr (Or.inl (congrArg P.curve hl.symm))
    rcases eq_or_lt_of_le ht.2 with hr | hr
    · exact Or.inr (Or.inr (congrArg P.curve hr))
    · exact Or.inl (mem_image_of_mem _ ⟨hl,hr⟩)
  · rintro (⟨t,ht,rfl⟩ | rfl | rfl)
    · exact mem_image_of_mem _ (Ioo_subset_Icc_self ht)
    · exact mem_image_of_mem _ ⟨le_rfl,E.ordered.le⟩
    · exact mem_image_of_mem _ ⟨E.ordered.le,le_rfl⟩

theorem IntervalEdge.closure_open_trace (E : IntervalEdge P V) :
    closure E.openTrace = E.closedTrace := by
  apply le_antisymm
  · apply closure_minimal _ E.closed_trace_isClosed
    exact image_mono Ioo_subset_Icc_self
  · rintro x ⟨t,ht,rfl⟩
    have hM := (P.continuousOn t (E.coordinate_subset ht)).mono
      (Ioo_subset_Icc_self.trans E.coordinate_subset)
    exact hM.mem_closure_image (by rwa [closure_Ioo E.ordered.ne])

theorem IntervalEdge.closure_open_trace_diff (E : IntervalEdge P V) :
    closure E.openTrace \ E.openTrace = {P.curve E.left,P.curve E.right} := by
  rw [E.closure_open_trace,E.closed_eq_open_union_vertices]
  ext x
  constructor
  · rintro ⟨hx,hNot⟩
    exact hx.resolve_left hNot
  · intro hx
    have hxV : x ∈ V := by
      rcases hx with rfl | rfl
      · exact E.left_vertex
      · exact E.right_vertex
    exact ⟨Or.inr hx, fun ht => E.open_trace_subset_compl ht hxV⟩

/-- Every prepared edge is an actual connected component of the vertex-free trace. -/
theorem IntervalEdge.connectedComponentIn_compl (E : IntervalEdge P V)
    {x : X} (hx : x ∈ E.openTrace) :
    connectedComponentIn Vᶜ x = E.openTrace := by
  let D : Set X := Vᶜ
  let J : Set D := (Subtype.val : D → X) ⁻¹' E.openTrace
  have hxD : x ∈ D := E.open_trace_subset_compl hx
  have hxJ : (⟨x,hxD⟩ : D) ∈ J := hx
  have hEqImg : (Subtype.val : D → X) '' J = E.openTrace := by
    rw [Subtype.image_preimage_coe,inter_eq_right.mpr E.open_trace_subset_compl]
  have hJClosedEq : J = (Subtype.val : D → X) ⁻¹' E.closedTrace := by
    ext y
    change y.1 ∈ E.openTrace ↔ y.1 ∈ E.closedTrace
    rw [E.closed_eq_open_union_vertices]
    constructor
    · exact Or.inl
    · rintro (h | h | h)
      · exact h
      · exact (y.2 (h.symm ▸ E.left_vertex)).elim
      · exact (y.2 (h.symm ▸ E.right_vertex)).elim
  have hJOpen : IsOpen J := E.open_trace_isOpen.preimage continuous_subtype_val
  have hJClosed : IsClosed J := hJClosedEq ▸ E.closed_trace_isClosed.preimage continuous_subtype_val
  have hJPre : IsPreconnected J := IsInducing.subtypeVal.isPreconnected_image.mp
    (hEqImg.symm ▸ E.open_trace_preconnected)
  have hJComp : connectedComponent (⟨x,hxD⟩ : D) = J :=
    le_antisymm (IsClopen.connectedComponent_subset ⟨hJClosed,hJOpen⟩ hxJ)
      (hJPre.subset_connectedComponent hxJ)
  rw [connectedComponentIn_eq_image hxD,hJComp,hEqImg]

/-- Positions of removed vertices in an original patch. -/
def IntervalPatch.cutCoordinates (P : IntervalPatch X) (V : Set X) : Set ℝ :=
  Icc P.left P.right ∩ P.curve ⁻¹' V

omit [T2Space X] in
theorem IntervalPatch.cutCoordinates_finite (P : IntervalPatch X) {V : Set X}
    (hV : V.Finite) : (P.cutCoordinates V).Finite :=
  Set.Finite.of_injOn (f := P.curve) (s := P.cutCoordinates V) (t := V)
    (fun _ h => h.2) (P.injOn.mono inter_subset_left) hV

omit [T2Space X] in
/-- Nearest deleted coordinates on the two sides of a point in a patch
give its actual open interval edge. -/
theorem IntervalPatch.exists_edge_at (P : IntervalPatch X) {V : Set X} (hV : V.Finite)
    (hL : P.curve P.left ∈ V) (hR : P.curve P.right ∈ V)
    {x : X} (hxP : x ∈ P.trace) (hxV : x ∉ V) :
    ∃ E : IntervalEdge P V, x ∈ E.openTrace := by
  classical
  obtain ⟨t,ht,rfl⟩ := hxP
  let D := P.cutCoordinates V
  have hD : D.Finite := P.cutCoordinates_finite hV
  have hDL : P.left ∈ D := ⟨⟨le_rfl,P.ordered.le⟩,hL⟩
  have hDR : P.right ∈ D := ⟨⟨P.ordered.le,le_rfl⟩,hR⟩
  have htD : t ∉ D := fun h => hxV h.2
  let A := D ∩ Iic t
  let B := D ∩ Ici t
  have hA : A.Finite := hD.subset inter_subset_left
  have hB : B.Finite := hD.subset inter_subset_left
  have hAn : hA.toFinset.Nonempty := ⟨P.left,hA.mem_toFinset.mpr ⟨hDL,ht.1⟩⟩
  have hBn : hB.toFinset.Nonempty := ⟨P.right,hB.mem_toFinset.mpr ⟨hDR,ht.2⟩⟩
  obtain ⟨a,ha,hMax⟩ := Finset.exists_max_image hA.toFinset id hAn
  obtain ⟨b,hb,hMin⟩ := Finset.exists_min_image hB.toFinset id hBn
  have ha' := hA.mem_toFinset.mp ha
  have hb' := hB.mem_toFinset.mp hb
  have hAt : a < t := lt_of_le_of_ne ha'.2 (fun h => htD (h ▸ ha'.1))
  have htB : t < b := lt_of_le_of_ne hb'.2 (fun h => htD (h.symm ▸ hb'.1))
  have hNo (s : ℝ) (hs : s ∈ Ioo a b) : P.curve s ∉ V := by
    intro hsV
    have hsD : s ∈ D := ⟨⟨ha'.1.1.1.trans hs.1.le,hs.2.le.trans hb'.1.1.2⟩,hsV⟩
    rcases le_or_gt s t with h | h
    · exact hs.1.not_ge (hMax _ (hA.mem_toFinset.mpr ⟨hsD,h⟩))
    · exact hs.2.not_ge (hMin _ (hB.mem_toFinset.mpr ⟨hsD,h.le⟩))
  let E : IntervalEdge P V := ⟨a,b,hAt.trans htB,ha'.1.1.1,hb'.1.1.2,
    ha'.1.2,hb'.1.2,hNo⟩
  exact ⟨E,mem_image_of_mem _ ⟨hAt,htB⟩⟩

/-- All closed patch endpoints are chosen as graph vertices. -/
def patchVertices {ι : Type*} (P : ι → IntervalPatch X) : Set X :=
  ⋃ i, {(P i).curve (P i).left,(P i).curve (P i).right}

omit [T2Space X] in
theorem patchVertices_finite {ι : Type*} [Finite ι] (P : ι → IntervalPatch X) :
    (patchVertices P).Finite := by
  unfold patchVertices
  exact Set.finite_iUnion fun _ => (Set.finite_singleton _).insert _

/-- Finite graph decomposition of the compact trace into the removed vertices and
the connected open subarcs between their nearest consecutive coordinates. -/
theorem finite_geometric_edges {ι : Type*} [Finite ι] (P : ι → IntervalPatch X)
    (hCover : ∀ x : X, ∃ i : ι, x ∈ (P i).trace) :
    let V := patchVertices P
    ({C : Set X | ∃ x ∉ V, C = connectedComponentIn Vᶜ x}).Finite ∧
      ∀ x ∉ V, ∃ (i : ι) (E : IntervalEdge (P i) V),
        connectedComponentIn Vᶜ x = E.openTrace ∧
          closure E.openTrace = E.closedTrace ∧
          closure E.openTrace \ E.openTrace = {(P i).curve E.left,(P i).curve E.right} := by
  let V := patchVertices P
  have hV : V.Finite := patchVertices_finite P
  have hEdges (x : X) (hx : x ∉ V) : ∃ i : ι, ∃ E : IntervalEdge (P i) V,
      connectedComponentIn Vᶜ x = E.openTrace := by
    obtain ⟨i,hi⟩ := hCover x
    have hL : (P i).curve (P i).left ∈ V := mem_iUnion.mpr ⟨i,Or.inl rfl⟩
    have hR : (P i).curve (P i).right ∈ V := mem_iUnion.mpr ⟨i,Or.inr rfl⟩
    obtain ⟨E,hEdgePoint⟩ := (P i).exists_edge_at hV hL hR hi hx
    exact ⟨i,E,E.connectedComponentIn_compl hEdgePoint⟩
  refine ⟨?_,fun x hx => ?_⟩
  · let family (i : ι) : Set (Set X) :=
      ⋃ a ∈ (P i).cutCoordinates V, ⋃ b ∈ (P i).cutCoordinates V, {(P i).curve '' Ioo a b}
    have hFam (i : ι) : (family i).Finite := by
      unfold family
      exact ((P i).cutCoordinates_finite hV).biUnion fun _ _ =>
        ((P i).cutCoordinates_finite hV).biUnion fun _ _ => Set.finite_singleton _
    refine (Set.finite_iUnion hFam).subset ?_
    rintro C ⟨x,hx,rfl⟩
    obtain ⟨i,E,hEq⟩ := hEdges x hx
    have hLc : E.left ∈ (P i).cutCoordinates V :=
      ⟨E.coordinate_subset ⟨le_rfl,E.ordered.le⟩,E.left_vertex⟩
    have hRc : E.right ∈ (P i).cutCoordinates V :=
      ⟨E.coordinate_subset ⟨E.ordered.le,le_rfl⟩,E.right_vertex⟩
    rw [hEq]
    exact mem_iUnion.mpr ⟨i,mem_iUnion.mpr ⟨E.left,mem_iUnion.mpr ⟨hLc,
      mem_iUnion.mpr ⟨E.right,mem_iUnion.mpr ⟨hRc,rfl⟩⟩⟩⟩⟩
  · obtain ⟨i,E,hEq⟩ := hEdges x hx
    exact ⟨i,E,hEq,E.closure_open_trace,E.closure_open_trace_diff⟩

end CriticalEuler.CompactIntervalPatches
