import IntervalIncidenceGraph

/-! Traverse the entire geometric component as a path or a once-around loop. -/

open Set Topology SimpleGraph

namespace CriticalEuler.CompactIntervalPatches

variable {X : Type*} [TopologicalSpace X] {V : Set X}

def originalVertex (a : ArcNode V) : Prop := ∃ v : V, a = Sum.inl v

theorem incidence_adj_opposite {a b : ArcNode V} (h : (incidenceGraph V).Adj a b) :
    originalVertex a ↔ ¬ originalVertex b := by
  rcases a with a | a <;> rcases b with b | b
  · exact (show False from h).elim
  · simp [originalVertex]
  · simp [originalVertex]
  · exact (show False from h).elim

private theorem endpoints_in_component (C : (incidenceGraph V).ConnectedComponent)
    {E : geometricEdges V} (hE : Sum.inr E ∈ C.supp)
    (hEnd : ∃ a b : V, a ≠ b ∧ closure E.1 \ E.1 = {a.1,b.1}) :
    ∃ a b : C.supp, a ≠ b ∧ C.toSimpleGraph.Adj ⟨.inr E,hE⟩ a ∧
      C.toSimpleGraph.Adj ⟨.inr E,hE⟩ b := by
  obtain ⟨a,b,hab,hEnds⟩ := hEnd
  have ha : a.1 ∈ closure E.1 := by
    have h : a.1 ∈ closure E.1 \ E.1 := by rw [hEnds]; exact Or.inl rfl
    exact h.1
  have hb : b.1 ∈ closure E.1 := by
    have h : b.1 ∈ closure E.1 \ E.1 := by rw [hEnds]; exact Or.inr rfl
    exact h.1
  have hA : (incidenceGraph V).Adj (.inr E) (.inl a) := ha
  have hB : (incidenceGraph V).Adj (.inr E) (.inl b) := hb
  let A : C.supp := ⟨.inl a,C.mem_supp_of_adj_mem_supp hE hA⟩
  let B : C.supp := ⟨.inl b,C.mem_supp_of_adj_mem_supp hE hB⟩
  exact ⟨A,B,fun he => hab (Sum.inl.inj (congrArg Subtype.val he)),hA,hB⟩

private theorem start_adj_unique_without_closing {C : (incidenceGraph V).ConnectedComponent}
    {u v : C.supp} {p : C.toSimpleGraph.Walk u v}
    (hSpan : ∀ w, w ∈ p.support)
    (hOrder : ∀ i j : ℕ, i < j → j ≤ p.length → C.toSimpleGraph.Adj (p.getVert i) (p.getVert j) →
      j = i+1 ∨ (i = 0 ∧ j = p.length))
    (hOpen : ¬C.toSimpleGraph.Adj u v)
    {w : C.supp} (hW : C.toSimpleGraph.Adj u w) : w = p.getVert 1 := by
  obtain ⟨i,hi,hBound⟩ := Walk.mem_support_iff_exists_getVert.mp (hSpan w)
  have hi₀ : 0 < i := by
    by_contra! h
    have h0 : i = 0 := by omega
    have he : u = w := (p.getVert_zero.symm.trans (h0 ▸ hi))
    exact hW.ne he
  have hAdj : C.toSimpleGraph.Adj (p.getVert 0) (p.getVert i) := by
    rw [p.getVert_zero,hi]
    exact hW
  rcases hOrder 0 i hi₀ hBound hAdj with h | h
  · simpa [h] using hi.symm
  · have he : v = w := (p.getVert_of_length_le h.2.ge).symm.trans hi
    exact (hOpen (he.symm ▸ hW)).elim

private theorem end_adj_unique_without_closing {C : (incidenceGraph V).ConnectedComponent}
    {u v : C.supp} {p : C.toSimpleGraph.Walk u v}
    (hSpan : ∀ w, w ∈ p.support)
    (hOrder : ∀ i j : ℕ, i < j → j ≤ p.length → C.toSimpleGraph.Adj (p.getVert i) (p.getVert j) →
      j = i+1 ∨ (i = 0 ∧ j = p.length))
    (hOpen : ¬C.toSimpleGraph.Adj u v)
    {w : C.supp} (hW : C.toSimpleGraph.Adj v w) : w = p.getVert (p.length-1) := by
  obtain ⟨i,hi,hBound⟩ := Walk.mem_support_iff_exists_getVert.mp (hSpan w)
  have hi₀ : i < p.length := by
    by_contra! h
    have he : v = w := (p.getVert_of_length_le h).symm.trans hi
    exact hW.ne he
  have hAdj : C.toSimpleGraph.Adj (p.getVert i) (p.getVert p.length) := by
    rw [hi,p.getVert_of_length_le le_rfl]
    exact hW.symm
  rcases hOrder i p.length hi₀ le_rfl hAdj with h | h
  · have he : p.length-1 = i := by omega
    rw [he]
    exact hi.symm
  · have he : u = w := p.getVert_zero.symm.trans (h.1 ▸ hi)
    exact (hOpen (he.symm ▸ hW.symm)).elim

/-- A traversal starts and ends at genuine original vertices. Its only
possible repeated occurrence is that its last vertex equals its first. -/
structure IncidenceTraversal (C : (incidenceGraph V).ConnectedComponent) where
  start : C.supp
  stop : C.supp
  walk : C.toSimpleGraph.Walk start stop
  positive : 0 < walk.length
  start_original : originalVertex start.1
  stop_original : originalVertex stop.1
  spans : ∀ w, w ∈ walk.support
  closed_length : start = stop → 3 ≤ walk.length
  only_endpoint_repetition : ∀ i j, i < j → j ≤ walk.length →
    walk.getVert i = walk.getVert j → i = 0 ∧ j = walk.length

private theorem traversal_from_closing_path {C : (incidenceGraph V).ConnectedComponent}
    {u v : C.supp} {p : C.toSimpleGraph.Walk u v} (hp : p.IsPath)
    (hSpan : ∀ w, w ∈ p.support) (hLen : 2 ≤ p.length)
    (hv : originalVertex v.1) (hClose : C.toSimpleGraph.Adj v u) :
    Nonempty (IncidenceTraversal C) := by
  let q : C.toSimpleGraph.Walk v v := Walk.cons hClose p
  have hCycle : q.IsCycle :=
    Walk.isCycle_iff_isPath_tail_and_le_length.mpr ⟨by simpa [q] using hp,by
      change 3 ≤ (Walk.cons hClose p).length
      rw [Walk.length_cons]; omega⟩
  refine ⟨⟨v,v,q,by change 0 < p.length+1; omega,hv,hv,
    fun w => by simp [q,hSpan w],fun _ => hCycle.three_le_length,?_⟩⟩
  intro i j hij hj hEq
  have hi : i = 0 := by
    by_contra h
    have he := hCycle.getVert_injOn (show 1 ≤ i ∧ i ≤ q.length by omega)
      (show 1 ≤ j ∧ j ≤ q.length by omega) hEq
    omega
  have hLenQ : 1 ≤ q.length := by change 1 ≤ p.length+1; omega
  have hLast : q.getVert j = q.getVert q.length := by
    rw [q.getVert_of_length_le le_rfl,← hEq,hi,q.getVert_zero]
  exact ⟨hi,hCycle.getVert_injOn (show 1 ≤ j ∧ j ≤ q.length by omega) ⟨hLenQ,le_rfl⟩ hLast⟩

/-- The compact trace component can be traversed by a path or a loop with only
its endpoint repetition, visiting every graph node. -/
theorem exists_incidence_traversal [T2Space X]
    (hV : V.Finite) (hEdge : (geometricEdges V).Finite)
    (hEnd : ∀ E : geometricEdges V, ∃ a b : V, a ≠ b ∧ closure E.1 \ E.1 = {a.1,b.1})
    (hLocal : ∀ x : X, ∃ (I : Set ℝ) (γ : ℝ → X), Convex ℝ I ∧ I.Nontrivial ∧
      IsOpenEmbedding (fun t : I => γ t.1) ∧ x ∈ γ '' I)
    (C : (incidenceGraph V).ConnectedComponent) :
    Nonempty (IncidenceTraversal C) := by
  classical
  obtain ⟨u,v,p,hp,hSpan,hOrder,_⟩ := realized_component_has_spanning_path hV hEdge hEnd hLocal C
  have hAnEdge : ∃ E : geometricEdges V, Sum.inr E ∈ C.supp := by
    rcases huEq : u.1 with a | E
    · have ha : Sum.inl a ∈ C.supp := huEq ▸ u.2
      obtain ⟨hNE,_⟩ := incident_edges_nonempty_and_at_most_two hLocal hV a.2
      obtain ⟨E,x,hx,he,hCl⟩ := hNE
      let J : geometricEdges V := ⟨E,x,hx,he⟩
      exact ⟨J,C.mem_supp_of_adj_mem_supp ha (show (incidenceGraph V).Adj (.inl a) (.inr J) from hCl)⟩
    · exact ⟨E,huEq ▸ u.2⟩
  obtain ⟨E,hE⟩ := hAnEdge
  let M : C.supp := ⟨.inr E,hE⟩
  obtain ⟨a,b,hab,hA,hB⟩ := endpoints_in_component C hE (hEnd E)
  have hLen : 2 ≤ p.length := by
    obtain ⟨i,hi,hiP⟩ := Walk.mem_support_iff_exists_getVert.mp (hSpan a)
    obtain ⟨j,hj,hjP⟩ := Walk.mem_support_iff_exists_getVert.mp (hSpan b)
    obtain ⟨k,hk,hkP⟩ := Walk.mem_support_iff_exists_getVert.mp (hSpan M)
    have hAM : a ≠ M := (show C.toSimpleGraph.Adj M a from hA).ne.symm
    have hBM : b ≠ M := (show C.toSimpleGraph.Adj M b from hB).ne.symm
    have hne₁ : i ≠ j := fun he => hab (hi.symm.trans (he.symm ▸ hj))
    have hne₂ : i ≠ k := fun he => hAM (hi.symm.trans (he.symm ▸ hk))
    have hne₃ : j ≠ k := fun he => hBM (hj.symm.trans (he.symm ▸ hk))
    omega
  by_cases hClose : C.toSimpleGraph.Adj u v
  · have hSide : originalVertex u.1 ↔ ¬ originalVertex v.1 :=
      incidence_adj_opposite (show (incidenceGraph V).Adj u.1 v.1 from hClose)
    by_cases hOrg : originalVertex v.1
    · exact traversal_from_closing_path hp hSpan hLen hOrg hClose.symm
    · have hu : originalVertex u.1 := hSide.mpr hOrg
      apply traversal_from_closing_path (p.isPath_reverse_iff.mpr hp) _
        (by simpa only [Walk.length_reverse] using hLen) hu hClose
      intro w
      rw [Walk.support_reverse,List.mem_reverse]
      exact hSpan w
  · have hu : originalVertex u.1 := by
      rcases huEq : u.1 with a | E
      · exact ⟨a,rfl⟩
      · have hE' : Sum.inr E ∈ C.supp := huEq ▸ u.2
        obtain ⟨a,b,hab,hA,hB⟩ := endpoints_in_component C hE' (hEnd E)
        have he : u = ⟨Sum.inr E,hE'⟩ := Subtype.ext huEq
        rw [← he] at hA hB
        exact (hab ((start_adj_unique_without_closing hSpan hOrder hClose hA).trans
          (start_adj_unique_without_closing hSpan hOrder hClose hB).symm)).elim
    have hv : originalVertex v.1 := by
      rcases hvEq : v.1 with a | E
      · exact ⟨a,rfl⟩
      · have hE' : Sum.inr E ∈ C.supp := hvEq ▸ v.2
        obtain ⟨a,b,hab,hA,hB⟩ := endpoints_in_component C hE' (hEnd E)
        have he : v = ⟨Sum.inr E,hE'⟩ := Subtype.ext hvEq
        rw [← he] at hA hB
        exact (hab ((end_adj_unique_without_closing hSpan hOrder hClose hA).trans
          (end_adj_unique_without_closing hSpan hOrder hClose hB).symm)).elim
    refine ⟨⟨u,v,p,by omega,hu,hv,hSpan,?_,?_⟩⟩
    · intro hEnd
      have he : p.getVert 0 = p.getVert p.length := by
        rw [p.getVert_zero,p.getVert_of_length_le le_rfl,hEnd]
      have h := hp.getVert_injOn (show 0 ≤ p.length by omega) (show p.length ≤ p.length from le_rfl) he
      omega
    intro i j hij hj he
    have h := hp.getVert_injOn (show i ≤ p.length by omega) hj he
    omega

end CriticalEuler.CompactIntervalPatches
