import IncidenceTraversal

/-! Recover an ordered chain of actual chart arcs from a spanning incidence traversal. -/

open Set Topology SimpleGraph

namespace CriticalEuler.CompactIntervalPatches

variable {X : Type*} [TopologicalSpace X] {V : Set X}
variable {C : (incidenceGraph V).ConnectedComponent}

private theorem IncidenceTraversal.parity (T : IncidenceTraversal C) :
    ∀ i ≤ T.walk.length, originalVertex (T.walk.getVert i).1 ↔ i%2 = 0 := by
  intro i
  induction i with
  | zero =>
    intro _
    rw [T.walk.getVert_zero]
    exact iff_of_true T.start_original (by norm_num)
  | succ i ih =>
    intro h
    have h₁ := T.walk.adj_getVert_succ (by omega : i < T.walk.length)
    have hO := incidence_adj_opposite
      (show (incidenceGraph V).Adj (T.walk.getVert (i+1)).1 (T.walk.getVert i).1 from h₁.symm)
    rw [hO,ih (by omega)]
    omega

private theorem IncidenceTraversal.even_length (T : IncidenceTraversal C) :
    T.walk.length%2 = 0 :=
  (T.parity T.walk.length le_rfl).mp (by rw [T.walk.getVert_of_length_le le_rfl]; exact T.stop_original)

private theorem not_originalVertex_iff {a : ArcNode V} :
    ¬originalVertex a ↔ ∃ E : geometricEdges V, a = Sum.inr E := by
  rcases a with a | a <;> simp [originalVertex]

/-- A finite ordered chain of actual geometric subarcs. Apart from a possible
closed loop formed by its two terminal vertices, all listed vertices are distinct. -/
structure GeometricArcChain (V : Set X) (n : ℕ) where
  vertex : Fin (n+1) → V
  edge : Fin n → geometricEdges V
  edge_inj : Function.Injective edge
  adjoining_distinct : ∀ i : Fin n, vertex i.castSucc ≠ vertex i.succ
  only_terminal_repetition : ∀ i j : Fin (n+1), i < j → vertex i = vertex j →
    i.1 = 0 ∧ j.1 = n
  edge_boundary : ∀ i : Fin n, closure (edge i).1 \ (edge i).1 =
    {(vertex i.castSucc).1,(vertex i.succ).1}

/-- The graph traversal gives a cyclic or linear ordering of the actual
whole geometric edges (not merely their barycentric halves). -/
theorem IncidenceTraversal.ordered_geometric_edges (T : IncidenceTraversal C)
    (hEnd : ∀ E : geometricEdges V, ∃ a b : V, a ≠ b ∧ closure E.1 \ E.1 = {a.1,b.1}) :
    ∃ n : ℕ, 0 < n ∧ ∃ A : GeometricArcChain V n,
      realizedComponent C = ⋃ i : Fin n, closure (A.edge i).1 := by
  classical
  let n := T.walk.length/2
  have hLen : T.walk.length = 2*n := by
    have hE := T.even_length
    have hDiv := Nat.mod_add_div T.walk.length 2
    dsimp [n]
    omega
  have hn : 0 < n := by have h := T.positive; omega
  let getVertex (i : Fin (n+1)) : originalVertex (T.walk.getVert (2*i.1)).1 :=
    (T.parity _ (by have := i.isLt; omega)).mpr (by omega)
  let getEdge (i : Fin n) : ∃ E : geometricEdges V, (T.walk.getVert (2*i.1+1)).1 = Sum.inr E :=
    not_originalVertex_iff.mp (fun h => by
      have he := (T.parity _ (by have := i.isLt; omega)).mp h
      omega)
  let vertex (i : Fin (n+1)) : V := (getVertex i).choose
  let edge (i : Fin n) : geometricEdges V := (getEdge i).choose
  have hv (i : Fin (n+1)) : (T.walk.getVert (2*i.1)).1 = Sum.inl (vertex i) :=
    (getVertex i).choose_spec
  have he (i : Fin n) : (T.walk.getVert (2*i.1+1)).1 = Sum.inr (edge i) :=
    (getEdge i).choose_spec
  have hVrep (i j : Fin (n+1)) (hij : i < j) (hSame : vertex i = vertex j) :
      i.1 = 0 ∧ j.1 = n := by
    have hEq : T.walk.getVert (2*i.1) = T.walk.getVert (2*j.1) :=
      Subtype.ext ((hv i).trans ((congrArg Sum.inl hSame).trans (hv j).symm))
    have h := T.only_endpoint_repetition _ _ (by have : i.1 < j.1 := hij; omega)
      (by have := j.isLt; omega) hEq
    omega
  have hVadj (i : Fin n) : vertex i.castSucc ≠ vertex i.succ := by
    intro h
    have hStep : i.castSucc < i.succ := by exact Fin.lt_def.mpr (by simp)
    have hp := hVrep i.castSucc i.succ hStep h
    have h0 : i.1 = 0 := hp.1
    have h1 : i.1+1 = n := hp.2
    have hEq : (T.start : C.supp) = T.stop := by
      have hEq' : T.walk.getVert (2*i.castSucc.1) = T.walk.getVert (2*i.succ.1) :=
        Subtype.ext ((hv i.castSucc).trans ((congrArg Sum.inl h).trans (hv i.succ).symm))
      rw [show 2*i.castSucc.1 = 0 by exact Nat.mul_eq_zero.mpr (Or.inr h0),
        show 2*i.succ.1 = T.walk.length by change 2*(i.1+1) = _; omega,
        T.walk.getVert_zero,T.walk.getVert_of_length_le le_rfl] at hEq'
      exact hEq'
    have h₃ := T.closed_length hEq
    omega
  have hEInj : Function.Injective edge := by
    intro i j hij
    by_contra hne
    have hneq : i.1 ≠ j.1 := fun h => hne (Fin.ext h)
    have hNo {a b : Fin n} (hab : a.1 < b.1) (hh : edge a = edge b) : False := by
      have hEq : T.walk.getVert (2*a.1+1) = T.walk.getVert (2*b.1+1) :=
        Subtype.ext ((he a).trans ((congrArg Sum.inr hh).trans (he b).symm))
      have h := T.only_endpoint_repetition _ _ (by omega) (by have := b.isLt; omega) hEq
      omega
    exact (lt_or_gt_of_ne hneq).elim (fun h => hNo h hij) (fun h => hNo h hij.symm)
  have hLeft (i : Fin n) : (vertex i.castSucc).1 ∈ closure (edge i).1 := by
    have ha := T.walk.adj_getVert_succ (i := 2*i.1) (by have := i.isLt; omega)
    have ha' : (incidenceGraph V).Adj (T.walk.getVert (2*i.1)).1 (T.walk.getVert (2*i.1+1)).1 := ha
    rw [show (T.walk.getVert (2*i.1)).1 = Sum.inl (vertex i.castSucc) from hv i.castSucc,he i] at ha'
    exact ha'
  have hRight (i : Fin n) : (vertex i.succ).1 ∈ closure (edge i).1 := by
    have ha := T.walk.adj_getVert_succ (i := 2*i.1+1) (by have := i.isLt; omega)
    have hh : 2*i.1+1+1 = 2*i.succ.1 := by change _ = 2*(i.1+1); omega
    have ha' : (incidenceGraph V).Adj (T.walk.getVert (2*i.1+1)).1 (T.walk.getVert (2*i.succ.1)).1 :=
      hh ▸ ha
    rw [he i,hv i.succ] at ha'
    exact ha'
  have hBd (i : Fin n) : closure (edge i).1 \ (edge i).1 =
      {(vertex i.castSucc).1,(vertex i.succ).1} := by
    obtain ⟨a,b,hab,hAb⟩ := hEnd (edge i)
    have hL : (vertex i.castSucc).1 ∈ closure (edge i).1 \ (edge i).1 :=
      ⟨hLeft i,fun h => geometric_edge_subset_compl (edge i) h (vertex i.castSucc).2⟩
    have hR : (vertex i.succ).1 ∈ closure (edge i).1 \ (edge i).1 :=
      ⟨hRight i,fun h => geometric_edge_subset_compl (edge i) h (vertex i.succ).2⟩
    rw [hAb] at hL hR ⊢
    rcases hL with hL | hL <;> rcases hR with hR | hR
    · exact (hVadj i (Subtype.ext (hL.trans hR.symm))).elim
    · rw [hL,hR]
    · rw [hL,hR,pair_comm]
    · exact (hVadj i (Subtype.ext (hL.trans hR.symm))).elim
  let A : GeometricArcChain V n := ⟨vertex,edge,hEInj,hVadj,hVrep,hBd⟩
  refine ⟨n,hn,A,?_⟩
  unfold realizedComponent
  ext x
  constructor
  · intro hx
    obtain ⟨node,hx⟩ := mem_iUnion.mp hx
    obtain ⟨k,hk,hkLen⟩ := Walk.mem_support_iff_exists_getVert.mp (T.spans node)
    by_cases hOdd : k%2 = 1
    · have hK : k = 2*(k/2)+1 := by omega
      let i : Fin n := ⟨k/2,by omega⟩
      have hEdge : node.1 = .inr (edge i) := by
        rw [← hk,show k = 2*i.1+1 from hK,he i]
      rw [hEdge] at hx
      exact mem_iUnion.mpr ⟨i,hx⟩
    · have hK : k = 2*(k/2) := by omega
      let j : Fin (n+1) := ⟨k/2,by omega⟩
      have hVertex : node.1 = .inl (vertex j) := by
        rw [← hk,show k = 2*j.1 from hK,hv j]
      rw [hVertex] at hx
      have hxV : x = (vertex j).1 := hx
      by_cases hj : j.1 < n
      · let i : Fin n := ⟨j.1,hj⟩
        have heq : i.castSucc = j := Fin.ext rfl
        exact mem_iUnion.mpr ⟨i,hxV.symm ▸ (heq ▸ hLeft i)⟩
      · let i : Fin n := ⟨n-1,by omega⟩
        have heq : i.succ = j := Fin.ext (by change n-1+1 = j.1; have := j.isLt; omega)
        exact mem_iUnion.mpr ⟨i,hxV.symm ▸ (heq ▸ hRight i)⟩
  · intro hx
    obtain ⟨i,hxi⟩ := mem_iUnion.mp hx
    refine mem_iUnion.mpr ⟨T.walk.getVert (2*i.1+1),?_⟩
    rw [he i]
    exact hxi

end CriticalEuler.CompactIntervalPatches
