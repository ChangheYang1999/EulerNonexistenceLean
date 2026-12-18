import Mathlib

/-! Connected finite graphs with valence at most two are paths with an optional closing edge. -/

open SimpleGraph

namespace CriticalEuler.DegreeTwoGraph

variable {V : Type*} {G : SimpleGraph V}

/-- No vertex admits three distinct neighbors. -/
def AtMostTwoNeighbors (G : SimpleGraph V) : Prop :=
  ∀ v a b c : V, G.Adj v a → G.Adj v b → G.Adj v c →
    a ≠ b → a ≠ c → b ≠ c → False

private theorem neighbors_at_inside_path (hG : AtMostTwoNeighbors G)
    {u v : V} {p : G.Walk u v} (hp : p.IsPath) {i : ℕ}
    (h₀ : 0 < i) (h₁ : i < p.length) {w : V} (hW : G.Adj (p.getVert i) w) :
    w = p.getVert (i-1) ∨ w = p.getVert (i+1) := by
  have hPrev := (p.adj_getVert_succ (i := i-1) (by omega)).symm
  have hStep : i-1+1 = i := by omega
  rw [hStep] at hPrev
  have hNext := p.adj_getVert_succ h₁
  have hNe : p.getVert (i-1) ≠ p.getVert (i+1) := by
    intro hEq
    have hEqIdx := hp.getVert_injOn (show i-1 ≤ p.length by omega)
      (show i+1 ≤ p.length by omega) hEq
    omega
  by_contra! h
  exact hG _ _ _ _ hPrev hNext hW hNe h.1.symm h.2.symm

/-- A connected finite graph of valence at most two has a Hamiltonian path.
Its only possible edge outside the successive path edges joins the endpoints. -/
theorem connected_degree_two_spanning_path {G : SimpleGraph V} [Finite V]
    (hG : AtMostTwoNeighbors G) (hConn : G.Connected) :
    ∃ (u v : V) (p : G.Walk u v), p.IsPath ∧ (∀ w, w ∈ p.support) ∧
      ∀ i j : ℕ, i < j → j ≤ p.length → G.Adj (p.getVert i) (p.getVert j) →
        j = i+1 ∨ (i = 0 ∧ j = p.length) := by
  letI : Nonempty V := hConn.nonempty
  obtain ⟨u,v,p,hp,hMax⟩ := Walk.exists_isPath_forall_isPath_length_le_length G
  have hClosed {x y : V} (hx : x ∈ p.support) (hxy : G.Adj x y) : y ∈ p.support := by
    by_contra hy
    obtain ⟨i,hi,hLen⟩ := Walk.mem_support_iff_exists_getVert.mp hx
    by_cases h₀ : i = 0
    · have hxu : x = u := by simpa [h₀] using hi.symm
      have hEdge : G.Adj y u := hxu ▸ hxy.symm
      have h := hMax _ _ (Walk.cons hEdge p) (hp.cons hy)
      simp only [Walk.length_cons] at h
      omega
    by_cases h₁ : i = p.length
    · have hxv : x = v := by simpa [h₁] using hi.symm
      have hEdge : G.Adj v y := hxv ▸ hxy
      have h := hMax _ _ (p.concat hEdge) (hp.concat hy hEdge)
      simp only [Walk.length_concat] at h
      omega
    have hxy' : G.Adj (p.getVert i) y := hi.symm ▸ hxy
    rcases neighbors_at_inside_path hG hp (by omega : 0 < i) (by omega : i < p.length) hxy' with h | h
    · exact hy (h.symm ▸ p.getVert_mem_support (i-1))
    · exact hy (h.symm ▸ p.getVert_mem_support (i+1))
  have hClosedWalk {x y : V} (w : G.Walk x y) : x ∈ p.support → y ∈ p.support := by
    induction w with
    | nil => exact id
    | cons h _ ih => exact fun hx => ih (hClosed hx h)
  have hCov (w : V) : w ∈ p.support := by
    obtain ⟨wPath⟩ := hConn.preconnected u w
    exact hClosedWalk wPath p.start_mem_support
  refine ⟨u,v,p,hp,hCov,fun i j hij hj hAdj => ?_⟩
  by_cases hi : i = 0
  · by_cases hj' : j = p.length
    · exact Or.inr ⟨hi,hj'⟩
    · rcases neighbors_at_inside_path hG hp (by omega : 0 < j)
        (by omega : j < p.length) hAdj.symm with h | h
      · exact Or.inl (by
          have he := hp.getVert_injOn (show i ≤ p.length by omega)
            (show j-1 ≤ p.length by omega) h
          omega)
      · have he := hp.getVert_injOn (show i ≤ p.length by omega)
          (show j+1 ≤ p.length by omega) h
        omega
  · rcases neighbors_at_inside_path hG hp (by omega : 0 < i)
      (by omega : i < p.length) hAdj with h | h
    · have he := hp.getVert_injOn hj (show i-1 ≤ p.length by omega) h
      omega
    · exact Or.inl (hp.getVert_injOn hj (show i+1 ≤ p.length by omega) h)

end CriticalEuler.DegreeTwoGraph
