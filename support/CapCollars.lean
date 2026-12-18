import ComplementSides
import Mathlib.Topology.OpenPartialHomeomorph.IsImage

/-! Exact local two-sided topology for straight and right-angle traces. -/

open Set Filter Topology

namespace CriticalEuler.CapCollars

open ComplementSides

noncomputable section

/-- Pull two connected sides and their trace-closure relations back through a planar chart. -/
def sides_of_chart {J T U V : Set Plane} {p : Plane}
    (e : OpenPartialHomeomorph Plane Plane) (hp : p ∈ e.source)
    (hTrace : ∀ x ∈ e.source, x ∈ J ↔ e x ∈ T)
    (hCover : e.target ∩ Tᶜ = U ∪ V)
    (hU : IsPreconnected U) (hV : IsPreconnected V)
    (hUne : U.Nonempty) (hVne : V.Nonempty)
    (hClosU : T ∩ e.target ⊆ closure U) (hClosV : T ∩ e.target ⊆ closure V) :
    LocalSides J p := by
  have hUT : U ⊆ e.target := fun y hy ↦ (show y ∈ e.target ∩ Tᶜ from hCover.symm ▸ Or.inl hy).1
  have hVT : V ⊆ e.target := fun y hy ↦ (show y ∈ e.target ∩ Tᶜ from hCover.symm ▸ Or.inr hy).1
  have hC : ContinuousOn e.symm e.target := e.symm.continuousOn
  refine ⟨e.source, e.symm '' U, e.symm '' V, e.open_source, hp, ?_, hU.image _ (hC.mono hUT),
    hV.image _ (hC.mono hVT), hUne.image _, hVne.image _, ?_, ?_⟩
  · ext x
    constructor
    · intro hx
      have ht : e x ∈ e.target ∩ Tᶜ := ⟨e.map_source hx.1, (hTrace x hx.1).not.mp hx.2⟩
      rcases (show e x ∈ U ∪ V from hCover ▸ ht) with h | h
      · exact Or.inl ⟨e x, h, e.left_inv hx.1⟩
      · exact Or.inr ⟨e x, h, e.left_inv hx.1⟩
    · rintro (⟨y, hy, rfl⟩ | ⟨y, hy, rfl⟩)
      · have h := (show y ∈ e.target ∩ Tᶜ from hCover.symm ▸ Or.inl hy)
        have hx := e.map_target h.1
        refine ⟨hx, ?_⟩
        rw [mem_compl_iff, hTrace _ hx, e.right_inv h.1]
        exact h.2
      · have h := (show y ∈ e.target ∩ Tᶜ from hCover.symm ▸ Or.inr hy)
        have hx := e.map_target h.1
        refine ⟨hx, ?_⟩
        rw [mem_compl_iff, hTrace _ hx, e.right_inv h.1]
        exact h.2
  · intro x hx
    have ht := e.map_source hx.2
    have hClos : e x ∈ closure U := hClosU ⟨(hTrace _ hx.2).mp hx.1, ht⟩
    exact e.left_inv hx.2 ▸ ((hC _ ht).mono hUT).mem_closure_image hClos
  · intro x hx
    have ht := e.map_source hx.2
    have hClos : e x ∈ closure V := hClosV ⟨(hTrace _ hx.2).mp hx.1, ht⟩
    exact e.left_inv hx.2 ▸ ((hC _ ht).mono hVT).mem_closure_image hClos

/-- The vertical downward ray and horizontal rightward ray form a two-sided corner in
any centered rectangular chart. -/
def sides_of_right_angle_trace {J : Set Plane} {p : Plane}
    (e : OpenPartialHomeomorph Plane Plane) (hp : p ∈ e.source)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hTarget : e.target = Ioo (-a) a ×ˢ Ioo (-b) b)
    (hTrace : ∀ x ∈ e.source,
      x ∈ J ↔ ((e x).1 = 0 ∧ (e x).2 ≤ 0) ∨ ((e x).2 = 0 ∧ 0 ≤ (e x).1)) :
    LocalSides J p := by
  let T : Set Plane := {x | (x.1 = 0 ∧ x.2 ≤ 0) ∨ (x.2 = 0 ∧ 0 ≤ x.1)}
  let U : Set Plane := Ioo 0 a ×ˢ Ioo (-b) 0
  let V₁ : Set Plane := Ioo (-a) 0 ×ˢ Ioo (-b) b
  let V₂ : Set Plane := Ioo (-a) a ×ˢ Ioo 0 b
  let V : Set Plane := V₁ ∪ V₂
  have ha' : -a < 0 := neg_lt_zero.mpr ha
  have hb' : -b < 0 := neg_lt_zero.mpr hb
  have hU : IsPreconnected U := ((convex_Ioo _ _).prod (convex_Ioo _ _)).isPreconnected
  have hV₁ : IsPreconnected V₁ := ((convex_Ioo _ _).prod (convex_Ioo _ _)).isPreconnected
  have hV₂ : IsPreconnected V₂ := ((convex_Ioo _ _).prod (convex_Ioo _ _)).isPreconnected
  have hx : (-a / 2, b / 2) ∈ V₁ ∩ V₂ := by
    change ((-a < -a / 2 ∧ -a / 2 < 0) ∧ (-b < b / 2 ∧ b / 2 < b)) ∧
      ((-a < -a / 2 ∧ -a / 2 < a) ∧ (0 < b / 2 ∧ b / 2 < b))
    constructor <;> constructor <;> constructor <;> linarith
  have hV : IsPreconnected V := IsPreconnected.union' ⟨_, hx⟩ hV₁ hV₂
  have hUne : U.Nonempty := by
    refine ⟨(a / 2, -b / 2), ?_⟩
    change (0 < a / 2 ∧ a / 2 < a) ∧ (-b < -b / 2 ∧ -b / 2 < 0)
    constructor <;> constructor <;> linarith
  have hVne : V.Nonempty := ⟨_, Or.inl hx.1⟩
  refine sides_of_chart e hp (T := T) (U := U) (V := V) hTrace ?_ hU hV hUne hVne ?_ ?_
  · rw [hTarget]
    ext x
    constructor
    · intro hx
      have hX := hx.1.1
      have hY := hx.1.2
      have hn : ¬ ((x.1 = 0 ∧ x.2 ≤ 0) ∨ (x.2 = 0 ∧ 0 ≤ x.1)) := hx.2
      rcases lt_trichotomy x.1 0 with hLeft | hCenter | hRight
      · exact Or.inr (Or.inl ⟨⟨hX.1, hLeft⟩, hY⟩)
      · have hUpper : 0 < x.2 := lt_of_not_ge (fun h ↦ hn (Or.inl ⟨hCenter, h⟩))
        exact Or.inr (Or.inr ⟨hX, ⟨hUpper, hY.2⟩⟩)
      · rcases lt_trichotomy x.2 0 with hBelow | hEq | hAbove
        · exact Or.inl ⟨⟨hRight, hX.2⟩, ⟨hY.1, hBelow⟩⟩
        · exact (hn (Or.inr ⟨hEq, hRight.le⟩)).elim
        · exact Or.inr (Or.inr ⟨hX, ⟨hAbove, hY.2⟩⟩)
    · intro hx
      rcases hx with h | h | h
      · refine ⟨⟨⟨ha'.trans h.1.1, h.1.2⟩, ⟨h.2.1, h.2.2.trans hb⟩⟩, ?_⟩
        rintro (⟨hEq, _⟩ | ⟨hEq, _⟩)
        · exact h.1.1.ne' hEq
        · exact h.2.2.ne hEq
      · refine ⟨⟨⟨h.1.1, h.1.2.trans ha⟩, h.2⟩, ?_⟩
        rintro (⟨hEq, _⟩ | ⟨_, hp⟩)
        · exact h.1.2.ne hEq
        · exact (not_le_of_gt h.1.2) hp
      · refine ⟨⟨h.1, hb'.trans h.2.1, h.2.2⟩, ?_⟩
        rintro (⟨_, hn⟩ | ⟨he, _⟩)
        · exact (not_le_of_gt h.2.1) hn
        · exact h.2.1.ne' he
  · intro x hx
    rw [show U = _ from rfl, closure_prod_eq, closure_Ioo ha.ne, closure_Ioo hb'.ne]
    have ht : x ∈ Ioo (-a) a ×ˢ Ioo (-b) b := hTarget ▸ hx.2
    rcases hx.1 with ⟨h0, hle⟩ | ⟨h0, hle⟩
    · exact ⟨⟨h0.ge, ht.1.2.le⟩, ⟨ht.2.1.le, hle⟩⟩
    · exact ⟨⟨hle, ht.1.2.le⟩, ⟨ht.2.1.le, h0.le⟩⟩
  · intro x hx
    have ht : x ∈ Ioo (-a) a ×ˢ Ioo (-b) b := hTarget ▸ hx.2
    rcases hx.1 with ⟨h0, _⟩ | ⟨h0, _⟩
    · apply closure_mono (show V₁ ⊆ V from subset_union_left)
      rw [show V₁ = _ from rfl, closure_prod_eq, closure_Ioo ha'.ne]
      exact ⟨⟨ht.1.1.le, h0.le⟩, subset_closure ht.2⟩
    · apply closure_mono (show V₂ ⊆ V from subset_union_right)
      rw [show V₂ = _ from rfl, closure_prod_eq, closure_Ioo hb.ne]
      exact ⟨subset_closure ht.1, ⟨h0.ge, ht.2.2.le⟩⟩

end

end CriticalEuler.CapCollars

#print axioms CriticalEuler.CapCollars.sides_of_chart
#print axioms CriticalEuler.CapCollars.sides_of_right_angle_trace
