import OpenChartLowOrderBounds

open Set
open scoped ContDiff

namespace CriticalEuler.CompactPositiveChart

/-- A nonempty compact chart image strictly off the physical axis fits
inside a positively padded rectangle whose entire closure stays off axis. -/
theorem exists_positive_padded_box {J : Set Plane} {Y : Plane → Plane}
    (hJ : IsCompact J) (hNe : J.Nonempty) (hCont : ContinuousOn Y J)
    (hPositive : ∀ p ∈ J, 0 < (Y p).1) :
    ∃ (lo hi : Plane) (δ m : ℝ), lo ≤ hi ∧ 0 < δ ∧ 0 < m ∧ m ≤ lo.1 ∧
      Y '' J ⊆ Icc (lo+(δ,δ)) (hi-(δ,δ)) := by
  have hS : ContinuousOn (fun p => (Y p).1) J := continuous_fst.comp_continuousOn hCont
  obtain ⟨p,hp,hMin⟩ := hJ.exists_isMinOn hNe hS
  obtain ⟨L,hL⟩ := hJ.exists_bound_of_continuousOn hCont
  let a := (Y p).1
  have ha : 0 < a := hPositive p hp
  have hBounds (q : Plane) (hq : q ∈ J) : a ≤ (Y q).1 ∧ |(Y q).1| ≤ L ∧ |(Y q).2| ≤ L := by
    have hQ := hL q hq
    rw [Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs] at hQ
    exact ⟨hMin hq,(le_max_left _ _).trans hQ,(le_max_right _ _).trans hQ⟩
  have hLa : a ≤ L := (le_abs_self a).trans (hBounds p hp).2.1
  let d := min (a / 4) 1
  have hd : 0 < d := lt_min (by linarith) zero_lt_one
  have hda : d ≤ a/4 := min_le_left _ _
  have hd₁ : d ≤ 1 := min_le_right _ _
  let lo : Plane := (a/2,-L-2)
  let hi : Plane := (L+2,L+2)
  refine ⟨lo,hi,d,a/2,⟨?_,?_⟩,hd,by linarith,le_rfl,?_⟩
  · change a/2 ≤ L+2
    linarith
  · change -L-2 ≤ L+2
    linarith
  · rintro _ ⟨q,hq,rfl⟩
    obtain ⟨h₁,h₂,h₃⟩ := hBounds q hq
    have h₂' := abs_le.mp h₂
    have h₃' := abs_le.mp h₃
    refine ⟨⟨?_,?_⟩,⟨?_,?_⟩⟩
    · change a/2+d ≤ (Y q).1
      linarith
    · change -L-2+d ≤ (Y q).2
      linarith [h₃'.1]
    · change (Y q).1 ≤ L+2-d
      linarith [h₂'.2]
    · change (Y q).2 ≤ L+2-d
      linarith [h₃'.2]

end CriticalEuler.CompactPositiveChart
