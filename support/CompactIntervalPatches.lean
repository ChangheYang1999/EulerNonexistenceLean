import Mathlib

/-! Finite compact subarcs in a compact space that is locally an interval or half-interval. -/

open Set Filter Topology

namespace CriticalEuler.CompactIntervalPatches

variable {X : Type*} [TopologicalSpace X]

/-- A compact interval subarc with relatively open interior. The curve is
retained so further subdivisions preserve the original parametrization. -/
structure IntervalPatch (X : Type*) [TopologicalSpace X] where
  left : ℝ
  right : ℝ
  ordered : left < right
  curve : ℝ → X
  continuousOn : ContinuousOn curve (Icc left right)
  injOn : InjOn curve (Icc left right)
  interior_open : IsOpen (curve '' Ioo left right)

def IntervalPatch.trace (P : IntervalPatch X) : Set X :=
  P.curve '' Icc P.left P.right

/-- A nontrivial convex real set can be trimmed to a closed interval containing
a relative neighborhood of a chosen point, including when the point is an endpoint. -/
theorem trim_convex_interval {I : Set ℝ} (hNon : I.Nontrivial)
    {s : ℝ} (hs : s ∈ I) :
    ∃ a b, a < b ∧ a ∈ I ∧ b ∈ I ∧
      ∃ V : Set ℝ, IsOpen V ∧ s ∈ V ∧ I ∩ V ⊆ Icc a b := by
  by_cases hL : ∃ a ∈ I, a < s
  · obtain ⟨a,ha,has⟩ := hL
    by_cases hR : ∃ b ∈ I, s < b
    · obtain ⟨b,hb,hsb⟩ := hR
      exact ⟨a,b,has.trans hsb,ha,hb,Ioo a b,isOpen_Ioo,⟨has,hsb⟩,fun _ h =>
        ⟨h.2.1.le,h.2.2.le⟩⟩
    · refine ⟨a,s,has,ha,hs,Ioi a,isOpen_Ioi,has,fun t ht => ⟨ht.2.le,?_⟩⟩
      exact le_of_not_gt (fun hh => hR ⟨t,ht.1,hh⟩)
  · have hR : ∃ b ∈ I, s < b := by
      by_contra! h
      obtain ⟨a,ha,b,hb,hab⟩ := hNon
      have ha' : a = s := le_antisymm (h a ha) (le_of_not_gt (fun hh => hL ⟨a,ha,hh⟩))
      have hb' : b = s := le_antisymm (h b hb) (le_of_not_gt (fun hh => hL ⟨b,hb,hh⟩))
      exact hab (ha'.trans hb'.symm)
    obtain ⟨b,hb,hsb⟩ := hR
    refine ⟨s,b,hsb,hs,hb,Iio b,isOpen_Iio,hsb,fun t ht => ⟨?_,ht.2.le⟩⟩
    exact le_of_not_gt (fun hh => hL ⟨t,ht.1,hh⟩)

omit [TopologicalSpace X] in
theorem image_subtype_preimage {I J : Set ℝ} {γ : ℝ → X} :
    (fun t : I => γ t.1) '' ((Subtype.val : I → ℝ) ⁻¹' J) = γ '' (I ∩ J) := by
  ext y
  constructor
  · rintro ⟨t,ht,rfl⟩
    exact ⟨t.1,⟨t.2,ht⟩,rfl⟩
  · rintro ⟨t,⟨htI,htJ⟩,rfl⟩
    exact ⟨⟨t,htI⟩,htJ,rfl⟩

/-- Restrict an actual open interval chart to a compact arc without losing
a relative neighborhood of the prescribed point. -/
theorem trim_open_interval_chart {I : Set ℝ} (hI : Convex ℝ I) (hNon : I.Nontrivial)
    {γ : ℝ → X} (hChart : IsOpenEmbedding (fun t : I => γ t.1))
    {s : ℝ} (hs : s ∈ I) :
    ∃ P : IntervalPatch X, P.curve = γ ∧ Icc P.left P.right ⊆ I ∧
      ∃ W : Set X, IsOpen W ∧ γ s ∈ W ∧ W ⊆ P.trace := by
  obtain ⟨a,b,hab,ha,hb,V,hV,hsV,hSub⟩ := trim_convex_interval hNon hs
  have hIcc : Icc a b ⊆ I := hI.ordConnected.out ha hb
  have hIoo : Ioo a b ⊆ I := Ioo_subset_Icc_self.trans hIcc
  have hC : ContinuousOn γ I := continuousOn_iff_continuous_domRestrict.mpr
    hChart.isEmbedding.continuous
  have hInj : InjOn γ I := by
    intro t ht u hu he
    exact congrArg Subtype.val (hChart.injective (show γ (⟨t,ht⟩ : I).1 = γ (⟨u,hu⟩ : I).1 from he))
  have hOpen (J : Set ℝ) (hJ : IsOpen J) : IsOpen (γ '' (I ∩ J)) := by
    rw [← image_subtype_preimage]
    exact hChart.isOpenMap _ (hJ.preimage continuous_subtypeVal)
  have hOpenArc : IsOpen (γ '' Ioo a b) := by
    rw [← inter_eq_right.mpr hIoo]
    exact hOpen _ isOpen_Ioo
  let P : IntervalPatch X := ⟨a,b,hab,γ,hC.mono hIcc,hInj.mono hIcc,hOpenArc⟩
  exact ⟨P,rfl,hIcc,γ '' (I ∩ V),hOpen V hV,mem_image_of_mem _ ⟨hs,hsV⟩,
    image_mono hSub⟩

/-- A compact, locally embedded interval space has a finite cover by compact
subarcs, with each point covered by a relative neighborhood in one subarc. -/
theorem exists_finite_interval_patch_cover [CompactSpace X]
    (hLocal : ∀ x : X, ∃ (I : Set ℝ) (γ : ℝ → X),
      Convex ℝ I ∧ I.Nontrivial ∧ IsOpenEmbedding (fun t : I => γ t.1) ∧ x ∈ γ '' I) :
    ∃ (J : Finset X) (P : J → IntervalPatch X), ∀ x : X,
      ∃ i : J, (P i).trace ∈ 𝓝 x := by
  classical
  have hAt (x : X) : ∃ (P : IntervalPatch X) (W : Set X),
      IsOpen W ∧ x ∈ W ∧ W ⊆ P.trace := by
    obtain ⟨I,γ,hI,hNon,hChart,s,hs,rfl⟩ := hLocal x
    obtain ⟨P,_,_,W,hW,hsW,hSub⟩ := trim_open_interval_chart hI hNon hChart hs
    exact ⟨P,W,hW,hsW,hSub⟩
  choose P W hW hxW hSub using hAt
  have hCover : (univ : Set X) ⊆ ⋃ x, W x := fun x _ => mem_iUnion.mpr ⟨x,hxW x⟩
  obtain ⟨J,hJ⟩ := isCompact_univ.elim_finite_subcover W hW hCover
  refine ⟨J,fun i => P i.1,fun x => ?_⟩
  obtain ⟨j,h⟩ := mem_iUnion.mp (hJ (mem_univ x))
  obtain ⟨hj,hx⟩ := mem_iUnion.mp h
  exact ⟨⟨j,hj⟩,Filter.mem_of_superset ((hW j).mem_nhds hx) (hSub j)⟩

theorem IntervalPatch.isCompact_trace (P : IntervalPatch X) : IsCompact P.trace :=
  isCompact_Icc.image_of_continuousOn P.continuousOn

end CriticalEuler.CompactIntervalPatches
