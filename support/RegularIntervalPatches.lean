import CompactIntervalPatches
import PhysicalArea

/-! Preserve the actual smooth planar functions while taking a finite interval cover. -/

open Set Filter Topology
open scoped ContDiff

namespace CriticalEuler.CompactIntervalPatches

/-- A genuine local smooth interval or half-interval in the stationary trace.
The parametrizing function is defined in the ambient plane. -/
structure AmbientIntervalChart (K : Set Plane) (x : K) where
  coord : Set ℝ
  window : Set Plane
  curve : ℝ → Plane
  window_open : IsOpen window
  center_in_window : x.1 ∈ window
  coord_convex : Convex ℝ coord
  coord_nontrivial : coord.Nontrivial
  embedded : IsEmbedding (fun t : coord => curve t.1)
  trace_eq : curve '' coord = K ∩ window
  smooth : ∀ t ∈ coord, ContDiffAt ℝ 1 curve t
  regular : ∀ t ∈ coord, deriv curve t ≠ 0

/-- A compact interval patch with its original globally defined ambient curve
and the original nonvanishing derivative on the closed patch. -/
structure RegularIntervalPatch (K : Set Plane) extends IntervalPatch K where
  ambientCurve : ℝ → Plane
  agrees : ∀ t ∈ Icc left right, (curve t).1 = ambientCurve t
  smooth : ∀ t ∈ Icc left right, ContDiffAt ℝ 1 ambientCurve t
  regular : ∀ t ∈ Icc left right, deriv ambientCurve t ≠ 0

/-- Open embedding into the trace with an ambient representative retained. -/
theorem AmbientIntervalChart.subtype_chart {K : Set Plane} {x : K}
    (J : AmbientIntervalChart K x) :
    ∃ g : ℝ → K, (∀ t ∈ J.coord, (g t).1 = J.curve t) ∧
      IsOpenEmbedding (fun t : J.coord => g t.1) ∧ x ∈ g '' J.coord := by
  classical
  have hK (t : ℝ) (ht : t ∈ J.coord) : J.curve t ∈ K := by
    have h : J.curve t ∈ J.curve '' J.coord := mem_image_of_mem _ ht
    rw [J.trace_eq] at h
    exact h.1
  let g (t : ℝ) : K := if h : t ∈ J.coord then ⟨J.curve t,hK t h⟩ else x
  have hEq (t : ℝ) (ht : t ∈ J.coord) : (g t).1 = J.curve t := by simp [g,ht]
  have hG : (fun t : J.coord => g t.1) =
      Set.codRestrict (fun t : J.coord => J.curve t.1) K (fun t => hK t.1 t.2) := by
    funext t
    exact Subtype.ext (hEq t.1 t.2)
  have hEmbed : IsEmbedding (fun t : J.coord => g t.1) := hG ▸ J.embedded.codRestrict K
    (fun t => hK t.1 t.2)
  have hRange : range (fun t : J.coord => g t.1) = (Subtype.val : K → Plane) ⁻¹' J.window := by
    ext p
    constructor
    · rintro ⟨t,ht⟩
      have h : J.curve (t : ℝ) ∈ J.curve '' J.coord := mem_image_of_mem _ t.2
      rw [J.trace_eq] at h
      have hp : p.1 = J.curve t.1 := (congrArg Subtype.val ht).symm.trans (hEq t.1 t.2)
      change p.1 ∈ J.window
      rw [hp]
      exact h.2
    · intro hp
      have h : p.1 ∈ J.curve '' J.coord := J.trace_eq.symm ▸ ⟨p.2,hp⟩
      obtain ⟨t,ht,he⟩ := h
      exact ⟨⟨t,ht⟩,Subtype.ext ((hEq t ht).trans he)⟩
  have hOpen : IsOpen (range (fun t : J.coord => g t.1)) := by
    rw [hRange]
    exact J.window_open.preimage continuous_subtype_val
  have hx : x ∈ range (fun t : J.coord => g t.1) := hRange.symm ▸ J.center_in_window
  obtain ⟨t,ht⟩ := hx
  exact ⟨g,hEq,⟨hEmbed,hOpen⟩,t.1,t.2,ht⟩

theorem ambient_charts_give_local_intervals {K : Set Plane}
    (hLocal : ∀ x : K, Nonempty (AmbientIntervalChart K x)) :
    ∀ x : K, ∃ (I : Set ℝ) (γ : ℝ → K),
      Convex ℝ I ∧ I.Nontrivial ∧ IsOpenEmbedding (fun t : I => γ t.1) ∧ x ∈ γ '' I := by
  intro x
  obtain ⟨J⟩ := hLocal x
  obtain ⟨g,_,hE,hx⟩ := J.subtype_chart
  exact ⟨J.coord,g,J.coord_convex,J.coord_nontrivial,hE,hx⟩

/-- Compactness yields a finite cover by subarcs with explicit smooth
ambient representatives for later parametrization and line integration. -/
theorem exists_finite_regular_interval_cover {K : Set Plane} (hK : IsCompact K)
    (hLocal : ∀ x : K, Nonempty (AmbientIntervalChart K x)) :
    ∃ (J : Finset K) (P : J → RegularIntervalPatch K), ∀ x : K,
      ∃ i : J, (P i).toIntervalPatch.trace ∈ 𝓝 x := by
  classical
  letI : CompactSpace K := isCompact_iff_compactSpace.mp hK
  have hAt (x : K) : ∃ (P : RegularIntervalPatch K) (W : Set K),
      IsOpen W ∧ x ∈ W ∧ W ⊆ P.toIntervalPatch.trace := by
    obtain ⟨J⟩ := hLocal x
    obtain ⟨g,hAg,hEmb,s,hs,he⟩ := J.subtype_chart
    obtain ⟨P,hP,hJ,W,hOW,hW,hSub⟩ :=
      trim_open_interval_chart J.coord_convex J.coord_nontrivial hEmb hs
    let A : RegularIntervalPatch K := {
      toIntervalPatch := P
      ambientCurve := J.curve
      agrees := fun t ht => by rw [hP]; exact hAg t (hJ ht)
      smooth := fun t ht => J.smooth t (hJ ht)
      regular := fun t ht => J.regular t (hJ ht) }
    exact ⟨A,W,hOW,he ▸ hW,hSub⟩
  choose P W hW hxW hSub using hAt
  have hCover : (univ : Set K) ⊆ ⋃ x, W x := fun x _ => mem_iUnion.mpr ⟨x,hxW x⟩
  obtain ⟨J,hJ⟩ := isCompact_univ.elim_finite_subcover W hW hCover
  refine ⟨J,fun i => P i.1,fun x => ?_⟩
  obtain ⟨j,h⟩ := mem_iUnion.mp (hJ (mem_univ x))
  obtain ⟨hj,hx⟩ := mem_iUnion.mp h
  exact ⟨⟨j,hj⟩,Filter.mem_of_superset ((hW j).mem_nhds hx) (hSub j)⟩

end CriticalEuler.CompactIntervalPatches
