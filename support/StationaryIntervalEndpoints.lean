import RegularIntervalPatches

/-! Endpoints of an embedded compact interval are characterized by the
one-sided local stationary chart. -/

open Set Filter Function Topology

namespace CriticalEuler.StationaryIntervalEndpoints

open CompactIntervalPatches

private theorem inverse_coordinate_of_embedding
    {I : Set ℝ} {γ : ℝ → Plane} (hE : IsEmbedding (fun t : I => γ (t : ℝ))) :
    ∃ g : Plane → ℝ, ContinuousOn g (γ '' I) ∧ MapsTo g (γ '' I) I ∧
      (∀ t ∈ I, g (γ t) = t) ∧ InjOn g (γ '' I) := by
  classical
  let e := hE.toHomeomorph
  have hRange : range (fun t : I => γ (t : ℝ)) = γ '' I := by
    ext x
    constructor
    · rintro ⟨t,rfl⟩
      exact mem_image_of_mem _ t.2
    · rintro ⟨t,ht,rfl⟩
      exact ⟨⟨t,ht⟩,rfl⟩
  let F := (Homeomorph.setCongr hRange).symm.trans e.symm
  let g := fun x : Plane => if h : x ∈ γ '' I then ((F ⟨x,h⟩ : I) : ℝ) else 0
  have hv (x : γ '' I) : g x = (F x : ℝ) := by
    unfold g
    rw [dite_eq_left x.2]
  refine ⟨g,continuousOn_iff_continuous_domRestrict.mpr ?_,?_,?_,?_⟩
  · change Continuous (fun x : γ '' I => g x)
    simp only [hv]
    exact continuous_subtypeVal.comp F.continuous
  · intro x hx
    rw [hv ⟨x,hx⟩]
    exact (F ⟨x,hx⟩).2
  · intro t ht
    rw [hv ⟨γ t,mem_image_of_mem _ ht⟩]
    change (((e.symm ⟨γ t, _⟩ : I)) : ℝ) = t
    exact congrArg Subtype.val (hE.toHomeomorph_symm_apply ⟨t,ht⟩)
  · intro x hx y hy he
    have h : F ⟨x,hx⟩ = F ⟨y,hy⟩ := Subtype.ext ((hv ⟨x,hx⟩).symm.trans (he.trans (hv ⟨y,hy⟩)))
    exact congrArg Subtype.val (F.injective h)

private theorem injective_interval_passes_both_sides
    {g : ℝ → ℝ} {a u b : ℝ} (hu : u ∈ Ioo a b)
    (hC : ContinuousOn g (Icc a b)) (hInj : InjOn g (Icc a b)) :
    (∃ x ∈ Icc a b, g x < g u) ∧ ∃ x ∈ Icc a b, g u < g x := by
  have ha : a ∈ Icc a b := left_mem_Icc.mpr (hu.1.trans hu.2).le
  have hb : b ∈ Icc a b := right_mem_Icc.mpr (hu.1.trans hu.2).le
  have hu' : u ∈ Icc a b := Ioo_subset_Icc_self hu
  rcases hC.strictMonoOn_of_injOn_Icc' (hu.1.trans hu.2).le hInj with h | h
  · exact ⟨⟨a,ha,h ha hu' hu.1⟩,⟨b,hb,h hu' hb hu.2⟩⟩
  · exact ⟨⟨b,hb,h hu' hb hu.2⟩,⟨a,ha,h ha hu' hu.1⟩⟩

private theorem exists_small_closed_interval {U : Set ℝ} {t : ℝ} (h : U ∈ 𝓝 t) :
    ∃ d > 0, Icc (t-d) (t+d) ⊆ U := by
  obtain ⟨r,hr,hB⟩ := Metric.mem_nhds_iff.mp h
  refine ⟨r/2,half_pos hr,fun x hx => hB ?_⟩
  rw [Metric.mem_ball,Real.dist_eq,abs_lt]
  constructor <;> linarith [hx.1,hx.2]

/-- A curve in the trace cannot pass through a one-sided local coordinate
from a strict interior parameter of an embedded interval. -/
theorem one_sided_chart_point_is_endpoint
    {K : Set Plane} {x : K} (J : AmbientIntervalChart K x)
    (hCenter : J.curve 0 = (x : Plane)) (h0I : 0 ∈ J.coord)
    (hSide : (∀ t ∈ J.coord, 0 ≤ t) ∨ (∀ t ∈ J.coord, t ≤ 0))
    {γ : ℝ → Plane} {l r u : ℝ} (hu : u ∈ Icc l r)
    (hC : ContinuousOn γ (Icc l r)) (hInj : InjOn γ (Icc l r))
    (hK : MapsTo γ (Icc l r) K) (he : γ u = x) :
    u = l ∨ u = r := by
  by_contra! hEnds
  have huI : u ∈ Ioo l r := ⟨lt_of_le_of_ne hu.1 hEnds.1.symm,lt_of_le_of_ne hu.2 hEnds.2⟩
  obtain ⟨g,hg,hgI,hInv,hgInj⟩ := inverse_coordinate_of_embedding J.embedded
  have hγC : ContinuousAt γ u := hC.continuousAt (Icc_mem_nhds huI.1 huI.2)
  have hP : {t | γ t ∈ J.window} ∈ 𝓝 u :=
    hγC.preimage_mem_nhds (J.window_open.mem_nhds (he.symm ▸ J.center_in_window))
  obtain ⟨d,hd,hD⟩ := exists_small_closed_interval (inter_mem
    (Icc_mem_nhds huI.1 huI.2) hP)
  let V := Icc (u-d) (u+d)
  have hU : u ∈ Ioo (u-d) (u+d) := ⟨by linarith,by linarith⟩
  have hMap : MapsTo γ V (J.curve '' J.coord) := by
    intro t ht
    rw [J.trace_eq]
    exact ⟨hK (hD ht).1,(hD ht).2⟩
  have hG0 : g (γ u) = 0 := by
    rw [he,← hCenter,hInv _ h0I]
  have hGC : ContinuousOn (g ∘ γ) V := hg.comp (hC.mono fun t ht => (hD ht).1) hMap
  have hGI : InjOn (g ∘ γ) V := hgInj.comp (hInj.mono fun t ht => (hD ht).1) hMap
  obtain ⟨⟨x',hx',hX⟩,⟨y',hy',hY⟩⟩ := injective_interval_passes_both_sides hU hGC hGI
  change g (γ x') < g (γ u) at hX
  change g (γ u) < g (γ y') at hY
  rw [hG0] at hX hY
  exact hSide.elim (fun h => (not_lt_of_ge (h _ (hgI (hMap hx')))) hX)
    (fun h => (not_lt_of_ge (h _ (hgI (hMap hy')))) hY)

/-- The endpoint of an actual compact interval component cannot lie in
a full local stationary interval. -/
theorem interval_endpoint_not_in_full_chart
    {K : Set Plane} {x : K} (J : AmbientIntervalChart K x)
    {d : ℝ} (hd : 0 < d) (hCoord : J.coord = Ioo (-d) d) (hCenter : J.curve 0 = (x : Plane))
    {γ : ℝ → Plane} {l r : ℝ} (hlr : l < r)
    (hC : ContinuousOn γ (Icc l r)) (hInj : InjOn γ (Icc l r))
    (hComp : γ '' Icc l r = connectedComponentIn K (x : Plane))
    (hEnd : γ l = x ∨ γ r = x) : False := by
  letI : CompactSpace (Icc l r) := isCompact_iff_compactSpace.mp isCompact_Icc
  have hCE : IsEmbedding (fun t : Icc l r => γ (t : ℝ)) :=
    ((continuousOn_iff_continuous_domRestrict.mp hC).isClosedEmbedding
      (fun a b h => Subtype.ext (hInj a.2 b.2 h))).isEmbedding
  obtain ⟨g,hg,hgI,hInv,hgInj⟩ := inverse_coordinate_of_embedding hCE
  have hJC : ContinuousOn J.curve J.coord := continuousOn_iff_continuous_domRestrict.mpr J.embedded.continuous
  have hJI : InjOn J.curve J.coord := fun a ha b hb he =>
    congrArg Subtype.val (J.embedded.injective (show J.curve (⟨a,ha⟩ : J.coord).1 = J.curve (⟨b,hb⟩ : J.coord).1 from he))
  have h0 : 0 ∈ J.coord := hCoord.symm ▸ ⟨neg_lt_zero.mpr hd,hd⟩
  have hPre : IsPreconnected (J.curve '' J.coord) := J.coord_convex.isPreconnected.image _ hJC
  have hxC : (x : Plane) ∈ J.curve '' J.coord := hCenter ▸ mem_image_of_mem J.curve h0
  have hSub : J.curve '' J.coord ⊆ K := J.trace_eq.symm ▸ inter_subset_left
  have hIncl : J.curve '' J.coord ⊆ γ '' Icc l r := by
    rw [hComp]
    exact hPre.subset_connectedComponentIn hxC hSub
  have hG (t : ℝ) (ht : t ∈ J.coord) : J.curve t ∈ γ '' Icc l r :=
    hIncl (mem_image_of_mem _ ht)
  let V := Icc (-d/2) (d/2)
  have hV : V ⊆ J.coord := by
    rw [hCoord]
    intro t ht
    exact ⟨by linarith [ht.1],by linarith [ht.2]⟩
  have hGC : ContinuousOn (g ∘ J.curve) V := hg.comp (hJC.mono hV) (fun t ht => hG t (hV ht))
  have hGI : InjOn (g ∘ J.curve) V := hgInj.comp (hJI.mono hV) (fun t ht => hG t (hV ht))
  have hMid : (0 : ℝ) ∈ Ioo (-d/2) (d/2) := ⟨by linarith,by positivity⟩
  obtain ⟨⟨a,ha,hA⟩,⟨b,hb,hB⟩⟩ := injective_interval_passes_both_sides hMid hGC hGI
  change g (J.curve a) < g (J.curve 0) at hA
  change g (J.curve 0) < g (J.curve b) at hB
  rw [hCenter] at hA hB
  rcases hEnd with h | h
  · rw [← h,hInv l (left_mem_Icc.mpr hlr.le)] at hA
    exact (not_lt_of_ge (hgI (hG a (hV ha))).1) hA
  · rw [← h,hInv r (right_mem_Icc.mpr hlr.le)] at hB
    exact (not_lt_of_ge (hgI (hG b (hV hb))).2) hB

end CriticalEuler.StationaryIntervalEndpoints
