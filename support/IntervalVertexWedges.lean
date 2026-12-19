import CompactArcEdges

/-! Local valence of the actual vertices in a compact interval trace. -/

open Set Filter Topology

namespace CriticalEuler.CompactIntervalPatches

variable {X : Type*} [TopologicalSpace X]

/-- Open interval charts form one or two local sides at each removed point,
and all nonempty sides accumulate at that point. -/
theorem exists_vertex_wedges [T2Space X] {V : Set X} (hV : V.Finite)
    {v : X} (hv : v ∈ V)
    {I : Set ℝ} (hI : Convex ℝ I) (hNon : I.Nontrivial) {γ : ℝ → X}
    (hChart : IsOpenEmbedding (fun t : I => γ t.1)) {s : ℝ} (hs : s ∈ I)
    (hvEq : γ s = v) :
    ∃ W L R : Set X, IsOpen W ∧ v ∈ W ∧
      W \ {v} = L ∪ R ∧ IsOpen L ∧ IsOpen R ∧ Disjoint L R ∧
      IsPreconnected L ∧ IsPreconnected R ∧ L ⊆ Vᶜ ∧ R ⊆ Vᶜ ∧
      (L.Nonempty ∨ R.Nonempty) ∧
      (L.Nonempty → v ∈ closure L) ∧ (R.Nonempty → v ∈ closure R) := by
  classical
  let F : Set ℝ := I ∩ γ ⁻¹' (V \ {v})
  have hInj : InjOn γ I := by
    intro x hx y hy he
    exact congrArg Subtype.val (hChart.injective (show γ (⟨x,hx⟩ : I).1 = γ (⟨y,hy⟩ : I).1 from he))
  have hC : ContinuousOn γ I := continuousOn_iff_continuous_domRestrict.mpr hChart.isEmbedding.continuous
  have hF : F.Finite := Set.Finite.of_injOn (f := γ) (s := F) (t := V \ {v})
    (fun _ x => x.2) (hInj.mono inter_subset_left) (hV.subset sdiff_subset)
  have hsF : s ∈ Fᶜ := by intro h; exact h.2.2 hvEq
  obtain ⟨δ,hδ,hBall⟩ := Metric.isOpen_iff.mp hF.isClosed.isOpen_compl s hsF
  let J := I ∩ Metric.ball s δ
  let A := J ∩ Iio s
  let B := J ∩ Ioi s
  let W := γ '' J
  let L := γ '' A
  let R := γ '' B
  have hsJ : s ∈ J := ⟨hs,Metric.mem_ball_self hδ⟩
  have hJConv : Convex ℝ J := hI.inter (convex_ball _ _)
  have hAConv : Convex ℝ A := hJConv.inter (convex_Iio _)
  have hBConv : Convex ℝ B := hJConv.inter (convex_Ioi _)
  have hOpen (U : Set ℝ) (hU : IsOpen U) : IsOpen (γ '' (I ∩ U)) := by
    rw [← image_subtype_preimage]
    exact hChart.isOpenMap _ (hU.preimage continuous_subtypeVal)
  have hOW : IsOpen W := hOpen _ Metric.isOpen_ball
  have hOL : IsOpen L := by
    change IsOpen (γ '' ((I ∩ Metric.ball s δ) ∩ Iio s))
    rw [inter_assoc]
    exact hOpen _ (Metric.isOpen_ball.inter isOpen_Iio)
  have hOR : IsOpen R := by
    change IsOpen (γ '' ((I ∩ Metric.ball s δ) ∩ Ioi s))
    rw [inter_assoc]
    exact hOpen _ (Metric.isOpen_ball.inter isOpen_Ioi)
  have hvW : v ∈ W := hvEq ▸ mem_image_of_mem _ hsJ
  have he (t : ℝ) (ht : t ∈ J) (hne : t ≠ s) : γ t ∉ V := by
    intro h
    have hne' : γ t ≠ v := fun h' => hne (hInj ht.1 hs (h'.trans hvEq.symm))
    exact hBall ht.2 ⟨ht.1,h,hne'⟩
  have hVL : L ⊆ Vᶜ := by
    rintro _ ⟨t,ht,rfl⟩
    exact he t ht.1 ht.2.ne
  have hVR : R ⊆ Vᶜ := by
    rintro _ ⟨t,ht,rfl⟩
    exact he t ht.1 ht.2.ne'
  have hEq : W \ {v} = L ∪ R := by
    ext y
    constructor
    · rintro ⟨⟨t,ht,rfl⟩,h⟩
      rcases lt_or_gt_of_ne (show t ≠ s from fun hh => h (hh.symm ▸ hvEq)) with hts | hst
      · exact Or.inl (mem_image_of_mem _ ⟨ht,hts⟩)
      · exact Or.inr (mem_image_of_mem _ ⟨ht,hst⟩)
    · intro h
      rcases h with ⟨t,ht,rfl⟩ | ⟨t,ht,rfl⟩
      · exact ⟨mem_image_of_mem _ ht.1, fun hh => (he t ht.1 ht.2.ne) (hh.symm ▸ hv)⟩
      · exact ⟨mem_image_of_mem _ ht.1, fun hh => (he t ht.1 ht.2.ne') (hh.symm ▸ hv)⟩
  have hDis : Disjoint L R := by
    rw [Set.disjoint_left]
    rintro y ⟨t,ht,rfl⟩ ⟨u,hu,heq⟩
    have h := hInj hu.1.1 ht.1.1 heq
    have hst : s < t := by
      have hsu : s < u := hu.2
      rwa [h] at hsu
    exact hst.not_ge ht.2.le
  have hPL : IsPreconnected L := hAConv.isPreconnected.image _
    (hC.mono (inter_subset_left.trans inter_subset_left))
  have hPR : IsPreconnected R := hBConv.isPreconnected.image _
    (hC.mono (inter_subset_left.trans inter_subset_left))
  have hAccL (hN : L.Nonempty) : v ∈ closure L := by
    obtain ⟨_,t,ht,rfl⟩ := hN
    have hSub : Ioo t s ⊆ A := fun q hq => ⟨(hJConv.ordConnected.out ht.1 hsJ)
      ⟨hq.1.le,hq.2.le⟩,hq.2⟩
    have hCt : ContinuousWithinAt γ A s := (hC s hs).mono (inter_subset_left.trans inter_subset_left)
    have hS : s ∈ closure (Ioo t s) := by rw [closure_Ioo ht.2.ne]; exact ⟨ht.2.le,le_rfl⟩
    rw [← hvEq]
    exact hCt.mem_closure_image (closure_mono hSub hS)
  have hAccR (hN : R.Nonempty) : v ∈ closure R := by
    obtain ⟨_,t,ht,rfl⟩ := hN
    have hSub : Ioo s t ⊆ B := fun q hq => ⟨(hJConv.ordConnected.out hsJ ht.1)
      ⟨hq.1.le,hq.2.le⟩,hq.1⟩
    have hCt : ContinuousWithinAt γ B s := (hC s hs).mono (inter_subset_left.trans inter_subset_left)
    have hS : s ∈ closure (Ioo s t) := by rw [closure_Ioo ht.2.ne]; exact ⟨le_rfl,ht.2.le⟩
    rw [← hvEq]
    exact hCt.mem_closure_image (closure_mono hSub hS)
  have hSides : L.Nonempty ∨ R.Nonempty := by
    obtain ⟨t,ht,hne⟩ : ∃ t ∈ I, t ≠ s := by
      obtain ⟨a,ha,b,hb,hab⟩ := hNon
      by_cases ha' : a = s
      · exact ⟨b,hb,fun h => hab (ha'.trans h.symm)⟩
      · exact ⟨a,ha,ha'⟩
    rcases lt_or_gt_of_ne hne with hts | hst
    · have h := max_lt (show s-δ < s by linarith) hts
      obtain ⟨u,hu₀,hu₁⟩ := exists_between h
      have huI : u ∈ I := (hI.ordConnected.out ht hs)
        ⟨(le_max_right _ _).trans hu₀.le,hu₁.le⟩
      have huBall : u ∈ Metric.ball s δ := by
        have hsub := (le_max_left (s-δ) t).trans_lt hu₀
        rw [Metric.mem_ball,Real.dist_eq,abs_lt]
        constructor <;> linarith
      exact Or.inl ⟨γ u,mem_image_of_mem _ ⟨⟨huI,huBall⟩,hu₁⟩⟩
    · have h := lt_min (show s < s+δ by linarith) hst
      obtain ⟨u,hu₀,hu₁⟩ := exists_between h
      have huI : u ∈ I := (hI.ordConnected.out hs ht)
        ⟨hu₀.le,hu₁.le.trans (min_le_right _ _)⟩
      have huBall : u ∈ Metric.ball s δ := by
        have hsub := hu₁.trans_le (min_le_left (s+δ) t)
        rw [Metric.mem_ball,Real.dist_eq,abs_lt]
        constructor <;> linarith
      exact Or.inr ⟨γ u,mem_image_of_mem _ ⟨⟨huI,huBall⟩,hu₀⟩⟩
  exact ⟨W,L,R,hOW,hvW,hEq,hOL,hOR,hDis,hPL,hPR,hVL,hVR,hSides,hAccL,hAccR⟩

/-- Incident edges are the actual connected components of the vertex-free trace
whose closure reaches the given vertex. -/
def incidentEdges (V : Set X) (v : X) : Set (Set X) :=
  {E | ∃ x ∉ V, E = connectedComponentIn Vᶜ x ∧ v ∈ closure E}

/-- An actual deleted point of a locally embedded interval space has at most two
incident geometric edges and at least one. -/
theorem incident_edges_nonempty_and_at_most_two [T2Space X]
    (hLocal : ∀ x : X, ∃ (I : Set ℝ) (γ : ℝ → X), Convex ℝ I ∧ I.Nontrivial ∧
      IsOpenEmbedding (fun t : I => γ t.1) ∧ x ∈ γ '' I)
    {V : Set X} (hV : V.Finite) {v : X} (hv : v ∈ V) :
    (incidentEdges V v).Nonempty ∧ ∃ C D : Set X, incidentEdges V v ⊆ {C,D} := by
  classical
  obtain ⟨I,γ,hI,hNon,hChart,s,hs,hsEq⟩ := hLocal v
  obtain ⟨W,L,R,hW,hvW,hEq,_,_,_,hPL,hPR,hVL,hVR,hSides,hAccL,hAccR⟩ :=
    exists_vertex_wedges hV hv hI hNon hChart hs hsEq
  let comp (U : Set X) : Set X := if h : U.Nonempty then connectedComponentIn Vᶜ h.choose else ∅
  have hSimple {U : Set X} (hP : IsPreconnected U) (hUV : U ⊆ Vᶜ)
      {y : X} (hy : y ∈ U) :
      connectedComponentIn Vᶜ y = comp U := by
    have hN : U.Nonempty := ⟨y,hy⟩
    have hUse : hN.choose ∈ connectedComponentIn Vᶜ y :=
      hP.subset_connectedComponentIn hy hUV hN.choose_spec
    rw [show comp U = connectedComponentIn Vᶜ hN.choose by simp [comp,hN]]
    exact connectedComponentIn_eq hUse
  constructor
  · have hOne {U : Set X} (hP : IsPreconnected U) (hUV : U ⊆ Vᶜ)
        (hN : U.Nonempty) (hAcc : v ∈ closure U) : (incidentEdges V v).Nonempty := by
      obtain ⟨y,hy⟩ := hN
      refine ⟨connectedComponentIn Vᶜ y,y,hUV hy,rfl,?_⟩
      exact closure_mono (hP.subset_connectedComponentIn hy hUV) hAcc
    rcases hSides with hl | hr
    · exact hOne hPL hVL hl (hAccL hl)
    · exact hOne hPR hVR hr (hAccR hr)
  · refine ⟨comp L,comp R,?_⟩
    intro E hE
    obtain ⟨x,hx,hxE,hvE⟩ := hE
    obtain ⟨y,hyW,hyE⟩ := (mem_closure_iff_nhds.mp hvE) W (hW.mem_nhds hvW)
    have hyD : y ∈ Vᶜ := connectedComponentIn_subset _ _ (hxE ▸ hyE)
    have hyW' : y ∈ W \ {v} := ⟨hyW,fun hh => hyD (hh.symm ▸ hv)⟩
    have he : E = connectedComponentIn Vᶜ y :=
      hxE.trans (connectedComponentIn_eq (hxE ▸ hyE))
    rw [hEq] at hyW'
    rcases hyW' with hl | hr
    · exact Or.inl (he.trans (hSimple hPL hVL hl))
    · exact Or.inr (he.trans (hSimple hPR hVR hr))

end CriticalEuler.CompactIntervalPatches
