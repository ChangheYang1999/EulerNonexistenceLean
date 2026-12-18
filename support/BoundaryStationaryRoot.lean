import RegularIntervalPatches
import StationaryArcAt
import CapTraceTopology

/-! The genuine one-sided ambient stationary patch at the root of the cap. -/

open Set Filter Function Topology
open scoped ContDiff

namespace CriticalEuler.BoundaryStationaryRoot

open Flow CompactIntervalPatches

/-- In the centered straight frontier chart, the two local horizontal sides are
oppositely assigned to the cap and its exterior. -/
theorem cap_side_sign_in_square
    {A E : Set Plane} (hA : IsOpen A) (hE : IsOpen E) (hDis : Disjoint A E)
    (hCover : A ∪ E = (frontier A)ᶜ)
    (e : OpenPartialHomeomorph Plane Plane) {p : Plane} (hp : p ∈ e.source)
    (hpA : p ∈ closure A) (hpE : p ∈ closure E)
    {ε : ℝ} (hε : 0 < ε) (hT : e.target = Ioo (-ε) ε ×ˢ Ioo (-ε) ε)
    (hF : ∀ x ∈ e.source, x ∈ frontier A ↔ (e x).1 = 0) :
    ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ ∀ x ∈ e.source, x ∈ A ↔ 0 < σ * (e x).1 := by
  let N := Ioo (-ε) 0 ×ˢ Ioo (-ε) ε
  let P := Ioo 0 ε ×ˢ Ioo (-ε) ε
  let L := e.symm '' N
  let R := e.symm '' P
  have hNT : N ⊆ e.target := by
    rw [hT]
    exact fun _ hx ↦ ⟨⟨hx.1.1, hx.1.2.trans hε⟩,hx.2⟩
  have hPT : P ⊆ e.target := by
    rw [hT]
    exact fun _ hx ↦ ⟨⟨(neg_lt_zero.mpr hε).trans hx.1.1, hx.1.2⟩,hx.2⟩
  have hLpre : IsPreconnected L :=
    ((convex_Ioo _ _).prod (convex_Ioo _ _)).isPreconnected.image _ (e.continuousOn_symm.mono hNT)
  have hRpre : IsPreconnected R :=
    ((convex_Ioo _ _).prod (convex_Ioo _ _)).isPreconnected.image _ (e.continuousOn_symm.mono hPT)
  have hLoff : L ⊆ A ∪ E := by
    rintro _ ⟨x,hx,rfl⟩
    rw [hCover]
    intro hFr
    have he := (hF _ (e.map_target (hNT hx))).mp hFr
    rw [e.right_inv (hNT hx)] at he
    exact hx.1.2.ne he
  have hRoff : R ⊆ A ∪ E := by
    rintro _ ⟨x,hx,rfl⟩
    rw [hCover]
    intro hFr
    have he := (hF _ (e.map_target (hPT hx))).mp hFr
    rw [e.right_inv (hPT hx)] at he
    exact hx.1.1.ne he.symm
  have hChoose {S : Set Plane} (hPre : IsPreconnected S) (hOff : S ⊆ A ∪ E) :
      S ⊆ A ∨ S ⊆ E := by
    by_cases hHit : (S ∩ A).Nonempty
    · exact Or.inl (hPre.subset_left_of_subset_union hA hE hDis hOff hHit)
    · right
      intro x hx
      exact (hOff hx).resolve_left (fun h ↦ hHit ⟨x,hx,h⟩)
  have hLive (x : Plane) (hx : x ∈ e.source) (hN : (e x).1 ≠ 0) : x ∈ L ∪ R := by
    have hq := e.map_source hx
    rw [hT] at hq
    rcases lt_or_gt_of_ne hN with h | h
    · exact Or.inl ⟨e x, ⟨⟨hq.1.1,h⟩,hq.2⟩, e.left_inv hx⟩
    · exact Or.inr ⟨e x, ⟨⟨h,hq.1.2⟩,hq.2⟩, e.left_inv hx⟩
  have hNoBdryA (x : Plane) (hx : x ∈ A) : x ∉ frontier A := by
    rw [frontier, hA.interior_eq]
    exact fun h ↦ h.2 hx
  have hNoBdryE (x : Plane) (hx : x ∈ E) : x ∉ frontier A := by
    change x ∈ (frontier A)ᶜ
    rw [← hCover]
    exact Or.inr hx
  obtain ⟨x,hxS,hxA⟩ := mem_closure_iff_nhds.mp hpA _ (e.open_source.mem_nhds hp)
  obtain ⟨y,hyS,hyE⟩ := mem_closure_iff_nhds.mp hpE _ (e.open_source.mem_nhds hp)
  have hxSide := hLive x hxS (fun h ↦ hNoBdryA x hxA ((hF x hxS).mpr h))
  have hySide := hLive y hyS (fun h ↦ hNoBdryE y hyE ((hF y hyS).mpr h))
  have hAt1 (x : Plane) (hx : x ∈ e.source) (hNeg : (e x).1 < 0) : x ∈ L := by
    have hq := e.map_source hx
    rw [hT] at hq
    exact ⟨e x, ⟨⟨hq.1.1,hNeg⟩,hq.2⟩, e.left_inv hx⟩
  have hAt2 (x : Plane) (hx : x ∈ e.source) (hPos : 0 < (e x).1) : x ∈ R := by
    have hq := e.map_source hx
    rw [hT] at hq
    exact ⟨e x, ⟨⟨hPos,hq.1.2⟩,hq.2⟩, e.left_inv hx⟩
  rcases hChoose hLpre hLoff with hL | hL <;> rcases hChoose hRpre hRoff with hR | hR
  · exact (Set.disjoint_left.mp hDis (hySide.elim (fun h ↦ hL h) (fun h ↦ hR h)) hyE).elim
  · refine ⟨-1, Or.inr rfl, fun z hz ↦ ?_⟩
    rw [neg_one_mul, neg_pos]
    refine ⟨?_, fun h ↦ hL (hAt1 z hz h)⟩
    intro hZA
    rcases lt_trichotomy (e z).1 0 with h | h | h
    · exact h
    · exact (hNoBdryA z hZA ((hF z hz).mpr h)).elim
    · exact (Set.disjoint_left.mp hDis hZA (hR (hAt2 z hz h))).elim
  · refine ⟨1, Or.inl rfl, fun z hz ↦ ?_⟩
    rw [one_mul]
    refine ⟨?_, fun h ↦ hR (hAt2 z hz h)⟩
    intro hZA
    rcases lt_trichotomy 0 (e z).1 with h | h | h
    · exact h
    · exact (hNoBdryA z hZA ((hF z hz).mpr h.symm)).elim
    · exact (Set.disjoint_left.mp hDis hZA (hL (hAt1 z hz h))).elim
  · exact (Set.disjoint_left.mp hDis hxA (hxSide.elim (fun h ↦ hL h) (fun h ↦ hR h))).elim

/-- The root foot is in the closure of the genuine stationary arcs from inside the cap.
In the actual chart that closed trace is exactly one smooth embedded half-interval. -/
theorem ambient_stationary_half_patch_at_cap_root
    {A E : Set Plane} {B : Plane → Plane} (hA : IsOpen A) (hE : IsOpen E) (hDis : Disjoint A E)
    (hCover : A ∪ E = (frontier A)ᶜ)
    (e : OpenPartialHomeomorph Plane Plane) {p : Plane} (hp : p ∈ e.source) (hp₀ : e p = 0)
    (hpA : p ∈ closure A) (hpE : p ∈ closure E)
    {ε : ℝ} (hε : 0 < ε) (hT : e.target = Ioo (-ε) ε ×ˢ Ioo (-ε) ε)
    (hF : ∀ x ∈ e.source, x ∈ frontier A ↔ (e x).1 = 0)
    (hB : ∀ x ∈ e.source, B x = 0 ↔ (e x).2 = 0)
    (hForward : ∀ x ∈ e.source, DifferentiableAt ℝ (fun p ↦ (e p).1) x)
    (hInverse : ∀ x ∈ e.target, ContDiffAt ℝ 1 e.symm x) :
    let M := closure (A ∩ {x | StationaryArcAt B x})
    ∃ hpM : p ∈ M, ∃ J : AmbientIntervalChart M ⟨p,hpM⟩,
      J.coord = Ico 0 ε ∧ J.curve 0 = p := by
  let K := A ∩ {x | StationaryArcAt B x}
  let M := closure K
  obtain ⟨σ,hσ,hSide⟩ := cap_side_sign_in_square hA hE hDis hCover e hp hpA hpE hε hT hF
  have hUnit : σ * σ = 1 := by rcases hσ with h | h <;> rw [h] <;> norm_num
  have hσNe : σ ≠ 0 := by rcases hσ with h | h <;> rw [h] <;> norm_num
  let I := Ico 0 ε
  let L := fun t : ℝ ↦ (σ*t,(0 : ℝ))
  let γ := e.symm ∘ L
  have hL (t : ℝ) (ht : t ∈ Ioo (-ε) ε) : L t ∈ e.target := by
    rw [hT]
    have hFirst : σ*t ∈ Ioo (-ε) ε := by
      rcases hσ with h | h
      · simpa only [h, one_mul] using ht
      · rw [h, neg_one_mul]
        exact ⟨by linarith only [ht.2], by linarith only [ht.1]⟩
    exact ⟨hFirst,neg_lt_zero.mpr hε,hε⟩
  have hIt (t : ℝ) (ht : t ∈ I) : t ∈ Ioo (-ε) ε := ⟨(neg_lt_zero.mpr hε).trans_le ht.1,ht.2⟩
  have heγ (t : ℝ) (ht : t ∈ Ioo (-ε) ε) : e (γ t) = L t := e.right_inv (hL t ht)
  have hγ₀ : γ 0 = p := by
    change e.symm (σ * 0, 0) = p
    rw [mul_zero, ← show e p = ((0,0) : Plane) from hp₀]
    exact e.left_inv hp
  have hZeroArc (x : Plane) (hx : x ∈ e.source) (hZero : (e x).2 = 0) : StationaryArcAt B x :=
    ⟨e,e.source,e.open_source,hx,Subset.rfl,hZero,hInverse _ (e.map_source hx),hB⟩
  have hγInside (t : ℝ) (ht : t ∈ Ioo 0 ε) : γ t ∈ K := by
    have ht' : t ∈ Ioo (-ε) ε := hIt t ⟨ht.1.le,ht.2⟩
    have hS : γ t ∈ e.source := e.map_target (hL t ht')
    have hProd : σ * (e (γ t)).1 = t := by rw [heγ t ht']; change σ*(σ*t)=t; rw [← mul_assoc,hUnit,one_mul]
    exact ⟨(hSide _ hS).mpr (hProd.symm ▸ ht.1), hZeroArc _ hS (by rw [heγ t ht'])⟩
  have hLineC : Continuous L := by unfold L; fun_prop
  have hBaseT : L 0 ∈ e.target := hL 0 ⟨neg_lt_zero.mpr hε,hε⟩
  have hγC0 : ContinuousAt γ 0 := (hInverse _ hBaseT).continuousAt.comp hLineC.continuousAt
  have hpM : p ∈ M := by
    have hZero : (0 : ℝ) ∈ closure (Ioo 0 ε) := by rw [closure_Ioo (show (0 : ℝ) ≠ ε from hε.ne)]; exact ⟨le_rfl,hε.le⟩
    have hC := mem_closure_image hγC0 hZero
    rw [hγ₀] at hC
    exact closure_mono (Set.image_subset_iff.mpr hγInside) hC
  have hImage : γ '' I = M ∩ e.source := by
    ext x
    constructor
    · rintro ⟨t,ht,rfl⟩
      exact ⟨(by
        rcases eq_or_lt_of_le ht.1 with h | h
        · rw [← h, hγ₀]; exact hpM
        · exact subset_closure (hγInside t ⟨h,ht.2⟩)), e.map_target (hL t (hIt t ht))⟩
    · rintro ⟨hxM,hxS⟩
      have hxK : x ∈ closure (K ∩ e.source) := e.open_source.closure_inter ⟨hxM,hxS⟩
      let C : Set Plane := {q | 0 ≤ σ*q.1 ∧ q.2 = 0}
      have hC : IsClosed C :=
        (isClosed_le continuous_const (continuous_const.mul continuous_fst)).inter
          (isClosed_eq continuous_snd continuous_const)
      have hMaps : MapsTo e (K ∩ e.source) C := by
        intro u hu
        have hStat : B u = 0 := by
          obtain ⟨e',O,_,huO,_,huZ,_,hStat⟩ := hu.1.2
          exact (hStat u huO).mpr huZ
        exact ⟨((hSide _ hu.2).mp hu.1.1).le, (hB _ hu.2).mp hStat⟩
      have hxC := ((e.continuousOn x hxS).mono inter_subset_right).mem_closure hxK hMaps
      rw [hC.closure_eq] at hxC
      have hQ := e.map_source hxS
      rw [hT] at hQ
      let t := σ*(e x).1
      have ht : t ∈ I := by
        refine ⟨hxC.1, ?_⟩
        dsimp [t]
        rcases hσ with h | h
        · simpa only [h,one_mul] using hQ.1.2
        · rw [h, neg_one_mul]
          linarith only [hQ.1.1]
      have hLx : L t = e x := by
        apply Prod.ext
        · change σ*(σ*(e x).1) = (e x).1
          rw [← mul_assoc,hUnit,one_mul]
        · exact hxC.2.symm
      exact ⟨t,ht,(congrArg e.symm hLx).trans (e.left_inv hxS)⟩
  have hLembed : Topology.IsEmbedding L := by
    let R := fun x : Plane ↦ σ*x.1
    have hInv : LeftInverse R L := fun t ↦ show σ*(σ*t)=t by rw [← mul_assoc,hUnit,one_mul]
    exact hInv.isEmbedding (by unfold R; fun_prop) hLineC
  have hLT : MapsTo (L ∘ (Subtype.val : I → ℝ)) univ e.target :=
    fun t _ ↦ hL t.1 (hIt t.1 t.2)
  have hSub : Topology.IsEmbedding (fun t : I ↦ γ t.1) := by
    let g : I → e.target := fun t ↦ ⟨L t.1,hL t.1 (hIt t.1 t.2)⟩
    have hG : Topology.IsEmbedding g := (hLembed.comp Topology.IsEmbedding.subtypeVal).codRestrict e.target _
    exact Topology.IsEmbedding.subtypeVal.comp (e.symm.toHomeomorphSourceTarget.isEmbedding.comp hG)
  have hSm (t : ℝ) (ht : t ∈ I) : ContDiffAt ℝ 1 γ t :=
    (hInverse _ (hL t (hIt t ht))).comp t (by unfold L; fun_prop)
  have hNonzero (t : ℝ) (ht : t ∈ I) : deriv γ t ≠ 0 := by
    intro hZero
    have hL' : HasDerivAt (fun s : ℝ ↦ σ*s) σ t := by
      simpa only [mul_one] using (hasDerivAt_id t).const_mul σ
    have hEq : (fun p ↦ (e p).1) ∘ γ =ᶠ[𝓝 t] (fun s ↦ σ*s) :=
      Filter.mem_of_superset (Ioo_mem_nhds (hIt t ht).1 ht.2)
        (fun s hs ↦ congrArg Prod.fst (heγ s hs))
    have hD := ((hForward _ (e.map_target (hL t (hIt t ht)))).hasFDerivAt.comp_hasDerivAt t
      ((hSm t ht).differentiableAt one_ne_zero).hasDerivAt).congr_of_eventuallyEq hEq.symm
    rw [hZero,map_zero] at hD
    exact hσNe (hL'.unique hD)
  have hNontrivial : I.Nontrivial :=
    ⟨0,⟨le_rfl,hε⟩,ε/2,⟨(half_pos hε).le,half_lt_self hε⟩,(half_pos hε).ne⟩
  exact ⟨hpM, ⟨I,e.source,γ,e.open_source,hp,convex_Ico _ _,hNontrivial,hSub,hImage,hSm,hNonzero⟩,rfl,hγ₀⟩

end CriticalEuler.BoundaryStationaryRoot

#print axioms CriticalEuler.BoundaryStationaryRoot.cap_side_sign_in_square
#print axioms CriticalEuler.BoundaryStationaryRoot.ambient_stationary_half_patch_at_cap_root
