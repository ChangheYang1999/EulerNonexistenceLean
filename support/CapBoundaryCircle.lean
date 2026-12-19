import ArcEndpoints
import NormalPullback

/-! The actual regular level arc and curved half-disk subarc form an embedded circle. -/

open Set Filter Topology
open scoped Topology ContDiff

namespace CriticalEuler.CapBoundaryCircle

open ArcEndpoints CapLevels HalfDiskFlux

noncomputable section

/-- A continuous closed interval parametrization that is injective on its half-open interval
induces a closed embedding of the unit circle with exactly the same image. -/
theorem closed_curve_embeds_circle {X : Type*} [TopologicalSpace X] [T2Space X]
    {f : ℝ → X} (hc : ContinuousOn f (Icc 0 2)) (hends : f 0 = f 2)
    (hi : InjOn f (Ico 0 2)) :
    ∃ J : Circle → X, IsClosedEmbedding J ∧ range J = f '' Icc 0 2 := by
  letI : Fact (0 < (2 : ℝ)) := ⟨by norm_num⟩
  let g := AddCircle.liftIco (2 : ℝ) 0 f
  have hg : Continuous g := AddCircle.liftIco_zero_continuous hends hc
  have hreps (q : AddCircle (2 : ℝ)) : ∃ t ∈ Ico (0 : ℝ) 2, (t : AddCircle (2 : ℝ)) = q := by
    have h := AddCircle.coe_image_Ico_eq (2 : ℝ) 0
    rw [zero_add] at h
    have hq : q ∈ ((↑) : ℝ → AddCircle (2 : ℝ)) '' Ico 0 2 := by
      change q ∈ QuotientAddGroup.mk '' Ico 0 2
      rw [h]
      exact mem_univ q
    exact hq
  have hgp (t : ℝ) (ht : t ∈ Ico (0 : ℝ) 2) : g (t : AddCircle (2 : ℝ)) = f t :=
    AddCircle.liftIco_zero_coe_apply ht
  have hginj : Function.Injective g := by
    intro x y he
    obtain ⟨s, hs, hsx⟩ := hreps x
    obtain ⟨t, ht, hty⟩ := hreps y
    rw [← hsx, ← hty, hgp _ hs, hgp _ ht] at he
    rw [← hsx, ← hty, hi hs ht he]
  have hImg : range g = f '' Icc 0 2 := by
    apply Subset.antisymm
    · rintro _ ⟨q, rfl⟩
      obtain ⟨t, ht, rfl⟩ := hreps q
      rw [hgp _ ht]
      exact mem_image_of_mem _ (Ico_subset_Icc_self ht)
    · rintro _ ⟨t, ht, rfl⟩
      rcases lt_or_eq_of_le ht.2 with hlt | heq
      · exact ⟨(t : AddCircle (2 : ℝ)), hgp t ⟨ht.1, hlt⟩⟩
      · rw [heq, ← hends]
        exact ⟨((0 : ℝ) : AddCircle (2 : ℝ)), hgp 0 ⟨le_rfl, by norm_num⟩⟩
  let e := AddCircle.homeomorphCircle (T := (2 : ℝ)) (by norm_num)
  refine ⟨g ∘ e.symm, (hg.comp e.symm.continuous).isClosedEmbedding (hginj.comp e.symm.injective), ?_⟩
  rw [range_comp, e.symm.surjective.range_eq, image_univ, hImg]

private def affineParameter (a b t : ℝ) : ℝ := a + (b - a) * t

private theorem affineParameter_image (a b : ℝ) :
    affineParameter a b '' Icc 0 1 = uIcc a b := by
  rw [← segment_eq_uIcc, segment_eq_image_lineMap]
  congr 1
  funext t
  unfold affineParameter
  simp only [AffineMap.lineMap_apply, smul_eq_mul, vsub_eq_sub, vadd_eq_add]
  ring

private theorem affineParameter_injective {a b : ℝ} (h : a ≠ b) :
    Function.Injective (affineParameter a b) := by
  intro x y e
  exact mul_left_cancel₀ (sub_ne_zero.mpr h.symm) (add_left_cancel e)

private theorem affineParameter_continuous (a b : ℝ) : Continuous (affineParameter a b) := by
  unfold affineParameter
  fun_prop

private theorem affineParameter_zero (a b : ℝ) : affineParameter a b 0 = a := by
  unfold affineParameter
  ring

private theorem affineParameter_one (a b : ℝ) : affineParameter a b 1 = b := by
  unfold affineParameter
  ring

private theorem curved_radius (L z : ℝ) : diskRadiusSq (curvedBoundary L z) = L ^ 2 := by
  unfold diskRadiusSq curvedBoundary halfWidth
  ring

private theorem curvedBoundary_continuous (L : ℝ) : Continuous (curvedBoundary L) := by
  unfold curvedBoundary halfWidth
  fun_prop

private theorem curvedBoundary_injective (L : ℝ) : Function.Injective (curvedBoundary L) :=
  fun _ _ h ↦ congrArg Prod.snd h

/-- The actual level arc and its curved boundary subarc are exactly the image of a closed
embedded circle. The whole image lies a uniform positive distance in the area coordinate
from the axis. -/
theorem level_arc_with_curved_edge_embeds_circle
    {U a : Scalar} {L c : ℝ} {p₀ : Plane} {n : WithTop ℕ∞}
    (A : SmoothLevelArc U a L c p₀ n) :
    ∃ zₗ ∈ Ioo (-L) L, ∃ zᵣ ∈ Ioo (-L) L,
      A.curve A.left = curvedBoundary L zₗ ∧ A.curve A.right = curvedBoundary L zᵣ ∧ zₗ ≠ zᵣ ∧
      ∃ J : Circle → Plane, IsClosedEmbedding J ∧
        range J = connectedComponentIn (diskLevel U L c) p₀ ∪ curvedBoundary L '' uIcc zₗ zᵣ ∧
        ∃ δ > 0, range J ⊆ areaHalfDisk L ∩ {x | δ ≤ x.1} := by
  classical
  have hlI : A.left ∈ Icc A.left A.right := ⟨le_rfl, A.nondegenerate.le⟩
  have hrI : A.right ∈ Icc A.left A.right := ⟨A.nondegenerate.le, le_rfl⟩
  obtain ⟨zₗ, hzₗ, hleft⟩ := (A.curved_boundary _ hlI).2 (Or.inl rfl)
  obtain ⟨zᵣ, hzᵣ, hright⟩ := (A.curved_boundary _ hrI).2 (Or.inr rfl)
  have hEnds : zₗ ≠ zᵣ := by
    intro h
    exact A.nondegenerate.ne (A.injective hlI hrI
      (hleft.trans ((congrArg (curvedBoundary L) h).trans hright.symm)))
  let ℓ := affineParameter A.left A.right
  let z := fun t ↦ affineParameter zᵣ zₗ (t - 1)
  let f₁ := A.curve ∘ ℓ
  let f₂ := curvedBoundary L ∘ z
  let f := (Iic (1 : ℝ)).piecewise f₁ f₂
  have hℓImg : ℓ '' Icc 0 1 = Icc A.left A.right := by
    rw [show ℓ '' Icc 0 1 = uIcc A.left A.right from affineParameter_image _ _,
      uIcc_of_le A.nondegenerate.le]
  have hzImg : z '' Icc 1 2 = uIcc zₗ zᵣ := by
    have hshift : (fun t : ℝ ↦ t - 1) '' Icc 1 2 = Icc 0 1 := by
      apply Subset.antisymm
      · rintro _ ⟨t, ht, rfl⟩
        exact ⟨by linarith only [ht.1], by linarith only [ht.2]⟩
      · intro t ht
        refine ⟨t + 1, ⟨by linarith only [ht.1], by linarith only [ht.2]⟩, by ring⟩
    calc
      _ = affineParameter zᵣ zₗ '' ((fun t : ℝ ↦ t - 1) '' Icc 1 2) :=
        (image_image (affineParameter zᵣ zₗ) (fun t : ℝ ↦ t - 1) (Icc 1 2)).symm
      _ = _ := by rw [hshift, affineParameter_image, uIcc_comm]
  have hZinterval : uIcc zₗ zᵣ ⊆ Ioo (-L) L :=
    (convex_Ioo (-L) L).ordConnected.uIcc_subset hzₗ hzᵣ
  have hzCases (t : ℝ) (ht : t ∈ Ioo (1 : ℝ) 2) : z t ≠ zₗ ∧ z t ≠ zᵣ := by
    have hi := affineParameter_injective hEnds.symm
    constructor
    · intro h
      have hh : affineParameter zᵣ zₗ (t - 1) = affineParameter zᵣ zₗ 1 :=
        h.trans (affineParameter_one _ _).symm
      have he := hi hh
      linarith only [he, ht.2]
    · intro h
      have hh : affineParameter zᵣ zₗ (t - 1) = affineParameter zᵣ zₗ 0 :=
        h.trans (affineParameter_zero _ _).symm
      have he := hi hh
      linarith only [he, ht.1]
  have hf₁ : EqOn f f₁ (Icc 0 1) := fun _ ht ↦ piecewise_eq_of_mem _ _ _ ht.2
  have hMeet : f₁ 1 = f₂ 1 := by
    change A.curve (affineParameter A.left A.right 1) =
      curvedBoundary L (affineParameter zᵣ zₗ ((1 : ℝ) - 1))
    rw [affineParameter_one, sub_self, affineParameter_zero, hright]
  have hf₂ : EqOn f f₂ (Icc 1 2) := by
    intro t ht
    rcases eq_or_lt_of_le ht.1 with h | h
    · rw [← h]
      exact (hf₁ ⟨by norm_num, le_rfl⟩).trans hMeet
    · exact piecewise_eq_of_notMem _ _ _ (not_le.mpr h)
  have hcc₁ : ContinuousOn f₁ (Icc 0 1) :=
    A.smooth.continuousOn.comp (affineParameter_continuous _ _).continuousOn
      (by rw [mapsTo_iff_image_subset, hℓImg])
  have hcc₂ : ContinuousOn f₂ (Icc 1 2) :=
    ((curvedBoundary_continuous L).comp ((affineParameter_continuous _ _).comp
      (continuous_id.sub continuous_const))).continuousOn
  have hSplit : Icc (0 : ℝ) 1 ∪ Icc 1 2 = Icc 0 2 :=
    Icc_union_Icc_eq_Icc (by norm_num) (by norm_num)
  have hc : ContinuousOn f (Icc 0 2) := by
    rw [← hSplit]
    exact (hcc₁.congr hf₁).union_of_isClosed (hcc₂.congr hf₂) isClosed_Icc isClosed_Icc
  have hf0 : f 0 = curvedBoundary L zₗ := by
    rw [hf₁ (by norm_num : (0 : ℝ) ∈ Icc 0 1)]
    change A.curve (affineParameter A.left A.right 0) = _
    rw [affineParameter_zero, hleft]
  have hf2 : f 2 = curvedBoundary L zₗ := by
    rw [hf₂ (by norm_num : (2 : ℝ) ∈ Icc 1 2)]
    change curvedBoundary L (affineParameter zᵣ zₗ ((2 : ℝ) - 1)) = _
    rw [show (2 : ℝ) - 1 = 1 by norm_num, affineParameter_one]
  have hi₁ : InjOn f₁ (Icc 0 1) := by
    have hMaps : MapsTo ℓ (Icc 0 1) (Icc A.left A.right) := by
      rw [mapsTo_iff_image_subset, hℓImg]
    exact A.injective.comp (affineParameter_injective A.nondegenerate.ne).injOn hMaps
  have hi₂ : Function.Injective f₂ :=
    (curvedBoundary_injective L).comp ((affineParameter_injective hEnds.symm).comp
      (show Function.Injective (fun t : ℝ ↦ t - 1) from fun x y heq ↦ by linarith only [heq]))
  have hDis (s t : ℝ) (hs : s ∈ Icc 0 1) (ht : t ∈ Ioo 1 2) : f₁ s ≠ f₂ t := by
    intro he
    have hp : ℓ s ∈ Icc A.left A.right := hℓImg ▸ mem_image_of_mem _ hs
    have hzt : z t ∈ Ioo (-L) L :=
      hZinterval (hzImg ▸ mem_image_of_mem z (Ioo_subset_Icc_self ht))
    have hloc : ℓ s = A.left ∨ ℓ s = A.right :=
      (A.curved_boundary _ hp).mp ⟨z t, hzt, he⟩
    change A.curve (ℓ s) = curvedBoundary L (z t) at he
    rcases hloc with h | h
    · rw [h, hleft] at he
      exact (hzCases t ht).1 ((curvedBoundary_injective L he).symm)
    · rw [h, hright] at he
      exact (hzCases t ht).2 ((curvedBoundary_injective L he).symm)
  have hi : InjOn f (Ico 0 2) := by
    intro s hs t ht he
    rcases le_or_gt s 1 with h₁ | h₁ <;> rcases le_or_gt t 1 with h₂ | h₂
    · rw [hf₁ ⟨hs.1, h₁⟩, hf₁ ⟨ht.1, h₂⟩] at he
      exact hi₁ ⟨hs.1, h₁⟩ ⟨ht.1, h₂⟩ he
    · rw [hf₁ ⟨hs.1, h₁⟩, hf₂ ⟨h₂.le, ht.2.le⟩] at he
      exact (hDis s t ⟨hs.1, h₁⟩ ⟨h₂, ht.2⟩ he).elim
    · rw [hf₂ ⟨h₁.le, hs.2.le⟩, hf₁ ⟨ht.1, h₂⟩] at he
      exact (hDis t s ⟨ht.1, h₂⟩ ⟨h₁, hs.2⟩ he.symm).elim
    · rw [hf₂ ⟨h₁.le, hs.2.le⟩, hf₂ ⟨h₂.le, ht.2.le⟩] at he
      exact hi₂ he
  have hLoopImage : f '' Icc 0 2 =
      connectedComponentIn (diskLevel U L c) p₀ ∪ curvedBoundary L '' uIcc zₗ zᵣ := by
    rw [← hSplit, image_union, hf₁.image_eq, hf₂.image_eq,
      show f₁ '' Icc 0 1 = A.curve '' (ℓ '' Icc 0 1) from (image_image A.curve ℓ (Icc 0 1)).symm,
      show f₂ '' Icc 1 2 = curvedBoundary L '' (z '' Icc 1 2) from
        (image_image (curvedBoundary L) z (Icc 1 2)).symm,
      hℓImg, hzImg, A.image]
  obtain ⟨J, hJ, hJImg⟩ := closed_curve_embeds_circle hc (hf0.trans hf2.symm) hi
  have hOff : ∀ x ∈ range J, x ∈ areaHalfDisk L ∧ 0 < x.1 := by
    intro x hx
    rw [hJImg, hLoopImage] at hx
    rcases hx with hK | ⟨t, ht, rfl⟩
    · have hD := connectedComponentIn_subset (diskLevel U L c) p₀ hK
      rw [← A.image] at hK
      obtain ⟨t, ht, rfl⟩ := hK
      refine ⟨hD.1, ?_⟩
      by_cases htI : t ∈ Ioo A.left A.right
      · exact (A.interior t htI).1
      · have hEnd : t = A.left ∨ t = A.right := by
          by_contra! hne
          exact htI ⟨lt_of_le_of_ne ht.1 hne.1.symm, lt_of_le_of_ne ht.2 hne.2⟩
        obtain ⟨z, hz, he⟩ := (A.curved_boundary t ht).2 hEnd
        rw [he]
        exact curvedBoundary_first_pos hz
    · exact ⟨curvedBoundary_mem_halfDisk (Ioo_subset_Icc_self (hZinterval ht)),
        curvedBoundary_first_pos (hZinterval ht)⟩
  have hComp : IsCompact (range J) := by
    rw [hJImg]
    exact isCompact_Icc.image_of_continuousOn hc
  obtain ⟨q, hq, hmin⟩ := hComp.exists_isMinOn (range_nonempty J) continuous_fst.continuousOn
  refine ⟨zₗ, hzₗ, zᵣ, hzᵣ, hleft, hright, hEnds, J, hJ, hJImg.trans hLoopImage,
    q.1, (hOff q hq).2, ?_⟩
  intro x hx
  exact ⟨(hOff x hx).1, hmin hx⟩


/-- The frontier of a complementary component lies in the removed closed set. -/
theorem frontier_component_complement_subset
    {X : Type*} [TopologicalSpace X] [LocallyConnectedSpace X]
    {J : Set X} (hJ : IsClosed J) (x : X) :
    frontier (connectedComponentIn Jᶜ x) ⊆ J := by
  let C := connectedComponentIn Jᶜ x
  have hO : IsOpen C := hJ.isOpen_compl.connectedComponentIn
  intro y hy
  change y ∈ frontier C at hy
  rw [hO.frontier_eq] at hy
  by_contra hyJ
  let B := connectedComponentIn Jᶜ y
  have hB : IsOpen B := hJ.isOpen_compl.connectedComponentIn
  have hyB : y ∈ B := mem_connectedComponentIn hyJ
  obtain ⟨z, hzB, hzC⟩ := mem_closure_iff_nhds.mp hy.1 B (hB.mem_nhds hyB)
  have heq : B = C := (connectedComponentIn_eq hzB).trans (connectedComponentIn_eq hzC).symm
  exact hy.2 (heq ▸ hyB)

/-- Any bounded complementary component of a trace confined to a closed off-axis half-disk
slab lies strictly inside that slab. A horizontal ray proves the exclusion on either side.
The conclusion is independent of how existence of a bounded component is obtained. -/
theorem bounded_component_confined_by_trace
    {J : Set Plane} {L δ : ℝ} (hJclosed : IsClosed J) (hδ : 0 < δ)
    (hJ : J ⊆ areaHalfDisk L ∩ {p | δ ≤ p.1})
    {x₀ : Plane} (hx₀ : x₀ ∉ J) (hBound : Bornology.IsBounded (connectedComponentIn Jᶜ x₀)) :
    let A := connectedComponentIn Jᶜ x₀
    IsOpen A ∧ A.Nonempty ∧ A ⊆ {p | δ < p.1 ∧ diskRadiusSq p < L ^ 2} ∧
      closure A ⊆ areaHalfDisk L ∩ {p | δ ≤ p.1} ∧ frontier A ⊆ J := by
  let A := connectedComponentIn Jᶜ x₀
  have hAcomp : A ⊆ Jᶜ := connectedComponentIn_subset Jᶜ x₀
  obtain ⟨R, hR, hRB⟩ := (hBound.image_fst).exists_pos_norm_le
  have hInside : A ⊆ {p | δ < p.1 ∧ diskRadiusSq p < L ^ 2} := by
    intro x hx
    have hxJ : x ∉ J := hAcomp hx
    have hRay (D : Set ℝ) (hDC : Convex ℝ D) (hDx : x.1 ∈ D)
        (ht : ∀ t ∈ D, (t, x.2) ∉ J) :
        ∀ t ∈ D, (t, x.2) ∈ A := by
      let F := fun t : ℝ ↦ (t, x.2)
      have hPre : IsPreconnected (F '' D) :=
        hDC.isPreconnected.image _ (by fun_prop)
      have hInc : F '' D ⊆ Jᶜ := by
        rintro _ ⟨t, htD, rfl⟩
        exact ht t htD
      have hBegin : x ∈ F '' D := ⟨x.1, hDx, rfl⟩
      have hAC := hPre.subset_connectedComponentIn hBegin hInc
      have hEq : connectedComponentIn Jᶜ x = A := (connectedComponentIn_eq hx).symm
      intro t htD
      exact hEq ▸ hAC (mem_image_of_mem F htD)
    constructor
    · by_contra! hL
      let s := min x.1 (-R - 1)
      have hsD : s ∈ Iic x.1 := by
        change s ≤ x.1
        exact min_le_left _ _
      have hSlit : s ≤ -R - 1 := min_le_right _ _
      have hneg : s < 0 := by linarith only [hSlit, hR]
      have hsA := hRay (Iic x.1) (convex_Iic _) (by change x.1 ≤ x.1; rfl) (fun t ht ↦ ?_) s hsD
      swap
      · have hle : t ≤ x.1 := ht
        rcases eq_or_lt_of_le hle with h | h
        · rw [h]
          exact hxJ
        · exact fun hj ↦ (not_le_of_gt (h.trans_le hL)) (hJ hj).2
      have hrb := hRB s ⟨(s, x.2), hsA, rfl⟩
      rw [Real.norm_eq_abs, abs_of_neg hneg] at hrb
      linarith only [hrb, hSlit]
    · by_contra! hP
      let s := max x.1 (R + 1)
      have hsD : s ∈ Ici x.1 := by
        change x.1 ≤ s
        exact le_max_left _ _
      have hSlit : R + 1 ≤ s := le_max_right _ _
      have hpos : 0 < s := by linarith only [hSlit, hR]
      have hsA := hRay (Ici x.1) (convex_Ici _) (by change x.1 ≤ x.1; rfl) (fun t ht ↦ ?_) s hsD
      swap
      · have hle : x.1 ≤ t := ht
        rcases eq_or_lt_of_le hle with h | h
        · rw [← h]
          exact hxJ
        · intro hj
          have hD := (hJ hj).1.2
          change 2 * t + x.2 ^ 2 ≤ L ^ 2 at hD
          change L ^ 2 ≤ 2 * x.1 + x.2 ^ 2 at hP
          linarith only [hD, hP, h]
      have hrb := hRB s ⟨(s, x.2), hsA, rfl⟩
      rw [Real.norm_eq_abs, abs_of_pos hpos] at hrb
      linarith only [hrb, hSlit]
  have hRadiusC : Continuous diskRadiusSq := by unfold diskRadiusSq; fun_prop
  have hClosed : IsClosed (areaHalfDisk L ∩ {p | δ ≤ p.1}) :=
    ((isClosed_le continuous_const continuous_fst).inter (isClosed_le hRadiusC continuous_const)).inter
      (isClosed_le continuous_const continuous_fst)
  refine ⟨hJclosed.isOpen_compl.connectedComponentIn, ⟨x₀, mem_connectedComponentIn hx₀⟩,
    hInside, closure_minimal ?_ hClosed, frontier_component_complement_subset hJclosed x₀⟩
  intro p hp
  have h := hInside hp
  exact ⟨⟨hδ.le.trans h.1.le, h.2.le⟩, h.1.le⟩


/-- A continuous trajectory in the open half-disk that preserves the angular momentum stays
in its initial complementary component of a level arc joined to a curved boundary subarc. -/
theorem level_circle_complement_contains_trajectory
    {U : Scalar} {L c zₗ zᵣ T : ℝ} {p₀ : Plane} {γ : ℝ → Plane} (hT : 0 ≤ T)
    (hC : ContinuousOn γ (Icc 0 T))
    (hInside : ∀ t ∈ Icc 0 T, γ t ∈ areaHalfDiskInterior L)
    (hLevel : ∀ t ∈ Icc 0 T, angularMomentumSq U (γ t) = angularMomentumSq U (γ 0))
    (hStart : γ 0 ∉ connectedComponentIn (diskLevel U L c) p₀ ∪ curvedBoundary L '' uIcc zₗ zᵣ) :
    let J := connectedComponentIn (diskLevel U L c) p₀ ∪ curvedBoundary L '' uIcc zₗ zᵣ
    MapsTo γ (Icc 0 T) (connectedComponentIn Jᶜ (γ 0)) := by
  let K := connectedComponentIn (diskLevel U L c) p₀
  let J := K ∪ curvedBoundary L '' uIcc zₗ zᵣ
  let P := γ '' Icc 0 T
  have h0 : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, hT⟩
  have h0P : γ 0 ∈ P := mem_image_of_mem _ h0
  have hP : IsPreconnected P := (convex_Icc _ _).isPreconnected.image _ hC
  have hAway : P ⊆ Jᶜ := by
    rintro p ⟨t, ht, rfl⟩ hJ
    rcases hJ with hK | ⟨z, hz, he⟩
    · have hval : angularMomentumSq U (γ 0) = c :=
        (hLevel t ht).symm.trans (connectedComponentIn_subset _ _ hK).2
      have hsub : P ⊆ diskLevel U L c := by
        rintro _ ⟨s, hs, rfl⟩
        have h := hInside s hs
        exact ⟨⟨h.1.le, h.2.le⟩, (hLevel s hs).trans hval⟩
      have hPt : γ t ∈ P := mem_image_of_mem _ ht
      have hIn := hP.subset_connectedComponentIn hPt hsub h0P
      have hEq : K = connectedComponentIn (diskLevel U L c) (γ t) :=
        connectedComponentIn_eq hK
      have hK₀ : γ 0 ∈ K := by rw [hEq]; exact hIn
      exact hStart (Or.inl hK₀)
    · have h : diskRadiusSq (γ t) < L ^ 2 := (hInside t ht).2
      rw [← he, curved_radius] at h
      exact (lt_irrefl _ h).elim
  have hsub := hP.subset_connectedComponentIn h0P hAway
  exact fun _ ht ↦ hsub (mem_image_of_mem _ ht)


/-- A negative scalar function cannot reach zero for the first time while its derivative is
strictly negative at each contact. -/
theorem strict_barrier_of_negative_contact_derivative
    {g : ℝ → ℝ} {T : ℝ}
    (hC : ContinuousOn g (Icc 0 T)) (hInit : g 0 < 0)
    (hD : ∀ t ∈ Ioc 0 T, g t = 0 → ∃ d < 0, HasDerivAt g d t) :
    ∀ t ∈ Icc 0 T, g t < 0 := by
  intro u hu
  by_contra! hn
  have huC : ContinuousOn g (Icc 0 u) := hC.mono (Icc_subset_Icc_right hu.2)
  obtain ⟨t₀, ht₀, hzero⟩ := intermediate_value_Icc hu.1 huC
    (show (0 : ℝ) ∈ Icc (g 0) (g u) from ⟨hInit.le, hn⟩)
  let Z := Icc (0 : ℝ) u ∩ g ⁻¹' {0}
  have hZ : IsCompact Z :=
    isCompact_Icc.of_isClosed_subset
      (huC.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton) inter_subset_left
  obtain ⟨t, ht, hMin⟩ := hZ.exists_isMinOn ⟨t₀, ht₀, hzero⟩ continuous_id.continuousOn
  have ht₀' : 0 < t := lt_of_le_of_ne ht.1.1 (fun he ↦ hInit.ne (he.symm ▸ ht.2))
  have htZ : g t = 0 := ht.2
  obtain ⟨d, hd, hdiff⟩ := hD t ⟨ht₀', ht.1.2.trans hu.2⟩ htZ
  have hlim : Tendsto (slope g t) (𝓝[<] t) (𝓝 d) :=
    hdiff.tendsto_slope.mono_left (nhdsLT_le_nhdsNE t)
  have hslope : ∀ᶠ v in 𝓝[<] t, slope g t v < 0 :=
    hlim.eventually (isOpen_Iio.mem_nhds hd)
  have hleft : ∀ᶠ v in 𝓝[<] t, 0 < v := by
    have hN : Ioi (0 : ℝ) ∈ 𝓝 t := isOpen_Ioi.mem_nhds ht₀'
    exact Filter.Eventually.filter_mono nhdsWithin_le_nhds hN
  have hGood : ∀ᶠ v in 𝓝[<] t, 0 < v ∧ v < t ∧ 0 < g v := by
    filter_upwards [hleft, self_mem_nhdsWithin, hslope] with v hv hvt hs
    refine ⟨hv, hvt, ?_⟩
    rw [slope_def_field, htZ, sub_zero] at hs
    by_contra! hgv
    rw [div_eq_mul_inv] at hs
    exact (not_lt_of_ge (mul_nonneg_of_nonpos_of_nonpos hgv (inv_nonpos.mpr (sub_nonpos.mpr hvt.le)))) hs
  obtain ⟨v, hv0, hvt, hvG⟩ := hGood.exists
  have hvC := huC.mono (Icc_subset_Icc_right (hvt.le.trans ht.1.2))
  obtain ⟨w, hw, hwZ⟩ := intermediate_value_Icc hv0.le hvC
    (show (0 : ℝ) ∈ Icc (g 0) (g v) from ⟨hInit.le, hvG.le⟩)
  have hwIn : w ∈ Z := ⟨⟨hw.1, hw.2.trans (hvt.le.trans ht.1.2)⟩, hwZ⟩
  exact (not_lt_of_ge (hMin hwIn)) (hw.2.trans_lt hvt)

/-- The strict radial condition on the open curved arc keeps any backward trajectory with
positive radial coordinate strictly inside the half-disk for its finite time of existence. -/
theorem reversed_trajectory_stays_in_open_halfDisk
    {B : Plane → Plane} {γ : ℝ → Plane} {L T : ℝ}
    (hInit : γ 0 ∈ areaHalfDiskInterior L)
    (hBack : ∀ t ∈ Icc 0 T, HasDerivAt γ (-B (γ t)) t)
    (hAxis : ∀ t ∈ Icc 0 T, 0 < (γ t).1)
    (hOut : ∀ p : Plane, 0 < p.1 → diskRadiusSq p = L ^ 2 →
      0 < fderiv ℝ diskRadiusSq p (B p)) :
    ∀ t ∈ Icc 0 T, γ t ∈ areaHalfDiskInterior L := by
  let g := fun t ↦ diskRadiusSq (γ t) - L ^ 2
  have hC : ContinuousOn γ (Icc 0 T) := fun t ht ↦ (hBack t ht).continuousAt.continuousWithinAt
  have hR : Continuous diskRadiusSq := by unfold diskRadiusSq; fun_prop
  have hgC : ContinuousOn g (Icc 0 T) := (hR.comp_continuousOn hC).sub continuousOn_const
  have hg0 : g 0 < 0 := sub_neg.mpr hInit.2
  have hgD : ∀ t ∈ Ioc 0 T, g t = 0 → ∃ a < 0, HasDerivAt g a t := by
    intro t ht htg
    have ht' := Ioc_subset_Icc_self ht
    have hEq : diskRadiusSq (γ t) = L ^ 2 := sub_eq_zero.mp htg
    have hd := ((diskRadiusSq_hasFDerivAt (γ t)).comp_hasDerivAt t (hBack t ht')).sub_const (L ^ 2)
    let A := (2 : ℝ) • ContinuousLinearMap.fst ℝ ℝ ℝ +
      (2 * (γ t).2) • ContinuousLinearMap.snd ℝ ℝ ℝ
    have hF : fderiv ℝ diskRadiusSq (γ t) = A := (diskRadiusSq_hasFDerivAt _).fderiv
    have hin : A (-B (γ t)) < 0 := by
      rw [map_neg, ← hF, neg_lt_zero]
      exact hOut _ (hAxis t ht') hEq
    exact ⟨A (-B (γ t)), hin, hd⟩
  intro t ht
  have h := strict_barrier_of_negative_contact_derivative hgC hg0 hgD t ht
  exact ⟨hAxis t ht, sub_neg.mp h⟩


/-- A scalar multiplicative trajectory with a positive initial value stays positive. -/
theorem positive_multiplicative_trajectory
    {s k : ℝ → ℝ} {T : ℝ} (hT : 0 ≤ T) (h₀ : 0 < s 0)
    (hC : ContinuousOn k (Icc 0 T))
    (hD : ∀ t ∈ Icc 0 T, HasDerivAt s (k t * s t) t) :
    ∀ t ∈ Icc 0 T, 0 < s t := by
  let w := fun u ↦ s u / s 0
  let a := fun u ↦ -k ((projIcc 0 T hT) u)
  have ha : Continuous (a ∘ id) := (hC.domRestrict.comp (LipschitzWith.projIcc hT).continuous).neg
  have hw0 : w 0 = 1 := div_self h₀.ne'
  intro t ht
  have hwD (u : ℝ) (hu : u ∈ Icc 0 t) : HasDerivAt w (-(a (id u)) * w u) u := by
    have huT : u ∈ Icc 0 T := ⟨hu.1, hu.2.trans ht.2⟩
    have he : -(a (id u)) * w u = (k u * s u) / s 0 := by
      simp only [a, id_eq, projIcc_of_mem hT huT, neg_neg, w, ← mul_div_assoc]
    rw [he]
    exact (hD u huT).div_const (s 0)
  have he := EulerNonexistence.NormalPullback.phase_variational_eq_normalContraction
    (γ := id) ht.1 ha hw0 hwD
  have hpos : 0 < w t := he.symm ▸ Real.exp_pos _
  exact (div_pos_iff_of_pos_right h₀).mp hpos

/-- A finite actual reverse trajectory from inside an off-axis cap cannot cross its level
circle. Radial multiplicative transport preserves positive S, strict outwardness prevents
reverse crossing of the curved boundary, and momentum conservation prevents crossing the
other part of the circle. -/
theorem reversed_trajectory_stays_in_level_circle_component
    {U : Scalar} {B : Plane → Plane} {k : Plane → ℝ} {γ : ℝ → Plane}
    {L c zₗ zᵣ T : ℝ} {p₀ : Plane} (hT : 0 ≤ T)
    (hInit : γ 0 ∈ areaHalfDiskInterior L)
    (hBack : ∀ t ∈ Icc 0 T, HasDerivAt γ (-B (γ t)) t)
    (hK : Continuous k)
    (hRadial : ∀ t ∈ Icc 0 T, (B (γ t)).1 = k (γ t) * (γ t).1)
    (hOut : ∀ p : Plane, 0 < p.1 → diskRadiusSq p = L ^ 2 →
      0 < fderiv ℝ diskRadiusSq p (B p))
    (hq : ∀ p ∈ areaHalfDiskInterior L, DifferentiableAt ℝ (angularMomentumSq U) p)
    (hTransport : ∀ p ∈ areaHalfDiskInterior L,
      fderiv ℝ (angularMomentumSq U) p (B p) = 0)
    (hStart : γ 0 ∉ connectedComponentIn (diskLevel U L c) p₀ ∪ curvedBoundary L '' uIcc zₗ zᵣ) :
    let J := connectedComponentIn (diskLevel U L c) p₀ ∪ curvedBoundary L '' uIcc zₗ zᵣ
    MapsTo γ (Icc 0 T) (connectedComponentIn Jᶜ (γ 0)) := by
  have hC : ContinuousOn γ (Icc 0 T) := fun t ht ↦ (hBack t ht).continuousAt.continuousWithinAt
  have hRad (t : ℝ) (ht : t ∈ Icc 0 T) :
      HasDerivAt (fun u ↦ (γ u).1) ((-k (γ t)) * (γ t).1) t := by
    have hd := (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t (hBack t ht)
    change HasDerivAt (fun u ↦ (γ u).1) (-(B (γ t)).1) t at hd
    rw [neg_mul]
    rwa [hRadial t ht] at hd
  have hAx : ∀ t ∈ Icc 0 T, 0 < (γ t).1 :=
    positive_multiplicative_trajectory hT hInit.1 (hK.neg.comp_continuousOn hC) hRad
  have hIn := reversed_trajectory_stays_in_open_halfDisk hInit hBack hAx hOut
  have hQ (t : ℝ) (ht : t ∈ Icc 0 T) :
      HasDerivAt (angularMomentumSq U ∘ γ) 0 t := by
    have h := ((hq _ (hIn t ht)).hasFDerivAt.comp_hasDerivAt t (hBack t ht))
    rwa [map_neg, hTransport _ (hIn t ht), neg_zero] at h
  have hConst (t : ℝ) (ht : t ∈ Icc 0 T) : angularMomentumSq U (γ t) = angularMomentumSq U (γ 0) := by
    have h := (convex_Icc (0 : ℝ) T).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := angularMomentumSq U ∘ γ) (f' := fun _ ↦ 0) (C := 0)
      (fun s hs ↦ (hQ s hs).hasDerivWithinAt) (fun _ _ ↦ by simp) ⟨le_rfl, hT⟩ ht
    exact sub_eq_zero.mp (norm_le_zero_iff.mp (by simpa only [zero_mul, Function.comp_apply] using h))
  exact level_circle_complement_contains_trajectory hT hC hIn hConst hStart

end

end CriticalEuler.CapBoundaryCircle

#print axioms CriticalEuler.CapBoundaryCircle.closed_curve_embeds_circle
#print axioms CriticalEuler.CapBoundaryCircle.level_arc_with_curved_edge_embeds_circle
#print axioms CriticalEuler.CapBoundaryCircle.frontier_component_complement_subset
#print axioms CriticalEuler.CapBoundaryCircle.bounded_component_confined_by_trace
#print axioms CriticalEuler.CapBoundaryCircle.level_circle_complement_contains_trajectory
#print axioms CriticalEuler.CapBoundaryCircle.strict_barrier_of_negative_contact_derivative
#print axioms CriticalEuler.CapBoundaryCircle.reversed_trajectory_stays_in_open_halfDisk
#print axioms CriticalEuler.CapBoundaryCircle.positive_multiplicative_trajectory
#print axioms CriticalEuler.CapBoundaryCircle.reversed_trajectory_stays_in_level_circle_component
