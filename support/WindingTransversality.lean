import WindingDomain
import Mathlib.Topology.DiscreteSubset

/-! The fixed area lower bound can be read directly from signed local jumps, independently of target coordinates. -/

open Set Filter Function Topology MeasureTheory

namespace CriticalEuler.WindingTransversality

open CapWinding CapGeometry FlowBoxOrientation WindingDomain

/-- Same oriented local windings are read after any fixed physical coordinate rotation. -/
def HasPositiveJump (J : ClosedPair) (e : Plane → Plane) (y : ℝ) : Prop :=
  ∃ ε > 0, ∀ s ∈ Ioo 0 ε,
    toComplex (e (0, y - s)) ∉ J.trace ∧ toComplex (e (0, y + s)) ∉ J.trace ∧
    (J.circulation (toComplex (e (0, y - s)))).im <
      (J.circulation (toComplex (e (0, y + s)))).im

private theorem transversalHits_finite (J : ClosedPair) (e : OpenPartialHomeomorph Plane Plane)
    {b : ℝ} (hSrc : ∀ y ∈ Icc (-b) b, ((0, y) : Plane) ∈ e.source)
    (hNorm : ∀ y ∈ Icc (-b) b, toComplex (e (0, y)) ∈ J.trace →
      HasPositiveJump J e y) :
    {y ∈ Icc (-b) b | toComplex (e (0, y)) ∈ J.trace}.Finite := by
  let f := fun y : ℝ ↦ toComplex (e (0, y))
  let S := {y ∈ Icc (-b) b | f y ∈ J.trace}
  have hC : ContinuousOn f (Icc (-b) b) := toComplex.continuous.comp_continuousOn
    (e.continuousOn.comp (by fun_prop) hSrc)
  let K := Icc (-b) b
  let g : K → ℂ := fun x ↦ f x
  letI : CompactSpace K := isCompact_iff_compactSpace.mp isCompact_Icc
  have hg : Continuous g := continuousOn_iff_continuous_domRestrict.mp hC
  have hPre : IsCompact (g ⁻¹' J.trace) := ((trace_isCompact J).isClosed.preimage hg).isCompact
  have hEq : Subtype.val '' (g ⁻¹' J.trace) = S := by
    ext x
    constructor
    · rintro ⟨s, hs, rfl⟩
      exact ⟨s.2, hs⟩
    · intro hx
      exact ⟨⟨x, hx.1⟩, hx.2, rfl⟩
  have hS : IsCompact S := hEq ▸ hPre.image continuous_subtypeVal
  apply hS.finite
  rw [isDiscrete_iff_forall_mem_exists_isOpen]
  intro y hy
  obtain ⟨ε, hε, hJump⟩ := hNorm y hy.1 hy.2
  refine ⟨Ioo (y - ε) (y + ε), isOpen_Ioo, ?_⟩
  ext x
  constructor
  · rintro ⟨hx, hxS⟩
    apply mem_singleton_iff.mpr
    rcases lt_trichotomy x y with hxy | h | hyx
    · let s := y - x
      have hs : s ∈ Ioo 0 ε := ⟨sub_pos.mpr hxy, by linarith only [hx.1]⟩
      have hEq : y - s = x := by dsimp [s]; ring
      exact ((hJump s hs).1 (hEq.symm ▸ hxS.2)).elim
    · exact h
    · let s := x - y
      have hs : s ∈ Ioo 0 ε := ⟨sub_pos.mpr hyx, by linarith only [hx.2]⟩
      have hEq : y + s = x := by dsimp [s]; ring
      exact ((hJump s hs).2.1 (hEq.symm ▸ hxS.2)).elim
  · rintro (rfl : x = y)
    exact ⟨⟨sub_lt_self _ hε, lt_add_of_pos_right _ hε⟩, hy⟩

/-- The same oriented contour yields a uniform lower bound equal to the smaller physical
half-box area. There is no component count or Jordan interior premise. A boundary point in
the box must give a hit at the matching transverse coordinate. -/
theorem halfBox_area_le_of_same_sign_jumps (J : ClosedPair)
    (e : OpenPartialHomeomorph Plane Plane) {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hSrc : flowBox a b ⊆ e.source)
    (hTSrc : ∀ y ∈ Icc (-b) b, ((0, y) : Plane) ∈ e.source)
    (hDiff : DifferentiableOn ℝ e (flowBox a b))
    (h0 : toComplex (e (0, 0)) ∈ J.trace)
    (hVisits : ∀ q ∈ flowBox a b, toComplex (e q) ∈ J.trace →
      toComplex (e (0, q.2)) ∈ J.trace)
    (hNorm : ∀ y ∈ Icc (-b) b, toComplex (e (0, y)) ∈ J.trace →
      HasPositiveJump J e y) :
    0 < min (volume (e '' upperHalfBox a b)) (volume (e '' lowerHalfBox a b)) ∧
      min (volume (e '' upperHalfBox a b)) (volume (e '' lowerHalfBox a b)) ≤
        volume (windingRegion J) := by
  classical
  let S := {y ∈ Icc (-b) b | toComplex (e (0, y)) ∈ J.trace}
  have hFinite : S.Finite := transversalHits_finite J e hTSrc hNorm
  let F := hFinite.toFinset
  have hF (y : ℝ) : y ∈ F ↔ y ∈ Icc (-b) b ∧ toComplex (e (0, y)) ∈ J.trace := hFinite.mem_toFinset
  let w := fun y : ℝ ↦ (J.circulation (toComplex (e (0, y)))).im
  have hConst (l r : ℝ) (hl : l ∈ Ioo (-b) b) (hr : r ∈ Ioo (-b) b) (hlr : l ≤ r)
      (hoff : ∀ t ∈ Icc l r, t ∉ F) : w l = w r := by
    let W := fun y : ℝ ↦ toComplex (e (0, y))
    have hC : ContinuousOn W (Icc l r) := toComplex.continuous.comp_continuousOn
      (e.continuousOn.comp (by fun_prop) (fun y hy ↦ hTSrc y ⟨hl.1.le.trans hy.1, hy.2.trans hr.2.le⟩))
    have hPre : IsPreconnected (W '' Icc l r) := isPreconnected_Icc.image _ hC
    have hAway : W '' Icc l r ⊆ J.traceᶜ := by
      rintro p ⟨s, hs, rfl⟩ hp
      exact hoff s hs ((hF s).2 ⟨⟨hl.1.le.trans hs.1, hs.2.trans hr.2.le⟩, hp⟩)
    exact congrArg Complex.im (LocalWindingJump.constant_on_preconnected_away J hPre hAway
      (mem_image_of_mem W (left_mem_Icc.mpr hlr)) (mem_image_of_mem W (right_mem_Icc.mpr hlr)))
  have hJump (t : ℝ) (ht : t ∈ F) (_ : t ∈ Ioo (-b) b) :
      ∃ ε > 0, ∀ s ∈ Ioo 0 ε, w (t - s) < w (t + s) := by
    obtain ⟨hI, hT⟩ := (hF t).1 ht
    obtain ⟨ε, hε, hLoc⟩ := hNorm t hI hT
    exact ⟨ε, hε, fun s hs ↦ (hLoc s hs).2.2⟩
  have hSides := one_side_nonzero_of_finite_positive_jumps F hb w
    ((hF 0).2 ⟨⟨neg_nonpos.mpr hb.le, hb.le⟩, h0⟩) hConst hJump
  have hLine (q : Plane) (hq : q ∈ flowBox a b) (hOff : q.2 ∉ F)
      (hw : w q.2 ≠ 0) : e q ∈ windingRegion J := by
    let W := fun t : ℝ ↦ toComplex (e (t, q.2))
    have hC : ContinuousOn W (Ioo (-a) a) := toComplex.continuous.comp_continuousOn
      (e.continuousOn.comp (by fun_prop) (fun t ht ↦ hSrc ⟨ht, hq.2⟩))
    have hPre : IsPreconnected (W '' Ioo (-a) a) := isPreconnected_Ioo.image _ hC
    have hAway : W '' Ioo (-a) a ⊆ J.traceᶜ := by
      rintro p ⟨t, ht, rfl⟩ hp
      exact hOff ((hF q.2).2 ⟨Ioo_subset_Icc_self hq.2, hVisits (t, q.2) ⟨ht, hq.2⟩ hp⟩)
    have hqW : W q.1 ∈ W '' Ioo (-a) a := mem_image_of_mem W hq.1
    have h0W : W 0 ∈ W '' Ioo (-a) a := mem_image_of_mem W ⟨neg_lt_zero.mpr ha, ha⟩
    refine ⟨hAway hqW, ?_⟩
    have hc := LocalWindingJump.constant_on_preconnected_away J hPre hAway hqW h0W
    change J.circulation (toComplex (e q)) = _ at hc
    rw [hc]
    exact fun hz ↦ hw (by change (J.circulation (W 0)).im = 0; rw [hz, Complex.zero_im])
  let N := Ioo (-a) a ×ˢ (F : Set ℝ)
  have hN : (volume : Measure Plane) N = 0 := by
    change ((volume : Measure ℝ).prod (volume : Measure ℝ)) (Ioo (-a) a ×ˢ (F : Set ℝ)) = 0
    rw [Measure.prod_prod, F.finite_toSet.countable.measure_zero, mul_zero]
  have hNull : (volume : Measure Plane) (e '' (N ∩ flowBox a b)) = 0 := by
    have h := measure_mono_null (inter_subset_left : N ∩ flowBox a b ⊆ N) hN
    exact addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume
      (hDiff.mono inter_subset_right) h
  have hArea {I : Set ℝ} (hs : I ⊆ Ioo (-b) b) (hw : ∀ y ∈ I, y ∉ F → w y ≠ 0) :
      volume (e '' (Ioo (-a) a ×ˢ I)) ≤ volume (windingRegion J) := by
    let U := Ioo (-a) a ×ˢ I
    have hU : U ⊆ flowBox a b := fun q hq ↦ ⟨hq.1, hs hq.2⟩
    have hCover : e '' U ⊆ windingRegion J ∪ e '' (N ∩ flowBox a b) := by
      rintro p ⟨q, hq, rfl⟩
      by_cases hFq : q.2 ∈ F
      · exact Or.inr ⟨q, ⟨⟨hq.1, hFq⟩, hU hq⟩, rfl⟩
      · exact Or.inl (hLine q (hU hq) hFq (hw _ hq.2 hFq))
    exact (measure_mono hCover).trans ((measure_union_le _ _).trans (by rw [hNull, add_zero]))
  have hUp : Ioo (0 : ℝ) b ⊆ Ioo (-b) b := Ioo_subset_Ioo_left (neg_nonpos.mpr hb.le)
  have hLow : Ioo (-b) (0 : ℝ) ⊆ Ioo (-b) b := Ioo_subset_Ioo_right hb.le
  have hOpenUp : IsOpen (e '' upperHalfBox a b) :=
    e.isOpen_image_of_subset_source (isOpen_Ioo.prod isOpen_Ioo) (fun _ q ↦ hSrc ⟨q.1, hUp q.2⟩)
  have hOpenLow : IsOpen (e '' lowerHalfBox a b) :=
    e.isOpen_image_of_subset_source (isOpen_Ioo.prod isOpen_Ioo) (fun _ q ↦ hSrc ⟨q.1, hLow q.2⟩)
  have hUpNon : (upperHalfBox a b).Nonempty := ⟨(0, b / 2),
    ⟨⟨neg_lt_zero.mpr ha, ha⟩, half_pos hb, half_lt_self hb⟩⟩
  have hLowNon : (lowerHalfBox a b).Nonempty := ⟨(0, -(b / 2)),
    ⟨⟨neg_lt_zero.mpr ha, ha⟩, neg_lt_neg (half_lt_self hb), neg_lt_zero.mpr (half_pos hb)⟩⟩
  refine ⟨lt_min (pos_iff_ne_zero.mpr (hOpenUp.measure_ne_zero volume (hUpNon.image e)))
    (pos_iff_ne_zero.mpr (hOpenLow.measure_ne_zero volume (hLowNon.image e))), ?_⟩
  rcases hSides with hL | hR
  · exact (min_le_right _ _).trans (hArea hLow hL)
  · exact (min_le_left _ _).trans (hArea hUp hR)

end CriticalEuler.WindingTransversality

#print axioms CriticalEuler.WindingTransversality.halfBox_area_le_of_same_sign_jumps
