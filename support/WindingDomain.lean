import FlowBoxOrientation

/-! A winding domain and its area lower bound from same-sign crossings, without a Jordan
component hypothesis. -/

open Set Filter Function Topology MeasureTheory

namespace CriticalEuler.WindingDomain

open CapWinding CapGeometry

noncomputable abbrev toComplex := Complex.equivRealProdCLM.symm

/-- The physical open set on which the oriented contour has nonzero winding. -/
def windingRegion (J : ClosedPair) : Set Plane :=
  {p | toComplex p ∉ J.trace ∧ J.circulation (toComplex p) ≠ 0}

theorem trace_isCompact (J : ClosedPair) : IsCompact J.trace :=
  (isCompact_Icc.image_of_continuousOn J.first.continuous).union
    (isCompact_Icc.image_of_continuousOn J.second.continuous)

private theorem windingRegion_local_profile (J : ClosedPair) {p : Plane}
    (hp : toComplex p ∉ J.trace) :
    ∀ᶠ q in 𝓝 p, toComplex q ∉ J.trace ∧
      J.circulation (toComplex q) = J.circulation (toComplex p) := by
  have hOff : ∀ᶠ z in 𝓝 (toComplex p), z ∉ J.trace :=
    (trace_isCompact J).isClosed.isOpen_compl.mem_nhds hp
  have h := hOff.and (J.circulation_eventually_constant hp)
  exact toComplex.continuous.continuousAt.tendsto.eventually h

theorem windingRegion_isOpen (J : ClosedPair) : IsOpen (windingRegion J) := by
  rw [isOpen_iff_mem_nhds]
  intro p hp
  filter_upwards [windingRegion_local_profile J hp.1] with q hq
  exact ⟨hq.1, hq.2.trans_ne hp.2⟩

theorem windingRegion_frontier_subset_trace (J : ClosedPair) :
    frontier (windingRegion J) ⊆ toComplex ⁻¹' J.trace := by
  intro p hp
  by_contra hAway
  have hWind := windingRegion_local_profile J hAway
  by_cases h0 : J.circulation (toComplex p) = 0
  · have hOff : (windingRegion J)ᶜ ∈ 𝓝 p := by
      filter_upwards [hWind] with q hq
      exact fun hmem ↦ hmem.2 (hq.2.trans h0)
    obtain ⟨q, hqOutside, hqInside⟩ := mem_closure_iff_nhds.mp hp.1 _ hOff
    exact hqOutside hqInside
  · have hMem : p ∈ windingRegion J := ⟨hAway, h0⟩
    exact hp.2 ((windingRegion_isOpen J).interior_eq.symm ▸ hMem)

/-- Ordered finite same-sign jumps make an otherwise locally constant profile monotone
away from its finite discontinuities. -/
theorem monotone_of_finite_positive_jumps
    (F : Finset ℝ) {a b : ℝ} (w : ℝ → ℝ)
    (hConst : ∀ l r : ℝ, l ∈ Ioo a b → r ∈ Ioo a b → l ≤ r →
      (∀ t ∈ Icc l r, t ∉ F) → w l = w r)
    (hJump : ∀ t ∈ F, t ∈ Ioo a b → ∃ ε > 0,
      ∀ s ∈ Ioo 0 ε, w (t - s) < w (t + s)) :
    ∀ l r : ℝ, l ∈ Ioo a b → r ∈ Ioo a b → l ∉ F → r ∉ F → l ≤ r → w l ≤ w r := by
  classical
  let N : ℝ → ℝ → ℕ := fun l r ↦ (F.filter (fun t ↦ t ∈ Ioo l r)).card
  suffices hMain : ∀ n l r, N l r = n → l ∈ Ioo a b → r ∈ Ioo a b →
      l ∉ F → r ∉ F → l ≤ r → w l ≤ w r from
    fun l r ↦ hMain (N l r) l r rfl
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro l r hn hl hr hFl hFr hle
    by_cases he : ∃ t ∈ F, t ∈ Ioo l r
    · obtain ⟨t, hFt, ht⟩ := he
      have htI : t ∈ Ioo a b := ⟨hl.1.trans ht.1, ht.2.trans hr.2⟩
      obtain ⟨ε, hε, hJumpT⟩ := hJump t hFt htI
      let E := Ioo (0 : ℝ) (min ε (min (t - l) (r - t)))
      have hE : E.Infinite := Ioo_infinite (lt_min hε (lt_min (sub_pos.mpr ht.1) (sub_pos.mpr ht.2)))
      let H := (fun x ↦ t - x) '' (F : Set ℝ) ∪ (fun x ↦ x - t) '' (F : Set ℝ)
      have hH : H.Finite := (F.finite_toSet.image _).union (F.finite_toSet.image _)
      obtain ⟨s, hs, hOff⟩ := hE.exists_notMem_finite hH
      have hsε : s < ε := hs.2.trans_le (min_le_left _ _)
      have hsl : s < t - l := hs.2.trans_le ((min_le_right _ _).trans (min_le_left _ _))
      have hsr : s < r - t := hs.2.trans_le ((min_le_right _ _).trans (min_le_right _ _))
      have hLeft : l < t - s := by linarith only [hsl]
      have hRight : t + s < r := by linarith only [hsr]
      have hsm : t - s < t := sub_lt_self _ hs.1
      have hsp : t < t + s := lt_add_of_pos_right _ hs.1
      have hOffL : t - s ∉ F := fun h ↦ hOff (Or.inl ⟨t - s, h, by ring⟩)
      have hOffR : t + s ∉ F := fun h ↦ hOff (Or.inr ⟨t + s, h, by ring⟩)
      have hNL : N l (t - s) < n := by
        rw [← hn]
        apply Finset.card_lt_card
        apply Finset.ssubset_iff_subset_ne.mpr
        refine ⟨?_, ?_⟩
        · intro x hx
          obtain ⟨hFx, hIx⟩ := Finset.mem_filter.mp hx
          exact Finset.mem_filter.mpr ⟨hFx, hIx.1, hIx.2.trans (hsm.trans ht.2)⟩
        · intro hh
          have hm : t ∈ F.filter (fun x ↦ x ∈ Ioo l (t - s)) := by rw [hh]; exact Finset.mem_filter.mpr ⟨hFt, ht⟩
          exact hsm.asymm (Finset.mem_filter.mp hm).2.2
      have hNR : N (t + s) r < n := by
        rw [← hn]
        apply Finset.card_lt_card
        apply Finset.ssubset_iff_subset_ne.mpr
        refine ⟨?_, ?_⟩
        · intro x hx
          obtain ⟨hFx, hIx⟩ := Finset.mem_filter.mp hx
          exact Finset.mem_filter.mpr ⟨hFx, (ht.1.trans hsp).trans hIx.1, hIx.2⟩
        · intro hh
          have hm : t ∈ F.filter (fun x ↦ x ∈ Ioo (t + s) r) := by rw [hh]; exact Finset.mem_filter.mpr ⟨hFt, ht⟩
          exact hsp.asymm (Finset.mem_filter.mp hm).2.1
      have hLeftI : t - s ∈ Ioo a b := ⟨hl.1.trans hLeft, hsm.trans htI.2⟩
      have hRightI : t + s ∈ Ioo a b := ⟨htI.1.trans hsp, hRight.trans hr.2⟩
      exact (ih _ hNL _ _ rfl hl hLeftI hFl hOffL hLeft.le).trans <|
        (hJumpT s ⟨hs.1, hsε⟩).le.trans (ih _ hNR _ _ rfl hRightI hr hOffR hFr hRight.le)
    · apply (hConst l r hl hr hle ?_).le
      intro t ht hFt
      have hl' : l < t := lt_of_le_of_ne ht.1 (fun h ↦ hFl (h.symm ▸ hFt))
      have hr' : t < r := lt_of_le_of_ne ht.2 (fun h ↦ hFr (h ▸ hFt))
      exact he ⟨t, hFt, hl', hr'⟩

/-- A nonzero jump at zero together with monotonicity implies that at least one whole
side has nonzero values at every point other than the finite hits. -/
theorem one_side_nonzero_of_finite_positive_jumps
    (F : Finset ℝ) {b : ℝ} (hb : 0 < b) (w : ℝ → ℝ) (h0 : 0 ∈ F)
    (hConst : ∀ l r : ℝ, l ∈ Ioo (-b) b → r ∈ Ioo (-b) b → l ≤ r →
      (∀ t ∈ Icc l r, t ∉ F) → w l = w r)
    (hJump : ∀ t ∈ F, t ∈ Ioo (-b) b → ∃ ε > 0,
      ∀ s ∈ Ioo 0 ε, w (t - s) < w (t + s)) :
    (∀ t ∈ Ioo (-b) 0, t ∉ F → w t ≠ 0) ∨
      (∀ t ∈ Ioo 0 b, t ∉ F → w t ≠ 0) := by
  classical
  have hMono := monotone_of_finite_positive_jumps F w hConst hJump
  by_contra! h
  obtain ⟨⟨l, hl, hFl, hwl⟩, ⟨r, hr, hFr, hwr⟩⟩ := h
  have hl' : l ∈ Ioo (-b) b := ⟨hl.1, hl.2.trans hb⟩
  have hr' : r ∈ Ioo (-b) b := ⟨(neg_lt_zero.mpr hb).trans hr.1, hr.2⟩
  obtain ⟨ε, hε, hj⟩ := hJump 0 h0 ⟨neg_lt_zero.mpr hb, hb⟩
  let E := Ioo (0 : ℝ) (min ε (min (-l) r))
  have hE : E.Infinite := Ioo_infinite (lt_min hε (lt_min (neg_pos.mpr hl.2) hr.1))
  let H := (fun x : ℝ ↦ -x) '' (F : Set ℝ) ∪ (F : Set ℝ)
  have hH : H.Finite := (F.finite_toSet.image _).union F.finite_toSet
  obtain ⟨s, hs, hsOff⟩ := hE.exists_notMem_finite hH
  have hsε : s < ε := hs.2.trans_le (min_le_left _ _)
  have hsl : s < -l := hs.2.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hsr : s < r := hs.2.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have hlm : l < -s := by linarith only [hsl]
  have hm : -s ∈ Ioo (-b) b := ⟨hl.1.trans hlm, (neg_lt_zero.mpr hs.1).trans hb⟩
  have hp : s ∈ Ioo (-b) b := ⟨(neg_lt_zero.mpr hb).trans hs.1, hsr.trans hr.2⟩
  have hFm : -s ∉ F := fun hh ↦ hsOff (Or.inl ⟨-s, hh, neg_neg _⟩)
  have hFp : s ∉ F := fun hh ↦ hsOff (Or.inr hh)
  have hm0 := hMono l (-s) hl' hm hFl hFm hlm.le
  have hp0 := hMono s r hp hr' hFp hFr hsr.le
  rw [hwl] at hm0
  rw [hwr] at hp0
  have hc := hj s ⟨hs.1, hsε⟩
  rw [zero_sub, zero_add] at hc
  exact (not_lt_of_ge (hp0.trans hm0)) hc

end CriticalEuler.WindingDomain

#print axioms CriticalEuler.WindingDomain.trace_isCompact
#print axioms CriticalEuler.WindingDomain.windingRegion_isOpen
#print axioms CriticalEuler.WindingDomain.windingRegion_frontier_subset_trace
#print axioms CriticalEuler.WindingDomain.monotone_of_finite_positive_jumps
#print axioms CriticalEuler.WindingDomain.one_side_nonzero_of_finite_positive_jumps
