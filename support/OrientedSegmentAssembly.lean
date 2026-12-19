import OrientedSegmentOps

/-! Smooth concatenation of finite oriented arc pieces without changing their circulation. -/

open Set Filter Function Topology MeasureTheory intervalIntegral

namespace CriticalEuler.OrientedSegmentAssembly

open CapWinding OrientedSegmentOps

noncomputable section

/-- A continuous segment with a continuous rate and its specified interior derivatives also
has the appropriate within derivative at both endpoints. -/
theorem segment_has_endpoint_deriv (A : Segment) {t : ℝ} (ht : t ∈ Icc A.lo A.hi) :
    HasDerivWithinAt A.path (A.rate t) (Icc A.lo A.hi) t := by
  let clamp := fun s : ℝ ↦ (projIcc A.lo A.hi A.strict.le s : ℝ)
  let R := A.rate ∘ clamp
  have hClamp : Continuous clamp := continuous_subtypeVal.comp continuous_projIcc
  have hR : Continuous R := A.rate_continuous.comp_continuous hClamp (fun s ↦
    (projIcc A.lo A.hi A.strict.le s).2)
  have hEq (s : ℝ) (hs : s ∈ Icc A.lo A.hi) : R s = A.rate s := by
    change A.rate (projIcc A.lo A.hi A.strict.le s) = A.rate s
    rw [projIcc_of_mem A.strict.le hs]
  let H := fun s ↦ A.path A.lo + ∫ x in A.lo..s, R x
  have hAg (s : ℝ) (hs : s ∈ Icc A.lo A.hi) : A.path s = H s := by
    have hI : (∫ x in A.lo..s, R x) = ∫ x in A.lo..s, A.rate x := by
      apply integral_congr
      intro x hx
      rw [uIcc_of_le hs.1] at hx
      exact hEq x ⟨hx.1, hx.2.trans hs.2⟩
    have hInt : IntervalIntegrable A.rate volume A.lo s :=
      (A.rate_continuous.mono (Icc_subset_Icc_right hs.2)).intervalIntegrable_of_Icc hs.1
    have hFTC := integral_eq_sub_of_hasDerivAt_of_le hs.1
      (A.continuous.mono (Icc_subset_Icc_right hs.2))
      (fun x hx ↦ A.diff x ⟨hx.1, hx.2.trans_le hs.2⟩) hInt
    change _ = A.path A.lo + ∫ x in A.lo..s, R x
    rw [hI, hFTC]
    abel
  have h := (hR.integral_hasStrictDerivAt A.lo t).hasDerivAt.const_add (A.path A.lo)
  rw [hEq t ht] at h
  exact h.hasDerivWithinAt.congr_of_mem hAg ht

private def cubic (s : ℝ) : ℝ := s ^ 2 * (3 - 2 * s)

private theorem cubic_inside {s : ℝ} (hs : s ∈ Ioo 0 1) : cubic s ∈ Ioo 0 1 := by
  have h₁ : 0 < cubic s := mul_pos (sq_pos_of_pos hs.1) (by linarith only [hs.2])
  have he : 1 - cubic s = (1 - s) ^ 2 * (1 + 2 * s) := by unfold cubic; ring
  have h₂ : 0 < (1 - s) ^ 2 * (1 + 2 * s) :=
    mul_pos (sq_pos_of_pos (sub_pos.mpr hs.2)) (by linarith only [hs.1])
  exact ⟨h₁, by linarith only [he, h₂]⟩

private theorem cubic_closed {s : ℝ} (hs : s ∈ Icc 0 1) : cubic s ∈ Icc 0 1 := by
  rcases eq_or_lt_of_le hs.1 with he | he
  · rw [← he]
    norm_num [cubic]
  rcases eq_or_lt_of_le hs.2 with h | h
  · rw [h]
    norm_num [cubic]
  exact Ioo_subset_Icc_self (cubic_inside ⟨he, h⟩)

/-- The same oriented segment can be put on any unit interval with zero endpoint velocities.
This changes no trace or circulation contribution off trace. -/
theorem unit_reparametrization_with_flat_ends (A : Segment) (o : ℝ) :
    ∃ P : Segment, P.lo = o ∧ P.hi = o + 1 ∧ P.path o = A.path A.lo ∧
      P.path (o + 1) = A.path A.hi ∧ P.rate o = 0 ∧ P.rate (o + 1) = 0 ∧
      P.trace = A.trace ∧ ∀ z ∉ A.trace, P.circulation z = A.circulation z := by
  let θ := fun s : ℝ ↦ A.lo + (A.hi - A.lo) * cubic (s - o)
  let θ' := fun s : ℝ ↦ (A.hi - A.lo) * (6 * (s - o) * (1 - (s - o)))
  have hθC : Continuous θ := by unfold θ cubic; fun_prop
  have hθ'C : Continuous θ' :=
    continuous_const.mul
      ((continuous_const.mul (continuous_id.sub continuous_const)).mul
        (continuous_const.sub (continuous_id.sub continuous_const)))
  have hD (s : ℝ) : HasDerivAt θ (θ' s) s := by
    have h := (hasDerivAt_id s).sub_const o
    have hpoly := (h.pow 2).mul ((h.const_mul 2).const_sub 3)
    have hraw := (hpoly.const_mul (A.hi - A.lo)).const_add A.lo
    have hraw' : HasDerivAt θ ((A.hi - A.lo) * (↑2 * (id s - o) ^ (2 - 1) * 1 * (3 - 2 * (id s - o)) +
        ((fun x => id x - o) ^ 2) s * -(2 * 1))) s := hraw
    refine hraw'.congr_deriv ?_
    simp only [θ', id_eq, mul_one, Pi.pow_apply, Nat.reduceSub, pow_one]
    ring
  have hPos : 0 < A.hi - A.lo := sub_pos.mpr A.strict
  have hMap : MapsTo θ (Icc o (o + 1)) (Icc A.lo A.hi) := by
    intro s hs
    have h := cubic_closed (show s - o ∈ Icc 0 1 from
      ⟨by linarith only [hs.1], by linarith only [hs.2]⟩)
    have h0 := mul_nonneg hPos.le h.1
    have h1 := mul_le_mul_of_nonneg_left h.2 hPos.le
    change A.lo ≤ A.lo + (A.hi - A.lo) * cubic (s - o) ∧ _ ≤ A.hi
    exact ⟨by linarith only [h0], by linarith only [h1]⟩
  have hInt : MapsTo θ (Ioo o (o + 1)) (Ioo A.lo A.hi) := by
    intro s hs
    have h := cubic_inside (show s - o ∈ Ioo 0 1 from
      ⟨by linarith only [hs.1], by linarith only [hs.2]⟩)
    have h0 := mul_pos hPos h.1
    have h1 := mul_lt_mul_of_pos_left h.2 hPos
    change A.lo < A.lo + (A.hi - A.lo) * cubic (s - o) ∧ _ < A.hi
    exact ⟨by linarith only [h0], by linarith only [h1]⟩
  have hL : θ o = A.lo := by simp [θ, cubic]
  have he : o + 1 - o = 1 := by ring
  have hR : θ (o + 1) = A.hi := by norm_num [θ, he, cubic]
  let hO : o < o + 1 := by linarith
  let P := reparametrizedSegment A hO hθC.continuousOn hθ'C.continuousOn (fun t _ ↦ hD t) hMap hInt
  obtain ⟨hStart, hEnd, hTrace, hCirc⟩ := reparametrization_preserves_trace_and_circulation A hO
    hθC.continuousOn hθ'C.continuousOn (fun t _ ↦ hD t) hMap hInt hL hR
  have hRateL : P.rate o = 0 := by change θ' o • _ = 0; simp [θ']
  have hRateR : P.rate (o + 1) = 0 := by change θ' (o + 1) • _ = 0; simp [θ', he]
  exact ⟨P, rfl, rfl, hStart, hEnd, hRateL, hRateR, hTrace, hCirc⟩

/-- Consecutive oriented pieces can be combined into a single C¹ segment, preserving both
the exact trace and the sum of their circulation contributions off the trace. -/
theorem join_segments_preserves_trace_and_circulation
    (A B : Segment) (hJoin : A.path A.hi = B.path B.lo) :
    ∃ P : Segment, P.path P.lo = A.path A.lo ∧ P.path P.hi = B.path B.hi ∧
      P.trace = A.trace ∪ B.trace ∧ ∀ z ∉ A.trace ∪ B.trace,
      P.circulation z = A.circulation z + B.circulation z := by
  obtain ⟨A', hAlo, hAhi, hA0, hA1, hAr0, hAr1, hAT, hAC⟩ := unit_reparametrization_with_flat_ends A 0
  obtain ⟨B', hBlo, hBhi, hB1, hB2, hBr1, hBr2, hBT, hBC⟩ := unit_reparametrization_with_flat_ends B 1
  have hAhi' : A'.hi = 1 := by simpa only [zero_add] using hAhi
  have hBhi' : B'.hi = 2 := by simpa only [one_add_one_eq_two] using hBhi
  have hB2' : B'.path 2 = B.path B.hi := by simpa only [one_add_one_eq_two] using hB2
  have hA1' : A'.path 1 = A.path A.hi := by simpa only [zero_add] using hA1
  have hAr1' : A'.rate 1 = 0 := by simpa only [zero_add] using hAr1
  have hPA : ContinuousOn A'.path (Icc 0 1) := by simpa only [hAlo, hAhi'] using A'.continuous
  have hPB : ContinuousOn B'.path (Icc 1 2) := by simpa only [hBlo, hBhi'] using B'.continuous
  have hRA : ContinuousOn A'.rate (Icc 0 1) := by simpa only [hAlo, hAhi'] using A'.rate_continuous
  have hRB : ContinuousOn B'.rate (Icc 1 2) := by simpa only [hBlo, hBhi'] using B'.rate_continuous
  let p := (Iic (1 : ℝ)).piecewise A'.path B'.path
  let r := (Iic (1 : ℝ)).piecewise A'.rate B'.rate
  have hPleft : EqOn p A'.path (Icc 0 1) := fun _ ht ↦ piecewise_eq_of_mem _ _ _ ht.2
  have hPright : EqOn p B'.path (Icc 1 2) := by
    intro t ht
    rcases eq_or_lt_of_le ht.1 with h | h
    · rw [← h, hPleft (by norm_num : (1 : ℝ) ∈ Icc 0 1), hA1', hJoin, hB1]
    · exact piecewise_eq_of_notMem _ _ _ (not_le.mpr h)
  have hRleft : EqOn r A'.rate (Icc 0 1) := fun _ ht ↦ piecewise_eq_of_mem _ _ _ ht.2
  have hRright : EqOn r B'.rate (Icc 1 2) := by
    intro t ht
    rcases eq_or_lt_of_le ht.1 with h | h
    · rw [← h, hRleft (by norm_num : (1 : ℝ) ∈ Icc 0 1), hAr1', hBr1]
    · exact piecewise_eq_of_notMem _ _ _ (not_le.mpr h)
  have hSplit : Icc (0 : ℝ) 1 ∪ Icc 1 2 = Icc 0 2 := Icc_union_Icc_eq_Icc (by norm_num) (by norm_num)
  have hPC : ContinuousOn p (Icc 0 2) := by
    rw [← hSplit]
    exact (hPA.congr hPleft).union_of_isClosed (hPB.congr hPright) isClosed_Icc isClosed_Icc
  have hRC : ContinuousOn r (Icc 0 2) := by
    rw [← hSplit]
    exact (hRA.congr hRleft).union_of_isClosed (hRB.congr hRright) isClosed_Icc isClosed_Icc
  have hD (t : ℝ) (ht : t ∈ Ioo 0 2) : HasDerivAt p (r t) t := by
    rcases lt_trichotomy t 1 with h | h | h
    · have hA := A'.diff t (by simpa only [hAlo, hAhi'] using (show t ∈ Ioo (0 : ℝ) 1 from ⟨ht.1, h⟩))
      rw [hRleft ⟨ht.1.le, h.le⟩]
      exact hA.congr_of_eventuallyEq (Filter.mem_of_superset (Icc_mem_nhds ht.1 h) (fun s hs ↦ hPleft hs))
    · subst t
      have hL := segment_has_endpoint_deriv A' (t := 1)
        (by simpa only [hAlo, hAhi'] using (show (1 : ℝ) ∈ Icc 0 1 by norm_num))
      have hR := segment_has_endpoint_deriv B' (t := 1)
        (by simpa only [hBlo, hBhi'] using (show (1 : ℝ) ∈ Icc 1 2 by norm_num))
      have hL' : HasDerivWithinAt A'.path 0 (Icc 0 1) 1 := by simpa only [hAlo, hAhi', hAr1'] using hL
      have hR' : HasDerivWithinAt B'.path 0 (Icc 1 2) 1 := by simpa only [hBlo, hBhi', hBr1] using hR
      have hL'' := hL'.congr_of_mem hPleft (by norm_num)
      have hR'' := hR'.congr_of_mem hPright (by norm_num)
      rw [hRleft (by norm_num : (1 : ℝ) ∈ Icc 0 1), hAr1']
      apply (hL''.union hR'').hasDerivAt
      rw [hSplit]
      exact Icc_mem_nhds (by norm_num) (by norm_num)
    · have hB := B'.diff t (by simpa only [hBlo, hBhi'] using (show t ∈ Ioo (1 : ℝ) 2 from ⟨h, ht.2⟩))
      rw [hRright ⟨h.le, ht.2.le⟩]
      exact hB.congr_of_eventuallyEq (Filter.mem_of_superset (Icc_mem_nhds h ht.2) (fun s hs ↦ hPright hs))
  let P : Segment := ⟨0, 2, by norm_num, p, r, hPC, hRC, hD⟩
  have hPT : P.trace = A.trace ∪ B.trace := by
    have hA'T : A'.path '' Icc 0 1 = A.trace := by simpa only [Segment.trace, hAlo, hAhi'] using hAT
    have hB'T : B'.path '' Icc 1 2 = B.trace := by simpa only [Segment.trace, hBlo, hBhi'] using hBT
    change p '' Icc 0 2 = _
    rw [← hSplit, image_union, hPleft.image_eq, hPright.image_eq, hA'T, hB'T]
  have h0 : P.path P.lo = A.path A.lo :=
    (hPleft (by norm_num : (0 : ℝ) ∈ Icc 0 1)).trans hA0
  have h2 : P.path P.hi = B.path B.hi :=
    (hPright (by norm_num : (2 : ℝ) ∈ Icc 1 2)).trans hB2'
  refine ⟨P, h0, h2, hPT, ?_⟩
  intro z hz
  have hAvoid (t : ℝ) (ht : t ∈ Icc 0 2) : p t - z ≠ 0 :=
    sub_ne_zero.mpr (fun he ↦ hz (hPT ▸ ⟨t, ht, he⟩))
  have hC := hRC.div (hPC.sub continuousOn_const) hAvoid
  have hIL : IntervalIntegrable (fun t ↦ r t / (p t - z)) volume 0 1 :=
    (hC.mono (Icc_subset_Icc_right (by norm_num : (1 : ℝ) ≤ 2))).intervalIntegrable_of_Icc (by norm_num)
  have hIR : IntervalIntegrable (fun t ↦ r t / (p t - z)) volume 1 2 :=
    (hC.mono (Icc_subset_Icc_left (by norm_num : (0 : ℝ) ≤ 1))).intervalIntegrable_of_Icc (by norm_num)
  have hIntL : (∫ t in 0..1, r t / (p t - z)) = A'.circulation z := by
    rw [Segment.circulation, hAlo, hAhi']
    apply integral_congr
    intro t ht
    rw [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at ht
    change r t / (p t - z) = A'.rate t / (A'.path t - z)
    rw [hPleft ht, hRleft ht]
  have hIntR : (∫ t in 1..2, r t / (p t - z)) = B'.circulation z := by
    rw [Segment.circulation, hBlo, hBhi']
    apply integral_congr
    intro t ht
    rw [uIcc_of_le (by norm_num : (1 : ℝ) ≤ 2)] at ht
    change r t / (p t - z) = B'.rate t / (B'.path t - z)
    rw [hPright ht, hRright ht]
  change (∫ t in 0..2, r t / (p t - z)) = _
  rw [← integral_add_adjacent_intervals hIL hIR, hIntL, hIntR, hAC z (fun h ↦ hz (Or.inl h)),
    hBC z (fun h ↦ hz (Or.inr h))]

end
end CriticalEuler.OrientedSegmentAssembly

#print axioms CriticalEuler.OrientedSegmentAssembly.segment_has_endpoint_deriv
#print axioms CriticalEuler.OrientedSegmentAssembly.unit_reparametrization_with_flat_ends
#print axioms CriticalEuler.OrientedSegmentAssembly.join_segments_preserves_trace_and_circulation
