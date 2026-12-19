import CapBoundaryCircle
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

/-! A winding integral for two-piece C¹ curves. -/

open Set Filter MeasureTheory intervalIntegral
open scoped Topology

namespace CriticalEuler.CapWinding

noncomputable section

structure Segment where
  lo : ℝ
  hi : ℝ
  strict : lo < hi
  path : ℝ → ℂ
  rate : ℝ → ℂ
  continuous : ContinuousOn path (Icc lo hi)
  rate_continuous : ContinuousOn rate (Icc lo hi)
  diff : ∀ t ∈ Ioo lo hi, HasDerivAt path (rate t) t

def Segment.trace (A : Segment) : Set ℂ := A.path '' Icc A.lo A.hi

def Segment.circulation (A : Segment) (z : ℂ) : ℂ :=
  ∫ t in A.lo..A.hi, A.rate t / (A.path t - z)

structure ClosedPair where
  first : Segment
  second : Segment
  join : first.path first.hi = second.path second.lo
  close : second.path second.hi = first.path first.lo

def ClosedPair.trace (J : ClosedPair) : Set ℂ := J.first.trace ∪ J.second.trace

def ClosedPair.circulation (J : ClosedPair) (z : ℂ) : ℂ :=
  J.first.circulation z + J.second.circulation z

private theorem Segment.integrable (A : Segment) {z : ℂ} (hz : z ∉ A.trace) :
    IntervalIntegrable (fun t ↦ A.rate t / (A.path t - z)) volume A.lo A.hi := by
  apply ContinuousOn.intervalIntegrable
  rw [uIcc_of_le A.strict.le]
  exact A.rate_continuous.div (A.continuous.sub continuousOn_const)
    (fun t ht ↦ sub_ne_zero.mpr (fun h ↦ hz ⟨t, ht, h⟩))

private theorem Segment.log_difference (A : Segment) {z w : ℂ}
    (hz : z ∉ A.trace) (hw : w ∉ A.trace)
    (hClose : ∀ t ∈ Icc A.lo A.hi, ‖z - w‖ < ‖A.path t - z‖) :
    A.circulation w - A.circulation z =
      Complex.log ((A.path A.hi - w) / (A.path A.hi - z)) -
        Complex.log ((A.path A.lo - w) / (A.path A.lo - z)) := by
  let f := fun t ↦ Complex.log ((A.path t - w) / (A.path t - z))
  have hDen (t : ℝ) (ht : t ∈ Icc A.lo A.hi) : A.path t - z ≠ 0 :=
    sub_ne_zero.mpr (fun h ↦ hz ⟨t, ht, h⟩)
  have hNum (t : ℝ) (ht : t ∈ Icc A.lo A.hi) : A.path t - w ≠ 0 :=
    sub_ne_zero.mpr (fun h ↦ hw ⟨t, ht, h⟩)
  have hSlit (t : ℝ) (ht : t ∈ Icc A.lo A.hi) :
      (A.path t - w) / (A.path t - z) ∈ Complex.slitPlane := by
    have he : (A.path t - w) / (A.path t - z) = 1 + (z - w) / (A.path t - z) := by
      field_simp [hDen t ht]
      ring
    rw [he]
    apply Complex.mem_slitPlane_of_norm_lt_one
    rw [norm_div, div_lt_iff₀ (norm_pos_iff.mpr (hDen t ht)), one_mul]
    exact hClose t ht
  have hF : ContinuousOn f (Icc A.lo A.hi) :=
    ((A.continuous.sub continuousOn_const).div
      (A.continuous.sub continuousOn_const) hDen).clog hSlit
  have hD (t : ℝ) (ht : t ∈ Ioo A.lo A.hi) :
      HasDerivAt f (A.rate t / (A.path t - w) - A.rate t / (A.path t - z)) t := by
    have ht' := Ioo_subset_Icc_self ht
    have h := ((A.diff t ht).sub_const w).div ((A.diff t ht).sub_const z) (hDen t ht')
    convert h.clog_real (hSlit t ht') using 1
    change _ = ((A.rate t * (A.path t - z) - (A.path t - w) * A.rate t) /
      (A.path t - z) ^ 2) / ((A.path t - w) / (A.path t - z))
    field_simp [hDen t ht', hNum t ht']
  rw [Segment.circulation, Segment.circulation, ← integral_sub (A.integrable hw) (A.integrable hz)]
  exact integral_eq_sub_of_hasDerivAt_of_le A.strict.le hF hD ((A.integrable hw).sub (A.integrable hz))

/-- The winding integral is locally constant away from the loop, by integrating a
single branch of the logarithm of the ratio for neighboring centers. -/
theorem ClosedPair.circulation_eventually_constant (J : ClosedPair)
    {z : ℂ} (hz : z ∉ J.trace) : ∀ᶠ w in 𝓝 z, J.circulation w = J.circulation z := by
  have hCompact : IsCompact J.trace := (isCompact_Icc.image_of_continuousOn J.first.continuous).union
    (isCompact_Icc.image_of_continuousOn J.second.continuous)
  obtain ⟨δ, hδ, hBall⟩ := Metric.isOpen_iff.mp hCompact.isClosed.isOpen_compl z hz
  filter_upwards [Metric.ball_mem_nhds z hδ] with w hw
  have hwTrace : w ∉ J.trace := hBall hw
  have hAway (a : ℂ) (ha : a ∈ J.trace) : ‖z - w‖ < ‖a - z‖ := by
    have hW : dist w z < δ := Metric.mem_ball.mp hw
    have hA : δ ≤ dist a z := le_of_not_gt (fun h ↦ hBall (Metric.mem_ball.mpr h) ha)
    rw [← dist_eq_norm, ← dist_eq_norm, dist_comm z w]
    exact hW.trans_le hA
  have hF := J.first.log_difference (fun hp ↦ hz (Or.inl hp))
    (fun hp ↦ hwTrace (Or.inl hp)) (fun _ ht ↦ hAway _ (Or.inl (mem_image_of_mem _ ht)))
  have hS := J.second.log_difference (fun hp ↦ hz (Or.inr hp))
    (fun hp ↦ hwTrace (Or.inr hp)) (fun _ ht ↦ hAway _ (Or.inr (mem_image_of_mem _ ht)))
  rw [J.join] at hF
  rw [J.close] at hS
  unfold ClosedPair.circulation
  linear_combination hF + hS

private theorem Segment.circulation_eq_log_of_large_center (A : Segment) {z : ℂ}
    (hz : z ≠ 0) (hBig : ∀ t ∈ Icc A.lo A.hi, ‖A.path t‖ < ‖z‖) :
    A.circulation z = Complex.log (1 - A.path A.hi / z) - Complex.log (1 - A.path A.lo / z) := by
  have hAvoid (t : ℝ) (ht : t ∈ Icc A.lo A.hi) : A.path t - z ≠ 0 := by
    intro h
    have hBound := hBig t ht
    rw [sub_eq_zero.mp h] at hBound
    exact (lt_irrefl _ hBound).elim
  have hSlit (t : ℝ) (ht : t ∈ Icc A.lo A.hi) : 1 - A.path t / z ∈ Complex.slitPlane := by
    rw [sub_eq_add_neg]
    apply Complex.mem_slitPlane_of_norm_lt_one
    rw [norm_neg, norm_div, div_lt_iff₀ (norm_pos_iff.mpr hz), one_mul]
    exact hBig t ht
  have hContinuous : ContinuousOn (fun t ↦ Complex.log (1 - A.path t / z)) (Icc A.lo A.hi) :=
    (continuousOn_const.sub (A.continuous.div_const z)).clog hSlit
  have hDeriv (t : ℝ) (ht : t ∈ Ioo A.lo A.hi) :
      HasDerivAt (fun u ↦ Complex.log (1 - A.path u / z)) (A.rate t / (A.path t - z)) t := by
    have ht' := Ioo_subset_Icc_self ht
    have h := ((A.diff t ht).div_const z).const_sub 1
    convert h.clog_real (hSlit t ht') using 1
    have hOpp : z - A.path t ≠ 0 := sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp (hAvoid t ht')))
    field_simp [hz, hAvoid t ht', hOpp]
    ring
  have hzTrace : z ∉ A.trace := by
    rintro ⟨t, ht, he⟩
    exact hAvoid t ht (sub_eq_zero.mpr he)
  exact integral_eq_sub_of_hasDerivAt_of_le A.strict.le hContinuous hDeriv (A.integrable hzTrace)

/-- Winding vanishes once the center lies beyond the norm bound of the trace. -/
theorem ClosedPair.circulation_eq_zero_of_large_center (J : ClosedPair)
    {z : ℂ} (hz : z ≠ 0) (hBig : ∀ a ∈ J.trace, ‖a‖ < ‖z‖) : J.circulation z = 0 := by
  rw [ClosedPair.circulation,
    J.first.circulation_eq_log_of_large_center hz (fun _ ht ↦ hBig _ (Or.inl (mem_image_of_mem _ ht))),
    J.second.circulation_eq_log_of_large_center hz (fun _ ht ↦ hBig _ (Or.inr (mem_image_of_mem _ ht))),
    J.join, J.close]
  ring

/-- Any complementary component carrying nonzero winding is bounded. -/
theorem ClosedPair.bounded_component_of_nonzero_circulation (J : ClosedPair)
    {z : ℂ} (hz : z ∉ J.trace) (hw : J.circulation z ≠ 0) :
    Bornology.IsBounded (connectedComponentIn J.traceᶜ z) := by
  let A := connectedComponentIn J.traceᶜ z
  have hA : IsPreconnected A := isPreconnected_connectedComponentIn
  have hzA : z ∈ A := mem_connectedComponentIn hz
  have hANot (x : ℂ) (hx : x ∈ A) : x ∉ J.trace := connectedComponentIn_subset _ _ hx
  have hC : ∀ x ∈ A, J.circulation x = J.circulation z := by
    let V := {x : A | J.circulation x = J.circulation z}
    have hCl (x : A) : ∀ᶠ y : A in 𝓝 x, J.circulation y = J.circulation x :=
      (continuous_subtypeVal.tendsto x).eventually (J.circulation_eventually_constant (hANot x x.2))
    have hV : IsClopen V := by
      constructor
      · rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
        intro x hx
        exact (hCl x).mono (fun y hy he ↦ hx (hy.symm.trans he))
      · rw [isOpen_iff_mem_nhds]
        intro x hx
        exact (hCl x).mono (fun y hy ↦ hy.trans hx)
    have hSpace : PreconnectedSpace A := isPreconnected_iff_preconnectedSpace.mp hA
    letI := hSpace
    have hAll := hV.eq_univ (show V.Nonempty from ⟨⟨z, hzA⟩, rfl⟩)
    exact fun x hx ↦ show (⟨x, hx⟩ : A) ∈ V from hAll ▸ mem_univ _
  have hCompact : IsCompact J.trace := (isCompact_Icc.image_of_continuousOn J.first.continuous).union
    (isCompact_Icc.image_of_continuousOn J.second.continuous)
  obtain ⟨R, hR, hBound⟩ := hCompact.isBounded.exists_pos_norm_le
  apply (Metric.isBounded_closedBall (x := (0 : ℂ)) (r := R)).subset
  intro a ha
  rw [Metric.mem_closedBall, dist_zero_right]
  by_contra! hLarge
  have hZero := J.circulation_eq_zero_of_large_center (norm_pos_iff.mp (hR.trans hLarge))
    (fun b hb ↦ (hBound b hb).trans_lt hLarge)
  exact hw ((hC a ha).symm.trans hZero)

private theorem Segment.circulation_eq_log_of_no_cut (A : Segment) {z : ℂ}
    (hSlit : ∀ t ∈ Icc A.lo A.hi, z - A.path t ∈ Complex.slitPlane) :
    A.circulation z = Complex.log (z - A.path A.hi) - Complex.log (z - A.path A.lo) := by
  have hz : z ∉ A.trace := by
    rintro ⟨t, ht, rfl⟩
    exact Complex.slitPlane_ne_zero (hSlit t ht) (sub_self _)
  have hC := (continuousOn_const.sub A.continuous).clog hSlit
  have hD (t : ℝ) (ht : t ∈ Ioo A.lo A.hi) :
      HasDerivAt (fun s ↦ Complex.log (z - A.path s)) (A.rate t / (A.path t - z)) t := by
    simpa only [neg_div, ← div_neg, neg_sub] using
      ((A.diff t ht).const_sub z).clog_real (hSlit t (Ioo_subset_Icc_self ht))
  exact integral_eq_sub_of_hasDerivAt_of_le A.strict.le hC hD (A.integrable hz)

/-- If a closed two-piece loop has exactly one crossing through the right ray from a center,
and this crossing occurs on the piece parametrized by increasing imaginary coordinate,
its circulation is exactly `2πi`. -/
theorem ClosedPair.circulation_of_increasing_cut_crossing (J : ClosedPair) {z : ℂ}
    (hFirst : ∀ t ∈ Icc J.first.lo J.first.hi, z - J.first.path t ∈ Complex.slitPlane)
    (hSecond : Continuous J.second.path) (hVert : ∀ t, (J.second.path t).im = t)
    (hm : z.im ∈ Ioo J.second.lo J.second.hi) (hCross : (z - J.second.path z.im).re < 0) :
    z ∉ J.trace ∧ J.circulation z = (2 * Real.pi : ℝ) * Complex.I := by
  let A := J.second
  let m := z.im
  let g := fun t ↦ z - A.path t
  have hg : Continuous g := continuous_const.sub hSecond
  have hIm (t : ℝ) : (g t).im = m - t := by simp [g, A, m, hVert]
  have hIm₀ : (g m).im = 0 := by rw [hIm, sub_self]
  have hSlit (t : ℝ) (ht : t ≠ m) : g t ∈ Complex.slitPlane :=
    Complex.mem_slitPlane_iff.mpr (Or.inr (hIm t ▸ sub_ne_zero.mpr ht.symm))
  have hAvoid : z ∉ A.trace := by
    rintro ⟨t, ht, he⟩
    have hm' : t = m := (hVert t).symm.trans (congrArg Complex.im he)
    have hZero : g t = 0 := sub_eq_zero.mpr he.symm
    have hZero' : (g m).re = 0 := by rw [← hm', hZero, Complex.zero_re]
    exact hCross.ne hZero'
  have hz : z ∉ J.trace := by
    rintro (⟨t, ht, rfl⟩ | he)
    · exact Complex.slitPlane_ne_zero (hFirst t ht) (sub_self _)
    · exact hAvoid he
  have hD (t : ℝ) (ht : t ∈ Ioo A.lo A.hi) (hnt : t ≠ m) :
      HasDerivAt (fun u ↦ Complex.log (g u)) (A.rate t / (A.path t - z)) t := by
    simpa only [g, neg_div, ← div_neg, neg_sub] using
      ((A.diff t ht).const_sub z).clog_real (hSlit t hnt)
  have hL : Tendsto g (𝓝[<] m) (𝓝[{u : ℂ | 0 ≤ u.im}] (g m)) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨hg.continuousAt.tendsto.mono_left nhdsWithin_le_nhds, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with t ht
    change t < m at ht
    rw [hIm]
    exact sub_nonneg.mpr ht.le
  have hR : Tendsto g (𝓝[>] m) (𝓝[{u : ℂ | u.im < 0}] (g m)) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨hg.continuousAt.tendsto.mono_left nhdsWithin_le_nhds, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with t ht
    change m < t at ht
    rw [hIm]
    exact sub_neg.mpr ht
  have hLimL := (Complex.tendsto_log_nhdsWithin_im_nonneg_of_re_neg_of_im_zero hCross hIm₀).comp hL
  have hLimR := (Complex.tendsto_log_nhdsWithin_im_neg_of_re_neg_of_im_zero hCross hIm₀).comp hR
  have hEndL : Tendsto (fun u ↦ Complex.log (g u)) (𝓝[>] A.lo) (𝓝 (Complex.log (g A.lo))) :=
    ((hg.continuousAt.tendsto).clog (hSlit A.lo hm.1.ne)).mono_left nhdsWithin_le_nhds
  have hEndR : Tendsto (fun u ↦ Complex.log (g u)) (𝓝[<] A.hi) (𝓝 (Complex.log (g A.hi))) :=
    ((hg.continuousAt.tendsto).clog (hSlit A.hi hm.2.ne')).mono_left nhdsWithin_le_nhds
  have hIntC : ContinuousOn (fun t ↦ A.rate t / (A.path t - z)) (Icc A.lo A.hi) :=
    A.rate_continuous.div (A.continuous.sub continuousOn_const)
      (fun t ht ↦ sub_ne_zero.mpr (fun he ↦ hAvoid ⟨t, ht, he⟩))
  have hIntL : IntervalIntegrable (fun t ↦ A.rate t / (A.path t - z)) volume A.lo m := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hm.1.le]
    exact hIntC.mono (Icc_subset_Icc_right hm.2.le)
  have hIntR : IntervalIntegrable (fun t ↦ A.rate t / (A.path t - z)) volume m A.hi := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hm.2.le]
    exact hIntC.mono (Icc_subset_Icc_left hm.1.le)
  have hPartL := integral_eq_sub_of_hasDerivAt_of_tendsto hm.1
      (fun t ht ↦ hD t ⟨ht.1, ht.2.trans hm.2⟩ ht.2.ne) hIntL hEndL hLimL
  have hPartR := integral_eq_sub_of_hasDerivAt_of_tendsto hm.2
      (fun t ht ↦ hD t ⟨hm.1.trans ht.1, ht.2⟩ ht.1.ne') hIntR hLimR hEndR
  have hAdj := integral_add_adjacent_intervals hIntL hIntR
  have hSecondEq : A.circulation z = Complex.log (g A.hi) - Complex.log (g A.lo) +
      (2 * Real.pi : ℝ) * Complex.I := by
    change (∫ t in A.lo..A.hi, A.rate t / (A.path t - z)) = _
    rw [← hAdj, hPartL, hPartR, Complex.ofReal_mul]
    push_cast
    ring
  refine ⟨hz, ?_⟩
  unfold ClosedPair.circulation
  change J.first.circulation z + A.circulation z = _
  rw [J.first.circulation_eq_log_of_no_cut hFirst, hSecondEq]
  unfold g A
  rw [J.join, J.close]
  ring

open ArcEndpoints CapLevels HalfDiskFlux CapBoundaryCircle

private def Segment.ofC1 {l r : ℝ} (hlt : l < r) {f : ℝ → ℂ}
    (hC : ContDiffOn ℝ 1 f (Icc l r)) : Segment where
  lo := l
  hi := r
  strict := hlt
  path := f
  rate := derivWithin f (Icc l r)
  continuous := hC.continuousOn
  rate_continuous := hC.continuousOn_derivWithin (uniqueDiffOn_Icc hlt) le_rfl
  diff := fun t ht ↦ ((hC.differentiableOn (by decide)) t (Ioo_subset_Icc_self ht)).hasDerivWithinAt.hasDerivAt
    (Icc_mem_nhds ht.1 ht.2)

/-- The actual regular level and curved half-disk subarc have a bounded complementary
component. A center just inside an intermediate curved point has one outward ray crossing,
which is detected by the integral of the complex logarithmic derivative. -/
theorem level_cap_has_bounded_complementary_component
    {U a : Scalar} {L c zₗ zᵣ : ℝ} {p₀ : Plane} {n : WithTop ℕ∞}
    (hn : 1 ≤ n) (A : SmoothLevelArc U a L c p₀ n)
    (hzₗ : zₗ ∈ Ioo (-L) L) (hzᵣ : zᵣ ∈ Ioo (-L) L)
    (hLeft : A.curve A.left = curvedBoundary L zₗ) (hRight : A.curve A.right = curvedBoundary L zᵣ) :
    let J := connectedComponentIn (diskLevel U L c) p₀ ∪ curvedBoundary L '' uIcc zₗ zᵣ
    ∃ x₀ ∉ J, Bornology.IsBounded (connectedComponentIn Jᶜ x₀) := by
  let K := connectedComponentIn (diskLevel U L c) p₀
  let J := K ∪ curvedBoundary L '' uIcc zₗ zᵣ
  let l := min zₗ zᵣ
  let r := max zₗ zᵣ
  have hli : A.left ∈ Icc A.left A.right := ⟨le_rfl, A.nondegenerate.le⟩
  have hri : A.right ∈ Icc A.left A.right := ⟨A.nondegenerate.le, le_rfl⟩
  have hne : zₗ ≠ zᵣ := by
    intro h
    exact A.nondegenerate.ne (A.injective hli hri (hLeft.trans (h ▸ hRight.symm)))
  have hlr : l < r := by
    rcases lt_or_gt_of_ne hne with h | h
    · simpa only [l, r, min_eq_left h.le, max_eq_right h.le] using h
    · simpa only [l, r, min_eq_right h.le, max_eq_left h.le] using h
  have hInterval : Icc l r = uIcc zₗ zᵣ := rfl
  have hOpen : Icc l r ⊆ Ioo (-L) L :=
    (convex_Ioo (-L) L).ordConnected.uIcc_subset hzₗ hzᵣ
  let m := (l + r) / 2
  have hm : m ∈ Ioo l r := ⟨by dsimp [m]; linarith, by dsimp [m]; linarith⟩
  let w := curvedBoundary L m
  have hArcImage : A.curve '' Icc A.left A.right = K := A.image
  have hwmK : w ∉ K := by
    intro hwK
    rw [← hArcImage] at hwK
    obtain ⟨t, ht, he⟩ := hwK
    have hmCurve := hOpen (Ioo_subset_Icc_self hm)
    rcases (A.curved_boundary t ht).mp ⟨m, hmCurve, he⟩ with heL | heR
    · have hEndpoint : A.curve A.left = w := by rw [← heL]; exact he
      have hEq : zₗ = m := congrArg Prod.snd (hLeft.symm.trans hEndpoint)
      rcases le_total zₗ zᵣ with h | h
      · exact hm.1.ne (by rw [show l = zₗ from min_eq_left h, hEq])
      · exact hm.2.ne (by rw [show r = zₗ from max_eq_left h, hEq])
    · have hEndpoint : A.curve A.right = w := by rw [← heR]; exact he
      have hEq : zᵣ = m := congrArg Prod.snd (hRight.symm.trans hEndpoint)
      rcases le_total zₗ zᵣ with h | h
      · exact hm.2.ne (by rw [show r = zᵣ from max_eq_right h, hEq])
      · exact hm.1.ne (by rw [show l = zᵣ from min_eq_right h, hEq])
  have hKClosed : IsClosed K := (show IsCompact K from by
    rw [← hArcImage]
    exact isCompact_Icc.image_of_continuousOn A.smooth.continuousOn).isClosed
  obtain ⟨ε, hε, hBall⟩ := Metric.isOpen_iff.mp hKClosed.isOpen_compl w hwmK
  let x₀ : Plane := (halfWidth L m - ε / 2, m)
  let e := Complex.equivRealProdCLM.symm
  let z := e x₀
  have hRe (p : Plane) : (e p).re = p.1 := by simp [e, Complex.equivRealProdCLM_symm_apply]
  have hIm (p : Plane) : (e p).im = p.2 := by simp [e, Complex.equivRealProdCLM_symm_apply]
  obtain ⟨f, hF, hFimg, hFstart, hFend⟩ : ∃ f : ℝ → Plane,
      ContDiffOn ℝ 1 f (Icc A.left A.right) ∧ f '' Icc A.left A.right = K ∧
      f A.left = curvedBoundary L r ∧ f A.right = curvedBoundary L l := by
    rcases le_total zᵣ zₗ with h | h
    · refine ⟨A.curve, A.smooth.of_le hn, A.image, ?_, ?_⟩
      · simpa only [r, max_eq_left h] using hLeft
      · simpa only [l, min_eq_right h] using hRight
    · let R := fun t : ℝ ↦ A.left + A.right - t
      have hR : MapsTo R (Icc A.left A.right) (Icc A.left A.right) := by
        intro t ht
        exact ⟨by dsimp [R]; linarith only [ht.2], by dsimp [R]; linarith only [ht.1]⟩
      have hImg : R '' Icc A.left A.right = Icc A.left A.right := by
        apply Subset.antisymm (mapsTo_iff_image_subset.mp hR)
        intro t ht
        exact ⟨R t, hR ht, by dsimp [R]; ring⟩
      have hCD : ContDiff ℝ 1 R := by unfold R; fun_prop
      refine ⟨A.curve ∘ R, (A.smooth.of_le hn).comp hCD.contDiffOn hR, ?_, ?_, ?_⟩
      · rw [image_comp, hImg]
        exact A.image
      · have he : R A.left = A.right := by dsimp [R]; ring
        simpa only [Function.comp_apply, he, r, max_eq_right h] using hRight
      · have he : R A.right = A.left := by dsimp [R]; ring
        simpa only [Function.comp_apply, he, l, min_eq_left h] using hLeft
  have hBoundCut (t : ℝ) (ht : t ∈ Icc A.left A.right) : z - e (f t) ∈ Complex.slitPlane := by
    rw [Complex.mem_slitPlane_iff, Complex.sub_re, Complex.sub_im, hRe, hRe, hIm, hIm]
    by_cases hVert : (f t).2 = m
    · left
      have htK : f t ∈ K := by rw [← hFimg]; exact mem_image_of_mem _ ht
      have hdisk : diskRadiusSq (f t) ≤ L ^ 2 := (connectedComponentIn_subset _ _ htK).1.2
      have hS : (f t).1 ≤ halfWidth L m := by
        unfold halfWidth
        change 2 * (f t).1 + (f t).2 ^ 2 ≤ L ^ 2 at hdisk
        rw [hVert] at hdisk
        linarith only [hdisk]
      have hOut : ε ≤ dist (f t) w := le_of_not_gt (fun hd ↦ hBall (Metric.mem_ball.mpr hd) htK)
      have hDistance : dist (f t) w = halfWidth L m - (f t).1 := by
        rw [Prod.dist_eq]
        change max (dist (f t).1 (halfWidth L m)) (dist (f t).2 m) = _
        rw [hVert, dist_self, max_eq_left dist_nonneg, Real.dist_eq,
          abs_of_nonpos (sub_nonpos.mpr hS), neg_sub]
      rw [hDistance] at hOut
      change 0 < halfWidth L m - ε / 2 - (f t).1
      linarith only [hOut, hε]
    · right
      change m - (f t).2 ≠ 0
      exact sub_ne_zero.mpr (fun he ↦ hVert he.symm)
  let P : Segment := Segment.ofC1 A.nondegenerate (e.contDiff.comp_contDiffOn hF)
  have hCurved : ContDiff ℝ 1 (curvedBoundary L) := by
    unfold curvedBoundary halfWidth
    fun_prop
  let Q : Segment := Segment.ofC1 hlr ((e.contDiff.comp hCurved).contDiffOn)
  let Loop : ClosedPair := ⟨P, Q, congrArg e hFend, (congrArg e hFstart).symm⟩
  have hTrace : Loop.trace = e '' J := by
    change (e ∘ f) '' Icc A.left A.right ∪ (e ∘ curvedBoundary L) '' Icc l r = _
    rw [image_comp, image_comp, hFimg, hInterval, show J = _ from rfl, image_union]
  have hZim : z.im = m := hIm x₀
  have hCross : (z - Loop.second.path z.im).re < 0 := by
    change (e x₀ - e (curvedBoundary L z.im)).re < 0
    rw [Complex.sub_re, hRe, hRe, hZim]
    change halfWidth L m - ε / 2 - halfWidth L m < 0
    linarith only [hε]
  have hAt : z.im ∈ Ioo Loop.second.lo Loop.second.hi := by rw [hZim]; exact hm
  have hV (t : ℝ) : (Loop.second.path t).im = t := hIm (curvedBoundary L t)
  have hCont : Continuous Loop.second.path := e.continuous.comp hCurved.continuous
  obtain ⟨hzLoop, hW⟩ := Loop.circulation_of_increasing_cut_crossing hBoundCut hCont hV hAt hCross
  have hWne : Loop.circulation z ≠ 0 := by
    rw [hW]
    exact mul_ne_zero (by exact_mod_cast mul_ne_zero (by norm_num : (2 : ℝ) ≠ 0) Real.pi_ne_zero) Complex.I_ne_zero
  have hComplexBound := Loop.bounded_component_of_nonzero_circulation hzLoop hWne
  have hx₀ : x₀ ∉ J := fun hx ↦ hzLoop (hTrace ▸ mem_image_of_mem e hx)
  refine ⟨x₀, hx₀, ?_⟩
  have hImgA := e.continuous.continuousOn.image_connectedComponentIn_subset (show x₀ ∈ Jᶜ from hx₀)
  have hImgCompl : e '' Jᶜ = Loop.traceᶜ := by
    rw [hTrace, image_compl_eq e.bijective]
  rw [hImgCompl] at hImgA
  have hB := Complex.lipschitz_equivRealProd.isBounded_image (hComplexBound.subset hImgA)
  have hEq : Complex.equivRealProd '' (e '' connectedComponentIn Jᶜ x₀) = connectedComponentIn Jᶜ x₀ := by
    rw [image_image]
    change (fun p : Plane ↦ e.symm (e p)) '' connectedComponentIn Jᶜ x₀ = _
    simp only [ContinuousLinearEquiv.symm_apply_apply, image_id']
  exact hEq ▸ hB

end

end CriticalEuler.CapWinding

#print axioms CriticalEuler.CapWinding.ClosedPair.circulation_eventually_constant
#print axioms CriticalEuler.CapWinding.ClosedPair.circulation_eq_zero_of_large_center
#print axioms CriticalEuler.CapWinding.ClosedPair.bounded_component_of_nonzero_circulation
#print axioms CriticalEuler.CapWinding.ClosedPair.circulation_of_increasing_cut_crossing
#print axioms CriticalEuler.CapWinding.level_cap_has_bounded_complementary_component
