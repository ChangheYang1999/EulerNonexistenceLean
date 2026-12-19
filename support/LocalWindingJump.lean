import CapWinding
import FlowJacobian
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

/-! The winding jump across one vertical oriented graph is independent of all other ray
intersections. A return arc is replaced by a quadratic arc away from the test segment. -/

open Set Filter Topology MeasureTheory intervalIntegral
open scoped ContDiff

namespace CriticalEuler.LocalWindingJump

open CapWinding

noncomputable section

def pointAt (m x : ℝ) : ℂ := (x : ℂ) + (m : ℂ) * Complex.I

private theorem pointAt_re (m x : ℝ) : (pointAt m x).re = x := by simp [pointAt]

private theorem pointAt_im (m x : ℝ) : (pointAt m x).im = m := by simp [pointAt]

private theorem continuous_pointAt (m : ℝ) : Continuous (pointAt m) := by unfold pointAt; fun_prop

/-- A single oriented loop has constant circulation on any connected portion of its complement. -/
theorem constant_on_preconnected_away (J : ClosedPair) {S : Set ℂ} (hS : IsPreconnected S)
    (hAway : S ⊆ J.traceᶜ) {x y : ℂ} (hx : x ∈ S) (hy : y ∈ S) :
    J.circulation x = J.circulation y := by
  let A := {w : S | J.circulation w = J.circulation y}
  have hCl (w : S) : ∀ᶠ z : S in 𝓝 w, J.circulation z = J.circulation w :=
    (continuous_subtypeVal.tendsto w).eventually (J.circulation_eventually_constant (hAway w.2))
  have hA : IsClopen A := by
    constructor
    · rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
      intro w hw
      exact (hCl w).mono (fun _ he hEq ↦ hw (he.symm.trans hEq))
    · rw [isOpen_iff_mem_nhds]
      intro w hw
      exact (hCl w).mono (fun _ he ↦ he.trans hw)
  let := isPreconnected_iff_preconnectedSpace.mp hS
  have hAll := hA.eq_univ (show A.Nonempty from ⟨⟨y, hy⟩, rfl⟩)
  exact (show (⟨x, hx⟩ : S) ∈ A from hAll ▸ mem_univ _)

private def reverse (A : Segment) : Segment where
  lo := -A.hi
  hi := -A.lo
  strict := neg_lt_neg A.strict
  path := fun t ↦ A.path (-t)
  rate := fun t ↦ -A.rate (-t)
  continuous := A.continuous.comp continuous_neg.continuousOn (fun t ht ↦
    ⟨by linarith only [ht.2], by linarith only [ht.1]⟩)
  rate_continuous := (A.rate_continuous.comp continuous_neg.continuousOn (fun t ht ↦
    ⟨by linarith only [ht.2], by linarith only [ht.1]⟩)).neg
  diff := fun t ht ↦ by
    have h := (A.diff (-t) ⟨by linarith only [ht.2], by linarith only [ht.1]⟩).scomp t
      ((hasDerivAt_id t).neg)
    simpa only [Function.comp_def, id_eq, neg_smul, one_smul] using h

private theorem reverse_trace (A : Segment) : (reverse A).trace = A.trace := by
  ext z
  constructor
  · rintro ⟨t, ht, rfl⟩
    change -A.hi ≤ t ∧ t ≤ -A.lo at ht
    exact ⟨-t, ⟨by linarith only [ht.2], by linarith only [ht.1]⟩, rfl⟩
  · rintro ⟨t, ht, rfl⟩
    refine ⟨-t, ?_, by simp [reverse]⟩
    change -A.hi ≤ -t ∧ -t ≤ -A.lo
    exact ⟨by linarith only [ht.2], by linarith only [ht.1]⟩

private theorem reverse_circulation (A : Segment) (z : ℂ) :
    (reverse A).circulation z = -A.circulation z := by
  change (∫ t in -A.hi..-A.lo, -A.rate (-t) / (A.path (-t) - z)) =
    -(∫ t in A.lo..A.hi, A.rate t / (A.path t - z))
  simp_rw [neg_div]
  rw [intervalIntegral.integral_neg]
  apply congrArg Neg.neg
  let f := fun t : ℝ ↦ A.rate t / (A.path t - z)
  simpa only [f, neg_neg] using
    (intervalIntegral.integral_comp_neg (f := f) (a := -A.hi) (b := -A.lo))

private theorem circulation_log_if_cut_avoiding (A : Segment) {z : ℂ}
    (hSlit : ∀ t ∈ Icc A.lo A.hi, z - A.path t ∈ Complex.slitPlane) :
    A.circulation z = Complex.log (z - A.path A.hi) - Complex.log (z - A.path A.lo) := by
  have hC := (continuousOn_const.sub A.continuous).clog hSlit
  have hD (t : ℝ) (ht : t ∈ Ioo A.lo A.hi) :
      HasDerivAt (fun s ↦ Complex.log (z - A.path s)) (A.rate t / (A.path t - z)) t := by
    simpa only [neg_div, ← div_neg, neg_sub] using
      ((A.diff t ht).const_sub z).clog_real (hSlit t (Ioo_subset_Icc_self ht))
  have hInt : IntervalIntegrable (fun t ↦ A.rate t / (A.path t - z)) volume A.lo A.hi := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le A.strict.le]
    exact A.rate_continuous.div (A.continuous.sub continuousOn_const)
      (fun t ht ↦ by rw [← neg_sub]; exact neg_ne_zero.mpr (Complex.slitPlane_ne_zero (hSlit t ht)))
  exact integral_eq_sub_of_hasDerivAt_of_le A.strict.le hC hD hInt

private theorem circulation_zero_if_cut_avoiding (J : ClosedPair) {z : ℂ}
    (hf : ∀ t ∈ Icc J.first.lo J.first.hi, z - J.first.path t ∈ Complex.slitPlane)
    (hs : ∀ t ∈ Icc J.second.lo J.second.hi, z - J.second.path t ∈ Complex.slitPlane) :
    J.circulation z = 0 := by
  rw [ClosedPair.circulation, circulation_log_if_cut_avoiding J.first hf,
    circulation_log_if_cut_avoiding J.second hs, J.join, J.close]
  ring

private def C1Segment {l r : ℝ} (h : l < r) {q : ℝ → ℂ} (hq : ContDiff ℝ 1 q) : Segment where
  lo := l
  hi := r
  strict := h
  path := q
  rate := deriv q
  continuous := hq.continuous.continuousOn
  rate_continuous := hq.continuous_deriv_one.continuousOn
  diff := fun t _ ↦ (hq.differentiable one_ne_zero t).hasDerivAt

private theorem exists_return_left_of_test_segment
    (A : Segment) (hVert : ∀ t, (A.path t).im = t) {m a : ℝ} (hm : m ∈ Ioo A.lo A.hi) :
    ∃ S : Segment, S.path S.lo = A.path A.hi ∧ S.path S.hi = A.path A.lo ∧
      ∀ x ≥ a, ∀ u ∈ Icc S.lo S.hi, pointAt m x - S.path u ∈ Complex.slitPlane := by
  let L := fun t : ℝ ↦ (A.path A.hi).re + ((A.path A.lo).re - (A.path A.hi).re) *
    ((t + A.hi) / (A.hi - A.lo))
  let W := fun t : ℝ ↦ (t + A.hi) * (-A.lo - t)
  let P := fun t : ℝ ↦ L t + (a - 1 - L (-m)) * (W t / W (-m))
  let p := fun t : ℝ ↦ pointAt (-t) (P t)
  have hWW : 0 < W (-m) := by dsimp [W]; apply mul_pos <;> linarith only [hm.1, hm.2]
  have hP : ContDiff ℝ 1 P := by unfold P W L; fun_prop
  have hN : ContDiff ℝ 1 (fun t : ℝ ↦ -t) := contDiff_id.neg
  have hSmooth : ContDiff ℝ 1 p :=
    (Complex.ofRealCLM.contDiff.comp hP).add ((Complex.ofRealCLM.contDiff.comp hN).mul contDiff_const)
  let S := C1Segment (neg_lt_neg A.strict) hSmooth
  have h₁ : p (-A.hi) = A.path A.hi := by
    apply Complex.ext
    · rw [show (p (-A.hi)).re = P (-A.hi) from pointAt_re _ _]
      simp [P, W, L]
    · rw [show (p (-A.hi)).im = -(-A.hi) from pointAt_im _ _, hVert, neg_neg]
  have h₂ : p (-A.lo) = A.path A.lo := by
    apply Complex.ext
    · rw [show (p (-A.lo)).re = P (-A.lo) from pointAt_re _ _]
      have hEq : -A.lo + A.hi = A.hi - A.lo := by ring
      simp [P, W, L, hEq, (sub_pos.mpr A.strict).ne']
    · rw [show (p (-A.lo)).im = -(-A.lo) from pointAt_im _ _, hVert, neg_neg]
  refine ⟨S, h₁, h₂, ?_⟩
  intro x hx u hu
  change pointAt m x - p u ∈ Complex.slitPlane
  rw [Complex.mem_slitPlane_iff, Complex.sub_re, Complex.sub_im, pointAt_re, pointAt_im]
  change 0 < x - (pointAt (-u) (P u)).re ∨ m - (pointAt (-u) (P u)).im ≠ 0
  rw [pointAt_re, pointAt_im]
  by_cases h : u = -m
  · left
    rw [h]
    have hE : P (-m) = a - 1 := by
      unfold P
      rw [div_self hWW.ne', mul_one]
      ring
    rw [hE]
    linarith only [hx]
  · right
    intro he
    exact h (by linarith only [he])

/-- The winding number has the oriented jump `2πi` across an increasing vertical graph.
The remote return may cross the ray elsewhere as long as it misses the short test segment. -/
theorem circulation_jump_across_vertical_graph (J : ClosedPair)
    (hGraph : Continuous J.second.path) (hVert : ∀ t, (J.second.path t).im = t)
    {m a b : ℝ} (hm : m ∈ Ioo J.second.lo J.second.hi)
    (ha : a < (J.second.path m).re) (hb : (J.second.path m).re < b)
    (hAway : ∀ x ∈ Icc a b, pointAt m x ∉ J.first.trace) :
    J.circulation (pointAt m a) - J.circulation (pointAt m b) = (2 * Real.pi : ℝ) * Complex.I := by
  obtain ⟨R, hR₀, hR₁, hR⟩ := exists_return_left_of_test_segment J.second hVert hm (a := a)
  let K : ClosedPair := ⟨R, J.second, hR₁, hR₀.symm⟩
  have hTest (x : ℝ) (hx : (J.second.path m).re < x) (t : ℝ) (ht : t ∈ Icc J.second.lo J.second.hi) :
      pointAt m x - J.second.path t ∈ Complex.slitPlane := by
    rw [Complex.mem_slitPlane_iff, Complex.sub_re, Complex.sub_im, pointAt_re, pointAt_im, hVert]
    by_cases h : t = m
    · exact Or.inl (sub_pos.mpr (h.symm ▸ hx))
    · exact Or.inr (sub_ne_zero.mpr (fun he ↦ h he.symm))
  have haS : ∀ u ∈ Icc K.first.lo K.first.hi, pointAt m a - K.first.path u ∈ Complex.slitPlane := hR a le_rfl
  have hCross : (pointAt m a - K.second.path (pointAt m a).im).re < 0 := by
    change (pointAt m a - J.second.path (pointAt m a).im).re < 0
    rw [Complex.sub_re, pointAt_re, pointAt_im]
    exact sub_neg.mpr ha
  have hMid : (pointAt m a).im ∈ Ioo K.second.lo K.second.hi := by
    rw [pointAt_im]
    exact hm
  have hLeft := (K.circulation_of_increasing_cut_crossing haS hGraph hVert hMid hCross).2
  have hab : a < b := ha.trans hb
  have hRight := circulation_zero_if_cut_avoiding K (hR b hab.le) (hTest b hb)
  have hRevLo : (reverse R).path (reverse R).lo = R.path R.hi := by simp [reverse]
  have hRevHi : (reverse R).path (reverse R).hi = R.path R.lo := by simp [reverse]
  let H : ClosedPair := ⟨J.first, reverse R, J.join.trans (hR₁.symm.trans hRevLo.symm),
    hRevHi.trans (hR₀.trans J.close)⟩
  let U := pointAt m '' Icc a b
  have hConn : IsPreconnected U := (convex_Icc _ _).isPreconnected.image _ (continuous_pointAt m).continuousOn
  have hU : U ⊆ H.traceᶜ := by
    rintro y ⟨x, hx, rfl⟩ hTrace
    rcases hTrace with h | h
    · exact hAway x hx h
    · change pointAt m x ∈ (reverse R).trace at h
      rw [reverse_trace] at h
      obtain ⟨t, ht, he⟩ := h
      exact Complex.slitPlane_ne_zero (hR x hx.1 t ht) (sub_eq_zero.mpr he.symm)
  have hEq := constant_on_preconnected_away H hConn hU
    (mem_image_of_mem _ (show a ∈ Icc a b from ⟨le_rfl, hab.le⟩))
    (mem_image_of_mem _ (show b ∈ Icc a b from ⟨hab.le, le_rfl⟩))
  have hE (x : ℂ) : H.circulation x = J.first.circulation x - R.circulation x := by
    change J.first.circulation x + (reverse R).circulation x = _
    rw [reverse_circulation, sub_eq_add_neg]
  rw [hE, hE] at hEq
  change R.circulation (pointAt m a) + J.second.circulation (pointAt m a) = _ at hLeft
  change R.circulation (pointAt m b) + J.second.circulation (pointAt m b) = _ at hRight
  unfold ClosedPair.circulation
  linear_combination hLeft - hRight + hEq

/-- A transverse curve with decreasing signed graph coordinate sees the same oriented
winding jump as the horizontal test line, with the prescribed direction. No global Jordan
separation or other ray-crossing premise is needed. -/
theorem circulation_jump_along_transverse_path (J : ClosedPair)
    (hGraph : Continuous J.second.path) (hVert : ∀ t, (J.second.path t).im = t)
    {m : ℝ} (hm : m ∈ Ioo J.second.lo J.second.hi)
    (hRemote : J.second.path m ∉ J.first.trace)
    {γ : ℝ → ℂ} (hC : ContinuousAt γ 0) (h0 : γ 0 = J.second.path m)
    {d : ℝ} (hD : HasDerivAt (fun s ↦ (γ s).re - (J.second.path (γ s).im).re) d 0) (hd : d < 0) :
    ∃ ε > 0, ∀ s ∈ Ioo 0 ε, γ (-s) ∉ J.trace ∧ γ s ∉ J.trace ∧
      J.circulation (γ (-s)) - J.circulation (γ s) = -((2 * Real.pi : ℝ) * Complex.I) := by
  let A := J.second
  let U := fun q : ℝ × ℝ ↦ pointAt q.2 ((A.path q.2).re + q.1)
  have hU : Continuous U := by
    have hR : Continuous (fun q : ℝ × ℝ ↦ (A.path q.2).re + q.1) :=
      (Complex.continuous_re.comp (hGraph.comp continuous_snd)).add continuous_fst
    exact (Complex.continuous_ofReal.comp hR).add ((Complex.continuous_ofReal.comp continuous_snd).mul continuous_const)
  have hU₀ : U (0, m) = J.second.path m := by
    apply Complex.ext
    · simp [U, A, pointAt_re]
    · simp [U, A, hVert, pointAt_im]
  have hRC : IsClosed J.first.trace := (isCompact_Icc.image_of_continuousOn J.first.continuous).isClosed
  have hSafe : {q : ℝ × ℝ | U q ∉ J.first.trace ∧ q.2 ∈ Ioo A.lo A.hi} ∈ 𝓝 ((0 : ℝ), m) := by
    change {q : ℝ × ℝ | U q ∉ J.first.trace} ∩ {q : ℝ × ℝ | q.2 ∈ Ioo A.lo A.hi} ∈ 𝓝 ((0 : ℝ), m)
    apply inter_mem
    · have he := hRC.isOpen_compl.mem_nhds hRemote
      change U ⁻¹' J.first.traceᶜ ∈ 𝓝 ((0 : ℝ), m)
      exact hU.continuousAt.tendsto (hU₀.symm ▸ he)
    · exact (isOpen_Ioo.preimage continuous_snd).mem_nhds hm
  obtain ⟨ρ, hρ, hBall⟩ := Metric.mem_nhds_iff.mp hSafe
  have hBox (q : ℝ × ℝ) (hX : |q.1| < ρ) (hY : q.2 ∈ Ioo (m - ρ) (m + ρ)) :
      U q ∉ J.first.trace ∧ q.2 ∈ Ioo A.lo A.hi := by
    apply hBall
    rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff, dist_zero_right, Real.norm_eq_abs, Real.dist_eq]
    refine ⟨hX, abs_lt.mpr ⟨?_, ?_⟩⟩
    · linarith only [hY.1]
    · linarith only [hY.2]
  let L := Ioo (-ρ) 0 ×ˢ Ioo (m - ρ) (m + ρ)
  let R := Ioo 0 ρ ×ˢ Ioo (m - ρ) (m + ρ)
  have hLPre : IsPreconnected (U '' L) := ((convex_Ioo _ _).prod (convex_Ioo _ _)).isPreconnected.image _ hU.continuousOn
  have hRPre : IsPreconnected (U '' R) := ((convex_Ioo _ _).prod (convex_Ioo _ _)).isPreconnected.image _ hU.continuousOn
  have hSide (q : ℝ × ℝ) (hq : q ∈ L ∪ R) : U q ∉ J.trace := by
    have hqNZ : q.1 ≠ 0 := hq.elim (fun h ↦ h.1.2.ne) (fun h ↦ h.1.1.ne')
    have hqX : |q.1| < ρ := by
      apply abs_lt.mpr
      rcases hq with h | h
      · exact ⟨h.1.1, h.1.2.trans hρ⟩
      · exact ⟨(neg_lt_zero.mpr hρ).trans h.1.1, h.1.2⟩
    have hqY : q.2 ∈ Ioo (m - ρ) (m + ρ) := hq.elim (fun h ↦ h.2) (fun h ↦ h.2)
    intro hHit
    rcases hHit with hHit | ⟨t, ht, he⟩
    · exact (hBox q hqX hqY).1 hHit
    · have hT : t = q.2 := by
        have h := congrArg Complex.im he
        simpa only [hVert, U, pointAt_im] using h
      have hQ := congrArg Complex.re he
      rw [hT] at hQ
      change (A.path q.2).re = (pointAt q.2 ((A.path q.2).re + q.1)).re at hQ
      rw [pointAt_re] at hQ
      exact hqNZ (by linarith only [hQ])
  have hLA : U '' L ⊆ J.traceᶜ := by
    rintro z ⟨q, hq, rfl⟩
    exact hSide q (Or.inl hq)
  have hRA : U '' R ⊆ J.traceᶜ := by
    rintro z ⟨q, hq, rfl⟩
    exact hSide q (Or.inr hq)
  let a := (A.path m).re - ρ / 2
  let b := (A.path m).re + ρ / 2
  let l := pointAt m a
  let r := pointAt m b
  have hmIn : m ∈ Ioo (m - ρ) (m + ρ) := ⟨by linarith only [hρ], by linarith only [hρ]⟩
  have hl : l ∈ U '' L := by
    refine ⟨(-ρ / 2, m), ⟨⟨by linarith only [hρ], by linarith only [hρ]⟩, hmIn⟩, ?_⟩
    change pointAt m ((A.path m).re + (-ρ / 2)) = pointAt m a
    congr 1
    dsimp [a]
    ring
  have hr : r ∈ U '' R := ⟨(ρ / 2, m), ⟨⟨by linarith only [hρ], by linarith only [hρ]⟩, hmIn⟩, rfl⟩
  have hTest (x : ℝ) (hx : x ∈ Icc a b) : pointAt m x ∉ J.first.trace := by
    let q := (x - (A.path m).re, m)
    have hq : |q.1| < ρ := by
      have hl := hx.1
      have hr := hx.2
      change (A.path m).re - ρ / 2 ≤ x at hl
      change x ≤ (A.path m).re + ρ / 2 at hr
      change |x - (A.path m).re| < ρ
      exact abs_lt.mpr ⟨by linarith only [hl, hρ], by linarith only [hr, hρ]⟩
    have he : U q = pointAt m x := by
      change pointAt m ((A.path m).re + (x - (A.path m).re)) = pointAt m x
      rw [add_sub_cancel]
    exact he ▸ (hBox q hq hmIn).1
  have hJump : J.circulation l - J.circulation r = (2 * Real.pi : ℝ) * Complex.I :=
    circulation_jump_across_vertical_graph J hGraph hVert hm
      (by dsimp [a, A]; linarith only [hρ]) (by dsimp [b, A]; linarith only [hρ]) hTest
  let C := fun s : ℝ ↦ ((γ s).re - (A.path (γ s).im).re, (γ s).im)
  have hZero : C 0 = (0, m) := by
    change ((γ 0).re - (A.path (γ 0).im).re, (γ 0).im) = (0, m)
    rw [h0, hVert]
    simp [A]
  have hCC : ContinuousAt C 0 :=
    ((Complex.continuous_re.continuousAt.comp hC).sub
      (Complex.continuous_re.continuousAt.comp (hGraph.continuousAt.comp (Complex.continuous_im.continuousAt.comp hC)))).prodMk
      (Complex.continuous_im.continuousAt.comp hC)
  have hN : ∀ᶠ u in 𝓝 (0 : ℝ), C u ∈ Ioo (-ρ) ρ ×ˢ Ioo (m - ρ) (m + ρ) := by
    apply hCC.tendsto
    rw [hZero]
    exact (isOpen_Ioo.prod isOpen_Ioo).mem_nhds ⟨⟨neg_lt_zero.mpr hρ, hρ⟩, hmIn⟩
  have hSlope : ∀ᶠ u in 𝓝 (0 : ℝ), u ≠ 0 → slope (fun u ↦ (C u).1) 0 u < 0 :=
    eventually_nhdsWithin_iff.mp (hD.tendsto_slope.eventually (isOpen_Iio.mem_nhds hd))
  obtain ⟨ε, hε, hBoth⟩ := Metric.mem_nhds_iff.mp (hN.and hSlope)
  refine ⟨ε, hε, fun s hs ↦ ?_⟩
  have hP : s ∈ Metric.ball (0 : ℝ) ε := by
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_of_pos hs.1]
    exact hs.2
  have hM : -s ∈ Metric.ball (0 : ℝ) ε := by
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_neg, abs_of_pos hs.1]
    exact hs.2
  obtain ⟨hPcross, hPs⟩ := hBoth hP
  obtain ⟨hMcross, hMs⟩ := hBoth hM
  have hSign (u : ℝ) (hu : u ∈ Metric.ball (0 : ℝ) ε) (hu' : u ≠ 0) : (C u).1 / u < 0 := by
    simpa only [slope_def_field, hZero, sub_zero] using (hBoth hu).2 hu'
  have hp : (C s).1 < 0 := by
    have h := (div_lt_iff₀ hs.1).mp (hSign s hP hs.1.ne')
    rwa [zero_mul] at h
  have hn : 0 < (C (-s)).1 := by
    have h := (div_lt_iff_of_neg (neg_lt_zero.mpr hs.1)).mp (hSign (-s) hM (neg_ne_zero.mpr hs.1.ne'))
    rwa [zero_mul] at h
  have hParam (s : ℝ) : U (C s) = γ s := by
    apply Complex.ext
    · simp [U, C, pointAt_re]
    · simp [U, C, pointAt_im]
  have hPL : γ s ∈ U '' L := ⟨C s, ⟨⟨hPcross.1.1, hp⟩, hPcross.2⟩, hParam s⟩
  have hMR : γ (-s) ∈ U '' R := ⟨C (-s), ⟨⟨hn, hMcross.1.2⟩, hMcross.2⟩, hParam (-s)⟩
  refine ⟨hRA hMR, hLA hPL, ?_⟩
  rw [constant_on_preconnected_away J hRPre hRA hMR hr, constant_on_preconnected_away J hLPre hLA hPL hl]
  linear_combination -hJump

/-- A positively oriented flow box and an increasing moving graph give the same signed
winding jump along their actual curved transversal. The positive scale is the moving
piece's vertical velocity in the chosen ambient coordinates. -/
theorem circulation_jump_along_oriented_box_transversal
    (J : ClosedPair) (hGraph : Continuous J.second.path) (hVert : ∀ t, (J.second.path t).im = t)
    {m : ℝ} (hm : m ∈ Ioo J.second.lo J.second.hi)
    (hRemote : J.second.path m ∉ J.first.trace)
    {e : Flow.Plane → Flow.Plane} {D : Flow.End} {y v : ℝ}
    (hE : HasFDerivAt e D (0, y)) (hOrientation : 0 < D.det)
    (hScale : 0 < v) (hMoving : D Flow.xBasis = v • ((J.second.rate m).re, (1 : ℝ)))
    (hBase : Complex.equivRealProdCLM.symm (e (0, y)) = J.second.path m) :
    ∃ ε > 0, ∀ s ∈ Ioo 0 ε,
      Complex.equivRealProdCLM.symm (e (0, y - s)) ∉ J.trace ∧
      Complex.equivRealProdCLM.symm (e (0, y + s)) ∉ J.trace ∧
      J.circulation (Complex.equivRealProdCLM.symm (e (0, y - s))) -
        J.circulation (Complex.equivRealProdCLM.symm (e (0, y + s))) =
          -((2 * Real.pi : ℝ) * Complex.I) := by
  let q := fun s : ℝ ↦ ((0 : ℝ), y + s)
  let τ := fun s : ℝ ↦ Complex.equivRealProdCLM.symm (e (q s))
  let w := D Flow.zBasis
  let b := (J.second.rate m).re
  have hq : HasDerivAt q Flow.zBasis 0 := (hasDerivAt_const 0 (0 : ℝ)).prodMk
    ((hasDerivAt_id 0).const_add y)
  have hq0 : q 0 = (0, y) := by simp [q]
  have hE' : HasFDerivAt e D (q 0) := hq0.symm ▸ hE
  have hFlow := hE'.comp_hasDerivAt 0 hq
  have hTau0 : τ 0 = J.second.path m := by simp only [τ, hq0]; exact hBase
  let L := Complex.equivRealProdCLM.symm.toContinuousLinearMap
  have hConv : HasFDerivAt (fun x : Flow.Plane ↦ Complex.equivRealProdCLM.symm x) L (e (q 0)) :=
    L.hasFDerivAt
  have hFlow' : HasDerivAt (fun s ↦ e (q s)) w 0 := hFlow
  have hτ : HasDerivAt τ (Complex.equivRealProdCLM.symm w) 0 := by
    have h := hConv.comp_hasDerivAt 0 hFlow'
    exact h
  have hRe : HasDerivAt (fun s ↦ (τ s).re) w.1 0 := by
    have h := Complex.reCLM.hasFDerivAt.comp_hasDerivAt 0 hτ
    change HasDerivAt (fun s ↦ (τ s).re) (Complex.equivRealProdCLM.symm w).re 0 at h
    simpa [Complex.equivRealProdCLM_symm_apply] using h
  have hIm : HasDerivAt (fun s ↦ (τ s).im) w.2 0 := by
    have h := Complex.imCLM.hasFDerivAt.comp_hasDerivAt 0 hτ
    change HasDerivAt (fun s ↦ (τ s).im) (Complex.equivRealProdCLM.symm w).im 0 at h
    simpa [Complex.equivRealProdCLM_symm_apply] using h
  have hArc : HasDerivAt (fun t ↦ (J.second.path t).re) b ((τ 0).im) := by
    rw [hTau0, hVert]
    exact Complex.reCLM.hasFDerivAt.comp_hasDerivAt m (J.second.diff m hm)
  have hDiff : HasDerivAt (fun s ↦ (τ s).re - (J.second.path (τ s).im).re)
      (w.1 - b * w.2) 0 := by
    have hcomp : ∀ {f g : ℝ → ℝ} {df dg : ℝ},
        HasDerivAt f df (g 0) → HasDerivAt g dg 0 →
        HasDerivAt (fun s ↦ f (g s)) (df * dg) 0 :=
      fun hf hg ↦ hf.comp 0 hg
    exact hRe.sub (hcomp hArc hIm)
  have hNeg : w.1 - b * w.2 < 0 := by
    rw [Flow.determinant_entries, hMoving] at hOrientation
    change 0 < (v * b) * w.2 - w.1 * (v * 1) at hOrientation
    by_contra! h
    have hLe := mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hScale.le) h
    nlinarith only [hOrientation, hLe]
  obtain ⟨ε, hε, h⟩ := circulation_jump_along_transverse_path J hGraph hVert hm hRemote
    hτ.continuousAt hTau0 hDiff hNeg
  exact ⟨ε, hε, fun s hs ↦ by simpa only [τ, q, sub_eq_add_neg] using h s hs⟩

/-- One actual oriented vertical regular piece, separated from the other pieces at an
interior point, already guarantees that the closed trace has a bounded complementary
component. The rest of the trace may cross arbitrary rays. -/
theorem exists_bounded_component_of_local_vertical_piece (J : ClosedPair)
    (hGraph : Continuous J.second.path) (hVert : ∀ t, (J.second.path t).im = t)
    {m : ℝ} (hm : m ∈ Ioo J.second.lo J.second.hi)
    (hRemote : J.second.path m ∉ J.first.trace) :
    ∃ x ∉ J.trace, Bornology.IsBounded (connectedComponentIn J.traceᶜ x) := by
  let γ := fun s : ℝ ↦ pointAt m ((J.second.path m).re - s)
  have hC : Continuous γ := (continuous_pointAt m).comp (continuous_const.sub continuous_id)
  have h0 : γ 0 = J.second.path m := by
    apply Complex.ext <;> simp [γ, pointAt_re, pointAt_im, hVert]
  have hD : HasDerivAt (fun s ↦ (γ s).re - (J.second.path (γ s).im).re) (-1) 0 := by
    have hf : (fun s ↦ (γ s).re - (J.second.path (γ s).im).re) = fun s : ℝ ↦ -s := by
      funext s
      simp only [γ, pointAt_re, pointAt_im]
      ring
    rw [hf]
    exact (hasDerivAt_id 0).neg
  obtain ⟨ε, hε, hJump⟩ := circulation_jump_along_transverse_path J hGraph hVert hm hRemote
    hC.continuousAt h0 hD (by norm_num)
  let s := ε / 2
  have hs : s ∈ Ioo 0 ε := ⟨half_pos hε, by dsimp [s]; linarith⟩
  obtain ⟨h₁, h₂, he⟩ := hJump s hs
  by_cases hL : J.circulation (γ (-s)) = 0
  · refine ⟨γ s, h₂, J.bounded_component_of_nonzero_circulation h₂ ?_⟩
    intro hR
    rw [hL, hR, sub_zero] at he
    have hNe : -((2 * Real.pi : ℝ) * Complex.I) ≠ 0 := neg_ne_zero.mpr
      (mul_ne_zero (by exact_mod_cast mul_ne_zero (by norm_num : (2 : ℝ) ≠ 0) Real.pi_ne_zero) Complex.I_ne_zero)
    exact hNe he.symm
  · exact ⟨γ (-s), h₁, J.bounded_component_of_nonzero_circulation h₁ hL⟩

end
end CriticalEuler.LocalWindingJump

#print axioms CriticalEuler.LocalWindingJump.circulation_jump_across_vertical_graph
#print axioms CriticalEuler.LocalWindingJump.circulation_jump_along_transverse_path
#print axioms CriticalEuler.LocalWindingJump.circulation_jump_along_oriented_box_transversal
#print axioms CriticalEuler.LocalWindingJump.constant_on_preconnected_away
#print axioms CriticalEuler.LocalWindingJump.exists_bounded_component_of_local_vertical_piece
