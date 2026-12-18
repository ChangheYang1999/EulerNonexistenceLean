import OrientedSegmentOps
import LocalWindingJump

/-! The genuine increasing vertical normalization of a moving regular arc. -/

open Set Filter Function Topology MeasureTheory intervalIntegral
open scoped ContDiff

namespace CriticalEuler.VerticalGraphNormalization

open CapWinding OrientedSegmentOps LocalWindingJump

noncomputable section

private theorem pointAt_re (m x : ℝ) : (pointAt m x).re = x := by simp [pointAt]

private theorem pointAt_im (m x : ℝ) : (pointAt m x).im = m := by simp [pointAt]

private theorem deriv_continuousAt_of_C1 {f : ℝ → ℝ} {x : ℝ} (h : ContDiffAt ℝ 1 f x) :
    ContinuousAt (deriv f) x := by
  have he := (h.continuousAt_fderiv one_ne_zero).clm_apply
    (continuousAt_const : ContinuousAt (fun _ : ℝ ↦ (1 : ℝ)) x)
  simpa only [fderiv_apply_one_eq_deriv] using he

private theorem height_contDiffOn (A : Segment) :
    ContDiffOn ℝ 1 (fun t ↦ (A.path t).im) (Ioo A.lo A.hi) := by
  let F := fun t ↦ (A.path t).im
  have hD (t : ℝ) (ht : t ∈ Ioo A.lo A.hi) : HasDerivAt F (A.rate t).im t :=
    Complex.imCLM.hasFDerivAt.comp_hasDerivAt t (A.diff t ht)
  have hC : ContinuousOn (deriv F) (Ioo A.lo A.hi) :=
    ((Complex.continuous_im.comp_continuousOn A.rate_continuous).mono Ioo_subset_Icc_self).congr
      (fun t ht ↦ (hD t ht).deriv)
  rw [show (1 : WithTop ℕ∞) = 0 + 1 from rfl, contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioo]
  exact ⟨fun t ht ↦ (hD t ht).differentiableAt.differentiableWithinAt, by simp, contDiffOn_zero.mpr hC⟩

/-- Data of a normalized subarc, with exact endpoints of the corresponding original subarc,
its trace and winding contribution off trace. The increasing parameter is the actual inverse
of the height coordinate. -/
structure VerticalPiece (A : Segment) (u : ℝ) where
  left : ℝ
  right : ℝ
  original_interval : A.lo < left ∧ left < u ∧ u < right ∧ right < A.hi
  graph : Segment
  graph_continuous : Continuous graph.path
  vertical : ∀ t, (graph.path t).im = t
  center_interior : (A.path u).im ∈ Ioo graph.lo graph.hi
  center_eq : graph.path (A.path u).im = A.path u
  endpoints : graph.path graph.lo = A.path left ∧ graph.path graph.hi = A.path right
  trace : graph.trace = A.path '' Icc left right
  circulation : ∀ z ∉ A.path '' Icc left right,
    graph.circulation z = ∫ t in left..right, A.rate t / (A.path t - z)
  inverse : ℝ → ℝ
  inverse_at_center : inverse (A.path u).im = u
  inverse_speed : ℝ
  speed_positive : 0 < inverse_speed
  inverse_derivative : HasDerivAt inverse inverse_speed (A.path u).im
  local_agreement : graph.path =ᶠ[𝓝 (A.path u).im] A.path ∘ inverse

/-- Positive vertical velocity of an actual moving piece produces its local increasing
vertical graph. The normalized piece retains the true oriented winding, so different
regular hits can use the same initial loop orientation. -/
theorem exists_vertical_piece_of_positive_velocity (A : Segment) {u : ℝ}
    (hu : u ∈ Ioo A.lo A.hi) (hPos : 0 < (A.rate u).im) : Nonempty (VerticalPiece A u) := by
  let F := fun t ↦ (A.path t).im
  let v := (A.rate u).im
  let c := F u
  have hF : ContDiffAt ℝ 1 F u := (height_contDiffOn A).contDiffAt (Ioo_mem_nhds hu.1 hu.2)
  have hFu : HasDerivAt F v u := Complex.imCLM.hasFDerivAt.comp_hasDerivAt u (A.diff u hu)
  let U := Units.mk0 v hPos.ne'
  let D := ContinuousLinearEquiv.unitsEquivAut ℝ U
  have heD : HasFDerivAt F (D : ℝ →L[ℝ] ℝ) u := by
    exact hFu.hasFDerivAt
  let e := hF.toOpenPartialHomeomorph F heD one_ne_zero
  let θ := e.symm
  have hSrc : u ∈ e.source := hF.mem_toOpenPartialHomeomorph_source heD one_ne_zero
  have hC : c ∈ e.target := e.map_source hSrc
  have hθc : θ c = u := e.left_inv hSrc
  have hθ : ContDiffAt ℝ 1 θ c := hF.to_localInverse heD one_ne_zero
  have hDiff : HasDerivAt θ (deriv θ c) c := (hθ.differentiableAt one_ne_zero).hasDerivAt
  have hInv : ∀ᶠ t in 𝓝 c, F (θ t) = t := by
    filter_upwards [e.open_target.mem_nhds hC] with t ht
    exact e.right_inv ht
  have hPosθ : 0 < deriv θ c := by
    have hf : HasDerivAt F v (θ c) := by rw [hθc]; exact hFu
    have hComp := hf.comp c hDiff
    have hOne : HasDerivAt (F ∘ θ) 1 c := (hasDerivAt_id c).congr_of_eventuallyEq hInv
    have heq := hComp.unique hOne
    by_contra! he
    have hp := mul_nonpos_of_nonneg_of_nonpos hPos.le he
    linarith only [heq, hp]
  have hθAt : ∀ᶠ t in 𝓝 c, ContDiffAt ℝ 1 θ t := hθ.eventually (by simp)
  have hθRight : ∀ᶠ t in 𝓝 c, θ t ∈ Ioo A.lo A.hi := by
    have hMem : θ c ∈ Ioo A.lo A.hi := hθc.symm ▸ hu
    exact hθ.continuousAt.eventually (isOpen_Ioo.mem_nhds hMem)
  have hθPositive : ∀ᶠ t in 𝓝 c, 0 < deriv θ t :=
    (deriv_continuousAt_of_C1 hθ).eventually (isOpen_Ioi.mem_nhds hPosθ)
  obtain ⟨ε, hε, hBall⟩ := Metric.mem_nhds_iff.mp (hθAt.and (hθRight.and (hθPositive.and hInv)))
  let l := c - ε / 2
  let r := c + ε / 2
  have hl : l < c := by dsimp [l]; linarith only [hε]
  have hr : c < r := by dsimp [r]; linarith only [hε]
  have hLR : l < r := hl.trans hr
  have hBox : Icc l r ⊆ Metric.ball c ε := by
    intro t ht
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    change c - ε / 2 ≤ t ∧ t ≤ c + ε / 2 at ht
    exact ⟨by linarith only [ht.1, hε], by linarith only [ht.2, hε]⟩
  have hSmooth (t : ℝ) (ht : t ∈ Icc l r) : ContDiffAt ℝ 1 θ t := (hBall (hBox ht)).1
  have hθCont : ContinuousOn θ (Icc l r) := fun t ht ↦ (hSmooth t ht).continuousAt.continuousWithinAt
  have hDerCont : ContinuousOn (deriv θ) (Icc l r) := fun t ht ↦
    (deriv_continuousAt_of_C1 (hSmooth t ht)).continuousWithinAt
  have hDer (t : ℝ) (ht : t ∈ Ioo l r) : HasDerivAt θ (deriv θ t) t :=
    ((hSmooth t (Ioo_subset_Icc_self ht)).differentiableAt one_ne_zero).hasDerivAt
  have hMono : StrictMonoOn θ (Icc l r) := strictMonoOn_of_deriv_pos (convex_Icc _ _) hθCont (by
    rw [interior_Icc]
    exact fun t ht ↦ (hBall (hBox (Ioo_subset_Icc_self ht))).2.2.1)
  have hl' : l ∈ Icc l r := ⟨le_rfl, hLR.le⟩
  have hr' : r ∈ Icc l r := ⟨hLR.le, le_rfl⟩
  have hc' : c ∈ Icc l r := ⟨hl.le, hr.le⟩
  let a := θ l
  let b := θ r
  have haU : a < u := by rw [← hθc]; exact hMono hl' hc' hl
  have hbU : u < b := by rw [← hθc]; exact hMono hc' hr' hr
  have ha : A.lo < a := (hBall (hBox hl')).2.1.1
  have hb : b < A.hi := (hBall (hBox hr')).2.1.2
  let S := restrictSegment A ha.le hb.le (haU.trans hbU)
  have hMap : MapsTo θ (Icc l r) (Icc S.lo S.hi) := fun t ht ↦
    ⟨hMono.monotoneOn hl' ht ht.1, hMono.monotoneOn ht hr' ht.2⟩
  have hInt : MapsTo θ (Ioo l r) (Ioo S.lo S.hi) := fun t ht ↦
    ⟨hMono hl' (Ioo_subset_Icc_self ht) ht.1, hMono (Ioo_subset_Icc_self ht) hr' ht.2⟩
  let R := reparametrizedSegment S hLR hθCont hDerCont hDer hMap hInt
  have hRTrace := reparametrization_preserves_trace_and_circulation S hLR hθCont hDerCont hDer hMap hInt rfl rfl
  let clamp := fun t : ℝ ↦ (projIcc l r hLR.le t : ℝ)
  let P := fun t : ℝ ↦ pointAt t (R.path (clamp t)).re
  have hClamp : Continuous clamp := continuous_subtype_val.comp continuous_projIcc
  have hP : Continuous P := by
    have hLine : Continuous (R.path ∘ clamp) := R.continuous.comp_continuous hClamp
      (fun t ↦ (projIcc l r hLR.le t).2)
    exact (Complex.continuous_ofReal.comp (Complex.continuous_re.comp hLine)).add
      (Complex.continuous_ofReal.mul continuous_const)
  have hPEq : EqOn P R.path (Icc l r) := by
    intro t ht
    have hClampEq : clamp t = t := by dsimp [clamp]; rw [projIcc_of_mem hLR.le ht]
    apply Complex.ext
    · change (pointAt t (R.path (clamp t)).re).re = (R.path t).re
      rw [pointAt_re, hClampEq]
    · change (pointAt t (R.path (clamp t)).re).im = F (θ t)
      rw [pointAt_im, (hBall (hBox ht)).2.2.2]
  let G : Segment := ⟨l, r, hLR, P, R.rate, hP.continuousOn, R.rate_continuous,
    fun t ht ↦ (R.diff t ht).congr_of_eventuallyEq
      (Filter.mem_of_superset (Icc_mem_nhds ht.1 ht.2) fun q hq ↦ hPEq hq)⟩
  have hGT : G.trace = A.path '' Icc a b := by
    change P '' Icc l r = _
    rw [hPEq.image_eq]
    exact hRTrace.2.2.1
  have hGC (z : ℂ) (hz : z ∉ A.path '' Icc a b) :
      G.circulation z = ∫ t in a..b, A.rate t / (A.path t - z) := by
    calc
      G.circulation z = R.circulation z := by
        unfold Segment.circulation
        change (∫ t in l..r, R.rate t / (P t - z)) = ∫ t in l..r, R.rate t / (R.path t - z)
        apply integral_congr
        intro t ht
        rw [uIcc_of_le hLR.le] at ht
        change R.rate t / (P t - z) = R.rate t / (R.path t - z)
        rw [hPEq ht]
      _ = S.circulation z := hRTrace.2.2.2 z hz
      _ = _ := rfl
  have hPcenter : G.path c = A.path u := by
    change P c = _
    rw [hPEq hc']
    change A.path (θ c) = A.path u
    rw [hθc]
  have hGerm : G.path =ᶠ[𝓝 c] A.path ∘ θ :=
    Filter.mem_of_superset (Icc_mem_nhds hl hr) fun t ht ↦ hPEq ht
  have hEnds : G.path G.lo = A.path a ∧ G.path G.hi = A.path b :=
    ⟨hPEq hl', hPEq hr'⟩
  refine ⟨⟨a, b, ⟨ha, haU, hbU, hb⟩, G, hP, (fun t ↦ pointAt_im _ _), ⟨hl, hr⟩,
    hPcenter, hEnds, hGT, hGC, θ, hθc, deriv θ c, hPosθ, hDiff, hGerm⟩⟩

end
end CriticalEuler.VerticalGraphNormalization

#print axioms CriticalEuler.VerticalGraphNormalization.exists_vertical_piece_of_positive_velocity
