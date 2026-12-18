import OrientedSegmentAssembly
import VerticalGraphNormalization
import FlowBoxOrientation

/-! Derive the moving graph data directly from a unique positively oriented contour visit. -/

open Set Filter Topology

namespace CriticalEuler.SimpleContourNormalization

open CapWinding OrientedSegmentOps OrientedSegmentAssembly VerticalGraphNormalization
open FlowBoxOrientation

noncomputable section

/-- A unique visit of the closed contour to the center of a normalized subarc leaves the
joined return piece away from the crossing, with the full contour circulation unchanged. -/
theorem normalize_closed_pair_with_return_away (J : ClosedPair) {u : ℝ}
    (V : VerticalPiece J.second u)
    (hFirst : J.second.path u ∉ J.first.trace)
    (hOnce : ∀ t ∈ Icc J.second.lo J.second.hi, J.second.path t = J.second.path u → t = u) :
    ∃ K : ClosedPair, K.second = V.graph ∧ K.trace = J.trace ∧
      J.second.path u ∉ K.first.trace ∧ ∀ z ∉ J.trace, K.circulation z = J.circulation z := by
  have hL : V.left ∈ Ioo J.second.lo J.second.hi :=
    ⟨V.original_interval.1, V.original_interval.2.1.trans
      (V.original_interval.2.2.1.trans V.original_interval.2.2.2)⟩
  have hR : V.right ∈ Ioo V.left J.second.hi :=
    ⟨V.original_interval.2.1.trans V.original_interval.2.2.1,
      V.original_interval.2.2.2⟩
  let L := restrictSegment J.second le_rfl hL.2.le hL.1
  let T := restrictSegment J.second hL.1.le le_rfl hL.2
  let C := restrictSegment T le_rfl hR.2.le hR.1
  let R := restrictSegment T hR.1.le le_rfl hR.2
  obtain ⟨hLT, hLTC⟩ := split_segment_preserves_trace_and_circulation J.second hL
  obtain ⟨hCR, hCRC⟩ := split_segment_preserves_trace_and_circulation T hR
  change L.trace ∪ T.trace = J.second.trace at hLT
  change ∀ z ∉ J.second.trace, L.circulation z + T.circulation z = J.second.circulation z at hLTC
  change C.trace ∪ R.trace = T.trace at hCR
  change ∀ z ∉ T.trace, C.circulation z + R.circulation z = T.circulation z at hCRC
  have hCT : V.graph.trace = C.trace := V.trace
  have hCE (z : ℂ) (hz : z ∉ C.trace) : V.graph.circulation z = C.circulation z :=
    V.circulation z hz
  have hRFirst : R.path R.hi = J.first.path J.first.lo := J.close
  obtain ⟨D, hD₀, hD₁, hDT, hDC⟩ :=
    join_segments_preserves_trace_and_circulation R J.first hRFirst
  have hDL : D.path D.hi = L.path L.lo := hD₁.trans J.join
  obtain ⟨E, hE₀, hE₁, hET, hEC⟩ := join_segments_preserves_trace_and_circulation D L hDL
  have hJoin : E.path E.hi = V.graph.path V.graph.lo := hE₁.trans V.endpoints.1.symm
  have hClose : V.graph.path V.graph.hi = E.path E.lo :=
    V.endpoints.2.trans (hE₀.trans hD₀).symm
  let K : ClosedPair := ⟨E, V.graph, hJoin, hClose⟩
  refine ⟨K, rfl, ?_, ?_, ?_⟩
  · change E.trace ∪ V.graph.trace = J.first.trace ∪ J.second.trace
    rw [hET, hDT, hCT, ← hLT, ← hCR]
    ext z
    simp only [mem_union]
    tauto
  · change J.second.path u ∉ E.trace
    rw [hET, hDT]
    rintro ((hRHit | hFHit) | hLHit)
    · obtain ⟨t, ht, he⟩ := hRHit
      have ht' : t ∈ Icc J.second.lo J.second.hi := ⟨hL.1.le.trans (hR.1.le.trans ht.1), ht.2⟩
      exact (V.original_interval.2.2.1.not_ge) (hOnce t ht' he ▸ ht.1)
    · exact hFirst hFHit
    · obtain ⟨t, ht, he⟩ := hLHit
      have ht' : t ∈ Icc J.second.lo J.second.hi := ⟨ht.1, ht.2.trans hL.2.le⟩
      exact (V.original_interval.2.1.not_ge) (hOnce t ht' he ▸ ht.2)
  · intro z hz
    have hOffFirst : z ∉ J.first.trace := fun h ↦ hz (Or.inl h)
    have hOffSecond : z ∉ J.second.trace := fun h ↦ hz (Or.inr h)
    have hOffL : z ∉ L.trace := fun h ↦ hOffSecond (hLT ▸ (Or.inl h : z ∈ L.trace ∪ T.trace))
    have hOffT : z ∉ T.trace := fun h ↦ hOffSecond (hLT ▸ (Or.inr h : z ∈ L.trace ∪ T.trace))
    have hOffC : z ∉ C.trace := fun h ↦ hOffT (hCR ▸ (Or.inl h : z ∈ C.trace ∪ R.trace))
    have hOffR : z ∉ R.trace := fun h ↦ hOffT (hCR ▸ (Or.inr h : z ∈ C.trace ∪ R.trace))
    have hOffD : z ∉ D.trace := by rw [hDT]; exact fun h ↦ h.elim hOffR hOffFirst
    change E.circulation z + V.graph.circulation z = J.first.circulation z + J.second.circulation z
    rw [hEC z (fun h ↦ h.elim hOffD hOffL), hDC z (fun h ↦ h.elim hOffR hOffFirst),
      hCE z hOffC, ← hLTC z hOffSecond, ← hCRC z hOffT]
    abel

/-- At a unique visit with increasing vertical velocity, the actual contour itself supplies
its normalized graph, absent return, and tangent alignment for the winding jump. -/
theorem moving_graph_of_unique_positive_second_visit
    (J : ClosedPair) (e : Flow.Plane → Flow.Plane) {y u : ℝ} {D : Flow.End} {speed : ℝ}
    (hu : u ∈ Ioo J.second.lo J.second.hi)
    (hFirst : J.second.path u ∉ J.first.trace)
    (hOnce : ∀ t ∈ Icc J.second.lo J.second.hi, J.second.path t = J.second.path u → t = u)
    (hHeight : 0 < (J.second.rate u).im)
    (hDerivative : HasFDerivAt e D (0, y)) (hDet : 0 < D.det)
    (hSpeed : 0 < speed)
    (hMoving : D Flow.xBasis = speed • Complex.equivRealProdCLM (J.second.rate u))
    (hHit : Complex.equivRealProdCLM.symm (e (0, y)) = J.second.path u) :
    Nonempty (MovingGraphNormalization J e y) := by
  obtain ⟨V⟩ := exists_vertical_piece_of_positive_velocity J.second hu hHeight
  obtain ⟨K, hK, hTrace, hReturn, hCirc⟩ := normalize_closed_pair_with_return_away J V hFirst hOnce
  let m := (J.second.path u).im
  have hm : m ∈ Ioo V.graph.lo V.graph.hi := V.center_interior
  have hCompose : HasDerivAt (J.second.path ∘ V.inverse) (V.inverse_speed • J.second.rate u) m := by
    have h := J.second.diff u hu
    rw [← V.inverse_at_center] at h
    have hU : J.second.rate (V.inverse m) = J.second.rate u := congrArg J.second.rate V.inverse_at_center
    rw [hU] at h
    exact h.scomp m V.inverse_derivative
  have hRate : V.graph.rate m = V.inverse_speed • J.second.rate u :=
    (V.graph.diff m hm).unique (hCompose.congr_of_eventuallyEq V.local_agreement)
  have hIm : (V.graph.rate m).im = 1 := by
    have h := Complex.imCLM.hasFDerivAt.comp_hasDerivAt m (V.graph.diff m hm)
    change HasDerivAt (fun t ↦ (V.graph.path t).im) (V.graph.rate m).im m at h
    rw [show (fun t ↦ (V.graph.path t).im) = id from funext V.vertical] at h
    exact h.unique (hasDerivAt_id m)
  let k := speed / V.inverse_speed
  have hk : 0 < k := div_pos hSpeed V.speed_positive
  have hGraphMoving : D Flow.xBasis = k • ((V.graph.rate m).re, (1 : ℝ)) := by
    have hVec : Complex.equivRealProdCLM (V.graph.rate m) = ((V.graph.rate m).re, (1 : ℝ)) := by
      exact Prod.ext rfl hIm
    rw [← hVec, hRate, map_smul, smul_smul]
    have hKspeed : k * V.inverse_speed = speed := div_mul_cancel₀ _ V.speed_positive.ne'
    rw [hKspeed]
    exact hMoving
  refine ⟨⟨K, hTrace, hCirc, ?_, ?_, m, ?_, ?_, D, hDerivative, hDet, k, hk, ?_, ?_⟩⟩
  · rw [hK]; exact V.graph_continuous
  · rw [hK]; exact V.vertical
  · rwa [hK]
  · rw [hK, V.center_eq]; exact hReturn
  · rwa [hK]
  · rw [hK, V.center_eq]; exact hHit

/-- The local normalization works on either of the two actual oriented contour pieces. -/
theorem moving_graph_of_unique_positive_first_visit
    (J : ClosedPair) (e : Flow.Plane → Flow.Plane) {y u : ℝ} {D : Flow.End} {speed : ℝ}
    (hu : u ∈ Ioo J.first.lo J.first.hi)
    (hSecond : J.first.path u ∉ J.second.trace)
    (hOnce : ∀ t ∈ Icc J.first.lo J.first.hi, J.first.path t = J.first.path u → t = u)
    (hHeight : 0 < (J.first.rate u).im)
    (hDerivative : HasFDerivAt e D (0, y)) (hDet : 0 < D.det)
    (hSpeed : 0 < speed)
    (hMoving : D Flow.xBasis = speed • Complex.equivRealProdCLM (J.first.rate u))
    (hHit : Complex.equivRealProdCLM.symm (e (0, y)) = J.first.path u) :
    Nonempty (MovingGraphNormalization J e y) := by
  let J' : ClosedPair := ⟨J.second, J.first, J.close, J.join⟩
  have hSet : J'.trace = J.trace := union_comm _ _
  have hC (z : ℂ) : J'.circulation z = J.circulation z := add_comm _ _
  obtain ⟨M⟩ := moving_graph_of_unique_positive_second_visit J' e hu hSecond hOnce
    hHeight hDerivative hDet hSpeed hMoving hHit
  exact ⟨⟨M.localLoop, M.same_trace.trans hSet, fun z hz ↦ (M.same_circulation z (hSet.symm ▸ hz)).trans (hC z),
    M.graph_continuous, M.vertical, M.height, M.height_interior, M.return_away,
    M.chartDerivative, M.derivative, M.determinant_pos, M.speed, M.speed_pos, M.moving, M.hit⟩⟩

end
end CriticalEuler.SimpleContourNormalization

#print axioms CriticalEuler.SimpleContourNormalization.normalize_closed_pair_with_return_away
#print axioms CriticalEuler.SimpleContourNormalization.moving_graph_of_unique_positive_second_visit
#print axioms CriticalEuler.SimpleContourNormalization.moving_graph_of_unique_positive_first_visit
