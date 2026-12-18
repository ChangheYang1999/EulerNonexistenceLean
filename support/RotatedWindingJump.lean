import SimpleContourNormalization
import WindingTransversality

/-! A positive physical orbit crossing gives the same winding jump in every oriented
area coordinate system. Multiplication by a nonzero complex number cancels exactly
in the winding integral. -/

open Set Filter Topology intervalIntegral

namespace CriticalEuler.RotatedWindingJump

open Flow CapWinding WindingDomain WindingTransversality SimpleContourNormalization

noncomputable section

def multiplySegment (μ : ℂ) (A : Segment) : Segment where
  lo := A.lo
  hi := A.hi
  strict := A.strict
  path := fun t ↦ μ * A.path t
  rate := fun t ↦ μ * A.rate t
  continuous := continuousOn_const.mul A.continuous
  rate_continuous := continuousOn_const.mul A.rate_continuous
  diff := fun t ht ↦ (ContinuousLinearMap.mul ℝ ℂ μ).hasFDerivAt.comp_hasDerivAt t (A.diff t ht)

def multiplyClosedPair (μ : ℂ) (J : ClosedPair) : ClosedPair where
  first := multiplySegment μ J.first
  second := multiplySegment μ J.second
  join := congrArg (μ * ·) J.join
  close := congrArg (μ * ·) J.close

theorem multiplySegment_trace (μ : ℂ) (A : Segment) :
    (multiplySegment μ A).trace = (μ * ·) '' A.trace := by
  unfold Segment.trace multiplySegment
  exact (Set.image_image (μ * ·) A.path (Icc A.lo A.hi)).symm

theorem multiplyClosedPair_trace (μ : ℂ) (J : ClosedPair) :
    (multiplyClosedPair μ J).trace = (μ * ·) '' J.trace := by
  simp only [ClosedPair.trace, multiplyClosedPair, multiplySegment_trace, image_union]

theorem multiplySegment_circulation {μ : ℂ} (hμ : μ ≠ 0) (A : Segment) (z : ℂ) :
    (multiplySegment μ A).circulation (μ * z) = A.circulation z := by
  apply integral_congr
  intro t _
  change (μ * A.rate t) / (μ * A.path t - μ * z) = _
  rw [← mul_sub, mul_div_mul_left _ _ hμ]

/-- Multiplying physical coordinates by any nonzero complex scalar leaves the actual
oriented contour circulation unchanged at the corresponding center. -/
theorem multiplyClosedPair_circulation {μ : ℂ} (hμ : μ ≠ 0) (J : ClosedPair) (z : ℂ) :
    (multiplyClosedPair μ J).circulation (μ * z) = J.circulation z := by
  exact congrArg₂ (· + ·) (multiplySegment_circulation hμ J.first z)
    (multiplySegment_circulation hμ J.second z)

def planeMultiplication (μ : ℂ) : End :=
  Complex.equivRealProdCLM.toContinuousLinearMap.comp
    ((ContinuousLinearMap.mul ℝ ℂ μ).comp toComplex.toContinuousLinearMap)

theorem planeMultiplication_apply (μ : ℂ) (p : Plane) :
    planeMultiplication μ p = (μ.re * p.1 - μ.im * p.2, μ.re * p.2 + μ.im * p.1) := by
  change Complex.equivRealProdCLM (μ * toComplex p) = _
  apply Prod.ext
  · simp [Complex.equivRealProdCLM_apply, Complex.equivRealProdCLM_symm_apply, Complex.mul_re]
  · simp [Complex.equivRealProdCLM_apply, Complex.equivRealProdCLM_symm_apply, Complex.mul_im, add_comm]

theorem planeMultiplication_det (μ : ℂ) :
    (planeMultiplication μ).det = μ.re ^ 2 + μ.im ^ 2 := by
  rw [determinant_entries, planeMultiplication_apply, planeMultiplication_apply]
  simp [xBasis, zBasis]
  ring

/-- A unique physically forward crossing gives a positive jump without an assumption about
the direction of its tangent in the ambient area coordinates. -/
theorem positive_jump_of_unique_second_visit
    (J : ClosedPair) (e : Plane → Plane) {y u : ℝ} {D : End} {speed : ℝ}
    (hu : u ∈ Ioo J.second.lo J.second.hi)
    (hAway : J.second.path u ∉ J.first.trace)
    (hOnce : ∀ t ∈ Icc J.second.lo J.second.hi, J.second.path t = J.second.path u → t = u)
    (hD : HasFDerivAt e D (0, y)) (hDet : 0 < D.det) (hSpeed : 0 < speed)
    (hMoving : D xBasis = speed • Complex.equivRealProdCLM (J.second.rate u))
    (hHit : toComplex (e (0, y)) = J.second.path u) :
    HasPositiveJump J e y := by
  let w := J.second.rate u
  have hw : w ≠ 0 := by
    intro h0
    have he : D xBasis = 0 := by
      rw [hMoving, show J.second.rate u = 0 from h0, map_zero, smul_zero]
    rw [determinant_entries, he] at hDet
    simp at hDet
  let μ : ℂ := (w.im : ℂ) + (w.re : ℂ) * Complex.I
  have hμre : μ.re = w.im := by simp [μ, Complex.mul_re]
  have hμim : μ.im = w.re := by simp [μ, Complex.mul_im]
  have hSum : 0 < w.re ^ 2 + w.im ^ 2 := by
    by_contra! h
    have hr : w.re = 0 := by nlinarith only [h, sq_nonneg w.im]
    have hi : w.im = 0 := by nlinarith only [h, sq_nonneg w.re]
    exact hw (Complex.ext (by simpa using hr) (by simpa using hi))
  have hμ : μ ≠ 0 := by
    intro h
    have h₁ := hμre
    have h₂ := hμim
    rw [h, Complex.zero_re] at h₁
    rw [h, Complex.zero_im] at h₂
    linarith only [hSum, (show w.re ^ 2 + w.im ^ 2 = 0 by rw [← h₁, ← h₂]; norm_num)]
  let R := planeMultiplication μ
  let G := multiplyClosedPair μ J
  let e' := R ∘ e
  let D' := R.comp D
  have hD' : HasFDerivAt e' D' (0, y) := R.hasFDerivAt.comp (0, y) hD
  have hDetR : 0 < R.det := by
    change 0 < (planeMultiplication μ).det
    rw [planeMultiplication_det, hμre, hμim, add_comm]
    exact hSum
  have hDet' : 0 < D'.det := by
    change 0 < (R.comp D).det
    rw [show (R.comp D).det = R.det * D.det from LinearMap.det_comp _ _]
    exact mul_pos hDetR hDet
  have hHit' : toComplex (e' (0, y)) = G.second.path u := by
    change toComplex (Complex.equivRealProdCLM (μ * toComplex (e (0, y)))) = μ * J.second.path u
    simp only [ContinuousLinearEquiv.symm_apply_apply, hHit]
  have hRate : 0 < (G.second.rate u).im := by
    change 0 < (μ * w).im
    rw [Complex.mul_im, hμre, hμim]
    nlinarith only [hSum]
  have hMove' : D' xBasis = speed • Complex.equivRealProdCLM (G.second.rate u) := by
    change R (D xBasis) = _
    rw [hMoving, map_smul]
    congr 1
  have hAway' : G.second.path u ∉ G.first.trace := by
    change μ * J.second.path u ∉ (multiplySegment μ J.first).trace
    rw [multiplySegment_trace]
    rintro ⟨x, hx, he⟩
    exact hAway ((mul_left_cancel₀ hμ he) ▸ hx)
  have hOnce' (t : ℝ) (ht : t ∈ Icc G.second.lo G.second.hi)
      (he : G.second.path t = G.second.path u) : t = u :=
    hOnce t ht (mul_left_cancel₀ hμ he)
  obtain ⟨N⟩ := moving_graph_of_unique_positive_second_visit G e' hu hAway' hOnce'
    hRate hD' hDet' hSpeed hMove' hHit'
  obtain ⟨ε, hε, hLocal⟩ := LocalWindingJump.circulation_jump_along_oriented_box_transversal
    N.localLoop N.graph_continuous N.vertical N.height_interior N.return_away N.derivative
    N.determinant_pos N.speed_pos N.moving N.hit
  refine ⟨ε, hε, ?_⟩
  intro s hs
  obtain ⟨hl, hr, he⟩ := hLocal s hs
  rw [N.same_trace] at hl hr
  rw [N.same_circulation _ hl, N.same_circulation _ hr] at he
  have hRot (z : ℝ) : toComplex (e' (0, z)) = μ * toComplex (e (0, z)) :=
    Complex.equivRealProdCLM.symm_apply_apply _
  rw [hRot, hRot, multiplyClosedPair_circulation hμ J, multiplyClosedPair_circulation hμ J] at he
  rw [hRot, multiplyClosedPair_trace] at hl hr
  refine ⟨fun h ↦ hl (mem_image_of_mem _ h), fun h ↦ hr (mem_image_of_mem _ h), ?_⟩
  have hIm := congrArg Complex.im he
  simp only [Complex.sub_im, Complex.neg_im, Complex.mul_im, Complex.ofReal_re,
    Complex.I_im, mul_one, Complex.ofReal_im, Complex.I_re, zero_mul, add_zero] at hIm
  linarith only [hIm, Real.pi_pos]

end
end CriticalEuler.RotatedWindingJump

#print axioms CriticalEuler.RotatedWindingJump.multiplyClosedPair_circulation
#print axioms CriticalEuler.RotatedWindingJump.planeMultiplication_det
#print axioms CriticalEuler.RotatedWindingJump.positive_jump_of_unique_second_visit
