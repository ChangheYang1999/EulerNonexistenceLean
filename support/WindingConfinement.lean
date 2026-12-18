import WindingDomain

/-! Confine nonzero winding to the compact physical parabolic strip of its contour. -/

open Set Filter Topology MeasureTheory

namespace CriticalEuler.WindingConfinement

open CapWinding CapGeometry WindingDomain

/-- A closed truncated off-axis half-disk in area coordinates. -/
def parabolicStrip (c d : ℝ) : Set Plane := {p | c ≤ p.1 ∧ 2 * p.1 + p.2 ^ 2 ≤ d}

theorem parabolicStrip_isCompact (c d : ℝ) : IsCompact (parabolicStrip c d) := by
  have hClosed : IsClosed (parabolicStrip c d) :=
    (isClosed_le continuous_const continuous_fst).inter
      (isClosed_le ((continuous_const.mul continuous_fst).add (continuous_snd.pow 2))
        continuous_const)
  let R := Real.sqrt (max 0 (d - 2 * c))
  refine ((isCompact_Icc (a := c) (b := d / 2)).prod (isCompact_Icc (a := -R) (b := R))).of_isClosed_subset hClosed ?_
  intro x hx
  have hX : x.1 ≤ d / 2 := by nlinarith only [hx.2, sq_nonneg x.2]
  have hR₀ : 0 ≤ R := Real.sqrt_nonneg _
  have hR₂ : R ^ 2 = max 0 (d - 2 * c) := Real.sq_sqrt (le_max_left _ _)
  have hZ : x.2 ^ 2 ≤ R ^ 2 := by
    rw [hR₂]
    exact (show x.2 ^ 2 ≤ d - 2 * c by linarith only [hx.1, hx.2]).trans (le_max_right _ _)
  exact ⟨⟨hx.1, hX⟩, abs_le_of_sq_le_sq' hZ hR₀⟩

private theorem ray_has_zero_winding (J : ClosedPair) {p : Plane} {I : Set ℝ}
    (hI : IsPreconnected I) (hp : p.1 ∈ I)
    (hAway : ∀ x ∈ I, toComplex (x, p.2) ∉ J.trace)
    (hFar : ∀ R : ℝ, ∃ x ∈ I, R < |x|) :
    J.circulation (toComplex p) = 0 := by
  let W := fun x : ℝ ↦ toComplex (x, p.2)
  have hC : Continuous W := toComplex.continuous.comp (continuous_id.prodMk continuous_const)
  have hPre := hI.image W hC.continuousOn
  have hOff : W '' I ⊆ J.traceᶜ := by
    rintro _ ⟨x, hx, rfl⟩
    exact hAway x hx
  obtain ⟨R, hR, hBound⟩ := (trace_isCompact J).isBounded.exists_pos_norm_le
  obtain ⟨x, hx, hAbs⟩ := hFar R
  have hRe : |x| ≤ ‖W x‖ := by
    simpa [W, Complex.equivRealProdCLM_symm_apply] using Complex.abs_re_le_norm (W x)
  have hLarge : R < ‖W x‖ := hAbs.trans_le hRe
  have h0 := J.circulation_eq_zero_of_large_center
    (norm_pos_iff.mp (hR.trans hLarge)) (fun z hz ↦ (hBound z hz).trans_lt hLarge)
  have hConst := LocalWindingJump.constant_on_preconnected_away J hPre hOff
    (mem_image_of_mem W hp) (mem_image_of_mem W hx)
  exact hConst.trans h0

/-- Two explicit horizontal escaping rays show that the winding domain stays between
the contour's smallest radial coordinate and largest parabolic radius. -/
theorem windingRegion_subset_parabolicStrip (J : ClosedPair) {c d : ℝ}
    (hJ : toComplex ⁻¹' J.trace ⊆ parabolicStrip c d) :
    windingRegion J ⊆ parabolicStrip c d := by
  intro p hp
  by_contra h
  by_cases hLow : p.1 < c
  · apply hp.2
    apply ray_has_zero_winding J isPreconnected_Iic (I := Iic p.1) (show p.1 ∈ Iic p.1 by simp)
    · intro x hx he
      exact (not_le_of_gt (hx.trans_lt hLow)) (hJ he).1
    · intro R
      let x := min p.1 (-R - 1)
      have hX : x ≤ -R - 1 := min_le_right _ _
      refine ⟨x, (show x ≤ p.1 from min_le_left _ _), ?_⟩
      have hN := neg_le_abs x
      linarith only [hN, hX]
  · have hHigh : d < 2 * p.1 + p.2 ^ 2 := by
      by_contra! h'
      exact h ⟨le_of_not_gt hLow, h'⟩
    apply hp.2
    apply ray_has_zero_winding J isPreconnected_Ici (I := Ici p.1) (show p.1 ∈ Ici p.1 by simp)
    · intro x hx he
      have hx' : p.1 ≤ x := hx
      have h₂ := (hJ he).2
      change 2 * x + p.2 ^ 2 ≤ d at h₂
      linarith only [hHigh, hx', h₂]
    · intro R
      let x := max p.1 (R + 1)
      have hX : R + 1 ≤ x := le_max_right _ _
      refine ⟨x, (show p.1 ≤ x from le_max_left _ _), ?_⟩
      have hN := le_abs_self x
      linarith only [hN, hX]

end CriticalEuler.WindingConfinement

#print axioms CriticalEuler.WindingConfinement.parabolicStrip_isCompact
#print axioms CriticalEuler.WindingConfinement.windingRegion_subset_parabolicStrip
