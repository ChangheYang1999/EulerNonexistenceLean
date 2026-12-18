import PDEAnalyticClosure

/-! The stronger pointwise analytic correction bound supplies the quantitative PDE input. -/

open Set MeasureTheory
open scoped ContDiff BigOperators

namespace CriticalEuler.CorrectionPDEBound

open EllipticEnergy InteriorElliptic RectangleAlgebra RectangleNorms AnalyticClosure

private theorem D_contDiffAt {n : ℕ} (i : Bool) {f : Scalar} {x : Plane}
    (hf : ContDiffAt ℝ ((n : WithTop ℕ∞) + 1) f x) : ContDiffAt ℝ n (D i f) x := by
  cases i <;> exact (hf.fderiv_right le_rfl).clm_apply contDiffAt_const

private theorem jet_continuousAt (j : JetIndex) {f : Scalar} {x : Plane}
    (hf : ContDiffAt ℝ 2 f x) : ContinuousAt (jet j f) x := by
  rcases j with _ | j
  · exact hf.continuousAt
  · rcases j with i | ⟨i,k⟩
    · exact (D_contDiffAt (n := 1) i hf).continuousAt
    · exact (D_contDiffAt (n := 0) i (D_contDiffAt (n := 1) k hf)).continuousAt

/-- The exact rectangle H² norm is bounded by the supremum of its classical jets. -/
theorem rectangle_H2_of_pointwise_jet_bound {l r : Plane} {f : Scalar} {A : ℝ}
    (hA : 0 ≤ A) (hf : ClassicalH2 l r f)
    (hBound : ∀ x ∈ Icc l r, ∀ j : JetIndex, |jet j f x| ≤ A) :
    H2 l r f ≤ Real.sqrt (7 * volume.real (Icc l r)) * A := by
  let g := fun p => ∑ J : JetIndex, jet J f p ^ 2
  have hgc : ContinuousOn g (Icc l r) := by
    apply continuousOn_finset_sum
    intro j _
    exact fun p hp => ((jet_continuousAt j (hf p hp)).pow 2).continuousWithinAt
  have hLe (p : Plane) (hp : p ∈ Icc l r) : g p ≤ (7 : ℝ) * A ^ 2 := by
    calc
      _ ≤ ∑ _j : JetIndex, A ^ 2 := Finset.sum_le_sum fun j _ => by
        have hh := pow_le_pow_left₀ (abs_nonneg _) (hBound p hp j) 2
        simpa only [sq_abs] using hh
      _ = _ := by simp [nsmul_eq_mul, JetIndex]
  have hInt : ∫ p in Icc l r, g p ≤ (7 : ℝ) * volume.real (Icc l r) * A ^ 2 := by
    have hi := integral_mono_ae (hgc.integrableOn_compact (μ := volume) isCompact_Icc)
      ((continuousOn_const : ContinuousOn (fun _ : Plane => (7 : ℝ) * A ^ 2) (Icc l r)).integrableOn_compact (μ := volume)
        isCompact_Icc) ((ae_restrict_mem measurableSet_Icc).mono hLe)
    rw [setIntegral_const, smul_eq_mul] at hi
    exact hi.trans_eq (by ring)
  change Real.sqrt (∫ p in Icc l r, g p) ≤ _
  exact (Real.sqrt_le_sqrt hInt).trans_eq (by rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hA])

/-- A C³ pointwise factorial bound becomes exactly the analytic correction factor
in the normalized recurrence, uniformly for all positive insets. -/
theorem normalized_correction_bound_of_C3_factorial {l r : Plane} {σ₀ C : ℝ} {f : Scalar}
    (hC : 0 ≤ C)
    (hReg : ∀ n, ClassicalH3 l r (rawNormal n f))
    (hJet : ∀ n, ∀ p ∈ Icc l r, ∀ (k : Bool) (J : JetIndex),
      |jet J (D k (rawNormal n f)) p| ≤ C ^ (n + 1) * n.factorial) :
    ∀ σ ∈ Ioc 0 σ₀, ∀ n (k : Bool),
      H2 (lowerInset l σ) (upperInset r σ) (D k (TransverseRecurrence.normalJet σ n f)) ≤
        (Real.sqrt (7 * volume.real (Icc l r)) * C) * (C * σ₀) ^ n := by
  intro σ hσ n k
  let B := Real.sqrt (7 * volume.real (Icc l r))
  let U := lowerInset l σ
  let V := upperInset r σ
  let w := D k (rawNormal n f)
  have hSub : Icc U V ⊆ Icc l r := slab_subset hσ.1.le
  have hReg' : ClassicalH2 U V w := fun p hp => D_contDiffAt (n := 2) k (hReg n p (hSub hp))
  have hU : volume.real (Icc U V) ≤ volume.real (Icc l r) :=
    measureReal_mono hSub (isCompact_Icc.measure_lt_top.ne)
  have hBase := rectangle_H2_of_pointwise_jet_bound (l := U) (r := V)
    (A := C ^ (n + 1) * n.factorial) (by positivity) hReg' (fun p hp J => hJet n p (hSub hp) k J)
  have hLocal : H2 U V w ≤ B * (C ^ (n + 1) * n.factorial) :=
    hBase.trans (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hU (by norm_num)))
      (by positivity))
  have hWeight : 0 ≤ weightFactor σ n :=
    div_nonneg (pow_nonneg hσ.1.le n) (by positivity)
  rw [weighted_eq, D_const_mul, H2_const_mul, abs_of_nonneg hWeight]
  change weightFactor σ n * H2 U V w ≤ _
  refine (mul_le_mul_of_nonneg_left hLocal hWeight).trans ?_
  have hfac : (n.factorial : ℝ) ≠ 0 := by positivity
  calc
    _ = B * C * (C * σ) ^ n := by unfold weightFactor; rw [mul_pow, pow_succ C]; field_simp
    _ ≤ _ := by
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (mul_nonneg hC hσ.1.le)
        (mul_le_mul_of_nonneg_left hσ.2 hC) n) (by positivity)

end CriticalEuler.CorrectionPDEBound

#print axioms CriticalEuler.CorrectionPDEBound.rectangle_H2_of_pointwise_jet_bound
#print axioms CriticalEuler.CorrectionPDEBound.normalized_correction_bound_of_C3_factorial
