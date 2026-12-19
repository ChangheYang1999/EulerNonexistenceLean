import PDEAnalyticClosure
import NormalGain

/-! The moving-inset characteristic estimates in the actual closed-rectangle Sobolev norms. -/

open Set Filter MeasureTheory
open scoped ENNReal BigOperators ContDiff

namespace CriticalEuler.CharacteristicGains

open EllipticEnergy InteriorElliptic RectangleAlgebra RectangleNorms AnalyticClosure
open TransverseRecurrence PDEAnalyticClosure
open EulerNonexistence.NormalPullback EulerNonexistence.NormalGain

noncomputable section

/-- The open moving rectangle and its closed Sobolev rectangle give the same measure. -/
theorem restrict_insetRectangle (b₀ left right σ : ℝ) :
    volume.restrict (insetRectangle b₀ left right σ) =
      volume.restrict (slab (-b₀, left) (b₀, right) σ) := by
  apply Measure.restrict_congr_set
  rw [slab, Icc_prod_eq, Measure.volume_eq_prod ℝ ℝ]
  exact Measure.set_prod_ae_eq Ioo_ae_eq_Icc Ioo_ae_eq_Icc

private theorem coord_smooth {n : ℕ} (i : Bool) {f : Scalar} {p : Plane}
    (h : ContDiffAt ℝ ((n : WithTop ℕ∞) + 1) f p) : ContDiffAt ℝ n (D i f) p := by
  cases i <;> exact (h.fderiv_right le_rfl).clm_apply contDiffAt_const

private theorem jet_smooth_one (J : JetIndex) {u : Scalar} {p : Plane}
    (hu : ContDiffAt ℝ 3 u p) : ContDiffAt ℝ 1 (jet J u) p := by
  rcases J with _ | (i | ⟨i,j⟩)
  · exact hu.of_le (by norm_num)
  · exact coord_smooth i (hu.of_le (by norm_num))
  · exact coord_smooth i (coord_smooth (n := 2) j hu)

private theorem continuousAt_gradientSquares {f g : Scalar} {p : Plane}
    (hf : ContDiffAt ℝ 1 f p) (hg : ContDiffAt ℝ 1 g p) :
    ContinuousAt (gradientSquares f g) p := by
  have h₁ := (coord_smooth (n := 0) false hf).continuousAt
  have h₂ := (coord_smooth (n := 0) true hf).continuousAt
  have h₃ := (coord_smooth (n := 0) false hg).continuousAt
  have h₄ := (coord_smooth (n := 0) true hg).continuousAt
  exact (((h₁.pow 2).add (h₂.pow 2)).add (h₃.pow 2)).add (h₄.pow 2)

private theorem H3Squares_continuousOn {l r : Plane} {u v : Scalar}
    (hu : ClassicalH3 l r u) (hv : ClassicalH3 l r v) :
    ContinuousOn (H3Squares u v) (Icc l r) := by
  apply ContinuousOn.add
  · intro p hp
    exact (((hu p hp).continuousAt.pow 2).add ((hv p hp).continuousAt.pow 2)).continuousWithinAt
  · exact continuousOn_finsetSum Finset.univ
      (f := fun J p => gradientSquares (jet J u) (jet J v) p) fun J _ p hp =>
      (continuousAt_gradientSquares (jet_smooth_one J (hu p hp))
        (jet_smooth_one J (hv p hp))).continuousWithinAt

private theorem H3Squares_nonneg (u v : Scalar) (p : Plane) : 0 ≤ H3Squares u v p := by
  apply add_nonneg
  · unfold pairSquares; positivity
  · exact Finset.sum_nonneg fun J _ => by unfold gradientSquares; positivity

private theorem ofReal_norm_toLp {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {f : X → ℝ} (hf : MemLp f 2 μ) :
    ENNReal.ofReal ‖hf.toLp f‖ = eLpNorm f 2 μ := by
  rw [Lp.norm_def, ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top (hf.toLp f)),
    eLpNorm_congr_ae hf.coeFn_toLp]

/-- The scalar envelope used under change of variables has precisely the pair's H³ norm. -/
theorem eLpNorm_sqrt_H3_eq {l r : Plane} {u v : Scalar}
    (hu : ClassicalH3 l r u) (hv : ClassicalH3 l r v) :
    eLpNorm (fun p => Real.sqrt (H3Squares u v p)) 2 (volume.restrict (Icc l r)) =
      ENNReal.ofReal (H3 l r u v) := by
  let f := fun p => Real.sqrt (H3Squares u v p)
  have hsq (p : Plane) : f p ^ 2 = H3Squares u v p := Real.sq_sqrt (H3Squares_nonneg u v p)
  have hcont := H3Squares_continuousOn hu hv
  have hf : MemLp f 2 (volume.restrict (Icc l r)) := by
    refine (memLp_two_iff_integrable_sq
      ((Real.continuous_sqrt.comp_continuousOn hcont).aestronglyMeasurable measurableSet_Icc)).2 ?_
    change Integrable (fun p => f p ^ 2) (volume.restrict (Icc l r))
    exact (hcont.integrableOn_compact (μ := volume) isCompact_Icc).congr_fun
      (fun p _ => (hsq p).symm) measurableSet_Icc
  have hnorm_sq : ‖hf.toLp f‖ ^ 2 = ∫ p in Icc l r, H3Squares u v p := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hf.coeFn_toLp] with p hp
    change (hf.toLp f) p * (hf.toLp f) p = H3Squares u v p
    rw [hp, ← sq, hsq]
  have hnorm : ‖hf.toLp f‖ = H3 l r u v := by
    rw [H3, ← hnorm_sq, Real.sqrt_sq (norm_nonneg _)]
  change eLpNorm f 2 _ = _
  rw [← ofReal_norm_toLp hf, hnorm]

/-- Each moving-inset source envelope is bounded by the actual normalized H³ supremum. -/
theorem weighted_eLpNorm_H3_raw_le_M {b₀ left right σ σ₀ : ℝ} {u v : Scalar} {n : ℕ}
    (hσ : σ ∈ Ioc 0 σ₀)
    (hu : ClassicalH3 (-b₀, left) (b₀, right) (rawNormal n u))
    (hv : ClassicalH3 (-b₀, left) (b₀, right) (rawNormal n v)) :
    ENNReal.ofReal (derivativeWeight σ n) *
        eLpNorm (fun p => Real.sqrt (H3Squares (rawNormal n u) (rawNormal n v) p)) 2
          (volume.restrict (insetRectangle b₀ left right σ)) ≤
      ENNReal.ofReal (M (-b₀, left) (b₀, right) σ₀ u v n) := by
  have hnonneg : 0 ≤ weightFactor σ n := by
    unfold weightFactor
    have := hσ.1
    positivity
  have hu' : ClassicalH3 (lowerInset (-b₀,left) σ) (upperInset (b₀,right) σ) (rawNormal n u) :=
    fun p hp => hu p (slab_subset hσ.1.le hp)
  have hv' : ClassicalH3 (lowerInset (-b₀,left) σ) (upperInset (b₀,right) σ) (rawNormal n v) :=
    fun p hp => hv p (slab_subset hσ.1.le hp)
  rw [restrict_insetRectangle, slab, eLpNorm_sqrt_H3_eq hu' hv']
  change ENNReal.ofReal (weightFactor σ n) * _ ≤ _
  rw [← ENNReal.ofReal_mul hnonneg]
  apply ENNReal.ofReal_le_ofReal
  have hscale :
      H3 (lowerInset (-b₀,left) σ) (upperInset (b₀,right) σ) (normalJet σ n u) (normalJet σ n v) =
        weightFactor σ n *
          H3 (lowerInset (-b₀,left) σ) (upperInset (b₀,right) σ) (rawNormal n u) (rawNormal n v) := by
    rw [weighted_eq σ n u, weighted_eq σ n v, H3_const_mul, abs_of_nonneg hnonneg]
  rw [← hscale]
  have h := H3_nonnegative (lowerInset (-b₀,left) σ) (upperInset (b₀,right) σ)
    (normalJet σ n u) (normalJet σ n v)
  exact (le_mul_of_one_le_left h (show (1 : ℝ) ≤ 3 by norm_num)).trans (le_M hσ hu hv)

/-- Seven ordered Cartesian jets suffice for the normalized H² gain on an open inset. -/
theorem H2_of_inset_jet_L2_gain {b₀ left right σ bound : ℝ} {f : Scalar}
    (hb : 0 ≤ bound)
    (hjet : ∀ J : JetIndex, MemLp (jet J f) 2 (volume.restrict (insetRectangle b₀ left right σ)) ∧
      eLpNorm (jet J f) 2 (volume.restrict (insetRectangle b₀ left right σ)) ≤ ENNReal.ofReal bound) :
    H2 (lowerInset (-b₀,left) σ) (upperInset (b₀,right) σ) f ≤ 7 * bound := by
  let μ := volume.restrict (insetRectangle b₀ left right σ)
  let A := fun J : JetIndex => (hjet J).1.toLp (jet J f)
  have hA (J : JetIndex) : ‖A J‖ ≤ bound := by
    apply (ENNReal.ofReal_le_ofReal_iff hb).mp
    rw [ofReal_norm_toLp (hjet J).1]
    exact (hjet J).2
  have hreps (J : JetIndex) : jet J f =ᵐ[μ] (A J : Plane → ℝ) := (hjet J).1.coeFn_toLp.symm
  have h := finite_jet_square_integral_le_sum_L2 (fun J => jet J f) A hreps
  have hsum : (∑ J, ‖A J‖) ≤ 7 * bound := by
    calc
      _ ≤ ∑ _J : JetIndex, bound := Finset.sum_le_sum fun J _ => hA J
      _ = _ := by simp [JetIndex]
  unfold H2 scalarH2Squared
  rw [← show volume.restrict (insetRectangle b₀ left right σ) =
    volume.restrict (Icc (lowerInset (-b₀,left) σ) (upperInset (b₀,right) σ)) from
      restrict_insetRectangle b₀ left right σ]
  exact h.trans hsum

private theorem inset_subset_closed (b₀ left right σ : ℝ) :
    insetRectangle b₀ left right σ ⊆ slab (-b₀,left) (b₀,right) σ :=
  fun _ h => ⟨⟨h.1.1.le,h.2.1.le⟩,⟨h.1.2.le,h.2.2.le⟩⟩

/-- At a zero of the majorant, the two raw source components vanish pointwise on every inset. -/
theorem rawNormal_eq_zero_of_M_zero {b₀ left right σ σ₀ : ℝ} {u v : Scalar} {n : ℕ}
    (hσ : σ ∈ Ioc 0 σ₀)
    (hu : ClassicalH3 (-b₀, left) (b₀, right) (rawNormal n u))
    (hv : ClassicalH3 (-b₀, left) (b₀, right) (rawNormal n v))
    (hM : M (-b₀,left) (b₀,right) σ₀ u v n = 0) :
    ∀ p ∈ insetRectangle b₀ left right σ, rawNormal n u p = 0 ∧ rawNormal n v p = 0 := by
  let U := insetRectangle b₀ left right σ
  let e := fun p => Real.sqrt (H3Squares (rawNormal n u) (rawNormal n v) p)
  have hOpen : IsOpen U := isOpen_Ioo.prod isOpen_Ioo
  have hu' : ClassicalH3 (lowerInset (-b₀,left) σ) (upperInset (b₀,right) σ) (rawNormal n u) :=
    fun p hp => hu p (slab_subset hσ.1.le hp)
  have hv' : ClassicalH3 (lowerInset (-b₀,left) σ) (upperInset (b₀,right) σ) (rawNormal n v) :=
    fun p hp => hv p (slab_subset hσ.1.le hp)
  have hc : ContinuousOn e U := (Real.continuous_sqrt.comp_continuousOn
    (H3Squares_continuousOn hu' hv')).mono (inset_subset_closed b₀ left right σ)
  have h := weighted_eLpNorm_H3_raw_le_M hσ hu hv
  rw [hM, ENNReal.ofReal_zero] at h
  have hw : 0 < derivativeWeight σ n := by
    unfold derivativeWeight
    have := hσ.1
    positivity
  have hnorm : eLpNorm e 2 (volume.restrict U) = 0 :=
    (mul_eq_zero.mp (le_antisymm h (zero_le))).resolve_left (by simpa using hw.not_ge)
  have hEq : EqOn e 0 U := Measure.eqOn_open_of_ae_eq
    ((eLpNorm_eq_zero_iff (by norm_num)).mp hnorm)
    hOpen hc continuousOn_const
  intro p hp
  have hsq : H3Squares (rawNormal n u) (rawNormal n v) p = 0 := by
    rw [← Real.sq_sqrt (H3Squares_nonneg _ _ _)]
    change e p ^ 2 = 0
    rw [hEq hp]
    norm_num
  have h0 : 0 ≤ ∑ J : JetIndex, gradientSquares (jet J (rawNormal n u)) (jet J (rawNormal n v)) p :=
    Finset.sum_nonneg fun J _ => by unfold gradientSquares; positivity
  unfold H3Squares pairSquares at hsq
  constructor
  · nlinarith only [hsq, h0, sq_nonneg (rawNormal n v p)]
  · nlinarith only [hsq, h0, sq_nonneg (rawNormal n u p)]

private theorem jet_eqOn_open {U : Set Plane} {f g : Scalar} (J : JetIndex) (hU : IsOpen U)
    (h : EqOn f g U) : EqOn (jet J f) (jet J g) U := by
  have hD (i : Bool) {f g : Scalar} (h : EqOn f g U) : EqOn (D i f) (D i g) U := by
    intro p hp
    have he := (h.eventuallyEq_of_mem (hU.mem_nhds hp)).fderiv_eq (𝕜 := ℝ)
    cases i
    · change fderiv ℝ f p (1,0) = fderiv ℝ g p (1,0)
      rw [he]
    · change fderiv ℝ f p (0,1) = fderiv ℝ g p (0,1)
      rw [he]
  rcases J with _ | (i | ⟨i,j⟩)
  · exact h
  · exact hD i h
  · exact hD i (hD j h)

/-- Values on the open inset determine the H² norm over the corresponding closed rectangle. -/
theorem H2_congrOn_inset {b₀ left right σ : ℝ} {f g : Scalar}
    (h : EqOn f g (insetRectangle b₀ left right σ)) :
    H2 (lowerInset (-b₀,left) σ) (upperInset (b₀,right) σ) f =
    H2 (lowerInset (-b₀,left) σ) (upperInset (b₀,right) σ) g := by
  have hOpen : IsOpen (insetRectangle b₀ left right σ) := isOpen_Ioo.prod isOpen_Ioo
  unfold H2 scalarH2Squared
  apply congrArg Real.sqrt
  rw [← show volume.restrict (insetRectangle b₀ left right σ) =
    volume.restrict (Icc (lowerInset (-b₀,left) σ) (upperInset (b₀,right) σ)) from
      restrict_insetRectangle b₀ left right σ]
  apply setIntegral_congr_fun hOpen.measurableSet
  intro p hp
  exact Finset.sum_congr rfl (fun J _ => by rw [jet_eqOn_open J hOpen h hp])


/-- A function that vanishes on the open inset has zero H² on the closed inset. -/
theorem H2_zero_of_eqOn_inset {b₀ left right σ : ℝ} {f : Scalar}
    (h : EqOn f 0 (insetRectangle b₀ left right σ)) :
    H2 (lowerInset (-b₀,left) σ) (upperInset (b₀,right) σ) f = 0 := by
  have hOpen : IsOpen (insetRectangle b₀ left right σ) := isOpen_Ioo.prod isOpen_Ioo
  have hz (J : JetIndex) : jet J (0 : Scalar) = 0 := by
    have hD (i : Bool) : D i (0 : Scalar) = 0 := by
      funext p
      cases i
      · change fderiv ℝ (fun _ : Plane => (0 : ℝ)) p (1,0) = 0
        simp
      · change fderiv ℝ (fun _ : Plane => (0 : ℝ)) p (0,1) = 0
        simp
    rcases J with _ | (i | ⟨i,j⟩)
    · rfl
    · exact hD i
    · change D i (D j 0) = 0
      rw [hD j, hD i]
  apply le_antisymm _ (H2_nonnegative _ _ _)
  simpa using (H2_of_inset_jet_L2_gain (b₀ := b₀) (left := left) (right := right) (σ := σ)
    (f := f) (bound := 0) le_rfl (by
      intro J
      have heq := (ae_restrict_mem (μ := volume) hOpen.measurableSet).mono (jet_eqOn_open J hOpen h)
      rw [hz] at heq
      exact ⟨(memLp_congr_ae heq).mpr MemLp.zero,
        (eLpNorm_congr_ae heq).trans_le (by simp)⟩))

/-- A fixed raw normal order has a uniform weighted H² bound over all insets. -/
theorem H2_normalJet_uniform_bound {l r : Plane} {σ σ₀ : ℝ} {f : Scalar} {n : ℕ}
    (hσ : σ ∈ Ioc 0 σ₀) (hf : ClassicalH2 l r (rawNormal n f)) :
    H2 (lowerInset l σ) (upperInset r σ) (normalJet σ n f) ≤
      weightFactor σ₀ n * H2 l r (rawNormal n f) := by
  let w := rawNormal n f
  have hjet (J : JetIndex) : ContinuousOn (jet J w) (Icc l r) := by
    intro p hp
    have h := hf p hp
    rcases J with _ | (i | ⟨i,j⟩)
    · exact h.continuousAt.continuousWithinAt
    · exact (coord_smooth (n := 1) i h).continuousAt.continuousWithinAt
    · exact (coord_smooth (n := 0) i (coord_smooth (n := 1) j h)).continuousAt.continuousWithinAt
  have hmono : H2 (lowerInset l σ) (upperInset r σ) w ≤ H2 l r w := by
    apply Real.sqrt_le_sqrt
    apply setIntegral_mono_set
    · exact integrable_finsetSum Finset.univ fun J _ =>
        ((hjet J).pow 2).integrableOn_compact isCompact_Icc
    · exact Eventually.of_forall fun p => Finset.sum_nonneg fun J _ => sq_nonneg (jet J w p)
    · exact Eventually.of_forall (slab_subset hσ.1.le)
  have hpos {s : ℝ} (hs : 0 ≤ s) : 0 ≤ weightFactor s n := by unfold weightFactor; positivity
  have hle : weightFactor σ n ≤ weightFactor σ₀ n :=
    div_le_div_of_nonneg_right (pow_le_pow_left₀ hσ.1.le hσ.2 n) (by positivity)
  rw [weighted_eq, H2_const_mul, abs_of_nonneg (hpos hσ.1.le)]
  exact mul_le_mul hle hmono (H2_nonnegative _ _ _) (hpos (hσ.1.le.trans hσ.2))


/-- Convert pointwise representations of all derivative jets into a factor gain.
The representing functions can be the Cartesian evaluations of the backward integrals. -/
theorem factorGain_of_directional_L2 {b₀ left right σ₀ C : ℝ} {Y : Plane → Plane}
    {u v f g : Scalar} {N : ℕ}
    (hC : 0 ≤ C)
    (hu : ∀ n, ClassicalH3 (-b₀,left) (b₀,right) (rawNormal n (scalarAdd u f)))
    (hv : ∀ n, ClassicalH3 (-b₀,left) (b₀,right) (rawNormal n (scalarAdd v g)))
    (hjet : ∀ s ∈ Ioc 0 σ₀, ∀ F n, N ≤ n → 1 ≤ n → ∀ J : JetIndex,
      ∃ A : Scalar, EqOn (jet J (normalJet s n (chartFactor Y F))) A
          (insetRectangle b₀ left right s) ∧
        MemLp A 2 (volume.restrict (insetRectangle b₀ left right s)) ∧
        eLpNorm A 2 (volume.restrict (insetRectangle b₀ left right s)) ≤
          ENNReal.ofReal (C *
            (M (-b₀,left) (b₀,right) σ₀ (scalarAdd u f) (scalarAdd v g) n / (n : ℝ)))) :
    ∀ s ∈ Ioc 0 σ₀, ∀ F n, N ≤ n → 1 ≤ n →
      H2 (lowerInset (-b₀,left) s) (upperInset (b₀,right) s) (normalJet s n (chartFactor Y F)) ≤
        (7 * C) * (M (-b₀,left) (b₀,right) σ₀ (scalarAdd u f) (scalarAdd v g) n / (n : ℝ)) := by
  intro s hs F n hn hn₁
  rw [mul_assoc]
  apply H2_of_inset_jet_L2_gain
  · have hM := M_nonnegative (hs.1.trans_le hs.2) (hu n) (hv n)
    positivity
  · intro J
    obtain ⟨A, hEq, hLp, hNorm⟩ := hjet s hs F n hn hn₁ J
    have ha := (ae_restrict_mem (μ := volume)
      (measurableSet_Ioo.prod measurableSet_Ioo : MeasurableSet (insetRectangle b₀ left right s))).mono hEq
    exact ⟨(memLp_congr_ae ha).mpr hLp, (eLpNorm_congr_ae ha).trans_le hNorm⟩

/-- A uniform tail estimate extends to all positive orders when each of the finitely many
initial numerators is uniformly bounded and vanishes whenever its source norm vanishes. -/
theorem complete_positive_order_gains {S F : Type*} {L : S → F → ℕ → ℝ} {M : ℕ → ℝ}
    {C : ℝ} {N : ℕ} (hC : 0 ≤ C) (hM : ∀ n, 0 ≤ M n)
    (hTail : ∀ s F n, N ≤ n → 1 ≤ n → L s F n ≤ C * (M n / (n : ℝ)))
    (hBound : ∀ n, 1 ≤ n → n < N → ∃ B : ℝ, ∀ s F, L s F n ≤ B)
    (hZero : ∀ n, 1 ≤ n → n < N → M n = 0 → ∀ s F, L s F n ≤ 0) :
    ∃ G : ℝ, 0 ≤ G ∧ ∀ s F n, 1 ≤ n → L s F n ≤ G * (M n / (n : ℝ)) := by
  classical
  have hLocal (n : ℕ) : ∃ B : ℝ, 0 ≤ B ∧
      (1 ≤ n → n < N → ∀ s F, L s F n ≤ B * (M n / (n : ℝ))) := by
    by_cases hn : 1 ≤ n ∧ n < N
    · by_cases hMn : M n = 0
      · exact ⟨0, le_rfl, fun _ _ s F => by simpa using hZero n hn.1 hn.2 hMn s F⟩
      · obtain ⟨B, hB⟩ := hBound n hn.1 hn.2
        have hP : 0 < M n / (n : ℝ) :=
          div_pos ((hM n).lt_of_ne (Ne.symm hMn)) (by exact_mod_cast (show 0 < n from hn.1))
        refine ⟨max B 0 / (M n / (n : ℝ)), div_nonneg (le_max_right B 0) hP.le,
          fun _ _ s F => ?_⟩
        rw [div_mul_cancel₀ _ hP.ne']
        exact (hB s F).trans (le_max_left B 0)
    · exact ⟨0, le_rfl, fun h₁ h₂ => False.elim (hn ⟨h₁,h₂⟩)⟩
  choose B hB using hLocal
  let G := C + ∑ n ∈ Finset.range N, B n
  have hSum : 0 ≤ ∑ n ∈ Finset.range N, B n := Finset.sum_nonneg fun n _ => (hB n).1
  refine ⟨G, add_nonneg hC hSum, fun s F n hn => ?_⟩
  have hQuot : 0 ≤ M n / (n : ℝ) := div_nonneg (hM n) (Nat.cast_nonneg _)
  by_cases hN : N ≤ n
  · exact (hTail s F n hN hn).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hSum) hQuot)
  · have hlt := Nat.lt_of_not_ge hN
    have hnB : B n ≤ G := (Finset.single_le_sum (fun i _ => (hB i).1)
      (Finset.mem_range.mpr hlt)).trans (le_add_of_nonneg_left hC)
    exact ((hB n).2 hn hlt s F).trans (mul_le_mul_of_nonneg_right hnB hQuot)

/-- Upgrade a characteristic tail bound to the exact factor field of `CorrectedGains`.
At a zero of the majorant, the needed vanishing follows from the characteristic identity. -/
theorem complete_chart_factor_gain {b₀ left right σ₀ C : ℝ} {Y : Plane → Plane}
    {u v f g : Scalar} {N : ℕ}
    (hσ₀ : 0 < σ₀) (hC : 0 ≤ C)
    (hu : ∀ n, ClassicalH3 (-b₀,left) (b₀,right) (rawNormal n (scalarAdd u f)))
    (hv : ∀ n, ClassicalH3 (-b₀,left) (b₀,right) (rawNormal n (scalarAdd v g)))
    (hReg : ∀ F n, ClassicalH2 (-b₀,left) (b₀,right) (rawNormal n (chartFactor Y F)))
    (hTail : ∀ s ∈ Ioc 0 σ₀, ∀ F n, N ≤ n → 1 ≤ n →
      H2 (lowerInset (-b₀,left) s) (upperInset (b₀,right) s) (normalJet s n (chartFactor Y F)) ≤
        C * (M (-b₀,left) (b₀,right) σ₀ (scalarAdd u f) (scalarAdd v g) n / (n : ℝ)))
    (hZero : ∀ n, 1 ≤ n → n < N →
      M (-b₀,left) (b₀,right) σ₀ (scalarAdd u f) (scalarAdd v g) n = 0 →
      ∀ s ∈ Ioc 0 σ₀, ∀ F, EqOn (rawNormal n (chartFactor Y F)) 0 (insetRectangle b₀ left right s)) :
    ∃ G : ℝ, 0 ≤ G ∧ ∀ s ∈ Ioc 0 σ₀, ∀ F n, 1 ≤ n →
      H2 (lowerInset (-b₀,left) s) (upperInset (b₀,right) s) (normalJet s n (chartFactor Y F)) ≤
        G * (M (-b₀,left) (b₀,right) σ₀ (scalarAdd u f) (scalarAdd v g) n / (n : ℝ)) := by
  classical
  let L (s : Ioc (0 : ℝ) σ₀) (F : Option (Bool × Bool)) (n : ℕ) :=
    H2 (lowerInset (-b₀,left) (s : ℝ)) (upperInset (b₀,right) (s : ℝ))
      (normalJet (s : ℝ) n (chartFactor Y F))
  have hTail' (s : Ioc (0 : ℝ) σ₀) (F : Option (Bool × Bool)) (n : ℕ) (hN : N ≤ n) (hn : 1 ≤ n) :
      L s F n ≤ C * (M (-b₀,left) (b₀,right) σ₀ (scalarAdd u f) (scalarAdd v g) n / (n : ℝ)) :=
    hTail s s.2 F n hN hn
  have hBound (n : ℕ) : ∃ B : ℝ, ∀ s F, L s F n ≤ B := by
    let K (F : Option (Bool × Bool)) := H2 (-b₀,left) (b₀,right) (rawNormal n (chartFactor Y F))
    refine ⟨weightFactor σ₀ n * ∑ F, K F, fun s F => ?_⟩
    apply (H2_normalJet_uniform_bound s.2 (hReg F n)).trans
    apply mul_le_mul_of_nonneg_left
    · exact Finset.single_le_sum (f := K) (fun _ _ => H2_nonnegative _ _ _) (Finset.mem_univ F)
    · unfold weightFactor
      positivity
  have hZero' (n : ℕ) (hn : 1 ≤ n) (hN : n < N)
      (hz : M (-b₀,left) (b₀,right) σ₀ (scalarAdd u f) (scalarAdd v g) n = 0)
      (s : Ioc (0 : ℝ) σ₀) (F : Option (Bool × Bool)) : L s F n ≤ 0 := by
    apply (H2_zero_of_eqOn_inset _).le
    intro p hp
    have he := hZero n hn hN hz s s.2 F hp
    change rawNormal n (chartFactor Y F) p = 0 at he
    change weightFactor (s : ℝ) n * rawNormal n (chartFactor Y F) p = 0
    rw [he, mul_zero]
  obtain ⟨G,hG,hGain⟩ := complete_positive_order_gains hC
    (fun n => M_nonnegative hσ₀ (hu n) (hv n)) hTail'
    (fun n _ _ => hBound n) hZero'
  exact ⟨G,hG,fun s hs => hGain ⟨s,hs⟩⟩

end

end CriticalEuler.CharacteristicGains

#print axioms CriticalEuler.CharacteristicGains.weighted_eLpNorm_H3_raw_le_M
#print axioms CriticalEuler.CharacteristicGains.H2_of_inset_jet_L2_gain

#print axioms CriticalEuler.CharacteristicGains.factorGain_of_directional_L2
#print axioms CriticalEuler.CharacteristicGains.complete_positive_order_gains

#print axioms CriticalEuler.CharacteristicGains.rawNormal_eq_zero_of_M_zero
#print axioms CriticalEuler.CharacteristicGains.H2_zero_of_eqOn_inset
#print axioms CriticalEuler.CharacteristicGains.H2_normalJet_uniform_bound

#print axioms CriticalEuler.CharacteristicGains.complete_chart_factor_gain
