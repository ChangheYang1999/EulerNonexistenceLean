import CharacteristicGains
import CharacteristicBootstrap
import DominatedSmoothIntegral
import NormalAverage

/-! Rectangular H² estimates for the actual normal average in the curl source. -/

open Set Filter MeasureTheory
open scoped ENNReal BigOperators ContDiff Interval Topology

namespace CriticalEuler.SourceGain

open EllipticEnergy InteriorElliptic RectangleAlgebra RectangleNorms AnalyticClosure
open TransverseRecurrence CharacteristicGains
open EulerNonexistence.NormalPullback EulerNonexistence.NormalAverage

noncomputable section

private theorem D_smooth {n : ℕ} (i : Bool) {f : Scalar} {p : Plane}
    (h : ContDiffAt ℝ ((n : WithTop ℕ∞) + 1) f p) : ContDiffAt ℝ n (D i f) p := by
  cases i <;> exact (h.fderiv_right le_rfl).clm_apply contDiffAt_const

private theorem jet_continuousOn {l r : Plane} {f : Scalar} (hf : ClassicalH2 l r f) (J : JetIndex) :
    ContinuousOn (jet J f) (Icc l r) := by
  intro p hp
  have h := hf p hp
  rcases J with _ | (i | ⟨i,j⟩)
  · exact h.continuousAt.continuousWithinAt
  · exact (D_smooth (n := 1) i h).continuousAt.continuousWithinAt
  · exact (D_smooth (n := 0) i (D_smooth (n := 1) j h)).continuousAt.continuousWithinAt

private theorem jet_L2_le_H2 {l r : Plane} {f : Scalar} (hf : ClassicalH2 l r f) (J : JetIndex) :
    eLpNorm (jet J f) 2 (volume.restrict (Icc l r)) ≤ ENNReal.ofReal (H2 l r f) := by
  let μ := (volume : Measure Plane).restrict (Icc l r)
  have hSq (J : JetIndex) : Integrable (fun p => jet J f p ^ 2) μ :=
    ((jet_continuousOn hf J).pow 2).integrableOn_compact isCompact_Icc
  have hmem : MemLp (jet J f) 2 μ :=
    (memLp_two_iff_integrable_sq ((jet_continuousOn hf J).aestronglyMeasurable measurableSet_Icc)).mpr (hSq J)
  let A := hmem.toLp (jet J f)
  have hNorm : ‖A‖ ^ 2 = ∫ p, jet J f p ^ 2 ∂μ := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hmem.coeFn_toLp] with p hp
    change A p * A p = _
    rw [show A p = jet J f p from hp, sq]
  have hBound : ‖A‖ ≤ H2 l r f := by
    rw [← Real.sqrt_sq (norm_nonneg A), hNorm, H2, scalarH2Squared]
    apply Real.sqrt_le_sqrt
    apply integral_mono (hSq J) (integrable_finsetSum Finset.univ (fun i _ => hSq i))
    exact fun p => Finset.single_le_sum (fun i _ => sq_nonneg (jet i f p)) (Finset.mem_univ J)
  have hb := ENNReal.ofReal_le_ofReal hBound
  rw [Lp.norm_def, ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top A), eLpNorm_congr_ae hmem.coeFn_toLp] at hb
  exact hb

private theorem D_normalMean_eq {b₀ left right σ : ℝ} {w : Scalar}
    (hw : ∀ p ∈ slab (-b₀,left) (b₀,right) σ, ContDiffAt ℝ 1 w p)
    (n : ℕ) (i : Bool) :
    EqOn (D i (normalMean n w)) (normalMean (if i then n else n + 1) (D i w))
      (insetRectangle b₀ left right σ) := by
  intro p hp
  have h := normalMean_fderiv_components n
    (fun q hq => ((hw q hq).differentiableAt one_ne_zero).hasFDerivAt)
    (fun q hq => ((hw q hq).continuousAt_fderiv one_ne_zero).continuousWithinAt) hp
  cases i
  · exact h.1
  · exact h.2

private theorem normalMean_jet_eq {b₀ left right σ : ℝ} {w : Scalar}
    (hw : ClassicalH2 (lowerInset (-b₀,left) σ) (upperInset (b₀,right) σ) w) (n : ℕ) (J : JetIndex) :
    ∃ k, EqOn (jet J (normalMean n w)) (normalMean k (jet J w)) (insetRectangle b₀ left right σ) := by
  let U := insetRectangle b₀ left right σ
  have hOpen : IsOpen U := isOpen_Ioo.prod isOpen_Ioo
  have hw₁ : ∀ p ∈ slab (-b₀,left) (b₀,right) σ, ContDiffAt ℝ 1 w p :=
    fun p hp => (hw p hp).of_le (by norm_num)
  rcases J with _ | (i | ⟨i,j⟩)
  · exact ⟨n, fun p _ => rfl⟩
  · exact ⟨_, D_normalMean_eq hw₁ n i⟩
  · let k := if j then n else n + 1
    have hInner := D_normalMean_eq hw₁ n j
    have hGerm : EqOn (D i (D j (normalMean n w))) (D i (normalMean k (D j w))) U := by
      intro p hp
      have he := (hInner.eventuallyEq_of_mem (hOpen.mem_nhds hp)).fderiv_eq (𝕜 := ℝ)
      cases i
      · change fderiv ℝ _ p (1,0) = fderiv ℝ _ p (1,0)
        rw [he]
      · change fderiv ℝ _ p (0,1) = fderiv ℝ _ p (0,1)
        rw [he]
    have hD : ∀ p ∈ slab (-b₀,left) (b₀,right) σ, ContDiffAt ℝ 1 (D j w) p :=
      fun p hp => D_smooth j (hw p hp)
    exact ⟨_, hGerm.trans (D_normalMean_eq hD k i)⟩

/-- Passing the dilation bound through the seven ordered jets gives the actual H² mean bound. -/
theorem H2_normalMean_le {b₀ left right σ : ℝ} {w : Scalar}
    (hb : σ < b₀) (ht : left + σ < right - σ)
    (hw : ClassicalH2 (lowerInset (-b₀,left) σ) (upperInset (b₀,right) σ) w) (n : ℕ) :
    H2 (lowerInset (-b₀,left) σ) (upperInset (b₀,right) σ) (normalMean n w) ≤
      14 * H2 (lowerInset (-b₀,left) σ) (upperInset (b₀,right) σ) w := by
  let K := H2 (lowerInset (-b₀,left) σ) (upperInset (b₀,right) σ) w
  change _ ≤ 14 * K
  rw [show (14 : ℝ) = 7 * 2 by norm_num, mul_assoc]
  have hK : 0 ≤ K := H2_nonnegative _ _ _
  apply H2_of_inset_jet_L2_gain (mul_nonneg (by norm_num) hK)
  intro J
  obtain ⟨k, hEq⟩ := normalMean_jet_eq hw n J
  have hOpen : MeasurableSet (insetRectangle b₀ left right σ) := measurableSet_Ioo.prod measurableSet_Ioo
  have hae := (ae_restrict_mem (μ := volume) hOpen).mono hEq
  obtain ⟨hMem, hNorm⟩ := normalMean_memLp_bound hb ht k (jet_continuousOn hw J)
  refine ⟨(memLp_congr_ae hae).mpr hMem, (eLpNorm_congr_ae hae).trans_le (hNorm.trans ?_)⟩
  have hB := jet_L2_le_H2 hw J
  rw [← show volume.restrict (insetRectangle b₀ left right σ) =
    volume.restrict (Icc (lowerInset (-b₀,left) σ) (upperInset (b₀,right) σ)) from
      restrict_insetRectangle b₀ left right σ] at hB
  rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
  simpa only [show ENNReal.ofReal 2 = (2 : ℝ≥0∞) by norm_num] using mul_le_mul_right hB 2

private def dilation (θ : ℝ) : Plane →L[ℝ] Plane :=
  (θ • ContinuousLinearMap.id ℝ ℝ).prodMap (ContinuousLinearMap.id ℝ ℝ)

private theorem dilation_continuous : Continuous dilation :=
  (ContinuousLinearMap.prodMapL ℝ ℝ ℝ ℝ ℝ).continuous.comp
    ((continuous_id.smul continuous_const).prodMk continuous_const)

set_option maxHeartbeats 1000000 in
/-- Normal averaging preserves the two-derivative germs needed for the source algebra. -/
theorem normalMean_classicalH2_at_inset {b₀ left right σ : ℝ} {w : Scalar}
    (hσ : 0 < σ) (hw : ClassicalH2 (-b₀,left) (b₀,right) w) (n : ℕ) :
    ClassicalH2 (lowerInset (-b₀,left) σ) (upperInset (b₀,right) σ) (normalMean n w) := by
  let K : Set Plane := Icc (-b₀,left) (b₀,right)
  let U : Set Plane := openRectangle (-b₀,left) (b₀,right)
  let J := Icc (0 : ℝ) 1
  let μ := (volume : Measure ℝ).restrict J
  have hOpen : IsOpen U := isOpen_Ioo.prod isOpen_Ioo
  have hSub : U ⊆ K := openRectangle_in_box _ _
  have hJ : ∀ᵐ t ∂μ, t ∈ J := ae_restrict_mem measurableSet_Icc
  have hMap {θ : ℝ} (hθ : θ ∈ J) {p : Plane} (hp : p ∈ K) : dilation θ p ∈ K := by
    have hb : |p.1| ≤ b₀ := abs_le.mpr ⟨hp.1.1,hp.2.1⟩
    have h : |θ * p.1| ≤ b₀ := calc
      _ = θ * |p.1| := by rw [abs_mul, abs_of_nonneg hθ.1]
      _ ≤ |p.1| := mul_le_of_le_one_left (abs_nonneg _) hθ.2
      _ ≤ _ := hb
    exact ⟨⟨(abs_le.mp h).1,hp.1.2⟩,⟨(abs_le.mp h).2,hp.2.2⟩⟩
  have hMapOpen {θ : ℝ} (hθ : θ ∈ J) {p : Plane} (hp : p ∈ U) : dilation θ p ∈ U := by
    have hb : |p.1| < b₀ := abs_lt.mpr hp.1
    have h : |θ * p.1| < b₀ := calc
      _ = θ * |p.1| := by rw [abs_mul, abs_of_nonneg hθ.1]
      _ ≤ |p.1| := mul_le_of_le_one_left (abs_nonneg _) hθ.2
      _ < _ := hb
    exact ⟨abs_lt.mp h,hp.2⟩
  let F : Plane → ℝ → ℝ := fun p t => t ^ n * w (dilation t p)
  let Q (i : ℕ) (p : Plane) (t : ℝ) :=
    t ^ n • (iteratedFDeriv ℝ i w (dilation t p)).compContinuousLinearMap
      (fun _ => dilation t)
  have hW : ContDiffOn ℝ 2 w U := fun p hp => (hw p (hSub hp)).contDiffWithinAt
  have hs {t : ℝ} (ht : t ∈ J) {p : Plane} (hp : p ∈ U) :
      ContDiffAt ℝ 2 (F · t) p := by
    exact (hw _ (hSub (hMapOpen ht hp))).comp p (dilation t).contDiff.contDiffAt
      |>.const_smul (t ^ n)
  have hId (i : ℕ) (hi : i ≤ 2) (p : Plane) (hp : p ∈ U) (t : ℝ) (ht : t ∈ J) :
      iteratedFDeriv ℝ i (F · t) p = Q i p t := by
    have h₁ : ContDiffAt ℝ (i : ℕ) (w ∘ dilation t) p := by
      exact ((hw _ (hSub (hMapOpen ht hp))).comp p (dilation t).contDiff.contDiffAt).of_le
        (by exact_mod_cast hi)
    have hOpen' : IsOpen (dilation t ⁻¹' U) := hOpen.preimage (dilation t).continuous
    have hComp := (dilation t).iteratedFDerivWithin_comp_right hW hOpen.uniqueDiffOn hOpen'.uniqueDiffOn
      (hMapOpen ht hp) (by exact_mod_cast hi)
    rw [iteratedFDerivWithin_of_isOpen _ hOpen' (hMapOpen ht hp),
      iteratedFDerivWithin_of_isOpen _ hOpen (hMapOpen ht hp)] at hComp
    have hF_eq : (fun x => F x t) = t ^ n • (w ∘ dilation t) := by
      funext x
      simp [F, smul_eq_mul]
    rw [hF_eq, iteratedFDeriv_const_smul_apply h₁, hComp]
  have hQ (i : ℕ) (hi : i ≤ 2) : ContinuousOn (Function.uncurry (Q i)) (K ×ˢ J) := by
    let X : Plane × ℝ → Plane := fun z => dilation z.2 z.1
    have hX : Continuous X := (dilation_continuous.comp continuous_snd).clm_apply continuous_fst
    have hDz : Continuous (fun z : Plane × ℝ => fun _ : Fin i => dilation z.2) :=
      continuous_pi fun _ => dilation_continuous.comp continuous_snd
    have hDeriv : ContinuousOn (iteratedFDeriv ℝ i w) K :=
      fun p hp => ((hw p hp).continuousAt_iteratedFDeriv (by exact_mod_cast hi)).continuousWithinAt
    have hXC : MapsTo X (K ×ˢ J) K := fun _ hz => hMap hz.2 hz.1
    have hC := hDeriv.comp hX.continuousOn hXC
    have hd := (ContinuousMultilinearMap.compContinuousLinearMapContinuousMultilinear
      ℝ (fun _ : Fin i => Plane) (fun _ : Fin i => Plane) ℝ).cont.comp hDz
    exact (continuous_snd.pow n).continuousOn.smul (hd.continuousOn.clm_apply hC)
  have hExists (i : ℕ) : ∃ B : ℝ, i ≤ 2 → ∀ p ∈ K, ∀ t ∈ J, ‖Q i p t‖ ≤ B := by
    by_cases hi : i ≤ 2
    · obtain ⟨B,hB⟩ := (isCompact_Icc.prod isCompact_Icc).bddAbove_image
        (continuous_norm.comp_continuousOn (hQ i hi))
      exact ⟨B,fun _ p hp t ht => hB ⟨(p,t),⟨hp,ht⟩,rfl⟩⟩
    · exact ⟨0,fun hi' => False.elim (hi hi')⟩
  choose B hB using hExists
  have hMeas (i : ℕ) (hi : i ≤ 2) (p : Plane) (hp : p ∈ U) :
      AEStronglyMeasurable (fun t => iteratedFDeriv ℝ i (F · t) p) μ := by
    apply AEStronglyMeasurable.congr (g := fun t => iteratedFDeriv ℝ i (F · t) p)
      (f := Q i p)
    · have hCt : ContinuousOn (Q i p) J := ContinuousOn.comp (g := Function.uncurry (Q i))
        (f := fun t : ℝ => (p, t)) (hQ i hi) (continuous_const.prodMk continuous_id).continuousOn
        (fun t ht => ⟨hSub hp, ht⟩)
      exact hCt.aestronglyMeasurable measurableSet_Icc
    · exact hJ.mono fun t ht => (hId i hi p hp t ht).symm
  have hMain := (EulerNonexistence.DominatedSmoothIntegral.parameter_integral_contDiffOn
    (μ := μ) hOpen 2 ℝ F (fun i _ => B i) (hJ.mono fun t ht p hp => (hs ht hp).contDiffWithinAt)
    hMeas (fun i _ => integrable_const (B i)) (fun i hi => hJ.mono fun t ht p hp => by
      rw [hId i hi p hp t ht]
      exact hB i hi p (hSub hp) t ht)).1
  have hEq : (fun p => ∫ t, F p t ∂μ) = normalMean n w := by
    funext p
    rw [normalMean, intervalIntegral.integral_of_le zero_le_one]
    exact integral_Icc_eq_integral_Ioc
  rw [hEq] at hMain
  intro p hp
  have hp₁ : -b₀ + σ ≤ p.1 := hp.1.1
  have hp₂ : p.1 ≤ b₀ - σ := hp.2.1
  have hp₃ : left + σ ≤ p.2 := hp.1.2
  have hp₄ : p.2 ≤ right - σ := hp.2.2
  exact hMain.contDiffAt (hOpen.mem_nhds (show p ∈ U from
    ⟨⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩⟩))

set_option maxHeartbeats 600000 in
/-- Differentiation of the actual normal mean gives one power of θ per normal derivative. -/
theorem rawNormal_normalMean {b₀ left right σ : ℝ} {w : Scalar}
    (hw : ∀ n, ∀ p ∈ slab (-b₀,left) (b₀,right) σ, ContDiffAt ℝ 1 (rawNormal n w) p) (n : ℕ) :
    EqOn (rawNormal n (normalMean 0 w)) (normalMean n (rawNormal n w))
      (insetRectangle b₀ left right σ) := by
  let l := -b₀ + σ
  let r := b₀ - σ
  let K := slab (-b₀,left) (b₀,right) σ
  induction n with
  | zero =>
    intro p hp
    rfl
  | succ n ih =>
    intro p hp
    have hb : p.1 ∈ Ioo l r := hp.1
    have hMap (z : ℝ × ℝ) (hz : z ∈ Icc l r ×ˢ Icc (0 : ℝ) 1) :
        (z.2 * z.1, p.2) ∈ K := by
      have hAbs : |z.1| ≤ r := by
        apply abs_le.mpr
        refine ⟨?_, hz.1.2⟩
        have hz0 := hz.1.1
        dsimp [l,r] at hz0 ⊢
        linarith
      have hd : |z.2 * z.1| ≤ r := by
        rw [abs_mul, abs_of_nonneg hz.2.1]
        exact (mul_le_of_le_one_left (abs_nonneg _) hz.2.2).trans hAbs
      refine ⟨⟨?_, hp.2.1.le⟩, ⟨(abs_le.mp hd).2,hp.2.2.le⟩⟩
      change -b₀ + σ ≤ z.2 * z.1
      have hdl := (abs_le.mp hd).1
      dsimp [r] at hdl
      linarith
    let G (i : ℕ) (b θ : ℝ) := θ ^ i * rawNormal i w (θ * b, p.2)
    have hc (i : ℕ) : ContinuousOn (Function.uncurry (G i)) (Icc l r ×ˢ Icc (0 : ℝ) 1) := by
      have hW : ContinuousOn (rawNormal i w) K := fun q hq => (hw i q hq).continuousAt.continuousWithinAt
      have hm : Continuous (fun z : ℝ × ℝ => (z.2 * z.1, p.2)) :=
        (continuous_snd.mul continuous_fst).prodMk continuous_const
      exact (continuous_snd.pow i).continuousOn.mul (hW.comp' hm.continuousOn hMap)
    have hd (θ : ℝ) (hθ : θ ∈ Icc (0 : ℝ) 1) (b : ℝ) (hbi : b ∈ Ioo l r) :
        HasDerivAt (G n · θ) (G (n + 1) b θ) b := by
      have hbBox : (θ * b,p.2) ∈ K := hMap (b,θ) ⟨Ioo_subset_Icc_self hbi,hθ⟩
      have hd' := hasDerivAt_first ((hw n _ hbBox).differentiableAt one_ne_zero)
      have he : HasDerivAt (fun x => rawNormal n w (x,p.2)) (rawNormal (n+1) w (θ*b,p.2)) (θ*b) := by
        have hEq : first (rawNormal n w) (θ*b,p.2) = rawNormal (n+1) w (θ*b,p.2) := by
          rw [rawNormal, iteratedDeriv_succ]
          exact hd'.deriv.symm
        exact hd'.congr_deriv hEq
      have hLin : HasDerivAt (fun y : ℝ => θ * y) θ b := by
        simpa using (hasDerivAt_id b).const_mul θ
      refine ((he.scomp b hLin).const_mul (θ ^ n)).congr_deriv ?_
      simp [G, pow_succ, smul_eq_mul, mul_assoc]
    have hInt := EulerNonexistence.CharacteristicBootstrap.finite_time_parameter_derivative
      hb zero_le_one (hc n) (hc (n+1)) hd
    rw [rawNormal, iteratedDeriv_succ]
    change deriv (fun b => rawNormal n (normalMean 0 w) (b,p.2)) p.1 =
      normalMean (n+1) (rawNormal (n+1) w) p
    have hEq : (fun b => rawNormal n (normalMean 0 w) (b,p.2)) =ᶠ[𝓝 p.1]
        fun b => normalMean n (rawNormal n w) (b,p.2) :=
      Filter.mem_of_superset (isOpen_Ioo.mem_nhds hb) (fun b hb' => ih ⟨hb',hp.2⟩)
    rw [hEq.deriv_eq]
    exact hInt.deriv

/-- A coefficient depending only on t leaves the normal weighting of the source unchanged. -/
theorem normalized_normalMean_source {b₀ left right σ : ℝ} {a : ℝ → ℝ} {w : Scalar}
    (hw : ∀ n, ∀ p ∈ slab (-b₀,left) (b₀,right) σ, ContDiffAt ℝ 1 (rawNormal n w) p) (n : ℕ) :
    EqOn (normalJet σ n (fun p => a p.2 * normalMean 0 w p))
      (fun p => a p.2 * normalMean n (normalJet σ n w) p)
      (insetRectangle b₀ left right σ) := by
  intro p hp
  have h := rawNormal_normalMean hw n hp
  rw [weighted_eq, weighted_eq]
  change weightFactor σ n * iteratedDeriv n (fun b => a p.2 * normalMean 0 w (b,p.2)) p.1 = _
  rw [iteratedDeriv_const_mul_field]
  change weightFactor σ n * (a p.2 * rawNormal n (normalMean 0 w) p) = _
  rw [h]
  simp only [normalMean]
  let c := weightFactor σ n
  change c * (a p.2 * ∫ θ in (0 : ℝ)..1, θ ^ n * rawNormal n w (θ*p.1,p.2)) =
    a p.2 * ∫ θ in (0 : ℝ)..1, θ ^ n * (c * rawNormal n w (θ*p.1,p.2))
  rw [mul_left_comm c, ← intervalIntegral.integral_const_mul]
  apply congrArg (fun t : ℝ => a p.2 * t)
  apply intervalIntegral.integral_congr
  intro θ _
  ring

/-- The source gain in the corrected div–curl recurrence follows from the H² gain
for the actual chart factor appearing inside the Bernoulli average. -/
theorem sourceGain_of_normalMean {b₀ left right σ₀ d G : ℝ} {N : ℕ}
    {a : ℝ → ℝ} {w R S : Scalar} {A : ℕ → ℝ} {c : ℝ}
    (hd : 0 < d) (hG : 0 ≤ G)
    (hWidth : ∀ s ∈ Ioc 0 σ₀,
      d ≤ (upperInset (b₀,right) s).1 - (lowerInset (-b₀,left) s).1 ∧
      d ≤ (upperInset (b₀,right) s).2 - (lowerInset (-b₀,left) s).2)
    (ha : ClassicalH2 (-b₀,left) (b₀,right) (fun p => a p.2))
    (hw : ∀ n, ClassicalH2 (-b₀,left) (b₀,right) (rawNormal n w))
    (hR : EqOn R (fun _ => c) (openRectangle (-b₀,left) (b₀,right)))
    (hS : EqOn S (fun p => a p.2 * normalMean 0 w p) (openRectangle (-b₀,left) (b₀,right)))
    (hGains : ∀ s ∈ Ioc 0 σ₀, ∀ n, N ≤ n → 2 ≤ n →
      H2 (lowerInset (-b₀,left) s) (upperInset (b₀,right) s) (normalJet s n w) ≤ G * (A n / (n : ℝ))) :
    ∃ E : ℝ, 0 ≤ E ∧ ∀ s ∈ Ioc 0 σ₀, ∀ n, N ≤ n → 2 ≤ n →
      H2 (lowerInset (-b₀,left) s) (upperInset (b₀,right) s) (normalJet s n R) +
      H2 (lowerInset (-b₀,left) s) (upperInset (b₀,right) s) (normalJet s n S) ≤ E * (A n / (n : ℝ)) := by
  let C := Real.sqrt (448 * (1 + 1 / d) ^ 2)
  let B := H2 (-b₀,left) (b₀,right) (fun p => a p.2)
  have hC : 0 ≤ C := Real.sqrt_nonneg _
  have hB : 0 ≤ B := H2_nonnegative _ _ _
  refine ⟨C * B * 14 * G, by positivity, ?_⟩
  intro s hs n hN hn
  let lo := lowerInset (-b₀,left) s
  let hi := upperInset (b₀,right) s
  let U := insetRectangle b₀ left right s
  let K := slab (-b₀,left) (b₀,right) s
  let T := openRectangle (-b₀,left) (b₀,right)
  have hUT : U ⊆ T := by
    intro p hp
    have hx : -b₀ + s < p.1 ∧ p.1 < b₀ - s := hp.1
    have hy : left + s < p.2 ∧ p.2 < right - s := hp.2
    exact ⟨⟨by linarith [hs.1,hx.1],by linarith [hs.1,hx.2]⟩,
      ⟨by linarith [hs.1,hy.1],by linarith [hs.1,hy.2]⟩⟩
  have hLocal {f g : Scalar} (he : EqOn f g T) : EqOn (normalJet s n f) (normalJet s n g) U := by
    intro p hp
    have hb : p.1 ∈ Ioo (-b₀) b₀ := (hUT hp).1
    have hgerm : (fun x => f (x,p.2)) =ᶠ[𝓝 p.1] (fun x => g (x,p.2)) :=
      Filter.mem_of_superset (isOpen_Ioo.mem_nhds hb) (fun x hx => he ⟨hx,(hUT hp).2⟩)
    exact congrArg (fun z : ℝ => weightFactor s n * z) (hgerm.iteratedDeriv_eq n)
  have hRzero : H2 lo hi (normalJet s n R) = 0 := by
    apply H2_zero_of_eqOn_inset
    refine (hLocal hR).trans ?_
    intro p _
    change weightFactor s n * iteratedDeriv n (fun _ : ℝ => c) p.1 = 0
    have hn' : n ≠ 0 := by omega
    simp [iteratedDeriv_const, hn']
  have hSrep : EqOn (normalJet s n S)
      (fun p => a p.2 * normalMean n (normalJet s n w) p) U :=
    (hLocal hS).trans (normalized_normalMean_source
      (fun j p hp => (hw j p (slab_subset hs.1.le hp)).of_le (by norm_num)) n)
  have hA : ClassicalH2 lo hi (fun p => a p.2) := fun p hp => ha p (slab_subset hs.1.le hp)
  have hW : ClassicalH2 (-b₀,left) (b₀,right) (normalJet s n w) := by
    intro p hp
    rw [weighted_eq]
    exact contDiffAt_const.mul (hw n p hp)
  have hW' : ClassicalH2 lo hi (normalJet s n w) := fun p hp => hW p (slab_subset hs.1.le hp)
  have hMean := normalMean_classicalH2_at_inset hs.1 hW n
  have hACoeff : H2 lo hi (fun p => a p.2) ≤ B := by
    have hEq (t : ℝ) (f : Scalar) : normalJet t 0 f = f := by
      funext p
      simp [weighted_eq, weightFactor, rawNormal]
    have h0 (f : Scalar) : rawNormal 0 f = f := by funext p; simp [rawNormal]
    have hReg : ClassicalH2 (-b₀,left) (b₀,right) (rawNormal 0 (fun p => a p.2)) := by
      simpa only [h0] using ha
    simpa only [hEq, h0, weightFactor, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, one_mul]
      using H2_normalJet_uniform_bound hs hReg
  have hD := hWidth s hs
  have hb : s < b₀ := by
    have hx : d ≤ b₀ - s - (-b₀ + s) := hD.1
    linarith
  have ht : left + s < right - s := by
    have ht : d ≤ right - s - (left + s) := hD.2
    linarith
  have hGeom : Real.sqrt (448 * rectangleFactor lo hi) ≤ C :=
    Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (rectangleFactor_uniform hd hD.1 hD.2) (by norm_num))
  have hWgain := (H2_normalMean_le hb ht hW' n).trans
    (mul_le_mul_of_nonneg_left (hGains s hs n hN hn) (by norm_num))
  rw [hRzero, zero_add, H2_congrOn_inset hSrep]
  calc
    _ ≤ Real.sqrt (448 * rectangleFactor lo hi) *
      H2 lo hi (fun p => a p.2) * H2 lo hi (normalMean n (normalJet s n w)) :=
        rectangle_H2_norm_mul (by linarith [hD.1]) (by linarith [hD.2]) hA hMean
    _ ≤ C * B * (14 * (G * (A n / (n : ℝ)))) := by
      apply mul_le_mul _ hWgain (H2_nonnegative _ _ _) (mul_nonneg hC hB)
      exact mul_le_mul hGeom hACoeff (H2_nonnegative _ _ _) hC
    _ = _ := by ring

end

end CriticalEuler.SourceGain

#print axioms CriticalEuler.SourceGain.H2_normalMean_le

#print axioms CriticalEuler.SourceGain.rawNormal_normalMean
#print axioms CriticalEuler.SourceGain.normalized_normalMean_source

#print axioms CriticalEuler.SourceGain.normalMean_classicalH2_at_inset

#print axioms CriticalEuler.SourceGain.sourceGain_of_normalMean
