import Mathlib
import NormalPullback
import NormalKernel

/-! The characteristic integral's weighted `L²` estimate and its Bochner representative. -/

open Set Filter MeasureTheory
open scoped BigOperators ENNReal Topology

namespace EulerNonexistence.NormalGain

abbrev Plane := NormalPullback.Plane
abbrev End := NormalPullback.End

/-- Integration of a jointly integrable kernel in the time variable agrees almost everywhere
with integration in real `L²`, whenever the time slices represent the kernel almost everywhere. -/
theorem coe_L2_integral_eq_pointwise_integral
    {T X : Type*} [MeasurableSpace T] [MeasurableSpace X]
    {ν : Measure T} [SFinite ν] {μ : Measure X} [IsFiniteMeasure μ]
    {F : T × X → ℝ} {H : T → Lp ℝ 2 μ}
    (hF : Integrable F (ν.prod μ)) (hH : Integrable H ν)
    (hrep : ∀ᵐ t ∂ν, (H t : X → ℝ) =ᵐ[μ] fun x ↦ F (t, x)) :
    ((∫ t, H t ∂ν : Lp ℝ 2 μ) : X → ℝ) =ᵐ[μ] fun x ↦ ∫ t, F (t, x) ∂ν := by
  let Havg : Lp ℝ 2 μ := ∫ t, H t ∂ν
  let G := fun x ↦ ∫ t, F (t, x) ∂ν
  have h1 : Integrable (Havg : X → ℝ) μ := by
    have h := integrableOn_Lp_of_measure_ne_top Havg (by norm_num : (1 : ℝ≥0∞) ≤ 2)
      (measure_ne_top μ (univ : Set X))
    simpa only [IntegrableOn, Measure.restrict_univ] using h
  have h2 : Integrable G μ := hF.integral_prod_right
  apply Integrable.ae_eq_of_forall_setIntegral_eq _ _ h1 h2
  intro s hs _
  let test : Lp ℝ 2 μ := indicatorConstLp 2 hs (measure_ne_top μ s) 1
  let L : Lp ℝ 2 μ →L[ℝ] ℝ := innerSL ℝ test
  have htest (f : Lp ℝ 2 μ) : L f = ∫ x in s, f x ∂μ := by
    exact L2.inner_indicatorConstLp_one hs (measure_ne_top μ s) f
  have hμs : Integrable F (ν.prod (μ.restrict s)) := by
    apply hF.mono_measure
    calc
      ν.prod (μ.restrict s) = (ν.restrict univ).prod (μ.restrict s) := by rw [Measure.restrict_univ]
      _ = (ν.prod μ).restrict (univ ×ˢ s) := Measure.prod_restrict _ _
      _ ≤ ν.prod μ := Measure.restrict_le_self
  change (∫ x in s, Havg x ∂μ) = ∫ x in s, G x ∂μ
  calc
    _ = L Havg := (htest Havg).symm
    _ = ∫ t, L (H t) ∂ν := (L.integral_comp_comm hH).symm
    _ = ∫ t, ∫ x in s, F (t, x) ∂μ ∂ν := by
      apply integral_congr_ae
      filter_upwards [hrep] with t ht
      rw [htest]
      exact integral_congr_ae (ae_restrict_of_ae ht)
    _ = ∫ x in s, G x ∂μ := (integral_prod F hμs).symm.trans (integral_prod_symm F hμs)

/-- A jointly measurable pointwise time envelope on a finite spatial domain yields an
integrable spacetime kernel. -/
theorem integrable_prod_of_time_envelope
    {T X : Type*} [MeasurableSpace T] [MeasurableSpace X]
    {ν : Measure T} {μ : Measure X} [IsFiniteMeasure μ]
    {F : T × X → ℝ} {bound : T → ℝ}
    (hmeas : AEStronglyMeasurable F (ν.prod μ)) (hbound : Integrable bound ν)
    (hdom : ∀ᵐ p ∂ν.prod μ, ‖F p‖ ≤ bound p.1) :
    Integrable F (ν.prod μ) := by
  have hprod : Integrable (fun p : T × X ↦ bound p.1 * (1 : ℝ)) (ν.prod μ) :=
    hbound.mul_prod (integrable_const 1)
  exact hprod.mono' hmeas (by simpa using hdom)

/-- A strongly measurable Banach-valued kernel with the scalar envelope of the manuscript
has a Bochner integral, and its norm gains a uniform factor `1/n`. -/
theorem bochner_kernel_gain (ε E₀ : ℝ) (hε : ε < 3 / 4) :
    ∃ K > 0, ∃ N : ℕ, ∀ n ≥ N, ∀ C M : ℝ, 0 ≤ C → 0 ≤ M →
      ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
        (H : ℝ → E),
        AEStronglyMeasurable H (volume.restrict (Ioi (0 : ℝ))) →
        (∀ᵐ u ∂volume.restrict (Ioi (0 : ℝ)),
          ‖H u‖ ≤ (C * M) * NormalKernel.kernel (3 / 2 - 2 * ε) E₀ n u) →
        IntegrableOn H (Ioi (0 : ℝ)) ∧ ‖∫ u in Ioi (0 : ℝ), H u‖ ≤ K * C * M / (n : ℝ) := by
  obtain ⟨K, hK, N, hN⟩ := NormalKernel.backward_kernel_gain hε E₀
  refine ⟨K, hK, N, ?_⟩
  intro n hn C M hC hM E _ _ _ H hmeas hdom
  have hkn := (hN n hn).1.const_mul (C * M)
  refine ⟨hkn.mono' hmeas hdom, ?_⟩
  calc
    _ ≤ ∫ u in Ioi (0 : ℝ), (C * M) * NormalKernel.kernel (3 / 2 - 2 * ε) E₀ n u :=
      norm_integral_le_of_norm_le hkn hdom
    _ = (C * M) * ∫ u in Ioi (0 : ℝ), NormalKernel.kernel (3 / 2 - 2 * ε) E₀ n u :=
      integral_const_mul _ _
    _ ≤ (C * M) * (K / (n : ℝ)) := mul_le_mul_of_nonneg_left (hN n hn).2 (mul_nonneg hC hM)
    _ = _ := by ring

noncomputable def derivativeWeight (σ : ℝ) (n : ℕ) : ℝ := σ ^ n / (n.factorial : ℝ)

/-- The change of inset in the normalized derivatives contributes exactly `exp(n ε u)`. -/
theorem derivativeWeight_at_backward_inset (σ ε u : ℝ) (n : ℕ) :
    derivativeWeight σ n =
      Real.exp ((n : ℝ) * ε * u) * derivativeWeight (σ * Real.exp (-ε * u)) n := by
  unfold derivativeWeight
  rw [mul_pow, ← Real.exp_natCast_mul, ← mul_div_assoc]
  congr 1
  rw [mul_left_comm, ← Real.exp_add]
  have he : (n : ℝ) * ε * u + (n : ℝ) * (-ε * u) = 0 := by ring
  rw [he, Real.exp_zero, mul_one]

/-- Fixed-order product and composition coefficients after up to three derivatives. The actual
bound on such coefficients is a hypothesis of the pullback theorem below. -/
noncomputable def coefficientEnvelope (ε E₀ : ℝ) (n : ℕ) (u : ℝ) : ℝ :=
  (1 + (n : ℝ) * u) ^ 3 * Real.exp (-(n : ℝ) * (3 / 2 - ε) * u + E₀ * u)

private theorem envelope_after_chart_pullback (σ ε E₀ C u : ℝ) (n : ℕ) :
    derivativeWeight σ n * (C * coefficientEnvelope ε E₀ n u) * Real.exp (3 * u / 4) =
      (C * NormalKernel.kernel (3 / 2 - 2 * ε) (E₀ + 3 / 4) n u) *
        derivativeWeight (σ * Real.exp (-ε * u)) n := by
  rw [derivativeWeight_at_backward_inset σ ε u n]
  unfold coefficientEnvelope NormalKernel.kernel
  have he : Real.exp ((n : ℝ) * ε * u) *
      Real.exp (-(n : ℝ) * (3 / 2 - ε) * u + E₀ * u) * Real.exp (3 * u / 4) =
      Real.exp (-(n : ℝ) * (3 / 2 - 2 * ε) * u + (E₀ + 3 / 4) * u) := by
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1
    ring
  rw [← he]
  ring

/-- For a single differentiated characteristic term, the weighted norm bound follows from
actual change of variables and inclusion in the moving inset. The coefficient estimate
contains the normal damping and the polynomial factor from fixed-order derivatives. -/
theorem weighted_chart_pullback_L2_bound
    {n : ℕ} {σ b₀ left right ε E₀ C M u : ℝ}
    (hσ : 0 ≤ σ) (hu : 0 ≤ u) (hC : 0 ≤ C) (hM : 0 ≤ M)
    (P : Plane → Plane) (J : Plane → End)
    (hInj : InjOn P (NormalPullback.insetRectangle b₀ left right σ))
    (hDeriv : ∀ p ∈ NormalPullback.insetRectangle b₀ left right σ,
      HasFDerivWithinAt P (J p) (NormalPullback.insetRectangle b₀ left right σ) p)
    (hDet : ∀ p ∈ NormalPullback.insetRectangle b₀ left right σ,
      (J p).det = Real.exp (-(3 * u / 2)))
    (hMap : MapsTo P (NormalPullback.insetRectangle b₀ left right σ)
      (NormalPullback.insetRectangle b₀ left right (σ * Real.exp (-ε * u))))
    (w coeff : Plane → ℝ)
    (H : Lp ℝ 2 (volume.restrict (NormalPullback.insetRectangle b₀ left right σ)))
    (hCoeff : ∀ p ∈ NormalPullback.insetRectangle b₀ left right σ,
      |coeff p| ≤ C * coefficientEnvelope ε E₀ n u)
    (hSource : ENNReal.ofReal (derivativeWeight (σ * Real.exp (-ε * u)) n) *
      eLpNorm w 2 (volume.restrict (NormalPullback.insetRectangle b₀ left right
        (σ * Real.exp (-ε * u)))) ≤ ENNReal.ofReal M)
    (hrep : (H : Plane → ℝ) =ᵐ[volume.restrict (NormalPullback.insetRectangle b₀ left right σ)]
      (fun p ↦ derivativeWeight σ n * coeff p * w (P p))) :
    ‖H‖ ≤ (C * M) * NormalKernel.kernel (3 / 2 - 2 * ε) (E₀ + 3 / 4) n u := by
  let s := NormalPullback.insetRectangle b₀ left right σ
  let t := NormalPullback.insetRectangle b₀ left right (σ * Real.exp (-ε * u))
  let c := C * coefficientEnvelope ε E₀ n u
  let B := C * NormalKernel.kernel (3 / 2 - 2 * ε) (E₀ + 3 / 4) n u
  have hs : MeasurableSet s := measurableSet_Ioo.prod measurableSet_Ioo
  have hws : 0 ≤ derivativeWeight σ n := by unfold derivativeWeight; positivity
  have hc : 0 ≤ c := by unfold c coefficientEnvelope; positivity
  have hB : 0 ≤ B := by unfold B NormalKernel.kernel; positivity
  have hPoint : ∀ᵐ p ∂volume.restrict s, ‖H p‖ ≤ (derivativeWeight σ n * c) * ‖w (P p)‖ := by
    filter_upwards [hrep, ae_restrict_mem hs] with p hp hps
    rw [hp, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg hws]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hCoeff p hps) hws) (abs_nonneg _)
  have hP : eLpNorm (w ∘ P) 2 (volume.restrict s) ≤
      ENNReal.ofReal (Real.exp (3 * u / 4)) * eLpNorm w 2 (volume.restrict t) := by
    rw [NormalPullback.eLpNorm_two_backward_of_det hs hInj hDeriv hDet w]
    gcongr
    exact hMap.image_subset
  have hNorm : eLpNorm H 2 (volume.restrict s) ≤
      ENNReal.ofReal (B * M) := by
    calc
      _ ≤ ENNReal.ofReal (derivativeWeight σ n * c) * eLpNorm (w ∘ P) 2 (volume.restrict s) :=
        eLpNorm_le_mul_eLpNorm_of_ae_le_mul (Lp.aestronglyMeasurable H) hPoint 2
      _ ≤ ENNReal.ofReal (derivativeWeight σ n * c) *
          (ENNReal.ofReal (Real.exp (3 * u / 4)) * eLpNorm w 2 (volume.restrict t)) := by
        gcongr
      _ = ENNReal.ofReal B *
          (ENNReal.ofReal (derivativeWeight (σ * Real.exp (-ε * u)) n) *
            eLpNorm w 2 (volume.restrict t)) := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul (mul_nonneg hws hc),
          show derivativeWeight σ n * c * Real.exp (3 * u / 4) =
            B * derivativeWeight (σ * Real.exp (-ε * u)) n
            from envelope_after_chart_pullback σ ε E₀ C u n,
          ENNReal.ofReal_mul hB, mul_assoc]
      _ ≤ ENNReal.ofReal B * ENNReal.ofReal M := by gcongr
      _ = ENNReal.ofReal (B * M) := (ENNReal.ofReal_mul hB).symm
  rw [Lp.norm_def]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hNorm).trans_eq
    ((ENNReal.toReal_ofReal (mul_nonneg hB hM)).trans (by dsimp [B]; ring))

/-- Actual scalar `L²` integration of a weighted characteristic term gains `1/n`, uniformly in
the rectangle inset. The initial input is the estimate for each differentiated coefficient on
the backward map, not a norm estimate for an abstract time family. -/
theorem weighted_chart_time_integral_gain (ε E₀ : ℝ) (hε : ε < 3 / 4) :
    ∃ K > 0, ∃ N : ℕ, ∀ n ≥ N, ∀ σ b₀ left right C M : ℝ,
      0 ≤ σ → 0 ≤ C → 0 ≤ M →
      let R := NormalPullback.insetRectangle b₀ left right σ
      let R' := fun u ↦ NormalPullback.insetRectangle b₀ left right (σ * Real.exp (-ε * u))
      ∀ (P : ℝ → Plane → Plane) (J : ℝ → Plane → End) (w : Plane → ℝ)
        (coeff : ℝ → Plane → ℝ)
        (H : ℝ → Lp ℝ 2 (volume.restrict R)),
        (∀ u > 0, InjOn (P u) R) →
        (∀ u > 0, ∀ p ∈ R, HasFDerivWithinAt (P u) (J u p) R p) →
        (∀ u > 0, ∀ p ∈ R, (J u p).det = Real.exp (-(3 * u / 2))) →
        (∀ u > 0, MapsTo (P u) R (R' u)) →
        (∀ u > 0, ∀ p ∈ R, |coeff u p| ≤ C * coefficientEnvelope ε E₀ n u) →
        (∀ u > 0, ENNReal.ofReal (derivativeWeight (σ * Real.exp (-ε * u)) n) *
          eLpNorm w 2 (volume.restrict (R' u)) ≤ ENNReal.ofReal M) →
        (∀ u > 0, (H u : Plane → ℝ) =ᵐ[volume.restrict R]
          (fun p ↦ derivativeWeight σ n * coeff u p * w (P u p))) →
        AEStronglyMeasurable H (volume.restrict (Ioi (0 : ℝ))) →
        IntegrableOn H (Ioi (0 : ℝ)) ∧ ‖∫ u in Ioi (0 : ℝ), H u‖ ≤ K * C * M / (n : ℝ) := by
  obtain ⟨K, hK, N, hN⟩ := bochner_kernel_gain ε (E₀ + 3 / 4) hε
  refine ⟨K, hK, N, ?_⟩
  intro n hn σ b₀ left right C M hσ hC hM
  dsimp only
  intro P J w coeff H hInj hDeriv hDet hMap hCoeff hSource hRep hMeas
  refine hN n hn C M hC hM H hMeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
  exact weighted_chart_pullback_L2_bound hσ hu.le hC hM (P u) (J u)
    (hInj u hu) (hDeriv u hu) (hDet u hu) (hMap u hu) w (coeff u) (H u)
    (hCoeff u hu) (hSource u hu) (hRep u hu)

/-- The real square-integral norm of a finite derivative jet is bounded by the sum of its
individual `L²` class norms. This is the comparison with the Cartesian `H²` norm. -/
theorem finite_jet_square_integral_le_sum_L2
    {ι X : Type*} [Fintype ι] [MeasurableSpace X] {μ : Measure X}
    (jet : ι → X → ℝ) (A : ι → Lp ℝ 2 μ)
    (hrep : ∀ i, jet i =ᵐ[μ] (A i : X → ℝ)) :
    Real.sqrt (∫ x, ∑ i, jet i x ^ 2 ∂μ) ≤ ∑ i, ‖A i‖ := by
  have heq (i : ι) : (∫ x, jet i x ^ 2 ∂μ) = ‖A i‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hrep i] with x hx
    rw [hx]
    change (A i x) ^ 2 = A i x * A i x
    ring
  have hint (i : ι) : Integrable (fun x ↦ jet i x ^ 2) μ := by
    have hsq : (fun x ↦ A i x ^ 2) =ᵐ[μ] (fun x ↦ jet i x ^ 2) := by
      filter_upwards [(hrep i).symm] with x hx using congrArg (fun z : ℝ ↦ z ^ 2) hx
    exact ((Lp.memLp (A i)).integrable_sq).congr hsq
  rw [integral_finsetSum (s := Finset.univ) (fun i _ ↦ hint i)]
  simp_rw [heq]
  exact (Real.sqrt_le_iff).mpr
    ⟨Finset.sum_nonneg (fun _ _ ↦ norm_nonneg _),
      Finset.sum_sq_le_sq_sum_of_nonneg (fun _ _ ↦ norm_nonneg _)⟩

/-- Combining a finite family of actual pointwise characteristic integrals with their
Bochner `L²` representatives gives the fixed-order derivative-jet estimate. -/
theorem finite_jet_integral_gain
    {ι X T : Type*} [Fintype ι] [MeasurableSpace X] [MeasurableSpace T]
    {μ : Measure X} [IsFiniteMeasure μ] {ν : Measure T} [SFinite ν]
    (w : ℝ) (hw : 0 ≤ w) (jet : ι → X → ℝ)
    (kernel : ι → T × X → ℝ) (family : ι → T → Lp ℝ 2 μ)
    (hF : ∀ i, Integrable (kernel i) (ν.prod μ))
    (hH : ∀ i, Integrable (family i) ν)
    (hrep : ∀ i, ∀ᵐ t ∂ν, (family i t : X → ℝ) =ᵐ[μ] fun x ↦ kernel i (t, x))
    (hj : ∀ i, (fun x ↦ w * jet i x) =ᵐ[μ] fun x ↦ ∫ t, kernel i (t, x) ∂ν)
    {bound : ℝ} (hnorm : ∀ i, ‖∫ t, family i t ∂ν‖ ≤ bound) :
    w * Real.sqrt (∫ x, ∑ i, jet i x ^ 2 ∂μ) ≤ (Fintype.card ι : ℝ) * bound := by
  let A := fun i ↦ ∫ t, family i t ∂ν
  have hA (i : ι) : (fun x ↦ w * jet i x) =ᵐ[μ] (A i : X → ℝ) :=
    (hj i).trans (coe_L2_integral_eq_pointwise_integral (hF i) (hH i) (hrep i)).symm
  have hmain := finite_jet_square_integral_le_sum_L2 (fun i x ↦ w * jet i x) A hA
  have hs : (fun x ↦ ∑ i, (w * jet i x) ^ 2) = fun x ↦ w ^ 2 * ∑ i, jet i x ^ 2 := by
    funext x
    simp only [mul_pow, Finset.mul_sum]
  rw [hs, integral_const_mul, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hw] at hmain
  refine hmain.trans ?_
  calc
    _ ≤ ∑ _i : ι, bound := Finset.sum_le_sum (fun i _ ↦ hnorm i)
    _ = _ := by simp

/-- On a finite spatial domain, the integrable (L²) envelope also yields integrability of the
jointly measurable scalar kernel. -/
theorem integrable_prod_of_integrable_L2_representatives
    {T X : Type*} [MeasurableSpace T] [MeasurableSpace X]
    {ν : Measure T} {μ : Measure X} [IsFiniteMeasure μ]
    {F : T × X → ℝ} {H : T → Lp ℝ 2 μ}
    (hmeas : AEStronglyMeasurable F (ν.prod μ)) (hH : Integrable H ν)
    (hrep : ∀ᵐ t ∂ν, (H t : X → ℝ) =ᵐ[μ] fun x ↦ F (t, x)) :
    Integrable F (ν.prod μ) := by
  let c : ℝ≥0∞ := μ univ ^ ((1 : ℝ) / 2)
  have hc : c ≠ ∞ := ENNReal.rpow_ne_top_of_nonneg (by norm_num) (measure_ne_top μ univ)
  have h1 (g : Lp ℝ 2 μ) : Integrable (g : X → ℝ) μ := by
    have h := integrableOn_Lp_of_measure_ne_top g (by norm_num : (1 : ℝ≥0∞) ≤ 2)
      (measure_ne_top μ (univ : Set X))
    simpa only [IntegrableOn, Measure.restrict_univ] using h
  have hfiber (g : Lp ℝ 2 μ) : (∫ x, ‖g x‖ ∂μ) ≤ c.toReal * ‖g‖ := by
    have hHolder : eLpNorm g 1 μ ≤ eLpNorm g 2 μ * c := by
      have h := eLpNorm_le_eLpNorm_mul_rpow_measure_univ
        (by norm_num : (1 : ℝ≥0∞) ≤ 2) (Lp.aestronglyMeasurable g)
      convert h using 2; norm_num [c]
    have h := ENNReal.toReal_mono (ENNReal.mul_ne_top (Lp.eLpNorm_ne_top g) hc) hHolder
    rwa [eLpNorm_one_eq_lintegral_eNorm (Lp.aestronglyMeasurable g),
      ← integral_norm_eq_lintegral_eNorm (Lp.aestronglyMeasurable g),
      ENNReal.toReal_mul, ← Lp.norm_def, mul_comm] at h
  refine (integrable_prod_iff hmeas).2 ⟨?_, ?_⟩
  · filter_upwards [hrep] with t ht
    exact (h1 (H t)).congr ht
  · refine (hH.norm.const_mul c.toReal).mono' hmeas.norm.integral_prod_right' ?_
    filter_upwards [hrep] with t ht
    have hi : (∫ x, ‖F (t, x)‖ ∂μ) = ∫ x, ‖H t x‖ ∂μ := by
      apply integral_congr_ae
      filter_upwards [ht] with x hx
      rw [hx]
    rw [Real.norm_of_nonneg (integral_nonneg fun x ↦ norm_nonneg _), hi]
    exact hfiber (H t)

/-- The (L²) class of a continuous time slice varies continuously on a compact spatial type. -/
theorem continuous_L2_representative_of_joint_continuity
    {T X : Type*} [TopologicalSpace T] [TopologicalSpace X]
    [MeasurableSpace X] [BorelSpace X] [CompactSpace X]
    {μ : Measure X} [IsFiniteMeasure μ]
    {F : T × X → ℝ} (hF : Continuous F) :
    ∃ H : T → Lp ℝ 2 μ, Continuous H ∧
      ∀ t, (H t : X → ℝ) =ᵐ[μ] fun x ↦ F (t, x) := by
  let fc : C(T × X, ℝ) := ⟨F, hF⟩
  let J := ContinuousMap.toLp (E := ℝ) (2 : ℝ≥0∞) μ ℝ
  exact ⟨J ∘ fc.curry, J.continuous.comp fc.curry.continuous,
    fun t ↦ ContinuousMap.coeFn_toLp μ (fc.curry t)⟩

/-- The same continuity statement for a finite ambient measure carried on a compact set. -/
theorem continuous_L2_representative_of_joint_continuity_on_compact
    {T X : Type*} [TopologicalSpace T] [TopologicalSpace X] [T2Space X]
    [MeasurableSpace X] [BorelSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    {K : Set X} (hK : IsCompact K) (hNonempty : K.Nonempty) (hμ : ∀ᵐ x ∂μ, x ∈ K)
    {F : T × X → ℝ} (hF : Continuous (fun p : T × K ↦ F (p.1, p.2))) :
    ∃ H : T → Lp ℝ 2 μ, Continuous H ∧
      ∀ t, (H t : X → ℝ) =ᵐ[μ] fun x ↦ F (t, x) := by
  classical
  letI : CompactSpace K := isCompact_iff_compactSpace.mp hK
  letI : Nonempty K := nonempty_subtype.mpr hNonempty
  let e : K → X := Subtype.val
  have he : MeasurableEmbedding e := MeasurableEmbedding.subtypeVal hK.measurableSet
  let r : X → K := he.invFun
  have hr : Measurable r := he.measurable_invFun
  have hleft : Function.LeftInverse r e := he.leftInverse_invFun
  let μK : Measure K := μ.map r
  haveI : IsFiniteMeasure μK := Measure.isFiniteMeasure_map μ r
  have hmr : MeasurePreserving r μ μK := ⟨hr, rfl⟩
  obtain ⟨H, hH, heq⟩ := continuous_L2_representative_of_joint_continuity (μ := μK) hF
  let J := Lp.compMeasurePreserving (E := ℝ) (p := 2) r hmr
  refine ⟨J ∘ H, (Lp.isometry_compMeasurePreserving hmr).continuous.comp hH, fun t ↦ ?_⟩
  refine (Lp.coeFn_compMeasurePreserving (H t) hmr).trans ?_
  have hh : ∀ᵐ x ∂μ, H t (r x) = F (t, e (r x)) := ae_of_ae_map hr.aemeasurable (heq t)
  filter_upwards [hh, hμ] with x hx hxK
  change H t (r x) = F (t, x)
  have hback : e (r x) = x := congrArg e (hleft (⟨x, hxK⟩ : K))
  rw [hx, hback]

/-- Continuity on positive times gives strongly measurable (L²) slice representatives. -/
theorem stronglyMeasurable_L2_representative_from_positive_time
    {X : Type*} [TopologicalSpace X] [T2Space X] [MeasurableSpace X] [BorelSpace X]
    {μ : Measure X} [IsFiniteMeasure μ]
    {K : Set X} (hK : IsCompact K) (hNonempty : K.Nonempty) (hμ : ∀ᵐ x ∂μ, x ∈ K)
    {F : ℝ × X → ℝ} (hF : Continuous (fun p : (Ioi (0 : ℝ)) × K ↦ F (p.1, p.2))) :
    ∃ H : ℝ → Lp ℝ 2 μ, StronglyMeasurable H ∧
      ∀ t > 0, (H t : X → ℝ) =ᵐ[μ] fun x ↦ F (t, x) := by
  obtain ⟨G, hG, hrep⟩ := continuous_L2_representative_of_joint_continuity_on_compact
    hK hNonempty hμ (F := fun p : (Ioi (0 : ℝ)) × X ↦ F (p.1, p.2)) hF
  have he : MeasurableEmbedding (Subtype.val : Ioi (0 : ℝ) → ℝ) :=
    MeasurableEmbedding.subtypeVal measurableSet_Ioi
  obtain ⟨H, hH, hHG⟩ := he.exists_stronglyMeasurable_extend hG.stronglyMeasurable
    (fun _ ↦ ⟨0⟩)
  refine ⟨H, hH, fun t ht ↦ ?_⟩
  have heq : H t = G ⟨t, ht⟩ := congrFun hHG (⟨t, ht⟩ : Ioi (0 : ℝ))
  rw [heq]
  exact hrep ⟨t, ht⟩

/-- Continuity on positive times and the spatial compact set gives jointly measurable slices
up to product-null sets for the restricted time and space measures. -/
theorem aestronglyMeasurable_prod_from_positive_time
    {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
    [MeasurableSpace X] [BorelSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    {K : Set X} (hK : IsCompact K) (hμ : ∀ᵐ x ∂μ, x ∈ K)
    {F : ℝ × X → ℝ} (hF : Continuous (fun p : (Ioi (0 : ℝ)) × K ↦ F (p.1, p.2))) :
    AEStronglyMeasurable F ((volume.restrict (Ioi (0 : ℝ))).prod μ) := by
  let ν := volume.restrict (Ioi (0 : ℝ))
  have he : MeasurableEmbedding (Prod.map (Subtype.val : Ioi (0 : ℝ) → ℝ)
      (Subtype.val : K → X)) :=
    (MeasurableEmbedding.subtypeVal measurableSet_Ioi).prodMap
      (MeasurableEmbedding.subtypeVal hK.measurableSet)
  obtain ⟨G, hG, hGF⟩ := he.exists_stronglyMeasurable_extend hF.stronglyMeasurable
    (fun _ ↦ ⟨(0 : ℝ)⟩)
  apply hG.aestronglyMeasurable.congr
  have hm : ∀ᵐ p ∂ν.prod μ, p ∈ Ioi (0 : ℝ) ×ˢ K := by
    apply (Measure.ae_prod_mem_iff_ae_ae_mem (measurableSet_Ioi.prod hK.measurableSet)).2
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with t ht
    filter_upwards [hμ] with x hx
    exact ⟨ht, hx⟩
  filter_upwards [hm] with p hp
  exact congrFun hGF ((⟨p.1, hp.1⟩ : Ioi (0 : ℝ)), (⟨p.2, hp.2⟩ : K))


/-- Joint continuity on the positive-time compact spatial slab supplies actual time (L²)
representatives. The scalar characteristic integral itself belongs to (L²) and gains (1/n). -/
theorem weighted_chart_pointwise_time_integral_gain (ε E₀ : ℝ) (hε : ε < 3 / 4) :
    ∃ A > 0, ∃ N : ℕ, ∀ n ≥ N, ∀ σ b₀ left right C M : ℝ,
      0 ≤ σ → 0 ≤ C → 0 ≤ M →
      let R := NormalPullback.insetRectangle b₀ left right σ
      let R' := fun u ↦ NormalPullback.insetRectangle b₀ left right (σ * Real.exp (-ε * u))
      ∀ (K : Set Plane) (P : ℝ → Plane → Plane) (J : ℝ → Plane → End)
        (w : Plane → ℝ) (coeff : ℝ → Plane → ℝ),
        IsCompact K → K.Nonempty → R ⊆ K →
        (∀ u > 0, InjOn (P u) R) →
        (∀ u > 0, ∀ p ∈ R, HasFDerivWithinAt (P u) (J u p) R p) →
        (∀ u > 0, ∀ p ∈ R, (J u p).det = Real.exp (-(3 * u / 2))) →
        (∀ u > 0, MapsTo (P u) R (R' u)) →
        (∀ u > 0, ∀ p ∈ R, |coeff u p| ≤ C * coefficientEnvelope ε E₀ n u) →
        (∀ u > 0, ENNReal.ofReal (derivativeWeight (σ * Real.exp (-ε * u)) n) *
          eLpNorm w 2 (volume.restrict (R' u)) ≤ ENNReal.ofReal M) →
        (Continuous (fun p : (Ioi (0 : ℝ)) × K ↦
          derivativeWeight σ n * coeff p.1 p.2 * w (P p.1 p.2))) →
        let G := fun p ↦ ∫ u in Ioi (0 : ℝ), derivativeWeight σ n * coeff u p * w (P u p)
        MemLp G 2 (volume.restrict R) ∧
          eLpNorm G 2 (volume.restrict R) ≤ ENNReal.ofReal (A * C * M / (n : ℝ)) := by
  obtain ⟨A, hA, N, hN⟩ := weighted_chart_time_integral_gain ε E₀ hε
  refine ⟨A, hA, N, ?_⟩
  intro n hn σ b₀ left right C M hσ hC hM
  dsimp only
  intro K P J w coeff hK hKne hRK hInj hDeriv hDet hMap hCoeff hSource hCont
  let R := NormalPullback.insetRectangle b₀ left right σ
  let μ : Measure Plane := volume.restrict R
  let ν : Measure ℝ := volume.restrict (Ioi (0 : ℝ))
  let F := fun p : ℝ × Plane ↦ derivativeWeight σ n * coeff p.1 p.2 * w (P p.1 p.2)
  haveI : IsFiniteMeasure μ :=
    isFiniteMeasure_restrict.mpr ((measure_mono hRK).trans_lt hK.measure_lt_top).ne
  have hs : MeasurableSet R := measurableSet_Ioo.prod measurableSet_Ioo
  have hμ : ∀ᵐ p ∂μ, p ∈ K := (ae_restrict_mem hs).mono hRK
  obtain ⟨H, hH, hRep⟩ := stronglyMeasurable_L2_representative_from_positive_time
    hK hKne hμ (F := F) hCont
  obtain ⟨hInt, hNorm⟩ := hN n hn σ b₀ left right C M hσ hC hM P J w coeff H
    hInj hDeriv hDet hMap hCoeff hSource hRep hH.aestronglyMeasurable
  have hRepAE : ∀ᵐ u ∂ν, (H u : Plane → ℝ) =ᵐ[μ] fun p ↦ F (u, p) :=
    (ae_restrict_mem measurableSet_Ioi).mono hRep
  have hMeas := aestronglyMeasurable_prod_from_positive_time hK hμ (F := F) hCont
  have hIntProd := integrable_prod_of_integrable_L2_representatives hMeas hInt hRepAE
  let I : Lp ℝ 2 μ := ∫ u, H u ∂ν
  have hPoint := coe_L2_integral_eq_pointwise_integral hIntProd hInt hRepAE
  change (I : Plane → ℝ) =ᵐ[μ] (fun p ↦ ∫ u, F (u, p) ∂ν) at hPoint
  refine ⟨(memLp_congr_ae hPoint).mp (Lp.memLp I), ?_⟩
  have hResult := ENNReal.ofReal_le_ofReal hNorm
  change ENNReal.ofReal ‖I‖ ≤ _ at hResult
  rwa [Lp.norm_def, ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top I), eLpNorm_congr_ae hPoint]
    at hResult

end EulerNonexistence.NormalGain

#print axioms EulerNonexistence.NormalGain.coe_L2_integral_eq_pointwise_integral
#print axioms EulerNonexistence.NormalGain.integrable_prod_of_time_envelope
#print axioms EulerNonexistence.NormalGain.bochner_kernel_gain
#print axioms EulerNonexistence.NormalGain.derivativeWeight_at_backward_inset
#print axioms EulerNonexistence.NormalGain.weighted_chart_pullback_L2_bound
#print axioms EulerNonexistence.NormalGain.weighted_chart_time_integral_gain
#print axioms EulerNonexistence.NormalGain.finite_jet_square_integral_le_sum_L2
#print axioms EulerNonexistence.NormalGain.finite_jet_integral_gain
#print axioms EulerNonexistence.NormalGain.integrable_prod_of_integrable_L2_representatives
#print axioms EulerNonexistence.NormalGain.continuous_L2_representative_of_joint_continuity
#print axioms EulerNonexistence.NormalGain.continuous_L2_representative_of_joint_continuity_on_compact
#print axioms EulerNonexistence.NormalGain.stronglyMeasurable_L2_representative_from_positive_time
#print axioms EulerNonexistence.NormalGain.aestronglyMeasurable_prod_from_positive_time
#print axioms EulerNonexistence.NormalGain.weighted_chart_pointwise_time_integral_gain
