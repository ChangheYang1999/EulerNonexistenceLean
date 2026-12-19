import CharacteristicBootstrap

/-! The unweighted physical characteristic and its exact normal-jet representation. -/

open Set Filter Function MeasureTheory
open scoped Topology ContDiff Interval

namespace EulerNonexistence.ActualBackwardIdentity

open CharacteristicBootstrap

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

omit [CompleteSpace E] in
private theorem scaled_jet_derivative {f : ℝ → E} {b β : ℝ} {n : ℕ}
    (h : DifferentiableAt ℝ (iteratedDeriv n f) (β * b)) :
    HasDerivAt (fun x => β ^ n • iteratedDeriv n f (β * x))
      (β ^ (n + 1) • iteratedDeriv (n + 1) f (β * b)) b := by
  simpa only [Function.comp_def, Pi.smul_def, smul_smul, pow_succ, iteratedDeriv_succ] using
    (h.hasDerivAt.scomp b (by simpa using (hasDerivAt_id b).const_mul β)).const_smul (β ^ n)

/-- Integrate the genuine backward triangular transport on its finite time segment.
The two scalar time equations are those of the center trajectory and normal contraction. -/
theorem triangular_transport_finite_characteristic
    {Y W : ℝ × ℝ → E} {f A β γ : ℝ → ℝ} {b t T : ℝ}
    (hT : 0 ≤ T) (hβ₀ : β 0 = 1) (hγ₀ : γ 0 = t)
    (hβ : ∀ u ≥ 0, HasDerivWithinAt β (-A (γ u) * β u) (Ici 0) u)
    (hγ : ∀ u ≥ 0, HasDerivWithinAt γ (-f (γ u)) (Ici 0) u)
    (hY : ∀ u ∈ Icc 0 T, DifferentiableAt ℝ Y (β u * b, γ u))
    (hW : ∀ u ∈ Icc 0 T,
      fderiv ℝ Y (β u * b, γ u) (A (γ u) * (β u * b), f (γ u)) = W (β u * b, γ u))
    (hCont : ContinuousOn (fun u => W (β u * b, γ u)) (Icc 0 T)) :
      Y (β T * b, γ T) = Y (b,t) - ∫ u in 0..T, W (β u * b, γ u) := by
  let P := fun u => (β u * b, γ u)
  have hD (u : ℝ) (hu : u ∈ Icc 0 T) :
      HasDerivWithinAt (Y ∘ P) (-W (P u)) (Ici 0) u := by
    have hp : HasDerivWithinAt P (-(A (γ u) * (β u * b), f (γ u))) (Ici 0) u := by
      convert ((hβ u hu.1).mul_const b).prodMk (hγ u hu.1) using 1
      ext <;> simp; ring
    have h := (hY u hu).hasFDerivAt.comp_hasDerivWithinAt u hp
    simpa only [map_neg, hW u hu] using h
  have hYcont : ContinuousOn (Y ∘ P) (Icc 0 T) :=
    fun u hu => ((hD u hu).continuousWithinAt).mono Icc_subset_Ici_self
  have hCompat : ContinuousOn (fun u => -W (P u)) (uIcc 0 T) := by
    simpa only [uIcc_of_le hT, P, Pi.neg_def] using hCont.neg
  have hInt := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hT hYcont
    (fun u hu => (hD u (Ioo_subset_Icc_self hu)).mono (fun x hx => hu.1.le.trans hx.le))
    hCompat.intervalIntegrable
  simp only [intervalIntegral.integral_neg, comp_apply, P, hβ₀, hγ₀, one_mul] at hInt
  exact (sub_eq_iff_eq_add.mp hInt.symm).trans (by abel)

omit [CompleteSpace E] in
/-- The normal commutation of the actual finite-time characteristic needs
the derivatives only along the local trapped rectangle and inside its normal slice. -/
theorem local_finite_commuted_characteristic
    {Y W : ℝ → ℝ → E} {β : ℝ → ℝ} {l r T : ℝ} {n : ℕ}
    (hT : 0 ≤ T) (hβ₀ : β 0 = 1)
    (hY : ∀ i < n, ∀ u ∈ Icc 0 T, ∀ b ∈ Ioo l r,
      DifferentiableAt ℝ (iteratedDeriv i (Y u)) (β u * b))
    (hW : ∀ i < n, ∀ u ∈ Icc 0 T, ∀ b ∈ Ioo l r,
      DifferentiableAt ℝ (iteratedDeriv i (W u)) (β u * b))
    (hCont : ∀ i ≤ n, ContinuousOn
      (fun x : ℝ × ℝ => β x.2 ^ i • iteratedDeriv i (W x.2) (β x.2 * x.1))
      (Icc l r ×ˢ Icc 0 T))
    (hEq : ∀ b ∈ Ioo l r, Y T (β T * b) = Y 0 b - ∫ u in 0..T, W u (β u * b)) :
    ∀ b ∈ Ioo l r, β T ^ n • iteratedDeriv n (Y T) (β T * b) =
      iteratedDeriv n (Y 0) b - ∫ u in 0..T, β u ^ n • iteratedDeriv n (W u) (β u * b) := by
  have hCore : ∀ i ≤ n, ∀ b ∈ Ioo l r,
      β T ^ i • iteratedDeriv i (Y T) (β T * b) =
      iteratedDeriv i (Y 0) b - ∫ u in 0..T, β u ^ i • iteratedDeriv i (W u) (β u * b) := by
    intro i
    induction i with
    | zero =>
      intro _ b hb
      simpa only [iteratedDeriv_zero, pow_zero, one_smul] using hEq b hb
    | succ i ih =>
      intro hi b hb
      have hi' : i < n := lt_of_lt_of_le (Nat.lt_succ_self i) hi
      have hL := scaled_jet_derivative (hY i hi' T ⟨hT,le_rfl⟩ b hb)
      have hR₀ : HasDerivAt (iteratedDeriv i (Y 0)) (iteratedDeriv (i + 1) (Y 0) b) b := by
        rw [iteratedDeriv_succ]
        have hh := hY i hi' 0 ⟨le_rfl,hT⟩ b hb
        rw [hβ₀, one_mul] at hh
        exact hh.hasDerivAt
      have hR₁ := finite_time_parameter_derivative
        (F := fun b u => β u ^ i • iteratedDeriv i (W u) (β u * b))
        (F' := fun b u => β u ^ (i + 1) • iteratedDeriv (i + 1) (W u) (β u * b))
        hb hT (hCont i hi'.le) (hCont (i + 1) hi)
        (fun u hu b hb => scaled_jet_derivative (hW i hi' u hu b hb))
      have hGerm :
          (fun x => β T ^ i • iteratedDeriv i (Y T) (β T * x)) =ᶠ[𝓝 b]
          (fun x => iteratedDeriv i (Y 0) x -
            ∫ u in 0..T, β u ^ i • iteratedDeriv i (W u) (β u * x)) :=
        Filter.mem_of_superset (isOpen_Ioo.mem_nhds hb) (ih hi'.le)
      exact hL.unique ((hR₀.sub hR₁).congr_of_eventuallyEq hGerm)
  exact hCore n le_rfl

omit [CompleteSpace E] in
/-- The actual infinite-time unweighted identity from the finite characteristic.
Exponential normal contraction gives integrability and removes the boundary term. -/
theorem infinite_commuted_characteristic
    {Y W : ℝ → ℝ → E} {β : ℝ → ℝ} {l r b κ C : ℝ} {n : ℕ}
    (hb : b ∈ Ioo l r) (hn : 0 < n) (hκ : 0 < κ) (_hC : 0 ≤ C) (hβ₀ : β 0 = 1)
    (hβ : ∀ u ≥ 0, 0 ≤ β u ∧ β u ≤ Real.exp (-κ * u))
    (hJY : ∀ i < n, ∀ u ≥ 0, ∀ x ∈ Ioo l r,
      DifferentiableAt ℝ (iteratedDeriv i (Y u)) (β u * x))
    (hJW : ∀ i < n, ∀ u ≥ 0, ∀ x ∈ Ioo l r,
      DifferentiableAt ℝ (iteratedDeriv i (W u)) (β u * x))
    (hCont : ∀ i ≤ n, ∀ T ≥ 0, ContinuousOn
      (fun x : ℝ × ℝ => β x.2 ^ i • iteratedDeriv i (W x.2) (β x.2 * x.1))
      (Icc l r ×ˢ Icc 0 T))
    (hDriver : ContinuousOn (fun u => β u ^ n • iteratedDeriv n (W u) (β u * b)) (Ioi 0))
    (hChar : ∀ T ≥ 0, ∀ x ∈ Ioo l r, Y T (β T * x) = Y 0 x - ∫ u in 0..T, W u (β u * x))
    (hNormY : ∀ u ≥ 0, ‖iteratedDeriv n (Y u) (β u * b)‖ ≤ C)
    (hNormW : ∀ u ≥ 0, ‖iteratedDeriv n (W u) (β u * b)‖ ≤ C) :
    IntegrableOn (fun u => β u ^ n • iteratedDeriv n (W u) (β u * b)) (Ioi 0) ∧
      iteratedDeriv n (Y 0) b = ∫ u in Ioi (0 : ℝ), β u ^ n • iteratedDeriv n (W u) (β u * b) := by
  let a := (n : ℝ) * κ
  have ha : 0 < a := mul_pos (by exact_mod_cast hn) hκ
  let F := fun u => β u ^ n • iteratedDeriv n (W u) (β u * b)
  let G := fun u => β u ^ n • iteratedDeriv n (Y u) (β u * b)
  have hbound (z : E) (u : ℝ) (hu : 0 ≤ u) (hz : ‖z‖ ≤ C) :
      ‖β u ^ n • z‖ ≤ C * Real.exp (-a * u) := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (hβ u hu).1 _)]
    calc
      _ ≤ (Real.exp (-κ * u)) ^ n * C :=
        mul_le_mul (pow_le_pow_left₀ (hβ u hu).1 (hβ u hu).2 n) hz (norm_nonneg _) (by positivity)
      _ = _ := by
        rw [← Real.exp_natCast_mul, mul_comm _ C]
        congr 2
        dsimp [a]
        ring
  have hInt : IntegrableOn F (Ioi 0) :=
    ((integrableOn_exp_mul_Ioi (neg_lt_zero.mpr ha) 0).const_mul C).mono'
      (hDriver.aestronglyMeasurable measurableSet_Ioi)
      ((ae_restrict_mem (μ := volume) measurableSet_Ioi).mono fun u hu =>
        hbound _ u hu.le (hNormW u hu.le))
  have hG : Tendsto G atTop (𝓝 0) := by
    apply squeeze_zero_norm'
    · filter_upwards [eventually_ge_atTop (0 : ℝ)] with u hu
      exact hbound _ u hu (hNormY u hu)
    · simpa [mul_comm] using (Real.tendsto_exp_atBot.comp ((tendsto_const_mul_atBot_of_neg (neg_lt_zero.mpr ha)).mpr tendsto_id)).const_mul C
  have hFinite : G =ᶠ[atTop] (fun T => iteratedDeriv n (Y 0) b - ∫ u in 0..T, F u) := by
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with T hT
    exact local_finite_commuted_characteristic hT hβ₀ (fun i hi u hu => hJY i hi u hu.1)
      (fun i hi u hu => hJW i hi u hu.1) (fun i hi => hCont i hi T hT) (hChar T hT) b hb
  have hconv : Tendsto (fun T : ℝ => iteratedDeriv n (Y 0) b - ∫ u in 0..T, F u) atTop
      (𝓝 (iteratedDeriv n (Y 0) b - ∫ u in Ioi (0 : ℝ), F u)) :=
    tendsto_const_nhds.sub (intervalIntegral_tendsto_integral_Ioi 0 hInt tendsto_id)
  have h := tendsto_nhds_unique hG (hconv.congr' hFinite.symm)
  exact ⟨hInt, sub_eq_zero.mp h.symm⟩

end EulerNonexistence.ActualBackwardIdentity

#print axioms EulerNonexistence.ActualBackwardIdentity.local_finite_commuted_characteristic
#print axioms EulerNonexistence.ActualBackwardIdentity.infinite_commuted_characteristic

#print axioms EulerNonexistence.ActualBackwardIdentity.triangular_transport_finite_characteristic
