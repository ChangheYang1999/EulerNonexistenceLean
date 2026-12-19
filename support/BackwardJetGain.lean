import WeightedJets
import DirectionalNorm

/-! Actual differentiated scalar backward integrals with a weighted rectangle gain. -/

open Set Filter MeasureTheory
open scoped ENNReal ContDiff Topology BigOperators

namespace EulerNonexistence.BackwardJetGain

open NormalPullback
open NormalGain (coefficientEnvelope derivativeWeight weighted_chart_pointwise_time_integral_gain)
open CriticalEuler.InteriorElliptic

/-- Apply chart gain directly to an actual spatial jet dominated by a scalar source
envelope. The measurable integrand is the given function, including at zeros of the envelope. -/
theorem dominated_chart_jet_gain (ε E₀ : ℝ) (hε : ε < 3 / 4) :
    ∃ A > 0, ∃ N : ℕ, ∀ n ≥ N, ∀ σ b₀ left right C M : ℝ,
      0 ≤ σ → 0 ≤ C → 0 ≤ M →
      let R := insetRectangle b₀ left right σ
      let R' := fun u => insetRectangle b₀ left right (σ * Real.exp (-ε * u))
      ∀ (K : Set Plane) (P : ℝ → Plane → Plane) (J : ℝ → Plane → End)
        (w : Plane → ℝ) (F : ℝ → Plane → ℝ),
        IsCompact K → K.Nonempty → R ⊆ K →
        (∀ u > 0, InjOn (P u) R) →
        (∀ u > 0, ∀ p ∈ R, HasFDerivWithinAt (P u) (J u p) R p) →
        (∀ u > 0, ∀ p ∈ R, (J u p).det = Real.exp (-(3 * u / 2))) →
        (∀ u > 0, MapsTo (P u) R (R' u)) →
        (∀ p, 0 ≤ w p) →
        (∀ u > 0, ∀ p ∈ K, |F u p| ≤ C * coefficientEnvelope ε E₀ n u * w (P u p)) →
        (∀ u > 0, ENNReal.ofReal (derivativeWeight (σ * Real.exp (-ε * u)) n) *
          eLpNorm w 2 (volume.restrict (R' u)) ≤ ENNReal.ofReal M) →
        (Continuous (fun p : (Ioi (0 : ℝ)) × K => derivativeWeight σ n * F p.1 p.2)) →
        let G := fun p => ∫ u in Ioi (0 : ℝ), derivativeWeight σ n * F u p
        MemLp G 2 (volume.restrict R) ∧
          eLpNorm G 2 (volume.restrict R) ≤ ENNReal.ofReal (A * C * M / (n : ℝ)) := by
  obtain ⟨A, hA, N, hN⟩ := weighted_chart_pointwise_time_integral_gain ε E₀ hε
  refine ⟨A, hA, N, ?_⟩
  intro n hn σ b₀ left right C M hσ hC hM R R' K P J w F hK hKne hRK hInj hDeriv hDet hMap
    hW hDom hSource hCont G
  let coeff := fun (u : ℝ) (p : Plane) => F u p / w (P u p)
  have hEq (u : ℝ) (hu : u > 0) (p : Plane) (hp : p ∈ K) :
      coeff u p * w (P u p) = F u p := by
    by_cases h : w (P u p) = 0
    · have hf : F u p = 0 := abs_eq_zero.mp (le_antisymm
        (by simpa only [h, mul_zero] using hDom u hu p hp) (abs_nonneg _))
      simp [coeff, h, hf]
    · exact div_mul_cancel₀ _ h
  have hCoeff (u : ℝ) (hu : 0 < u) (p : Plane) (hp : p ∈ R) :
      |coeff u p| ≤ C * coefficientEnvelope ε E₀ n u := by
    by_cases h : w (P u p) = 0
    · simp only [coeff, h, div_zero, abs_zero]
      unfold coefficientEnvelope
      positivity
    · have hpos := (hW (P u p)).lt_of_ne (Ne.symm h)
      change |F u p / w (P u p)| ≤ _
      rw [abs_div, abs_of_nonneg hpos.le]
      exact (div_le_iff₀ hpos).mpr (hDom u hu p (hRK hp))
  have hCont' : Continuous (fun p : (Ioi (0 : ℝ)) × K =>
      derivativeWeight σ n * coeff p.1 p.2 * w (P p.1 p.2)) := by
    convert hCont using 1
    funext p
    rw [mul_assoc, hEq p.1 p.1.2 p.2 p.2.2]
  obtain ⟨hLp, hBound⟩ := hN n hn σ b₀ left right C M hσ hC hM K P J w coeff hK hKne hRK
    hInj hDeriv hDet hMap hCoeff hSource hCont'
  have heq : (fun p => ∫ u in Ioi (0 : ℝ), derivativeWeight σ n * coeff u p * w (P u p)) =ᵐ[
      volume.restrict R] G := by
    filter_upwards [ae_restrict_mem (μ := volume) (show MeasurableSet R from
      measurableSet_Ioo.prod measurableSet_Ioo)] with p hp
    apply setIntegral_congr_fun measurableSet_Ioi
    intro u hu
    change derivativeWeight σ n * coeff u p * w (P u p) = derivativeWeight σ n * F u p
    rw [mul_assoc, hEq u hu p (hRK hp)]
  exact ⟨(memLp_congr_ae heq).mp hLp, (eLpNorm_congr_ae heq).symm.trans_le hBound⟩

/-- The actual directional derivatives through order three of the weighted
pullback give L² time integrals with the correct 1/n gain. The source is the
classical div–curl H³ square-integrand, on the moving inset. -/
theorem actual_backward_directional_gain (ε D A : ℝ) (hε : ε < 3 / 4) (hD : 0 ≤ D)
    (hεD : ε ≤ D) (hA : 1 ≤ A) :
    ∃ C > 0, ∃ N : ℕ, ∀ n ≥ N, ∀ σ b₀ left right M : ℝ,
      0 ≤ σ → 0 ≤ M →
      let R := insetRectangle b₀ left right σ
      let R' := fun u => insetRectangle b₀ left right (σ * Real.exp (-ε * u))
      ∀ (K : Set Plane) (P : ℝ → Plane → Plane) (J : ℝ → Plane → End)
        (L : ℝ → ℝ → ℝ) (w z : Plane → ℝ) (m : ℕ) (v : Fin m → Plane),
        m ≤ 3 → (∀ i, ‖v i‖ ≤ 1) →
        IsCompact K → K.Nonempty → R ⊆ K →
        (∀ u > 0, InjOn (P u) R) →
        (∀ u > 0, ∀ p ∈ R, HasFDerivWithinAt (P u) (J u p) R p) →
        (∀ u > 0, ∀ p ∈ R, (J u p).det = Real.exp (-(3 * u / 2))) →
        (∀ u > 0, MapsTo (P u) R (R' u)) →
        (∀ u > 0, ContDiff ℝ 3 (L u) ∧ ContDiff ℝ 3 (P u)) →
        (∀ u > 0, ∀ p ∈ K, ContDiffAt ℝ 3 w (P u p)) →
        (∀ u > 0, ∀ p ∈ K, L u p.2 ≤ -(3 / 2 - ε) * u) →
        (∀ u > 0, ∀ p ∈ K, ∀ i, 1 ≤ i → i ≤ 3 →
          ‖iteratedDeriv i (L u) p.2‖ ≤ A * u * Real.exp ((i : ℝ) * ε * u)) →
        (∀ u > 0, ∀ p ∈ K, ∀ i, 1 ≤ i → i ≤ 3 →
          ‖iteratedFDeriv ℝ i (P u) p‖ ≤ A ^ i * Real.exp ((i : ℝ) * D * u)) →
        (∀ u > 0, ENNReal.ofReal (derivativeWeight (σ * Real.exp (-ε * u)) n) *
          eLpNorm (fun p => Real.sqrt (H3Squares w z p)) 2 (volume.restrict (R' u)) ≤ ENNReal.ofReal M) →
        let F := fun u p => iteratedFDeriv ℝ m
          (fun x : Plane => Real.exp (L u x.2) ^ n * w (P u x)) p v
        (Continuous (fun p : (Ioi (0 : ℝ)) × K => derivativeWeight σ n * F p.1 p.2)) →
        let G := fun p => ∫ u in Ioi (0 : ℝ), derivativeWeight σ n * F u p
        MemLp G 2 (volume.restrict R) ∧
          eLpNorm G 2 (volume.restrict R) ≤ ENNReal.ofReal (C * M / (n : ℝ)) := by
  obtain ⟨C₀,hC₀,N,hN⟩ := dominated_chart_jet_gain ε (6 * D) hε
  let C₁ := 17280 * A ^ 6
  have hC₁ : 0 < C₁ := by dsimp [C₁]; positivity
  refine ⟨C₀ * C₁, mul_pos hC₀ hC₁, N, ?_⟩
  intro n hn σ b₀ left right M hσ hM R R' K P J L w z m v hm hv hK hKne hRK hInj hJac hDet hMap
    hSmooth hW hLog hJet hPJ hSource F hCont G
  apply hN n hn σ b₀ left right C₁ M hσ hC₁.le hM K P J (fun p => Real.sqrt (H3Squares w z p)) F
    hK hKne hRK hInj hJac hDet hMap (fun _ => Real.sqrt_nonneg _) _ hSource hCont
  intro u hu p hp
  have hbound := WeightedJets.weighted_pullback_derivative_envelope (n := n) hm hA hu.le hD hεD
    (hSmooth u hu).1 (hSmooth u hu).2 (hW u hu p hp) (hLog u hu p hp)
    (hJet u hu p hp) (hPJ u hu p hp)
  have hNorm := CriticalEuler.DirectionalNorm.iteratedFDeriv_norm_sum_le_H3Squares (v := z) (hW u hu p hp)
  have hE : 0 ≤ coefficientEnvelope ε (6 * D) n u := by unfold coefficientEnvelope; positivity
  have hEval : |F u p| ≤ ‖iteratedFDeriv ℝ m
      (fun x : Plane => Real.exp (L u x.2) ^ n * w (P u x)) p‖ := by
    rw [← Real.norm_eq_abs]
    apply (ContinuousMultilinearMap.le_opNorm _ v).trans
    exact (mul_le_mul_of_nonneg_left (Finset.prod_le_one₀ (fun i _ => norm_nonneg (v i))
      (fun i _ => hv i)) (norm_nonneg _)).trans_eq (mul_one _)
  calc
    _ ≤ _ := hEval
    _ ≤ _ := hbound
    _ ≤ 1152 * A ^ 6 * coefficientEnvelope ε (6 * D) n u *
          (15 * Real.sqrt (H3Squares w z (P u p))) :=
      mul_le_mul_of_nonneg_left hNorm (by positivity)
    _ = _ := by dsimp [C₁]; ring

end EulerNonexistence.BackwardJetGain

#print axioms EulerNonexistence.BackwardJetGain.dominated_chart_jet_gain
#print axioms EulerNonexistence.BackwardJetGain.actual_backward_directional_gain
