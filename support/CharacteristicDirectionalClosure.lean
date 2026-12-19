import BackwardJetGain
import CharacteristicGains
import DifferentiatedCharacteristicIntegral

/-! Extract the normalized directional gain of an actual chart component. -/

open Set Filter MeasureTheory
open scoped ContDiff Topology ENNReal BigOperators

namespace CriticalEuler.CharacteristicDirectionalClosure

open EllipticEnergy InteriorElliptic RectangleNorms AnalyticClosure CharacteristicGains
open EulerNonexistence.NormalPullback (insetRectangle End)
open EulerNonexistence.NormalGain (coefficientEnvelope derivativeWeight)
open EulerNonexistence

/-- From the actual characteristic identity and differentiated triangular flow estimates,
the weighted directional chart derivatives are in L² and gain 1/n relative to the true Mₙ. -/
theorem directional_gain_from_characteristic
    (ε D A : ℝ) (hε₀ : 0 ≤ ε) (hε : ε < 3 / 4) (hD : 0 ≤ D)
    (hεD : ε ≤ D) (hA : 1 ≤ A) :
    ∃ C > 0, ∃ N : ℕ, ∀ n ≥ N, ∀ {σ σ₀ b₀ left right : ℝ}, σ ∈ Ioc 0 σ₀ →
      let K : Set Plane := Icc (-b₀,left) (b₀,right)
      let R := insetRectangle b₀ left right σ
      let R' := fun u => insetRectangle b₀ left right (σ * Real.exp (-ε * u))
      ∀ (P : ℝ → Plane → Plane) (J : ℝ → Plane → End) (L : ℝ → ℝ → ℝ)
        (U V y : Scalar),
        K.Nonempty →
        ClassicalH3 (-b₀,left) (b₀,right) (rawNormal n U) →
        ClassicalH3 (-b₀,left) (b₀,right) (rawNormal n V) →
        (∀ u > 0, MapsTo (P u) K K) →
        (∀ u > 0, InjOn (P u) R) →
        (∀ u > 0, ∀ p ∈ R, HasFDerivWithinAt (P u) (J u p) R p) →
        (∀ u > 0, ∀ p ∈ R, (J u p).det = Real.exp (-(3 * u / 2))) →
        (∀ u > 0, MapsTo (P u) R (R' u)) →
        (∀ u > 0, ContDiff ℝ 3 (L u) ∧ ContDiff ℝ 3 (P u)) →
        (∀ u > 0, ∀ p ∈ K, L u p.2 ≤ -(3 / 2 - ε) * u) →
        (∀ u > 0, ∀ p ∈ K, ∀ i, 1 ≤ i → i ≤ 3 →
          ‖iteratedDeriv i (L u) p.2‖ ≤ A * u * Real.exp ((i : ℝ) * ε * u)) →
        (∀ u > 0, ∀ p ∈ K, ∀ i, 1 ≤ i → i ≤ 3 →
          ‖iteratedFDeriv ℝ i (P u) p‖ ≤ A ^ i * Real.exp ((i : ℝ) * D * u)) →
        let F := fun (p : Plane) (u : ℝ) => Real.exp (L u p.2) ^ n * rawNormal n U (P u p)
        EqOn y (fun p => ∫ u in Ioi (0 : ℝ), F p u) R →
        (∀ i ≤ 3, Continuous (fun z : (Ioi (0 : ℝ)) × K =>
          iteratedFDeriv ℝ i (F · z.1) z.2)) →
        ∀ m ≤ 3, ∀ v : Fin m → Plane, (∀ i, ‖v i‖ ≤ 1) →
        let G := fun p => iteratedFDeriv ℝ m (fun x => derivativeWeight σ n * y x) p v
        MemLp G 2 (volume.restrict R) ∧
          eLpNorm G 2 (volume.restrict R) ≤ ENNReal.ofReal
            (C * (M (-b₀,left) (b₀,right) σ₀ U V n / (n : ℝ))) := by
  obtain ⟨C,hC,N₁,hGain⟩ := BackwardJetGain.actual_backward_directional_gain ε D A hε hD hεD hA
  have hRate : 0 < (3 / 2 : ℝ) - ε := by linarith
  obtain ⟨K₀, hK₀, hKernel⟩ := NormalKernel.integral_bound hRate (6 * D)
  obtain ⟨N₂,hN₂⟩ := exists_nat_gt (2 * (6 * D) / (3 / 2 - ε))
  refine ⟨C,hC,max (max N₁ N₂) 1,?_⟩
  intro n hn σ σ₀ b₀ left right hσ K R R' P J L U V y hKne hU hV hTrap hInj hJac hDet hMap
    hSmooth hLog hLogJets hPJets F hId hCont m hm v hv G
  have hn₁ : N₁ ≤ n := (le_max_left _ _).trans ((le_max_left _ _).trans hn)
  have hn₂ : N₂ ≤ n := (le_max_right _ _).trans ((le_max_left _ _).trans hn)
  have hn₀ : 0 < n := (le_max_right _ _).trans hn
  have hRateN : 6 * D ≤ (n : ℝ) * (3 / 2 - ε) / 2 := by
    have hcast : (N₂ : ℝ) ≤ n := by exact_mod_cast hn₂
    have hN := (div_lt_iff₀ hRate).mp (hN₂.trans_le hcast)
    linarith
  have hEnvInt : IntegrableOn (coefficientEnvelope ε (6 * D) n) (Ioi 0) :=
    (hKernel n hn₀ hRateN).1
  have hRK : R ⊆ K := by
    intro p hp
    have hb : p.1 ∈ Ioo (-b₀ + σ) (b₀ - σ) := hp.1
    have ht : p.2 ∈ Ioo (left + σ) (right - σ) := hp.2
    exact ⟨⟨by linarith [hb.1, hσ.1],by linarith [ht.1, hσ.1]⟩,
      ⟨by linarith [hb.2, hσ.1],by linarith [ht.2, hσ.1]⟩⟩
  let w := rawNormal n U
  let z := rawNormal n V
  have hH : 0 ≤ M (-b₀,left) (b₀,right) σ₀ U V n :=
    M_nonnegative (hσ.1.trans_le hσ.2) hU hV
  have hSource (u : ℝ) (hu : 0 < u) :
      ENNReal.ofReal (derivativeWeight (σ * Real.exp (-ε * u)) n) *
        eLpNorm (fun p => Real.sqrt (H3Squares w z p)) 2 (volume.restrict (R' u)) ≤
          ENNReal.ofReal (M (-b₀,left) (b₀,right) σ₀ U V n) := by
    have hεu : -ε * u ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hε₀) hu.le
    have hmul := mul_le_of_le_one_right hσ.1.le (Real.exp_le_one_iff.mpr hεu)
    have hs : σ * Real.exp (-ε * u) ∈ Ioc 0 σ₀ := ⟨mul_pos hσ.1 (Real.exp_pos _), hmul.trans hσ.2⟩
    exact weighted_eLpNorm_H3_raw_le_M hs hU hV
  let B := fun p => ∑ i ∈ Finset.range 4, ‖iteratedFDeriv ℝ i w p‖
  have hB : ContinuousOn B K := by
    apply continuousOn_finsetSum
    intro i hi p hp
    have hir : i ≤ 3 := by have := Finset.mem_range.mp hi; omega
    exact ((hU p hp).continuousAt_iteratedFDeriv (by exact_mod_cast hir)).norm.continuousWithinAt
  obtain ⟨Q,hQ⟩ := isCompact_Icc.exists_bound_of_continuousOn hB
  let bound := fun _ : ℕ => fun u => (1152 * A ^ 6 * max Q 0) * coefficientEnvelope ε (6 * D) n u
  have hBR (i : ℕ) (hi : i ≤ m) (u : ℝ) (hu : 0 < u) (p : Plane) (hp : p ∈ R) :
      ‖iteratedFDeriv ℝ i (F · u) p‖ ≤ bound i u := by
    have hpK := hRK hp
    have hW := hU (P u p) (hTrap u hu hpK)
    have hB' := WeightedJets.weighted_pullback_derivative_envelope (n := n) (hi.trans hm)
      hA hu.le hD hεD (hSmooth u hu).1 (hSmooth u hu).2 hW
      (hLog u hu p hpK) (hLogJets u hu p hpK) (hPJets u hu p hpK)
    have hQ' : B (P u p) ≤ max Q 0 :=
      (le_abs_self _).trans ((hQ _ (hTrap u hu hpK)).trans (le_max_left _ _))
    have hE : 0 ≤ coefficientEnvelope ε (6 * D) n u := by unfold coefficientEnvelope; positivity
    exact hB'.trans ((mul_le_mul_of_nonneg_left hQ' (by positivity)).trans_eq (by dsimp [bound]; ring))
  let μ := volume.restrict (Ioi (0 : ℝ))
  have hμ : ∀ᵐ u ∂μ, u ∈ Ioi (0 : ℝ) := ae_restrict_mem measurableSet_Ioi
  have hSm : ∀ᵐ u ∂μ, ContDiffOn ℝ (m : ℕ) (F · u) R := by
    filter_upwards [hμ] with u hu
    intro p hp
    have hW := hU (P u p) (hTrap u hu (hRK hp))
    have hC₃ : ContDiffAt ℝ 3 (F · u) p :=
      (((Real.contDiff_exp.comp ((hSmooth u hu).1.comp contDiff_snd)).pow n).contDiffAt).mul
        (hW.comp p (hSmooth u hu).2.contDiffAt)
    exact (hC₃.of_le (by exact_mod_cast hm)).contDiffWithinAt
  have hMeas (i : ℕ) (hi : i ≤ m) (p : Plane) (hp : p ∈ R) :
      AEStronglyMeasurable (fun u => iteratedFDeriv ℝ i (F · u) p) μ := by
    apply ContinuousOn.aestronglyMeasurable _ measurableSet_Ioi
    rw [continuousOn_iff_continuous_domRestrict]
    exact Continuous.comp (g := fun z : (Ioi (0 : ℝ)) × K => iteratedFDeriv ℝ i (F · z.1) z.2)
      (f := fun u : Ioi (0 : ℝ) => (u, (⟨p, hRK hp⟩ : K)))
      (hCont i (hi.trans hm)) (continuous_id.prodMk continuous_const)
  have hWeighted := (DifferentiatedCharacteristicIntegral.normalized_directional_integral_identity
    (isOpen_Ioo.prod isOpen_Ioo) (β := fun u s => Real.exp (L u s))
    n m σ v bound hId hSm hMeas (fun _ _ => hEnvInt.const_mul _)
    (fun i hi => hμ.mono fun u hu p hp => hBR i hi u hu p hp)).2
  have hContW : Continuous (fun p : (Ioi (0 : ℝ)) × K => derivativeWeight σ n *
      iteratedFDeriv ℝ m (F · p.1) p.2 v) :=
    continuous_const.mul ((ContinuousMultilinearMap.apply ℝ (fun _ : Fin m => Plane) ℝ v).continuous.comp
      (hCont m hm))
  obtain ⟨hLp,hNorm⟩ := hGain n hn₁ σ b₀ left right (M (-b₀,left) (b₀,right) σ₀ U V n)
    hσ.1.le hH K P J L w z m v hm hv isCompact_Icc hKne hRK hInj hJac hDet hMap
    hSmooth (fun u hu p hp => hU _ (hTrap u hu hp)) hLog hLogJets hPJets hSource hContW
  have hEq : G =ᵐ[volume.restrict R]
      (fun p => ∫ u in Ioi (0 : ℝ), derivativeWeight σ n * iteratedFDeriv ℝ m (F · u) p v) :=
    (ae_restrict_mem (measurableSet_Ioo.prod measurableSet_Ioo : MeasurableSet R)).mono hWeighted
  refine ⟨(memLp_congr_ae hEq).mpr hLp, (eLpNorm_congr_ae hEq).trans_le ?_⟩
  simpa only [mul_div_assoc] using hNorm

end CriticalEuler.CharacteristicDirectionalClosure

#print axioms CriticalEuler.CharacteristicDirectionalClosure.directional_gain_from_characteristic
