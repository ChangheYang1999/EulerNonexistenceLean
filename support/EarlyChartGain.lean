import ChartGainAssembly

/-! Complete the finitely many early chart-factor gains by the undifferentiated characteristic. -/

open Set Filter MeasureTheory
open scoped Topology ContDiff

namespace CriticalEuler.EarlyChartGain

open EllipticEnergy InteriorElliptic RectangleNorms AnalyticClosure TransverseRecurrence
open CharacteristicGains ChartGainAssembly
open EulerNonexistence.NormalPullback

noncomputable section

/-- If the normalized H³ source is zero, its exact ordinary backward integral vanishes.
Mixed commutation then gives zero for all the chart factors on every open inset. -/
theorem chart_factor_zero_of_characteristic {b₀ left right σ₀ ε : ℝ}
    {Y : Plane → Plane} {u v : Scalar} {P : ℝ → Plane → Plane} {β : ℝ → Plane → ℝ}
    {n : ℕ} (hε : 0 ≤ ε)
    (hReg : ∀ (j : Bool) k, ClassicalH3 (-b₀,left) (b₀,right)
      (rawNormal k (chartComponent Y j)))
    (hu : ClassicalH3 (-b₀,left) (b₀,right) (rawNormal n u))
    (hv : ClassicalH3 (-b₀,left) (b₀,right) (rawNormal n v))
    (hMap : ∀ s ∈ Ioc 0 σ₀, ∀ t > 0, MapsTo (P t) (insetRectangle b₀ left right s)
      (insetRectangle b₀ left right (s * Real.exp (-ε * t))))
    (hIntegral : ∀ s ∈ Ioc 0 σ₀, ∀ j : Bool,
      EqOn (rawNormal n (chartComponent Y j))
        (fun p => ∫ t in Ioi (0 : ℝ), β t p ^ n * rawNormal n (if j then v else u) (P t p))
        (insetRectangle b₀ left right s))
    (hM : M (-b₀,left) (b₀,right) σ₀ u v n = 0) :
    ∀ s ∈ Ioc 0 σ₀, ∀ F, EqOn (rawNormal n (chartFactor Y F)) 0 (insetRectangle b₀ left right s) := by
  intro s hs F p hp
  let U := insetRectangle b₀ left right s
  have hU : IsOpen U := isOpen_Ioo.prod isOpen_Ioo
  have hpBase : p ∈ openRectangle (-b₀,left) (b₀,right) := by
    have hn := hp.1
    have ht := hp.2
    change -b₀ + s < p.1 ∧ p.1 < b₀ - s at hn
    change left + s < p.2 ∧ p.2 < right - s at ht
    exact ⟨⟨by linarith [hs.1,hn.1],by linarith [hs.1,hn.2]⟩,
      ⟨by linarith [hs.1,ht.1],by linarith [hs.1,ht.2]⟩⟩
  obtain ⟨j,m,hm,d,hd,hJet⟩ := chart_factor_jet_has_unit_evaluation hReg F none
  have hC : EqOn (normalJet s n (chartComponent Y j)) 0 U := by
    intro q hq
    have he := hIntegral s hs j hq
    change _ = (∫ t in Ioi (0 : ℝ), β t q ^ n * rawNormal n (if j then v else u) (P t q)) at he
    have hZ (t : ℝ) (ht : t ∈ Ioi (0 : ℝ)) :
        rawNormal n (if j then v else u) (P t q) = 0 := by
      have hτ : s * Real.exp (-ε * t) ∈ Ioc 0 σ₀ :=
        ⟨mul_pos hs.1 (Real.exp_pos _),
          (mul_le_of_le_one_right hs.1.le (Real.exp_le_one_iff.mpr (by
            have ht' : 0 ≤ t := ht.le
            nlinarith))).trans hs.2⟩
      have h := rawNormal_eq_zero_of_M_zero hτ hu hv hM (P t q) (hMap s hs t ht hq)
      cases j
      · exact h.1
      · exact h.2
    have hintegral :
      (∫ t in Ioi (0 : ℝ), β t q ^ n * rawNormal n (if j then v else u) (P t q)) = 0 := by
      calc
        _ = ∫ t in Ioi (0 : ℝ), (0 : ℝ) := by
          apply setIntegral_congr_fun measurableSet_Ioi
          intro t ht
          change β t q ^ n * rawNormal n (if j then v else u) (P t q) = 0
          rw [hZ t ht, mul_zero]
        _ = 0 := by simp
    change weightFactor s n * rawNormal n _ q = 0
    rw [he, hintegral, mul_zero]
  have hGerm := (hC.eventuallyEq_of_mem (hU.mem_nhds hp)).iteratedFDeriv ℝ m
  have h := hJet s n p hpBase
  change normalJet s n (chartFactor Y F) p = _ at h
  rw [hGerm.eq_of_nhds, iteratedFDeriv_zero] at h
  simp only [Pi.zero_apply, ContinuousMultilinearMap.zero_apply] at h
  change weightFactor s n * rawNormal n (chartFactor Y F) p = 0 at h
  have hW : 0 < weightFactor s n := by
    unfold weightFactor
    have hp := hs.1
    positivity
  exact (mul_eq_zero.mp h).resolve_left hW.ne'

end

end CriticalEuler.EarlyChartGain

#print axioms CriticalEuler.EarlyChartGain.chart_factor_zero_of_characteristic
