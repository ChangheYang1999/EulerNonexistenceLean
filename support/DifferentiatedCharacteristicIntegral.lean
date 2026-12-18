import DominatedSmoothIntegral
import ActualBackwardIdentity
import NormalGain

/-! Exact classical jet identities for the normalized characteristic integrals. -/

open Set Filter MeasureTheory
open scoped ContDiff Topology

namespace EulerNonexistence.DifferentiatedCharacteristicIntegral

open DominatedSmoothIntegral

/-- The normalized directional derivative of the actual chart jet equals the
corresponding differentiated characteristic integral, with the same normal weight. -/
theorem normalized_directional_integral_identity
    {U : Set (ℝ × ℝ)} (hU : IsOpen U)
    {Y : (ℝ × ℝ) → ℝ} {P : ℝ → (ℝ × ℝ) → (ℝ × ℝ)} {β : ℝ → ℝ → ℝ}
    {W : (ℝ × ℝ) → ℝ} (n m : ℕ) (σ : ℝ) (v : Fin m → ℝ × ℝ)
    (bound : ℕ → ℝ → ℝ)
    (hId : EqOn Y (fun p => ∫ u in Ioi (0 : ℝ), β u p.2 ^ n * W (P u p)) U)
    (hSmooth : ∀ᵐ u ∂volume.restrict (Ioi (0 : ℝ)),
      ContDiffOn ℝ (m : ℕ) (fun p : ℝ × ℝ => β u p.2 ^ n * W (P u p)) U)
    (hMeas : ∀ i ≤ m, ∀ p ∈ U,
      AEStronglyMeasurable (fun u =>
        iteratedFDeriv ℝ i (fun z : ℝ × ℝ => β u z.2 ^ n * W (P u z)) p)
        (volume.restrict (Ioi (0 : ℝ))))
    (hInt : ∀ i ≤ m, IntegrableOn (bound i) (Ioi 0))
    (hBound : ∀ i ≤ m, ∀ᵐ u ∂volume.restrict (Ioi (0 : ℝ)), ∀ p ∈ U,
      ‖iteratedFDeriv ℝ i (fun z : ℝ × ℝ => β u z.2 ^ n * W (P u z)) p‖ ≤ bound i u) :
    ContDiffOn ℝ (m : ℕ) Y U ∧ ∀ p ∈ U,
      iteratedFDeriv ℝ m (fun q => NormalGain.derivativeWeight σ n * Y q) p v =
        ∫ u in Ioi (0 : ℝ), NormalGain.derivativeWeight σ n *
          iteratedFDeriv ℝ m (fun z : ℝ × ℝ => β u z.2 ^ n * W (P u z)) p v := by
  let F := fun (p : ℝ × ℝ) (u : ℝ) => β u p.2 ^ n * W (P u p)
  let μ := volume.restrict (Ioi (0 : ℝ))
  have hC := (parameter_integral_contDiffOn (μ := μ) hU m ℝ F bound
    hSmooth hMeas hInt hBound).1.congr hId
  refine ⟨hC, ?_⟩
  intro p hp
  let c := NormalGain.derivativeWeight σ n
  have hEq : Y =ᶠ[𝓝 p] (fun q => ∫ u, F q u ∂μ) :=
    Filter.mem_of_superset (hU.mem_nhds hp) hId
  have hEq' := (hEq.iteratedFDeriv ℝ m).eq_of_nhds
  have hDerivative := parameter_integral_iteratedFDeriv (μ := μ) hU m ℝ F bound
    hSmooth hMeas hInt hBound p hp
  let L := ContinuousMultilinearMap.apply ℝ (fun _ : Fin m => ℝ × ℝ) ℝ v
  have hDInt : Integrable (fun u => iteratedFDeriv ℝ m (F · u) p) μ :=
    (hInt m le_rfl).mono' (hMeas m le_rfl p hp)
      ((hBound m le_rfl).mono fun u hu => hu p hp)
  change iteratedFDeriv ℝ m (fun q => c * Y q) p v =
    ∫ u, c * iteratedFDeriv ℝ m (F · u) p v ∂μ
  calc
    _ = c * iteratedFDeriv ℝ m Y p v := by
      change iteratedFDeriv ℝ m (fun q => c • Y q) p v = _
      rw [iteratedFDeriv_const_smul_apply' (a := c) (hC.contDiffAt (hU.mem_nhds hp)),
        ContinuousMultilinearMap.smul_apply, smul_eq_mul]
    _ = c * L (∫ u, iteratedFDeriv ℝ m (F · u) p ∂μ) := by rw [hEq', hDerivative]; rfl
    _ = _ := by rw [← L.integral_comp_comm hDInt, integral_const_mul]; rfl

end EulerNonexistence.DifferentiatedCharacteristicIntegral

#print axioms EulerNonexistence.DifferentiatedCharacteristicIntegral.normalized_directional_integral_identity
