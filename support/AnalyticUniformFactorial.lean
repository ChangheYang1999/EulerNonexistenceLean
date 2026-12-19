import Mathlib.Analysis.Analytic.IteratedFDeriv
import Mathlib.Analysis.Analytic.ChangeOrigin

open scoped BigOperators NNReal ENNReal
open Set

namespace CriticalEuler.AnalyticUniformFactorial

variable {𝕜 E F : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F] [CompleteSpace F]

private theorem norm_of_symmetric_sum_bound {f : E → F} {p : FormalMultilinearSeries 𝕜 E F}
    {x : E} {r : ℝ≥0∞} (h : HasFPowerSeriesOnBall f p x r) (n : ℕ) :
    ‖iteratedFDeriv 𝕜 n f x‖ ≤ (n.factorial : ℝ) * ‖p n‖ := by
  refine ContinuousMultilinearMap.opNorm_le_bound (by positivity) ?_
  intro v
  rw [h.iteratedFDeriv_eq_sum_of_completeSpace v]
  calc
    _ ≤ ∑ σ : Equiv.Perm (Fin n), ‖p n (fun i => v (σ i))‖ := norm_sum_le _ _
    _ ≤ ∑ _ : Equiv.Perm (Fin n), ‖p n‖ * ∏ i, ‖v i‖ := by
      apply Finset.sum_le_sum
      intro σ _
      have he : (∏ i, ‖v (σ i)‖) = ∏ i, ‖v i‖ := Equiv.prod_comp σ (fun i => ‖v i‖)
      simpa only [he] using (p n).le_opNorm (fun i => v (σ i))
    _ = _ := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
        nsmul_eq_mul]
      ring

/-- A single real or complex analytic germ controls the Fréchet derivatives
uniformly by a factorial on a smaller closed ball. -/
theorem exists_uniform_factorial {f : E → F} {x : E} (hf : AnalyticAt 𝕜 f x) :
    ∃ d > 0, ∃ Q ≥ 0, ∀ n z, z ∈ Metric.closedBall x d →
      ‖iteratedFDeriv 𝕜 n f z‖ ≤ Q * d⁻¹ ^ n * n.factorial := by
  obtain ⟨p,r,h⟩ := hf
  obtain ⟨R,hR,hRr⟩ := ENNReal.lt_iff_exists_add_pos_lt.mp (show (↑(0 : ℝ≥0) : ℝ≥0∞) < r by simpa using h.r_pos)
  have hRr' : (↑R : ℝ≥0∞) < r := by simpa using hRr
  let d : ℝ≥0 := R / 4
  have hd : 0 < d := by dsimp only [d]; positivity
  have hda : d+d ≤ R := by
    exact_mod_cast (show (d : ℝ)+(d : ℝ) ≤ (R : ℝ) by
      simp only [d, NNReal.coe_div, NNReal.coe_ofNat]
      linarith only [R.coe_nonneg])
  have hdR : (↑d + ↑d : ℝ≥0∞) < r := by
    rw [← ENNReal.coe_add]
    exact (ENNReal.coe_le_coe.mpr hda).trans_lt hRr'
  have hRad : (↑d + ↑d : ℝ≥0∞) < p.radius := hdR.trans_le h.r_le
  let T (k : ℕ) (s : Σ l : ℕ, {s : Finset (Fin (k+l)) // s.card = l}) : ℝ≥0 :=
    ‖p (k+s.1)‖₊ * d ^ s.1 * d ^ k
  have hSum := NNReal.summable_sigma.mp (p.changeOriginSeries_summable_aux₁ hRad)
  let M : ℝ≥0 := ∑' k : ℕ, ∑' s, T k s
  refine ⟨d,hd,M,M.coe_nonneg,?_⟩
  intro n z hz
  have hy : ‖z-x‖₊ ≤ d := by
    have hdist : dist z x ≤ (d : ℝ) := Metric.mem_closedBall.mp hz
    rw [dist_eq_norm] at hdist
    exact_mod_cast hdist
  have hsmall : (↑‖z-x‖₊ : ℝ≥0∞) < r :=
    ((ENNReal.coe_le_coe.mpr hy).trans (le_add_right le_rfl)).trans_lt hdR
  have hCoeff : ‖p.changeOrigin (z-x) n‖₊ * d^n ≤ M := by
    calc
      _ ≤ (∑' s : Σ l : ℕ, {s : Finset (Fin (n+l)) // s.card = l},
          ‖p (n+s.1)‖₊ * ‖z-x‖₊^s.1) * d^n :=
        mul_le_mul' (p.nnNorm_changeOrigin_le n (hsmall.trans_le h.r_le)) le_rfl
      _ ≤ ∑' s, T n s := by
        rw [← NNReal.tsum_mul_right]
        apply Summable.tsum_le_tsum
        · intro s
          dsimp only [T]
          gcongr
        · exact (p.changeOriginSeries_summable_aux₂ (hsmall.trans_le h.r_le) n).mul_right _
        · exact hSum.1 n
      _ ≤ M := hSum.2.le_tsum' n
  have hCoeffR : ‖p.changeOrigin (z-x) n‖ * (d:ℝ)^n ≤ (M:ℝ) := by exact_mod_cast hCoeff
  have hDr : 0 < (d:ℝ)^n := pow_pos hd n
  have hCoeffR' : ‖p.changeOrigin (z-x) n‖ ≤ (M:ℝ) * (d:ℝ)⁻¹^n := by
    rw [inv_pow, ← div_eq_mul_inv]
    exact (le_div_iff₀ hDr).mpr hCoeffR
  have h' := h.changeOrigin (y := z-x) (by simpa only [Metric.mem_eball, eDist_eq_eNorm_sub,
    sub_zero] using hsmall)
  rw [add_sub_cancel] at h'
  exact (norm_of_symmetric_sum_bound h' n).trans
    ((mul_le_mul_of_nonneg_left hCoeffR' (by positivity)).trans_eq (by ring))

end CriticalEuler.AnalyticUniformFactorial

#print axioms CriticalEuler.AnalyticUniformFactorial.exists_uniform_factorial
