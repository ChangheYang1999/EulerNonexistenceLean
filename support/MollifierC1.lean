import PhysicalArea
import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Tactic

/-! Smooth approximants of C¹ compactly supported fields for the div–curl estimate. -/

open Filter Function MeasureTheory Set Metric
open scoped Topology Pointwise Convolution

namespace CriticalEuler.MollifierC1

private noncomputable def mollifier (δ : ℝ) (hδ : 0 < δ) (n : ℕ) : ContDiffBump (0 : Plane) :=
  ⟨δ / (4 * ((n : ℝ) + 1)), δ / (2 * ((n : ℝ) + 1)), by positivity,
    by have hn : 0 < (n : ℝ) + 1 := by positivity
       rw [div_lt_div_iff₀ (by positivity : 0 < 4 * ((n : ℝ) + 1))
         (by positivity : 0 < 2 * ((n : ℝ) + 1))]
       linarith [mul_pos hδ hn]⟩

private theorem tendsto_radius (δ : ℝ) (hδ : 0 < δ) :
    Tendsto (fun n : ℕ => (mollifier δ hδ n).rOut) atTop (𝓝 0) := by
  have hN : Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop :=
    tendsto_atTop_mono (fun n => by simp) tendsto_natCast_atTop_atTop
  have h := (tendsto_inv_atTop_zero.comp hN).const_mul (δ / 2)
  convert h using 1
  · funext n
    change δ / (2 * ((n : ℝ) + 1)) = _
    simp only [Function.comp_apply, inv_eq_one_div]
    field_simp
  · simp

private theorem conv_tendsto_uniformly {f : Scalar}
    (hf : Continuous f) (huc : UniformContinuous f) (δ : ℝ) (hδ : 0 < δ) :
    TendstoUniformly
      (fun n => ((mollifier δ hδ n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] f))
      f atTop := by
  rw [Metric.tendstoUniformly_iff]
  intro ε hε
  obtain ⟨q, hq, hqle⟩ := Metric.uniformContinuous_iff.mp huc (ε / 2) (by positivity)
  filter_upwards [(tendsto_radius δ hδ).eventually (eventually_lt_nhds hq)] with n hn p
  have hClose (x : Plane) (hx : x ∈ ball p (mollifier δ hδ n).rOut) :
      dist (f x) (f p) ≤ ε / 2 :=
    (hqle (lt_trans (mem_ball.mp hx) hn)).le
  have h := (mollifier δ hδ n).dist_normed_convolution_le (μ := volume) hf.aestronglyMeasurable hClose
  exact lt_of_le_of_lt (by simpa [dist_comm] using h) (by linarith)

/-- Smooth compactly supported approximants with simultaneous uniform convergence
of both first derivatives. The support begins a fixed distance inside a box, so
every approximant still has zero trace on its boundary. -/
theorem compact_box_C1_approximation {f : Scalar} {a b : Plane} {δ : ℝ}
    (hδ : 0 < δ) (hf : ContDiff ℝ 1 f)
    (hSupport : support f ⊆ Icc (a + (δ, δ)) (b - (δ, δ))) :
    ∃ v : ℕ → Scalar,
      (∀ n, ContDiff ℝ 2 (v n)) ∧
      (∀ n, support (v n) ⊆ (Ioo a.1 b.1 ×ˢ Ioo a.2 b.2)) ∧
      TendstoUniformly v f atTop ∧
      TendstoUniformly (fun n => first (v n)) (first f) atTop ∧
      TendstoUniformly (fun n => second (v n)) (second f) atTop := by
  let φ := mollifier δ hδ
  let L := ContinuousLinearMap.lsmul ℝ ℝ (E := ℝ)
  let v n := (φ n).normed volume ⋆[L, volume] f
  have hcf : HasCompactSupport f :=
    isCompact_Icc.of_isClosed_subset isClosed_closure (closure_minimal hSupport isClosed_Icc)
  have hdf : Continuous (fderiv ℝ f) := hf.continuous_fderiv one_ne_zero
  have hf1 : Continuous (first f) := hdf.clm_apply continuous_const
  have hf2 : Continuous (second f) := hdf.clm_apply continuous_const
  have hloc (n : ℕ) : LocallyIntegrable ((φ n).normed volume) volume :=
    ((φ n).continuous_normed (μ := volume)).locallyIntegrable
  have hvC (n : ℕ) : ContDiff ℝ 2 (v n) :=
    ((φ n).hasCompactSupport_normed (μ := volume)).contDiff_convolution_left L
      ((φ n).contDiff_normed (μ := volume)) hf.continuous.locallyIntegrable
  have hd (n : ℕ) (x w : Plane) :
      fderiv ℝ (v n) x w = ((φ n).normed volume ⋆[L, volume] fun y => fderiv ℝ f y w) x := by
    rw [(hcf.hasFDerivAt_convolution_right L (hloc n) hf x).fderiv]
    exact convolution_precompR_apply L (hloc n) (hcf.fderiv ℝ) hdf x w
  have h1 (n : ℕ) : first (v n) = (φ n).normed volume ⋆[L, volume] first f :=
    funext fun x => hd n x (1, 0)
  have h2 (n : ℕ) : second (v n) = (φ n).normed volume ⋆[L, volume] second f :=
    funext fun x => hd n x (0, 1)
  have hcf1 : HasCompactSupport (first f) := hcf.fderiv_apply ℝ (1, 0)
  have hcf2 : HasCompactSupport (second f) := hcf.fderiv_apply ℝ (0, 1)
  refine ⟨v, hvC, ?_, conv_tendsto_uniformly hf.continuous
    (hcf.uniformContinuous_of_continuous hf.continuous) δ hδ, ?_, ?_⟩
  · intro n x hx
    have hx' : x ∈ support ((φ n).normed volume) + support f :=
      support_convolution_subset L hx
    rcases hx' with ⟨y, hy, z, hz, rfl⟩
    have hdist : dist y 0 < (φ n).rOut := by
      rw [(φ n).support_normed_eq] at hy
      exact mem_ball.mp hy
    have hRad : (φ n).rOut ≤ δ / 2 := by
      change δ / (2 * ((n : ℝ) + 1)) ≤ δ / 2
      apply div_le_div_of_nonneg_left hδ.le (by positivity)
      nlinarith [show 0 ≤ (n : ℝ) by positivity]
    rw [Prod.dist_eq, Prod.fst_zero, Prod.snd_zero, Real.dist_eq, Real.dist_eq,
      sub_zero, sub_zero, max_lt_iff] at hdist
    have hz' := hSupport hz
    change (a.1 < y.1 + z.1 ∧ y.1 + z.1 < b.1) ∧
      (a.2 < y.2 + z.2 ∧ y.2 + z.2 < b.2)
    have hza₁ : a.1 + δ ≤ z.1 := hz'.1.1
    have hza₂ : a.2 + δ ≤ z.2 := hz'.1.2
    have hzb₁ : z.1 ≤ b.1 - δ := hz'.2.1
    have hzb₂ : z.2 ≤ b.2 - δ := hz'.2.2
    have hya := abs_lt.mp (hdist.1.trans_le hRad)
    have hyb := abs_lt.mp (hdist.2.trans_le hRad)
    exact ⟨by constructor <;> linarith [hya.1, hya.2],
      by constructor <;> linarith [hyb.1, hyb.2]⟩
  · simpa only [h1] using conv_tendsto_uniformly hf1 (hcf1.uniformContinuous_of_continuous hf1) δ hδ
  · simpa only [h2] using conv_tendsto_uniformly hf2 (hcf2.uniformContinuous_of_continuous hf2) δ hδ

end CriticalEuler.MollifierC1

#print axioms CriticalEuler.MollifierC1.compact_box_C1_approximation
