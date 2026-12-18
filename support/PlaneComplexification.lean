import GlobalFlowGerm

/-! Complexification of real-analytic plane germs by the two Cartesian axes. -/

open Complex Filter Function Metric Set
open scoped ENNReal NNReal Topology BigOperators

namespace CriticalEuler.PlaneComplexification

open HolomorphicFlowContinuation GlobalFlowGerm

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 550000

private abbrev RPlane := ℝ × ℝ
private abbrev CPlane := ℂ × ℂ

private def axis : Bool → RPlane
  | false => (1,0)
  | true => (0,1)

private def coordR (b : Bool) (x : RPlane) : ℝ := if b then x.2 else x.1

private def coordC : Bool → CPlane →L[ℂ] ℂ
  | false => ContinuousLinearMap.fst ℂ ℂ ℂ
  | true => ContinuousLinearMap.snd ℂ ℂ ℂ

private theorem norm_axis (b : Bool) : ‖axis b‖ = 1 := by
  cases b <;> norm_num [axis,Prod.norm_def]

private theorem norm_coordC_le (b : Bool) : ‖coordC b‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
  intro x
  cases b
  · simpa [coordC] using norm_fst_le x
  · simpa [coordC] using norm_snd_le x

private theorem coordC_realPair (b : Bool) (x : RPlane) :
    coordC b (realPair x) = (coordR b x : ℂ) := by cases b <;> rfl

private theorem sum_axes (x : RPlane) : (∑ b : Bool, coordR b x • axis b) = x := by
  ext <;> simp [axis, coordR, Prod.smul_def]

private def componentTerm {n : ℕ} (p : RPlane [×n]→L[ℝ] ℝ) (s : Fin n → Bool) :
    CPlane [×n]→L[ℂ] ℂ :=
  (ContinuousMultilinearMap.mkPiRing ℂ (Fin n) ((p (axis ∘ s) : ℝ) : ℂ)).compContinuousLinearMap
    (fun i => coordC (s i))

private theorem norm_componentTerm_le {n : ℕ} (p : RPlane [×n]→L[ℝ] ℝ) (s : Fin n → Bool) :
    ‖componentTerm p s‖ ≤ ‖p‖ := by
  unfold componentTerm
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  rw [ContinuousMultilinearMap.norm_mkPiRing, Complex.norm_real]
  have hNorm : ‖p (axis ∘ s)‖ ≤ ‖p‖ := by
    simpa only [Function.comp_apply, norm_axis, Finset.prod_const_one, mul_one] using p.le_opNorm (axis ∘ s)
  have hProd : ∏ i : Fin n, ‖coordC (s i)‖ ≤ 1 :=
    Finset.prod_le_one (fun _ _ => norm_nonneg _) (fun _ _ => norm_coordC_le _)
  exact (mul_le_of_le_one_right (norm_nonneg _) hProd).trans hNorm

private def extendCoeff {n : ℕ} (p : RPlane [×n]→L[ℝ] ℝ) : CPlane [×n]→L[ℂ] ℂ :=
  ∑ s : Fin n → Bool, componentTerm p s

private theorem norm_extendCoeff_le {n : ℕ} (p : RPlane [×n]→L[ℝ] ℝ) :
    ‖extendCoeff p‖ ≤ (2 : ℝ) ^ n * ‖p‖ := by
  unfold extendCoeff
  calc
    _ ≤ ∑ s : Fin n → Bool, ‖componentTerm p s‖ := norm_sum_le _ _
    _ ≤ ∑ _ : Fin n → Bool, ‖p‖ := Finset.sum_le_sum fun s _ => norm_componentTerm_le p s
    _ = _ := by simp [nsmul_eq_mul]

private theorem extendCoeff_on_real {n : ℕ} (p : RPlane [×n]→L[ℝ] ℝ) (x : Fin n → RPlane) :
    extendCoeff p (fun i => realPair (x i)) = (p x : ℂ) := by
  have hExpansion : p x = ∑ s : Fin n → Bool, (∏ i, coordR (s i) (x i)) * p (axis ∘ s) := by
    have h := p.map_sum (fun i b => coordR b (x i) • axis b)
    simp only [sum_axes] at h
    rw [h]
    apply Finset.sum_congr rfl
    intro s _
    simpa only [Function.comp_apply,smul_eq_mul] using
      p.map_smul_univ (fun i => coordR (s i) (x i)) (axis ∘ s)
  rw [hExpansion, Complex.ofReal_sum]
  simp only [extendCoeff,ContinuousMultilinearMap.sum_apply,componentTerm,
    ContinuousMultilinearMap.compContinuousLinearMap_apply,coordC_realPair,
    ContinuousMultilinearMap.mkPiRing_apply,smul_eq_mul,Complex.ofReal_mul,Complex.ofReal_prod]

private def extendSeries (p : FormalMultilinearSeries ℝ RPlane ℝ) :
    FormalMultilinearSeries ℂ CPlane ℂ := fun n => extendCoeff (p n)

private theorem half_radius_le_extendSeries (p : FormalMultilinearSeries ℝ RPlane ℝ) {ρ : ℝ≥0}
    (hρ : (ρ : ℝ≥0∞) < p.radius) :
    ((ρ / 2 : ℝ≥0) : ℝ≥0∞) ≤ (extendSeries p).radius := by
  apply FormalMultilinearSeries.le_radius_of_summable_norm
  refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun n => ?_)
    (p.summable_norm_mul_pow hρ)
  calc
    _ ≤ ((2 : ℝ) ^ n * ‖p n‖) * ((ρ / 2 : ℝ≥0) : ℝ) ^ n :=
      mul_le_mul_of_nonneg_right (norm_extendCoeff_le _) (by positivity)
    _ = ‖p n‖ * (2 * ((ρ / 2 : ℝ≥0) : ℝ)) ^ n := by rw [mul_pow]; ring
    _ = _ := by rw [NNReal.coe_div,NNReal.coe_ofNat, mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0)]


private theorem realPair_sub (x y : RPlane) : realPair (x-y) = realPair x - realPair y := by
  ext <;> simp [realPair]

private theorem norm_realPair (x : RPlane) : ‖realPair x‖ = ‖x‖ := by
  simp only [realPair, Prod.norm_def, Complex.norm_real]

/-- A real-analytic scalar function on the plane has a holomorphic germ extending it. -/
theorem scalar_holomorphic_germ_of_real_analytic {f : RPlane → ℝ} {x₀ : RPlane}
    (hf : AnalyticAt ℝ f x₀) :
    HasJointGerm (fun x => (f x : ℂ)) x₀.1 x₀.2 := by
  obtain ⟨p,r,hp⟩ := hf
  obtain ⟨ρ,hρ₀,hρr⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hp.r_pos
  let q := extendSeries p
  let δ : ℝ≥0 := ρ / 2
  have hδ : 0 < δ := div_pos (by exact_mod_cast hρ₀) (by norm_num)
  have hδρ : (δ : ℝ≥0∞) ≤ ρ := by
    exact ENNReal.coe_le_coe.mpr (div_le_self (zero_le _) (by norm_num))
  have hδq : (δ : ℝ≥0∞) ≤ q.radius :=
    half_radius_le_extendSeries p (hρr.trans_le hp.r_le)
  have hqpos : 0 < q.radius := (by exact_mod_cast hδ : (0 : ℝ≥0∞) < δ).trans_le hδq
  let H : CPlane → ℂ := fun z => q.sum (z - realPair x₀)
  have hH : AnalyticAt ℂ H (realPair x₀) := by
    simpa only [zero_add] using (q.hasFPowerSeriesOnBall hqpos).analyticAt.comp_sub (realPair x₀)
  refine ⟨H,hH,?_⟩
  have hBall : ball x₀ (δ : ℝ) ∈ 𝓝 x₀ := ball_mem_nhds _ (by exact_mod_cast hδ)
  filter_upwards [hBall] with x hx
  let v := x - x₀
  have hv : ‖v‖ < (δ : ℝ) := by simpa only [mem_ball,dist_eq_norm] using hx
  have hv' : (‖v‖₊ : ℝ≥0∞) < δ := by exact_mod_cast hv
  have hvr : v ∈ Metric.eball (0 : RPlane) r := by
    rw [mem_eball,edist_zero_right,enorm_eq_nnnorm]
    exact (hv'.trans_le hδρ).trans hρr
  have hvq : realPair v ∈ Metric.eball (0 : CPlane) q.radius := by
    rw [mem_eball,edist_zero_right,enorm_eq_nnnorm]
    have hNorm : ‖realPair v‖₊ = ‖v‖₊ := NNReal.eq (norm_realPair v)
    rw [hNorm]
    exact hv'.trans_le hδq
  have hReal := Complex.ofRealCLM.hasSum (hp.hasSum hvr)
  have hx₀ : x₀ + v = x := by dsimp [v]; abel
  rw [hx₀] at hReal
  have hComplex := q.hasSum hvq
  have hMap : HasSum (fun n => q n (fun _ => realPair v)) (f x : ℂ) := by
    simpa only [q,extendSeries,extendCoeff_on_real,Complex.ofRealCLM_apply] using hReal
  change H (realPair x) = (f x : ℂ)
  have hsum := hComplex.unique hMap
  change q.sum (realPair x - realPair x₀) = _
  rw [← realPair_sub]
  exact hsum

/-- A real-analytic plane-valued germ has a holomorphic plane-valued extension. -/
theorem plane_holomorphic_germ_of_real_analytic {f : RPlane → RPlane} {x₀ : RPlane}
    (hf : AnalyticAt ℝ f x₀) :
    HasJointGerm (realPair ∘ f) x₀.1 x₀.2 := by
  let L₁ := ContinuousLinearMap.fst ℝ ℝ ℝ
  let L₂ := ContinuousLinearMap.snd ℝ ℝ ℝ
  have h₁ : AnalyticAt ℝ (fun x => (f x).1) x₀ := (L₁.analyticAt _).comp hf
  have h₂ : AnalyticAt ℝ (fun x => (f x).2) x₀ := (L₂.analyticAt _).comp hf
  obtain ⟨F,hF,heF⟩ := scalar_holomorphic_germ_of_real_analytic h₁
  obtain ⟨G,hG,heG⟩ := scalar_holomorphic_germ_of_real_analytic h₂
  refine ⟨fun z => (F z,G z),hF.prod hG,?_⟩
  filter_upwards [heF,heG] with x hx hy
  exact Prod.ext hx hy

/-- Real analyticity on a compact set yields one bounded holomorphic complexification. -/
theorem compact_holomorphic_extension_of_real_analytic_plane {f : RPlane → RPlane}
    {K : Set RPlane} (hK : IsCompact K) (hf : ∀ p ∈ K, AnalyticAt ℝ f p) :
    ∃ (G : CPlane → CPlane) (r M : ℝ), 0 < r ∧ 0 < M ∧ ∀ p ∈ K,
      AnalyticOnNhd ℂ G (closedBall (realPair p) r) ∧
      EqOn (G ∘ realPair) (realPair ∘ f) (closedBall p r) ∧
      ∀ z ∈ closedBall (realPair p) r, ‖G z‖ ≤ M := by
  exact global_uniform_joint_extension hK (fun p hp => plane_holomorphic_germ_of_real_analytic (hf p hp))

end

end CriticalEuler.PlaneComplexification

#print axioms CriticalEuler.PlaneComplexification.scalar_holomorphic_germ_of_real_analytic
#print axioms CriticalEuler.PlaneComplexification.plane_holomorphic_germ_of_real_analytic
#print axioms CriticalEuler.PlaneComplexification.compact_holomorphic_extension_of_real_analytic_plane
