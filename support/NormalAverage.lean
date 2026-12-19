import NormalGain

/-! The normal mean in the Bernoulli source is a bounded operator on the inset rectangle. -/

open Set Filter MeasureTheory
open scoped ENNReal Topology

namespace EulerNonexistence.NormalAverage

open NormalPullback
open NormalGain (continuous_L2_representative_of_joint_continuity_on_compact
  integrable_prod_of_integrable_L2_representatives coe_L2_integral_eq_pointwise_integral)

noncomputable section

/-- The weighted *pointwise* normal mean, including the powers introduced by commutation. -/
def normalMean (n : ℕ) (w : Plane → ℝ) (p : Plane) : ℝ :=
  ∫ θ in (0 : ℝ)..1, θ ^ n * w (θ * p.1, p.2)

/-- On any nonempty inset rectangle, the actual normal mean has a uniform L²
operator bound, with no growth in the normal derivative order. -/
theorem normalMean_memLp_bound {b₀ left right σ : ℝ}
    (hb : σ < b₀) (ht : left + σ < right - σ)
    (n : ℕ) {w : Plane → ℝ}
    (hCont : ContinuousOn w (Icc (-b₀ + σ, left + σ) (b₀ - σ, right - σ))) :
    let μ := volume.restrict (insetRectangle b₀ left right σ)
    MemLp (normalMean n w) 2 μ ∧
      eLpNorm (normalMean n w) 2 μ ≤ 2 * eLpNorm w 2 μ := by
  classical
  intro μ
  let R := insetRectangle b₀ left right σ
  let K : Set Plane := Icc (-b₀ + σ, left + σ) (b₀ - σ, right - σ)
  let T := Icc (0 : ℝ) 1
  let ν : Measure ℝ := volume.restrict (Ioc 0 1)
  let F : ℝ × Plane → ℝ := fun p => p.1 ^ n * w (p.1 * p.2.1, p.2.2)
  have hR : MeasurableSet R := measurableSet_Ioo.prod measurableSet_Ioo
  have hK : IsCompact K := isCompact_Icc
  have hSub : R ⊆ K := fun _ h => ⟨⟨h.1.1.le,h.2.1.le⟩,⟨h.1.2.le,h.2.2.le⟩⟩
  have hKne : K.Nonempty := ⟨(0,left + σ), ⟨⟨by linarith, le_rfl⟩,⟨by linarith, ht.le⟩⟩⟩
  haveI : IsFiniteMeasure μ :=
    isFiniteMeasure_restrict.mpr ((measure_mono hSub).trans_lt hK.measure_lt_top).ne
  have hμ : ∀ᵐ x ∂μ, x ∈ K := (ae_restrict_mem hR).mono hSub
  have hT : ∀ᵐ θ ∂ν, θ ∈ Ioc (0 : ℝ) 1 := ae_restrict_mem measurableSet_Ioc
  have hD (θ : T) (p : K) : ((θ : ℝ) * p.val.1, p.val.2) ∈ K := by
    have hbp : |p.val.1| ≤ b₀ - σ := abs_le.mpr ⟨by linarith [p.2.1.1], p.2.2.1⟩
    have hd : |(θ : ℝ) * p.val.1| ≤ b₀ - σ := by
      rw [abs_mul, abs_of_nonneg θ.2.1]
      exact (mul_le_of_le_one_left (abs_nonneg _) θ.2.2).trans hbp
    exact ⟨⟨by linarith [(abs_le.mp hd).1], p.2.1.2⟩,⟨(abs_le.mp hd).2,p.2.2.2⟩⟩
  have hF : Continuous (fun p : T × K => F (p.1, p.2)) := by
    have hMap : Continuous (fun p : T × K => ((p.1 : ℝ) * p.2.val.1, p.2.val.2)) :=
      (((continuous_subtypeVal.comp continuous_fst).mul
        (continuous_fst.comp (continuous_subtypeVal.comp continuous_snd))).prodMk
        (continuous_snd.comp (continuous_subtypeVal.comp continuous_snd)))
    exact ((continuous_subtypeVal.comp continuous_fst).pow n).mul
      (hCont.comp_continuous hMap fun p => hD p.1 p.2)
  obtain ⟨G, hG, hRep⟩ := continuous_L2_representative_of_joint_continuity_on_compact
    hK hKne hμ (F := fun p : T × Plane => F (p.1,p.2)) hF
  let e : T → ℝ := Subtype.val
  have he : MeasurableEmbedding e := MeasurableEmbedding.subtypeVal measurableSet_Icc
  obtain ⟨H, hH, hEq⟩ := he.exists_stronglyMeasurable_extend hG.stronglyMeasurable
    (fun _ => ⟨(0 : Lp ℝ 2 μ)⟩)
  have hRep' : ∀ᵐ θ ∂ν, (H θ : Plane → ℝ) =ᵐ[μ] fun p => F (θ,p) := by
    filter_upwards [hT] with θ hθ
    let t : T := ⟨θ, ⟨hθ.1.le,hθ.2⟩⟩
    rw [show H θ = G t from congrFun hEq t]
    exact hRep t
  have hw : eLpNorm w 2 μ ≠ ⊤ := by
    have hTw : (1 : ℝ) ∈ T := ⟨zero_le_one, le_rfl⟩
    let t : T := ⟨1, hTw⟩
    have hOne : (G t : Plane → ℝ) =ᵐ[μ] w :=
      (hRep t).mono fun x hx => by simpa [F, t] using hx
    rw [← eLpNorm_congr_ae hOne]
    exact Lp.eLpNorm_ne_top (G t)
  let M := (eLpNorm w 2 μ).toReal
  let bound : ℝ → ℝ := fun θ => M * θ ^ (-(1 / 2) : ℝ)
  have hboundInt : Integrable bound ν := by
    have hInt := intervalIntegral.intervalIntegrable_rpow' (a := (0 : ℝ)) (b := 1)
      (by norm_num : (-1 : ℝ) < -(1 / 2))
    exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp hInt).const_mul M
  have hbound : ∀ᵐ θ ∂ν, ‖H θ‖ ≤ bound θ := by
    filter_upwards [hT, hRep'] with θ hθ hrep
    have hpow : ‖θ ^ n‖ₑ ≤ (1 : ℝ≥0∞) := by
      rw [Real.eNorm_eq_ofReal (pow_nonneg hθ.1.le n), ← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal (pow_le_one₀ hθ.1.le hθ.2)
    have hd : eLpNorm (fun p : Plane => F (θ,p)) 2 μ ≤
        ENNReal.ofReal (Real.sqrt θ)⁻¹ * eLpNorm w 2 μ := by
      change eLpNorm ((θ ^ n) • fun p : Plane => w (θ * p.1,p.2)) 2 μ ≤ _
      rw [eLpNorm_const_smul]
      exact (mul_le_mul_of_nonneg_right hpow (by positivity)).trans_eq (one_mul _) |>.trans
        (eLpNorm_two_normal_dilation_on_inset hθ.1 hθ.2 w)
    rw [← eLpNorm_congr_ae hrep] at hd
    have hh := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hw) hd
    rw [← Lp.norm_def, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)] at hh
    have hEq : (Real.sqrt θ)⁻¹ = θ ^ (-(1 / 2) : ℝ) := by
      rw [Real.sqrt_eq_rpow, Real.rpow_neg hθ.1.le]
    simpa [bound, M, hEq, mul_comm] using hh
  have hInt : Integrable H ν := hboundInt.mono' hH.aestronglyMeasurable hbound
  have hMeas : AEStronglyMeasurable F (ν.prod μ) := by
    let j : T × K → ℝ × Plane := Prod.map Subtype.val Subtype.val
    have hj : MeasurableEmbedding j := he.prodMap (MeasurableEmbedding.subtypeVal hK.measurableSet)
    obtain ⟨f, hf, heq⟩ := hj.exists_stronglyMeasurable_extend hF.stronglyMeasurable (fun _ => ⟨(0 : ℝ)⟩)
    apply hf.aestronglyMeasurable.congr
    have hm : ∀ᵐ p ∂ν.prod μ, p ∈ T ×ˢ K := by
      apply (Measure.ae_prod_mem_iff_ae_ae_mem (measurableSet_Icc.prod hK.measurableSet)).2
      filter_upwards [hT] with θ hθ
      filter_upwards [hμ] with x hx
      exact ⟨⟨hθ.1.le,hθ.2⟩,hx⟩
    filter_upwards [hm] with z hz
    exact congrFun heq ((⟨z.1,hz.1⟩ : T),(⟨z.2,hz.2⟩ : K))
  have hIntProd := integrable_prod_of_integrable_L2_representatives hMeas hInt hRep'
  let I : Lp ℝ 2 μ := ∫ θ, H θ ∂ν
  have hI : (I : Plane → ℝ) =ᵐ[μ] normalMean n w := by
    refine (coe_L2_integral_eq_pointwise_integral hIntProd hInt hRep').mono ?_
    intro x h
    simpa [normalMean, intervalIntegral.integral_of_le zero_le_one, F, ν] using h
  refine ⟨(memLp_congr_ae hI).mp (Lp.memLp I), ?_⟩
  have hBoundValue : (∫ θ, bound θ ∂ν) = 2 * M := by
    change (∫ θ in Ioc (0 : ℝ) 1, M * θ ^ (-(1 / 2) : ℝ)) = _
    rw [← intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_const_mul]
    have hx : (∫ θ in (0 : ℝ)..1, θ ^ (-(1 / 2) : ℝ)) = 2 := by
      rw [integral_rpow (Or.inl (by norm_num : (-1 : ℝ) < -(1 / 2)))]
      norm_num [Real.zero_rpow (by norm_num : (-(1 / 2) + 1 : ℝ) ≠ 0)]
    rw [hx, mul_comm]
  have hFinal : ‖I‖ ≤ 2 * M :=
    (norm_integral_le_integral_norm _).trans ((integral_mono_ae hInt.norm hboundInt hbound).trans_eq hBoundValue)
  have hENN := ENNReal.ofReal_le_ofReal hFinal
  change ENNReal.ofReal ‖I‖ ≤ ENNReal.ofReal (2 * M) at hENN
  rw [Lp.norm_def, ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top I), eLpNorm_congr_ae hI,
    ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2), ENNReal.ofReal_toReal hw] at hENN
  simpa using hENN

private def dilation (θ : ℝ) : Plane →L[ℝ] Plane :=
  (θ • ContinuousLinearMap.id ℝ ℝ).prodMap (ContinuousLinearMap.id ℝ ℝ)

private theorem dilation_continuous : Continuous dilation := by
  unfold dilation
  exact (ContinuousLinearMap.prodMapL ℝ ℝ ℝ ℝ ℝ).continuous.comp
    ((continuous_id.smul continuous_const).prodMk continuous_const)

private theorem dilation_apply (θ : ℝ) (p : Plane) : dilation θ p = (θ * p.1, p.2) := rfl

set_option maxHeartbeats 650000 in
/-- Differentiate the actual normal mean in both coordinates on an inset rectangle.
Only the normal derivative supplies an additional power of the dilation parameter. -/
theorem normalMean_fderiv_components {b₀ left right σ : ℝ} (n : ℕ)
    {w : Plane → ℝ} {dw : Plane → Plane →L[ℝ] ℝ}
    (hd : ∀ p ∈ Icc (-b₀ + σ, left + σ) (b₀ - σ, right - σ), HasFDerivAt w (dw p) p)
    (hc : ContinuousOn dw (Icc (-b₀ + σ, left + σ) (b₀ - σ, right - σ)))
    {p : Plane} (hp : p ∈ insetRectangle b₀ left right σ) :
    fderiv ℝ (normalMean n w) p (1, 0) =
      normalMean (n + 1) (fun x => dw x (1, 0)) p ∧
    fderiv ℝ (normalMean n w) p (0, 1) =
      normalMean n (fun x => dw x (0, 1)) p := by
  let K : Set Plane := Icc (-b₀ + σ, left + σ) (b₀ - σ, right - σ)
  let U := insetRectangle b₀ left right σ
  let J := Icc (0 : ℝ) 1
  let μ := volume.restrict J
  have hOpen : IsOpen U := isOpen_Ioo.prod isOpen_Ioo
  have hU : U ⊆ K := fun _ h => ⟨⟨h.1.1.le,h.2.1.le⟩,⟨h.1.2.le,h.2.2.le⟩⟩
  have hD (θ : ℝ) (hθ : θ ∈ J) (q : Plane) (hq : q ∈ K) : dilation θ q ∈ K := by
    rw [dilation_apply]
    have hb : |q.1| ≤ b₀ - σ := abs_le.mpr ⟨by linarith [hq.1.1], hq.2.1⟩
    have hb' : |θ * q.1| ≤ b₀ - σ := by
      rw [abs_mul, abs_of_nonneg hθ.1]
      exact (mul_le_of_le_one_left (abs_nonneg _) hθ.2).trans hb
    exact ⟨⟨by linarith [(abs_le.mp hb').1], hq.1.2⟩,⟨(abs_le.mp hb').2,hq.2.2⟩⟩
  let F : Plane → ℝ → ℝ := fun q t => t ^ n * w (dilation t q)
  let F' : Plane → ℝ → Plane →L[ℝ] ℝ :=
    fun q t => (t ^ n) • (dw (dilation t q)).comp (dilation t)
  have hFF' (q : Plane) (hq : q ∈ K) (t : ℝ) (ht : t ∈ J) :
      HasFDerivAt (F · t) (F' q t) q :=
    (((hd _ (hD t ht q hq)).comp q (dilation t).hasFDerivAt).const_smul (t ^ n))
  have hcw : ContinuousOn w K := fun q hq => (hd q hq).continuousAt.continuousWithinAt
  have hF (q : Plane) (hq : q ∈ K) : ContinuousOn (F q) J := by
    have hct := dilation_continuous.clm_apply (continuous_const (y := q))
    exact (continuous_id.pow n).continuousOn.mul
      (hcw.comp hct.continuousOn (fun t ht => hD t ht q hq))
  have hF'c : ContinuousOn (Function.uncurry F') (K ×ˢ J) := by
    have hct := dilation_continuous.comp (continuous_snd : Continuous (Prod.snd : Plane × ℝ → ℝ))
    have hmap := hct.clm_apply (continuous_fst : Continuous (Prod.fst : Plane × ℝ → Plane))
    have hmaps : MapsTo (fun z : Plane × ℝ => dilation z.2 z.1) (K ×ˢ J) K :=
      fun z hz => hD z.2 hz.2 z.1 hz.1
    have hcomp := (hc.comp hmap.continuousOn hmaps).clm_comp hct.continuousOn
    exact (continuous_snd.pow n).continuousOn.smul hcomp
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (-b₀ + σ, left + σ))).prod
    (isCompact_Icc (a := (0 : ℝ)) (b := 1)) |>.bddAbove_image
      (continuous_norm.comp_continuousOn hF'c)
  have hctAt : ContinuousOn (F' p) J := by
    have hmap : Continuous (fun t : ℝ => dilation t p) := dilation_continuous.clm_apply continuous_const
    have hmaps : MapsTo (fun t : ℝ => dilation t p) J K := fun t ht => hD t ht p (hU hp)
    exact ((continuous_id.pow n).continuousOn).smul
      ((hc.comp hmap.continuousOn hmaps).clm_comp dilation_continuous.continuousOn)
  have hJ : ∀ᵐ t ∂μ, t ∈ J := ae_restrict_mem measurableSet_Icc
  have hnhds : U ∈ 𝓝 p := hOpen.mem_nhds hp
  have hUniform (q : Plane) (hq : q ∈ K) (t : ℝ) (ht : t ∈ J) : ‖F' q t‖ ≤ M := by
    apply hM
    show ‖F' q t‖ ∈ (fun z : Plane × ℝ => ‖F' z.1 z.2‖) '' (K ×ˢ J)
    exact ⟨(q,t), ⟨hq,ht⟩, rfl⟩
  have hresult : HasFDerivAt (fun q => ∫ t, F q t ∂μ) (∫ t, F' p t ∂μ) p :=
    hasFDerivAt_integral_of_dominated_of_fderiv_le
    (μ := μ) (F := F) (F' := F') (bound := fun _ => M) hnhds
    (Filter.mem_of_superset hnhds (fun q hq => (hF q (hU hq)).aestronglyMeasurable measurableSet_Icc))
    ((hF p (hU hp)).integrableOn_compact isCompact_Icc)
    (hctAt.aestronglyMeasurable measurableSet_Icc)
    (hJ.mono fun t ht q hq => hUniform q (hU hq) t ht)
    (integrable_const M)
    (hJ.mono fun t ht q hq => hFF' q (hU hq) t ht)
  have hEq : (fun q => ∫ t, F q t ∂μ) = normalMean n w := by
    funext q
    rw [normalMean, intervalIntegral.integral_of_le zero_le_one]
    simp only [μ, J, integral_Icc_eq_integral_Ioc, F, dilation_apply]
  rw [hEq] at hresult
  have hEval (e : Plane) : fderiv ℝ (normalMean n w) p e = ∫ t, F' p t e ∂μ := by
    rw [hresult.fderiv]
    exact (ContinuousLinearMap.apply ℝ ℝ e).integral_comp_comm
      (hctAt.integrableOn_compact isCompact_Icc) |>.symm
  constructor
  · rw [hEval, normalMean, intervalIntegral.integral_of_le zero_le_one]
    change (∫ t in J, F' p t (1, 0)) = _
    rw [integral_Icc_eq_integral_Ioc]
    apply integral_congr_ae
    filter_upwards with t
    simp [F', dilation_apply, pow_succ, mul_assoc, mul_comm]
    have he : (t, (0 : ℝ)) = t • ((1, 0) : Plane) := by simp [Prod.smul_def]
    rw [he, map_smul]
    simp [smul_eq_mul, mul_left_comm]
  · rw [hEval, normalMean, intervalIntegral.integral_of_le zero_le_one]
    change (∫ t in J, F' p t (0, 1)) = _
    rw [integral_Icc_eq_integral_Ioc]
    apply integral_congr_ae
    filter_upwards with t
    simp [F', dilation_apply]

end

end EulerNonexistence.NormalAverage

#print axioms EulerNonexistence.NormalAverage.normalMean_memLp_bound

#print axioms EulerNonexistence.NormalAverage.normalMean_fderiv_components
