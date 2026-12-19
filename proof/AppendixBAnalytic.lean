import Mathlib
import AppendixBSystem
import AnalyticClosure
import PDEAnalyticClosure
import TransverseRecurrence
import NormalAverage
import NormalPullback
import NormalGain
import RectangleNorms
import RectangleAlgebra
import OpenChartLowOrderBounds
import CompactPositiveChart
import Majorant
import SourceGain
import CharacteristicGains
import ChartGainAssembly

/-!
# Appendix B.2: Transverse analyticity estimates (`lem:analytic`)

Formalizes Appendix B.2 of `main.tex`, proving Lemma 15 (`lem:analytic`):
for every `s_* ∈ I`, `b ↦ X(b, s_*)` is real analytic near `b = 0`.
- **Step 1 (Preliminary estimates):** `normalMean_memLp_gain`, `H2_normalMean_gain`, `H3_normalMean_gain`,
  the dilation gain `M_X n ≤ (1 / n) * M_P n` (`n ≥ 2`), and the positive-determinant interior `H³`
  estimate `uniform_inset_divCurl_H3_posDet`.
- **Step 2 (Recurrence for `M_n = M_P n + M_X n`):** cutoff loss (`cutoff_loss_at_next`), vorticity
  source (`H2_normalMean_gain` on `c(s) * ∫₀¹ θⁿ D_θ ∂_b^{n+1} y dθ`), differentiated Jacobian and
  commutator terms (`chart_coefficient_model` + `normalized_commuted_row_norm`).
- **Step 3 (Factorial bounds and analyticity):** `recurrence_majorant_after_absorption` and
  `normal_analytic_from_M`.
-/

open Filter Set Function MeasureTheory Metric Topology
open scoped ContDiff NNReal ENNReal Interval BigOperators

namespace CurrentEuler.AppendixB

open CurrentEuler.Section2 CurrentEuler.Section3
open CriticalEuler CriticalEuler.HalfDiskFlux CriticalEuler.ActualEulerCap
open CriticalEuler.OffAxisChartEquations CriticalEuler.CapLevels
open CriticalEuler.EllipticEnergy CriticalEuler.InteriorElliptic CriticalEuler.ChartElliptic
open CriticalEuler.RectangleNorms CriticalEuler.RectangleAlgebra CriticalEuler.AnalyticClosure
open CriticalEuler.TransverseRecurrence CriticalEuler.OpenChartLowOrderBounds CriticalEuler.CompactPositiveChart
open CriticalEuler.CharacteristicGains CriticalEuler.SourceGain CriticalEuler.ChartGainAssembly
open CriticalEuler.PDEAnalyticClosure (actual_corrected_row_H2 scalarAdd)
open EulerNonexistence.Majorant
open EulerNonexistence.Inset (inset_ratio)
open EulerNonexistence.NormalAverage (normalMean normalMean_fderiv_components)
open EulerNonexistence.NormalPullback (insetRectangle eLpNorm_two_normal_dilation_on_inset)

private theorem row_representation (A : Coefficients) (u v : Scalar) :
    applyRow A u v = fun p => ∑ ij : Bool × Bool, A ij p * D ij.2 (part u v ij.1) p := rfl

private lemma apply_divRow_loc (Y : Plane → Plane) (u v : Scalar) :
    applyRow (divRow Y) u v = chartDivergence Y u v := by
  funext p
  rw [row_representation]
  simp [Fintype.sum_prod_type, part, D, divRow, chartDivergence, pullFirst, pullSecond]
  ring

private lemma apply_curlRow_loc (Y : Plane → Plane) (u v : Scalar) :
    applyRow (curlRow Y) u v = chartCurl Y u v := by
  funext p
  rw [row_representation]
  simp [Fintype.sum_prod_type, part, D, curlRow, chartCurl, pullFirst, pullSecond]
  ring
open EulerNonexistence.NormalGain (continuous_L2_representative_of_joint_continuity_on_compact
  integrable_prod_of_integrable_L2_representatives coe_L2_integral_eq_pointwise_integral)

noncomputable section

/-! ## Step 1 Helpers: Sobolev dilation gain for `normalMean` -/

/-- Exact `L²` operator norm bound for `normalMean n` on an inset rectangle, retaining the
`1 / (n + 1/2)` factor from `∫₀¹ θ^{n - 1/2} dθ`. -/
lemma normalMean_memLp_gain {b₀ left right σ : ℝ}
    (hb : σ < b₀) (ht : left + σ < right - σ)
    (n : ℕ) {w : Plane → ℝ}
    (hCont : ContinuousOn w (Icc (-b₀ + σ, left + σ) (b₀ - σ, right - σ))) :
    let μ := volume.restrict (insetRectangle b₀ left right σ)
    MemLp (normalMean n w) 2 μ ∧
      eLpNorm (normalMean n w) 2 μ ≤
        ENNReal.ofReal (1 / ((n : ℝ) + 1 / 2)) * eLpNorm w 2 μ := by
  classical
  intro μ
  let R := insetRectangle b₀ left right σ
  let K : Set Plane := Icc (-b₀ + σ, left + σ) (b₀ - σ, right - σ)
  let T := Icc (0 : ℝ) 1
  let ν : Measure ℝ := volume.restrict (Ioc 0 1)
  let F : ℝ × Plane → ℝ := fun p => p.1 ^ n * w (p.1 * p.2.1, p.2.2)
  have hR : MeasurableSet R := measurableSet_Ioo.prod measurableSet_Ioo
  have hK : IsCompact K := isCompact_Icc
  have hSub : R ⊆ K := fun _ h => ⟨⟨h.1.1.le, h.2.1.le⟩, ⟨h.1.2.le, h.2.2.le⟩⟩
  have hKne : K.Nonempty := ⟨(0, left + σ), ⟨⟨by linarith, le_rfl⟩, ⟨by linarith, ht.le⟩⟩⟩
  have : IsFiniteMeasure μ :=
    isFiniteMeasure_restrict.mpr ((measure_mono hSub).trans_lt hK.measure_lt_top).ne
  have hμ : ∀ᵐ x ∂μ, x ∈ K := (ae_restrict_mem hR).mono hSub
  have hT : ∀ᵐ θ ∂ν, θ ∈ Ioc (0 : ℝ) 1 := ae_restrict_mem measurableSet_Ioc
  have hD (θ : T) (p : K) : ((θ : ℝ) * p.val.1, p.val.2) ∈ K := by
    have hbp : |p.val.1| ≤ b₀ - σ := abs_le.mpr ⟨by linarith [p.2.1.1], p.2.2.1⟩
    have hd : |(θ : ℝ) * p.val.1| ≤ b₀ - σ := by
      rw [abs_mul, abs_of_nonneg θ.2.1]
      exact (mul_le_of_le_one_left (abs_nonneg _) θ.2.2).trans hbp
    exact ⟨⟨by linarith [(abs_le.mp hd).1], p.2.1.2⟩, ⟨(abs_le.mp hd).2, p.2.2.2⟩⟩
  have hF : Continuous (fun p : T × K => F (p.1, p.2)) := by
    have hMap : Continuous (fun p : T × K => ((p.1 : ℝ) * p.2.val.1, p.2.val.2)) :=
      (((continuous_subtypeVal.comp continuous_fst).mul
        (continuous_fst.comp (continuous_subtypeVal.comp continuous_snd))).prodMk
        (continuous_snd.comp (continuous_subtypeVal.comp continuous_snd)))
    exact ((continuous_subtypeVal.comp continuous_fst).pow n).mul
      (hCont.comp_continuous hMap fun p => hD p.1 p.2)
  obtain ⟨G, hG, hRep⟩ := continuous_L2_representative_of_joint_continuity_on_compact
    hK hKne hμ (F := fun p : T × Plane => F (p.1, p.2)) hF
  let e : T → ℝ := Subtype.val
  have he : MeasurableEmbedding e := MeasurableEmbedding.subtypeVal measurableSet_Icc
  obtain ⟨H, hH, hEq⟩ := he.exists_stronglyMeasurable_extend hG.stronglyMeasurable
    (fun _ => ⟨(0 : Lp ℝ 2 μ)⟩)
  have hRep' : ∀ᵐ θ ∂ν, (H θ : Plane → ℝ) =ᵐ[μ] fun p => F (θ, p) := by
    filter_upwards [hT] with θ hθ
    let t : T := ⟨θ, ⟨hθ.1.le, hθ.2⟩⟩
    rw [show H θ = G t from congrFun hEq t]
    exact hRep t
  have hw : eLpNorm w 2 μ ≠ ⊤ := by
    have hTw : (1 : ℝ) ∈ T := ⟨zero_le_one, le_rfl⟩
    let t : T := ⟨1, hTw⟩
    have hOne : (G t : Plane → ℝ) =ᵐ[μ] w :=
      (hRep t).mono fun x hx => by simpa [F, t] using hx
    rw [← eLpNorm_congr_ae hOne]
    exact Lp.eLpNorm_ne_top (G t)
  let M_val := (eLpNorm w 2 μ).toReal
  let bound : ℝ → ℝ := fun θ => M_val * θ ^ ((n : ℝ) - 1 / 2)
  have hexp_gt : (-1 : ℝ) < (n : ℝ) - 1 / 2 := by linarith [show (0 : ℝ) ≤ n by positivity]
  have hexp_ne : ((n : ℝ) - 1 / 2 + 1 : ℝ) ≠ 0 := by linarith [show (0 : ℝ) ≤ n by positivity]
  have hboundInt : Integrable bound ν := by
    have hInt := intervalIntegral.intervalIntegrable_rpow' (a := (0 : ℝ)) (b := 1) hexp_gt
    exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp hInt).const_mul M_val
  have hbound : ∀ᵐ θ ∂ν, ‖H θ‖ ≤ bound θ := by
    filter_upwards [hT, hRep'] with θ hθ hrep
    have hpow : ‖θ ^ n‖ₑ ≤ ENNReal.ofReal (θ ^ n) := by
      rw [Real.eNorm_eq_ofReal (pow_nonneg hθ.1.le n)]
    have hd : eLpNorm (fun p : Plane => F (θ, p)) 2 μ ≤
        (ENNReal.ofReal (θ ^ n) * ENNReal.ofReal (Real.sqrt θ)⁻¹) * eLpNorm w 2 μ := by
      change eLpNorm ((θ ^ n) • fun p : Plane => w (θ * p.1, p.2)) 2 μ ≤ _
      rw [eLpNorm_const_smul, mul_assoc]
      exact mul_le_mul hpow (eLpNorm_two_normal_dilation_on_inset hθ.1 hθ.2 w) (by positivity) (by positivity)
    rw [← eLpNorm_congr_ae hrep, ← ENNReal.ofReal_mul (pow_nonneg hθ.1.le n)] at hd
    have hh := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hw) hd
    rw [← Lp.norm_def, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (mul_nonneg (pow_nonneg hθ.1.le n) (by positivity))] at hh
    have hEq_pow : θ ^ n * (Real.sqrt θ)⁻¹ = θ ^ ((n : ℝ) - 1 / 2) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_neg hθ.1.le, ← Real.rpow_natCast θ n, ← Real.rpow_add hθ.1]
      ring_nf
    simpa [bound, M_val, hEq_pow, mul_comm] using hh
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
      exact ⟨⟨hθ.1.le, hθ.2⟩, hx⟩
    filter_upwards [hm] with z hz
    exact congrFun heq ((⟨z.1, hz.1⟩ : T), (⟨z.2, hz.2⟩ : K))
  have hIntProd := integrable_prod_of_integrable_L2_representatives hMeas hInt hRep'
  let I_lp : Lp ℝ 2 μ := ∫ θ, H θ ∂ν
  have hI : (I_lp : Plane → ℝ) =ᵐ[μ] normalMean n w := by
    refine (coe_L2_integral_eq_pointwise_integral hIntProd hInt hRep').mono ?_
    intro x h
    simpa [normalMean, intervalIntegral.integral_of_le zero_le_one, F, ν] using h
  refine ⟨(memLp_congr_ae hI).mp (Lp.memLp I_lp), ?_⟩
  have hBoundValue : (∫ θ, bound θ ∂ν) = (1 / ((n : ℝ) + 1 / 2)) * M_val := by
    change (∫ θ in Ioc (0 : ℝ) 1, M_val * θ ^ ((n : ℝ) - 1 / 2)) = _
    rw [← intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_const_mul]
    have hx : (∫ θ in (0 : ℝ)..1, θ ^ ((n : ℝ) - 1 / 2)) = 1 / ((n : ℝ) + 1 / 2) := by
      rw [integral_rpow (Or.inl hexp_gt), Real.one_rpow, Real.zero_rpow hexp_ne, sub_zero]
      ring
    rw [hx, mul_comm]
  have hFinal : ‖I_lp‖ ≤ (1 / ((n : ℝ) + 1 / 2)) * M_val :=
    (norm_integral_le_integral_norm _).trans ((integral_mono_ae hInt.norm hboundInt hbound).trans_eq hBoundValue)
  have hENN := ENNReal.ofReal_le_ofReal hFinal
  change ENNReal.ofReal ‖I_lp‖ ≤ ENNReal.ofReal ((1 / ((n : ℝ) + 1 / 2)) * M_val) at hENN
  rw [Lp.norm_def, ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top I_lp), eLpNorm_congr_ae hI,
    ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_toReal hw] at hENN
  exact hENN

private lemma D_smooth_loc {n : ℕ} (i : Bool) {f : Scalar} {p : Plane}
    (h : ContDiffAt ℝ ((n : WithTop ℕ∞) + 1) f p) : ContDiffAt ℝ n (D i f) p := by
  cases i <;> exact (h.fderiv_right le_rfl).clm_apply contDiffAt_const

private lemma jet_contOn_loc {l r : Plane} {f : Scalar} (hf : ClassicalH2 l r f) (J : JetIndex) :
    ContinuousOn (jet J f) (Icc l r) := by
  intro p hp
  have h := hf p hp
  rcases J with _ | (i | ⟨i, j⟩)
  · exact h.continuousAt.continuousWithinAt
  · exact (D_smooth_loc (n := 1) i h).continuousAt.continuousWithinAt
  · exact (D_smooth_loc (n := 0) i (D_smooth_loc (n := 1) j h)).continuousAt.continuousWithinAt

private lemma L2_sq_integral_of_contOn {l r : Plane} {f : Scalar}
    (hf_cont : ContinuousOn f (Icc l r)) :
    ∫ p in Icc l r, f p ^ 2 = ((eLpNorm f 2 (volume.restrict (Icc l r))).toReal) ^ 2 := by
  let μ := (volume : Measure Plane).restrict (Icc l r)
  have hSq : Integrable (fun p => f p ^ 2) μ := (hf_cont.pow 2).integrableOn_compact isCompact_Icc
  have hmem : MemLp f 2 μ :=
    (memLp_two_iff_integrable_sq (hf_cont.aestronglyMeasurable measurableSet_Icc)).mpr hSq
  let A := hmem.toLp f
  have hNorm : ‖A‖ ^ 2 = ∫ p in Icc l r, f p ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hmem.coeFn_toLp] with p hp
    change A p * A p = _
    rw [show A p = f p from hp, sq]
  rw [← hNorm, Lp.norm_def, eLpNorm_congr_ae hmem.coeFn_toLp]

private lemma L2_integral_normalMean_gain {b₀ left right σ : ℝ}
    (hb : σ < b₀) (ht : left + σ < right - σ) (n k : ℕ) (hnk : n ≤ k)
    {g w : Scalar}
    (hg_cont : ContinuousOn g (Icc (-b₀ + σ, left + σ) (b₀ - σ, right - σ)))
    (hw_cont : ContinuousOn w (Icc (-b₀ + σ, left + σ) (b₀ - σ, right - σ)))
    (heq : EqOn g (normalMean k w) (insetRectangle b₀ left right σ)) :
    ∫ p in Icc (-b₀ + σ, left + σ) (b₀ - σ, right - σ), g p ^ 2 ≤
      (1 / ((n : ℝ) + 1 / 2)) ^ 2 *
        ∫ p in Icc (-b₀ + σ, left + σ) (b₀ - σ, right - σ), w p ^ 2 := by
  let lo : Plane := (-b₀ + σ, left + σ)
  let hi : Plane := (b₀ - σ, right - σ)
  let μ := (volume : Measure Plane).restrict (Icc lo hi)
  let μ_int := (volume : Measure Plane).restrict (insetRectangle b₀ left right σ)
  have hμ_eq : μ_int = μ := restrict_insetRectangle b₀ left right σ
  have hOpen : MeasurableSet (insetRectangle b₀ left right σ) := measurableSet_Ioo.prod measurableSet_Ioo
  have hae : g =ᵐ[μ_int] normalMean k w := (ae_restrict_mem hOpen).mono heq
  obtain ⟨_, hGain⟩ := normalMean_memLp_gain hb ht k hw_cont
  have hnkR : (1 : ℝ) / ((k : ℝ) + 1 / 2) ≤ 1 / ((n : ℝ) + 1 / 2) := by
    apply one_div_le_one_div_of_le (by positivity)
    have h1 : (n : ℝ) ≤ k := by exact_mod_cast hnk
    linarith
  have hw_mem : MemLp w 2 μ :=
    (memLp_two_iff_integrable_sq (hw_cont.aestronglyMeasurable measurableSet_Icc)).mpr
      ((hw_cont.pow 2).integrableOn_compact isCompact_Icc)
  have hw_fin : eLpNorm w 2 μ ≠ ⊤ := hw_mem.eLpNorm_ne_top
  have hg_eLp : eLpNorm g 2 μ ≤ ENNReal.ofReal (1 / ((n : ℝ) + 1 / 2)) * eLpNorm w 2 μ := by
    rw [← hμ_eq, eLpNorm_congr_ae hae]
    exact hGain.trans (mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal hnkR) (by positivity))
  have hg_toReal : (eLpNorm g 2 μ).toReal ≤ (1 / ((n : ℝ) + 1 / 2)) * (eLpNorm w 2 μ).toReal := by
    have hTop : ENNReal.ofReal (1 / ((n : ℝ) + 1 / 2)) * eLpNorm w 2 μ ≠ ⊤ :=
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top hw_fin
    have hReal := ENNReal.toReal_mono hTop hg_eLp
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity : 0 ≤ 1 / ((n : ℝ) + 1 / 2))] at hReal
    exact hReal
  rw [L2_sq_integral_of_contOn hg_cont, L2_sq_integral_of_contOn hw_cont, ← mul_pow]
  exact pow_le_pow_left₀ ENNReal.toReal_nonneg hg_toReal 2

private lemma D_normalMean_eq_loc {b₀ left right σ : ℝ} {w : Scalar}
    (hw : ∀ p ∈ slab (-b₀, left) (b₀, right) σ, ContDiffAt ℝ 1 w p) (n : ℕ) (i : Bool) :
    EqOn (D i (normalMean n w)) (normalMean (if i then n else n + 1) (D i w))
      (insetRectangle b₀ left right σ) := by
  intro p hp
  have h := normalMean_fderiv_components n
    (fun q hq => ((hw q hq).differentiableAt one_ne_zero).hasFDerivAt)
    (fun q hq => ((hw q hq).continuousAt_fderiv one_ne_zero).continuousWithinAt) hp
  cases i <;> [exact h.1; exact h.2]

private lemma D_eqOn_open {U : Set Plane} (hU : IsOpen U) {f g : Scalar}
    (heq : EqOn f g U) (i : Bool) : EqOn (D i f) (D i g) U := by
  intro p hp
  have he := (heq.eventuallyEq_of_mem (hU.mem_nhds hp)).fderiv_eq (𝕜 := ℝ)
  cases i
  · change fderiv ℝ f p (1, 0) = fderiv ℝ g p (1, 0); rw [he]
  · change fderiv ℝ f p (0, 1) = fderiv ℝ g p (0, 1); rw [he]

private lemma normalMean_jet_comm {b₀ left right σ : ℝ} {w : Scalar}
    (hw : ClassicalH2 (lowerInset (-b₀, left) σ) (upperInset (b₀, right) σ) w) (n : ℕ) (J : JetIndex) :
    ∃ k, n ≤ k ∧ EqOn (jet J (normalMean n w)) (normalMean k (jet J w))
      (insetRectangle b₀ left right σ) := by
  let U := insetRectangle b₀ left right σ
  have hU : IsOpen U := isOpen_Ioo.prod isOpen_Ioo
  have hw₁ : ∀ p ∈ slab (-b₀, left) (b₀, right) σ, ContDiffAt ℝ 1 w p :=
    fun p hp => (hw p hp).of_le (by norm_num)
  rcases J with _ | (i | ⟨i, j⟩)
  · exact ⟨n, le_rfl, fun _ _ => rfl⟩
  · refine ⟨if i then n else n + 1, ?_, D_normalMean_eq_loc hw₁ n i⟩
    cases i <;> simp
  · let k := if j then n else n + 1
    have hInner := D_normalMean_eq_loc hw₁ n j
    have hGerm : EqOn (D i (D j (normalMean n w))) (D i (normalMean k (D j w))) U :=
      D_eqOn_open hU hInner i
    have hD : ∀ p ∈ slab (-b₀, left) (b₀, right) σ, ContDiffAt ℝ 1 (D j w) p :=
      fun p hp => D_smooth_loc j (hw p hp)
    refine ⟨if i then k else k + 1, ?_, hGerm.trans (D_normalMean_eq_loc hD k i)⟩
    cases i <;> cases j <;> simp [k]
    omega

/-- Sharp `H²` gain for `normalMean n`: improves factor `14` in `SourceGain.H2_normalMean_le`
to the exact `1 / (n + 1/2)`. -/
lemma H2_normalMean_gain {b₀ left right σ : ℝ}
    (hb : σ < b₀) (ht : left + σ < right - σ) (n : ℕ) {w f : Scalar}
    (hw : ClassicalH2 (lowerInset (-b₀, left) σ) (upperInset (b₀, right) σ) w)
    (hf : ClassicalH2 (lowerInset (-b₀, left) σ) (upperInset (b₀, right) σ) f)
    (heq : EqOn f (normalMean n w) (insetRectangle b₀ left right σ)) :
    H2 (lowerInset (-b₀, left) σ) (upperInset (b₀, right) σ) f ≤
      (1 / ((n : ℝ) + 1 / 2)) *
        H2 (lowerInset (-b₀, left) σ) (upperInset (b₀, right) σ) w := by
  let lo := lowerInset (-b₀, left) σ
  let hi := upperInset (b₀, right) σ
  let U := insetRectangle b₀ left right σ
  have hU_open : IsOpen U := isOpen_Ioo.prod isOpen_Ioo
  have hTerm (J : JetIndex) :
      ∫ p in Icc lo hi, jet J f p ^ 2 ≤
        (1 / ((n : ℝ) + 1 / 2)) ^ 2 * ∫ p in Icc lo hi, jet J w p ^ 2 := by
    obtain ⟨k, hnk, hJ_comm⟩ := normalMean_jet_comm hw n J
    have hfJ : EqOn (jet J f) (jet J (normalMean n w)) U := by
      rcases J with _ | (i | ⟨i, j⟩)
      · exact heq
      · exact D_eqOn_open hU_open heq i
      · exact D_eqOn_open hU_open (D_eqOn_open hU_open heq j) i
    exact L2_integral_normalMean_gain hb ht n k hnk
      (jet_contOn_loc hf J) (jet_contOn_loc hw J) (hfJ.trans hJ_comm)
  have hInt_f (J : JetIndex) : IntegrableOn (fun p => jet J f p ^ 2) (Icc lo hi) :=
    ((jet_contOn_loc hf J).pow 2).integrableOn_compact isCompact_Icc
  have hInt_w (J : JetIndex) : IntegrableOn (fun p => jet J w p ^ 2) (Icc lo hi) :=
    ((jet_contOn_loc hw J).pow 2).integrableOn_compact isCompact_Icc
  let c := (1 : ℝ) / ((n : ℝ) + 1 / 2)
  have hc : 0 ≤ c := by positivity
  have hSq : scalarH2Squared lo hi f ≤ c ^ 2 * scalarH2Squared lo hi w := by
    unfold scalarH2Squared
    rw [integral_finsetSum Finset.univ (fun J _ => hInt_f J),
      integral_finsetSum Finset.univ (fun J _ => hInt_w J), Finset.mul_sum]
    exact Finset.sum_le_sum fun J _ => hTerm J
  unfold H2
  have hW_pos : 0 ≤ scalarH2Squared lo hi w := by
    unfold scalarH2Squared
    exact integral_nonneg fun p => Finset.sum_nonneg fun _ _ => sq_nonneg _
  calc
    Real.sqrt (scalarH2Squared lo hi f)
      ≤ Real.sqrt (c ^ 2 * scalarH2Squared lo hi w) := Real.sqrt_le_sqrt hSq
    _ = Real.sqrt (c ^ 2) * Real.sqrt (scalarH2Squared lo hi w) :=
      Real.sqrt_mul (sq_nonneg c) _
    _ = c * Real.sqrt (scalarH2Squared lo hi w) := by rw [Real.sqrt_sq hc]

private lemma jet_D_contOn_loc {l r : Plane} {f : Scalar} (hf : ClassicalH3 l r f)
    (J : JetIndex) (k : Bool) : ContinuousOn (D k (jet J f)) (Icc l r) := by
  intro p hp
  have hf_J : ContDiffAt ℝ 1 (jet J f) p := by
    rcases J with _ | (i | ⟨i, j⟩)
    · exact (hf p hp).of_le (by norm_num)
    · exact D_smooth_loc (n := 1) i ((hf p hp).of_le (by norm_num))
    · exact D_smooth_loc (n := 1) i (D_smooth_loc (n := 2) j (hf p hp))
  exact (D_smooth_loc (n := 0) k hf_J).continuousAt.continuousWithinAt

/-- Sharp `H³` gain for `normalMean n` on inset rectangles: gives the exact `1 / (n + 1/2)`
factor without losing dimensional constants. -/
lemma H3_normalMean_gain {b₀ left right σ : ℝ} (hb : σ < b₀) (ht : left + σ < right - σ)
    (n : ℕ) {u v f₁ f₂ : Scalar}
    (hu : ClassicalH3 (lowerInset (-b₀, left) σ) (upperInset (b₀, right) σ) u)
    (hv : ClassicalH3 (lowerInset (-b₀, left) σ) (upperInset (b₀, right) σ) v)
    (hf₁ : ClassicalH3 (lowerInset (-b₀, left) σ) (upperInset (b₀, right) σ) f₁)
    (hf₂ : ClassicalH3 (lowerInset (-b₀, left) σ) (upperInset (b₀, right) σ) f₂)
    (heq₁ : EqOn f₁ (normalMean n u) (insetRectangle b₀ left right σ))
    (heq₂ : EqOn f₂ (normalMean n v) (insetRectangle b₀ left right σ)) :
    H3 (lowerInset (-b₀, left) σ) (upperInset (b₀, right) σ) f₁ f₂ ≤
      (1 / ((n : ℝ) + 1 / 2)) *
        H3 (lowerInset (-b₀, left) σ) (upperInset (b₀, right) σ) u v := by
  let lo := lowerInset (-b₀, left) σ
  let hi := upperInset (b₀, right) σ
  let U := insetRectangle b₀ left right σ
  have hU_open : IsOpen U := isOpen_Ioo.prod isOpen_Ioo
  let c := (1 : ℝ) / ((n : ℝ) + 1 / 2)
  have hc : 0 ≤ c := by positivity
  have hBase {g w : Scalar}
      (hg : ClassicalH3 lo hi g) (hw : ClassicalH3 lo hi w) (heq : EqOn g (normalMean n w) U) :
      ∫ p in Icc lo hi, g p ^ 2 ≤ c ^ 2 * ∫ p in Icc lo hi, w p ^ 2 :=
    L2_integral_normalMean_gain hb ht n n le_rfl
      (fun p hp => (hg p hp).continuousAt.continuousWithinAt)
      (fun p hp => (hw p hp).continuousAt.continuousWithinAt) heq
  have hDeriv {g w : Scalar}
      (hg : ClassicalH3 lo hi g) (hw : ClassicalH3 lo hi w) (heq : EqOn g (normalMean n w) U)
      (J : JetIndex) (k : Bool) :
      ∫ p in Icc lo hi, D k (jet J g) p ^ 2 ≤ c ^ 2 * ∫ p in Icc lo hi, D k (jet J w) p ^ 2 := by
    have hw2 : ClassicalH2 lo hi w := fun p hp => (hw p hp).of_le (by norm_num)
    obtain ⟨k0, _, hJ_comm⟩ := normalMean_jet_comm hw2 n J
    have hwJ_cont : ∀ p ∈ slab (-b₀, left) (b₀, right) σ, ContDiffAt ℝ 1 (jet J w) p := by
      intro p hp
      rcases J with _ | (i | ⟨i, j⟩)
      · exact (hw p hp).of_le (by norm_num)
      · exact D_smooth_loc (n := 1) i ((hw p hp).of_le (by norm_num))
      · exact D_smooth_loc (n := 1) i (D_smooth_loc (n := 2) j (hw p hp))
    have hOuter := D_normalMean_eq_loc hwJ_cont k0 k
    have hgJ : EqOn (jet J g) (normalMean k0 (jet J w)) U := by
      have h1 : EqOn (jet J g) (jet J (normalMean n w)) U := by
        rcases J with _ | (i | ⟨i, j⟩)
        · exact heq
        · exact D_eqOn_open hU_open heq i
        · exact D_eqOn_open hU_open (D_eqOn_open hU_open heq j) i
      exact h1.trans hJ_comm
    have hFinal_eq : EqOn (D k (jet J g)) (normalMean (if k then k0 else k0 + 1) (D k (jet J w))) U :=
      (D_eqOn_open hU_open hgJ k).trans hOuter
    have hle : n ≤ if k then k0 else k0 + 1 := by
      cases k <;> simp <;> omega
    exact L2_integral_normalMean_gain hb ht n _ hle
      (jet_D_contOn_loc hg J k) (jet_D_contOn_loc hw J k) hFinal_eq
  have hPair : ∫ p in Icc lo hi, pairSquares f₁ f₂ p ≤
      c ^ 2 * ∫ p in Icc lo hi, pairSquares u v p := by
    have hf1_int : IntegrableOn (fun p => f₁ p ^ 2) (Icc lo hi) :=
      (show ContinuousOn (fun p => f₁ p ^ 2) (Icc lo hi) from
        fun p hp => ((hf₁ p hp).continuousAt.pow 2).continuousWithinAt).integrableOn_compact isCompact_Icc
    have hf2_int : IntegrableOn (fun p => f₂ p ^ 2) (Icc lo hi) :=
      (show ContinuousOn (fun p => f₂ p ^ 2) (Icc lo hi) from
        fun p hp => ((hf₂ p hp).continuousAt.pow 2).continuousWithinAt).integrableOn_compact isCompact_Icc
    have hu_int : IntegrableOn (fun p => u p ^ 2) (Icc lo hi) :=
      (show ContinuousOn (fun p => u p ^ 2) (Icc lo hi) from
        fun p hp => ((hu p hp).continuousAt.pow 2).continuousWithinAt).integrableOn_compact isCompact_Icc
    have hv_int : IntegrableOn (fun p => v p ^ 2) (Icc lo hi) :=
      (show ContinuousOn (fun p => v p ^ 2) (Icc lo hi) from
        fun p hp => ((hv p hp).continuousAt.pow 2).continuousWithinAt).integrableOn_compact isCompact_Icc
    unfold pairSquares
    rw [integral_add hf1_int hf2_int, integral_add hu_int hv_int, mul_add]
    exact add_le_add (hBase hf₁ hu heq₁) (hBase hf₂ hv heq₂)
  have hGrad (J : JetIndex) : ∫ p in Icc lo hi, gradientSquares (jet J f₁) (jet J f₂) p ≤
      c ^ 2 * ∫ p in Icc lo hi, gradientSquares (jet J u) (jet J v) p := by
    have hInt {g : Scalar} (hg : ClassicalH3 lo hi g) (k : Bool) :
        IntegrableOn (fun p => D k (jet J g) p ^ 2) (Icc lo hi) :=
      ((jet_D_contOn_loc hg J k).pow 2).integrableOn_compact isCompact_Icc
    have hInt_sum {g w : Scalar} (hg : ClassicalH3 lo hi g) (hw : ClassicalH3 lo hi w) :
        ∫ p in Icc lo hi, gradientSquares (jet J g) (jet J w) p =
          ((∫ p in Icc lo hi, D false (jet J g) p ^ 2) + (∫ p in Icc lo hi, D true (jet J g) p ^ 2)) +
          ((∫ p in Icc lo hi, D false (jet J w) p ^ 2) + (∫ p in Icc lo hi, D true (jet J w) p ^ 2)) := by
      have hInt1 : IntegrableOn (fun p => D false (jet J g) p ^ 2 + D true (jet J g) p ^ 2) (Icc lo hi) :=
        (hInt hg false).add (hInt hg true)
      have hInt2 : IntegrableOn (fun p => D false (jet J w) p ^ 2 + D true (jet J w) p ^ 2) (Icc lo hi) :=
        (hInt hw false).add (hInt hw true)
      calc
        ∫ p in Icc lo hi, gradientSquares (jet J g) (jet J w) p
          = ∫ p in Icc lo hi, (D false (jet J g) p ^ 2 + D true (jet J g) p ^ 2) +
              (D false (jet J w) p ^ 2 + D true (jet J w) p ^ 2) := by
            congr 1; funext p; unfold gradientSquares; simp [D]; ring
        _ = (∫ p in Icc lo hi, D false (jet J g) p ^ 2 + D true (jet J g) p ^ 2) +
              (∫ p in Icc lo hi, D false (jet J w) p ^ 2 + D true (jet J w) p ^ 2) :=
            integral_add hInt1 hInt2
        _ = ((∫ p in Icc lo hi, D false (jet J g) p ^ 2) + (∫ p in Icc lo hi, D true (jet J g) p ^ 2)) +
              ((∫ p in Icc lo hi, D false (jet J w) p ^ 2) + (∫ p in Icc lo hi, D true (jet J w) p ^ 2)) := by
            rw [integral_add (hInt hg false) (hInt hg true), integral_add (hInt hw false) (hInt hw true)]
    rw [hInt_sum hf₁ hf₂, hInt_sum hu hv, mul_add, mul_add, mul_add]
    exact add_le_add (add_le_add (hDeriv hf₁ hu heq₁ J false) (hDeriv hf₁ hu heq₁ J true))
      (add_le_add (hDeriv hf₂ hv heq₂ J false) (hDeriv hf₂ hv heq₂ J true))
  have hSumGrad : ∫ p in Icc lo hi, ∑ J : JetIndex, gradientSquares (jet J f₁) (jet J f₂) p ≤
      c ^ 2 * ∫ p in Icc lo hi, ∑ J : JetIndex, gradientSquares (jet J u) (jet J v) p := by
    have hi1 {g w : Scalar} (hg : ClassicalH3 lo hi g) (hw : ClassicalH3 lo hi w) (J : JetIndex) :
        IntegrableOn (fun p => gradientSquares (jet J g) (jet J w) p) (Icc lo hi) := by
      have hc0 : ContinuousOn (fun p => gradientSquares (jet J g) (jet J w) p) (Icc lo hi) := by
        intro p hp
        exact ((((jet_D_contOn_loc hg J false p hp).pow 2).add ((jet_D_contOn_loc hg J true p hp).pow 2)).add
          (((jet_D_contOn_loc hw J false p hp).pow 2).add ((jet_D_contOn_loc hw J true p hp).pow 2))).congr
          (fun q _ => by unfold gradientSquares; simp [D]; ring)
          (by unfold gradientSquares; simp [D]; ring)
      exact hc0.integrableOn_compact isCompact_Icc
    rw [integral_finsetSum Finset.univ (fun J _ => hi1 hf₁ hf₂ J),
      integral_finsetSum Finset.univ (fun J _ => hi1 hu hv J), Finset.mul_sum]
    exact Finset.sum_le_sum fun J _ => hGrad J
  have hPair_int {g w : Scalar} (hg : ClassicalH3 lo hi g) (hw : ClassicalH3 lo hi w) :
      IntegrableOn (pairSquares g w) (Icc lo hi) := by
    apply ContinuousOn.integrableOn_compact isCompact_Icc; intro p hp
    exact (((hg p hp).continuousAt.pow 2).add ((hw p hp).continuousAt.pow 2)).continuousWithinAt
  have hGradSum_int {g w : Scalar} (hg : ClassicalH3 lo hi g) (hw : ClassicalH3 lo hi w) :
      IntegrableOn (fun p => ∑ J : JetIndex, gradientSquares (jet J g) (jet J w) p) (Icc lo hi) := by
    apply integrable_finsetSum Finset.univ; intro J _
    apply ContinuousOn.integrableOn_compact isCompact_Icc; intro p hp
    exact ((((jet_D_contOn_loc hg J false p hp).pow 2).add ((jet_D_contOn_loc hg J true p hp).pow 2)).add
      (((jet_D_contOn_loc hw J false p hp).pow 2).add ((jet_D_contOn_loc hw J true p hp).pow 2))).congr
      (fun q _ => by unfold gradientSquares; simp [D]; ring)
      (by unfold gradientSquares; simp [D]; ring)
  have hSq : ∫ p in Icc lo hi, H3Squares f₁ f₂ p ≤ c ^ 2 * ∫ p in Icc lo hi, H3Squares u v p := by
    unfold H3Squares
    rw [integral_add (hPair_int hf₁ hf₂) (hGradSum_int hf₁ hf₂),
      integral_add (hPair_int hu hv) (hGradSum_int hu hv), mul_add]
    exact add_le_add hPair hSumGrad
  have hUV_pos : 0 ≤ ∫ p in Icc lo hi, H3Squares u v p := by
    apply integral_nonneg; intro p
    unfold H3Squares pairSquares gradientSquares
    positivity
  unfold H3
  calc
    Real.sqrt (∫ p in Icc lo hi, H3Squares f₁ f₂ p)
      ≤ Real.sqrt (c ^ 2 * ∫ p in Icc lo hi, H3Squares u v p) := Real.sqrt_le_sqrt hSq
    _ = Real.sqrt (c ^ 2) * Real.sqrt (∫ p in Icc lo hi, H3Squares u v p) :=
      Real.sqrt_mul (sq_nonneg c) _
    _ = c * Real.sqrt (∫ p in Icc lo hi, H3Squares u v p) := by rw [Real.sqrt_sq hc]

/-! ## Smoothness & Dilation Integral Representation on `Q ⊂ cc.Q₁` -/

private lemma rawNormal_contDiffOn_of_contDiffOn {U : Set Plane} (hU : IsOpen U) {Z : Scalar}
    (hZ : ContDiffOn ℝ ∞ Z U) : ∀ n : ℕ, ContDiffOn ℝ ∞ (rawNormal n Z) U := by
  intro n
  induction n with
  | zero =>
    have h0 : rawNormal 0 Z = Z := by funext q; simp [rawNormal]
    rwa [h0]
  | succ k ih =>
    have hEq : EqOn (rawNormal (k + 1) Z) (D false (rawNormal k Z)) U := by
      intro q hq
      have hd : DifferentiableAt ℝ (rawNormal k Z) q :=
        (ih.contDiffAt (hU.mem_nhds hq)).differentiableAt (by simp)
      change iteratedDeriv (k + 1) (fun x => Z (x, q.2)) q.1 = D false (rawNormal k Z) q
      rw [iteratedDeriv_succ]
      change deriv (fun x => rawNormal k Z (x, q.2)) q.1 = _
      exact (hasDerivAt_first hd).deriv
    have hD : ContDiffOn ℝ ∞ (D false (rawNormal k Z)) U := by
      intro q hq
      have hq_cd := ih.contDiffAt (hU.mem_nhds hq)
      exact ((hq_cd.fderiv_right (by simp : (∞ : WithTop ℕ∞) + 1 ≤ (∞ : WithTop ℕ∞))).clm_apply
        contDiffAt_const).contDiffWithinAt
    exact hD.congr hEq

private lemma dilation_integral_eq {Ψ : Scalar} {L : ℝ} {U_open : Set Plane} {e : Plane}
    (hΨ : SmoothAxisRegular Ψ) (chart : TransverseChart Ψ L U_open e)
    {b₀ left right : ℝ} (hSub : Icc (-b₀, left) (b₀, right) ⊆ chart.Q_star)
    (n : ℕ) (hn : 2 ≤ n) (i : Bool) :
    let P := physicalAreaDrift Ψ ∘ chart.X
    let Xi : Scalar := fun q => if i then (chart.X q).2 else (chart.X q).1
    let Pi : Scalar := fun q => if i then (P q).2 else (P q).1
    EqOn (rawNormal n Xi) (fun p => (2 / 3 : ℝ) * normalMean (n - 1) (rawNormal n Pi) p)
      (Icc (-b₀, left) (b₀, right)) := by
  intro P Xi Pi p hp
  have hQ_open : IsOpen chart.Q_star := by
    rw [chart.hQ_star_eq, chart.hI_star_eq]; exact isOpen_Ioo.prod isOpen_Ioo
  have hP_cd : ContDiffOn ℝ ∞ P chart.Q_star := by
    intro q hq
    have hqD := (chart.geom.hU_q_sub (chart.U_X_sub (by rw [chart.hU_X_eq]; exact ⟨q, hq, rfl⟩))).2
    exact (physicalAreaDrift_contDiffAt hqD.1 hΨ.1.contDiffAt).comp q (chart.X_smooth.contDiffAt (hQ_open.mem_nhds hq))
      |>.contDiffWithinAt
  have hXi_cd : ContDiffOn ℝ ∞ Xi chart.Q_star := by
    cases i <;> simp only [Xi, Bool.false_eq_true, ↓reduceIte]
    · exact contDiff_fst.contDiffOn.comp chart.X_smooth (fun _ _ => mem_univ _)
    · exact contDiff_snd.contDiffOn.comp chart.X_smooth (fun _ _ => mem_univ _)
  have hPi_cd : ContDiffOn ℝ ∞ Pi chart.Q_star := by
    cases i <;> simp only [Pi, Bool.false_eq_true, ↓reduceIte]
    · exact contDiff_fst.contDiffOn.comp hP_cd (fun _ _ => mem_univ _)
    · exact contDiff_snd.contDiffOn.comp hP_cd (fun _ _ => mem_univ _)
  have hR_cd := rawNormal_contDiffOn_of_contDiffOn hQ_open hXi_cd n
  have hRP_cd := rawNormal_contDiffOn_of_contDiffOn hQ_open hPi_cd n
  have hp_mem : ∀ θ ∈ uIcc (0 : ℝ) 1, (θ * p.1, p.2) ∈ chart.Q_star := by
    intro θ hθ
    rw [uIcc_of_le zero_le_one] at hθ
    have hpQ := hSub hp
    rw [chart.hQ_star_eq] at hpQ ⊢
    have hbp : |p.1| < chart.b_star := abs_lt.mpr hpQ.1
    have hmul : |θ * p.1| < chart.b_star := by
      rw [abs_mul, abs_of_nonneg hθ.1]
      exact (mul_le_of_le_one_left (abs_nonneg _) hθ.2).trans_lt hbp
    exact ⟨abs_lt.mp hmul, hpQ.2⟩
  have hDeriv : ∀ θ ∈ uIcc (0 : ℝ) 1,
      HasDerivAt (fun t => t ^ n * rawNormal n Xi (t * p.1, p.2))
        ((2 / 3 : ℝ) * θ ^ (n - 1) * rawNormal n Pi (θ * p.1, p.2)) θ := by
    intro θ hθ
    have hqQ := hp_mem θ hθ
    have hq_cd : ContDiffAt ℝ ∞ (rawNormal n Xi) (θ * p.1, p.2) :=
      hR_cd.contDiffAt (hQ_open.mem_nhds hqQ)
    have hLine : HasDerivAt (fun t => (t * p.1, p.2)) (p.1 • ((1, 0) : Plane)) θ := by
      have h1 : HasDerivAt (fun t => t * p.1) p.1 θ := by simpa using (hasDerivAt_id θ).mul_const p.1
      convert h1.prodMk (hasDerivAt_const θ p.2) using 1
      ext <;> simp [Prod.smul_def]
    have hComp : HasDerivAt (fun t => rawNormal n Xi (t * p.1, p.2))
        (p.1 * rawNormal (n + 1) Xi (θ * p.1, p.2)) θ := by
      have hc := (hq_cd.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt θ hLine
      refine hc.congr_deriv ?_
      rw [map_smul, smul_eq_mul]
      have hNext : (fderiv ℝ (rawNormal n Xi) (θ * p.1, p.2)) (1, 0) =
          rawNormal (n + 1) Xi (θ * p.1, p.2) := by
        have hd0 : DifferentiableAt ℝ (rawNormal n Xi) (θ * p.1, p.2) := hq_cd.differentiableAt (by simp)
        change D false (rawNormal n Xi) (θ * p.1, p.2) =
          iteratedDeriv (n + 1) (fun b => Xi (b, p.2)) (θ * p.1)
        rw [iteratedDeriv_succ]
        change D false (rawNormal n Xi) (θ * p.1, p.2) =
          deriv (fun b => rawNormal n Xi (b, p.2)) (θ * p.1)
        exact (hasDerivAt_first hd0).deriv.symm
      rw [hNext]
    have hMul := (hasDerivAt_pow n θ).mul hComp
    have hDil := chart.diff_dilation (θ * p.1, p.2) hqQ n hn
    have hComp_dil : (3 / 2 : ℝ) * ((θ * p.1) * rawNormal (n + 1) Xi (θ * p.1, p.2) +
        (n : ℝ) * rawNormal n Xi (θ * p.1, p.2)) = rawNormal n Pi (θ * p.1, p.2) := by
      have hLine_cd_X : ContDiffAt ℝ ∞ (fun b => chart.X (b, p.2)) (θ * p.1) := by
        have hM : ContDiffAt ℝ ∞ (fun b : ℝ => (b, p.2)) (θ * p.1) :=
          contDiffAt_id.prodMk contDiffAt_const
        exact (chart.X_smooth.contDiffAt (hQ_open.mem_nhds hqQ)).comp (θ * p.1) hM
      have hLine_cd_P : ContDiffAt ℝ ∞ (fun b => P (b, p.2)) (θ * p.1) := by
        have hM : ContDiffAt ℝ ∞ (fun b : ℝ => (b, p.2)) (θ * p.1) :=
          contDiffAt_id.prodMk contDiffAt_const
        exact (hP_cd.contDiffAt (hQ_open.mem_nhds hqQ)).comp (f := fun b : ℝ => (b, p.2)) (θ * p.1) hM
      have hit_X (k : ℕ) : iteratedDeriv k (fun b => Xi (b, p.2)) (θ * p.1) =
          if i then (iteratedDeriv k (fun b => chart.X (b, p.2)) (θ * p.1)).2
          else (iteratedDeriv k (fun b => chart.X (b, p.2)) (θ * p.1)).1 := by
        cases i <;> simp only [Xi, Bool.false_eq_true, ↓reduceIte]
        · rw [iteratedDeriv_eq_iteratedFDeriv,
            show (fun b => (chart.X (b, p.2)).1) =
              (ContinuousLinearMap.fst ℝ ℝ ℝ) ∘ (fun b => chart.X (b, p.2)) from rfl,
            (ContinuousLinearMap.fst ℝ ℝ ℝ).iteratedFDeriv_comp_left
              (hLine_cd_X.of_le (WithTop.coe_le_coe.mpr le_top)) le_rfl,
            iteratedDeriv_eq_iteratedFDeriv]
          rfl
        · rw [iteratedDeriv_eq_iteratedFDeriv,
            show (fun b => (chart.X (b, p.2)).2) =
              (ContinuousLinearMap.snd ℝ ℝ ℝ) ∘ (fun b => chart.X (b, p.2)) from rfl,
            (ContinuousLinearMap.snd ℝ ℝ ℝ).iteratedFDeriv_comp_left
              (hLine_cd_X.of_le (WithTop.coe_le_coe.mpr le_top)) le_rfl,
            iteratedDeriv_eq_iteratedFDeriv]
          rfl
      have hit_P : iteratedDeriv n (fun b => Pi (b, p.2)) (θ * p.1) =
          if i then (iteratedDeriv n (fun b => P (b, p.2)) (θ * p.1)).2
          else (iteratedDeriv n (fun b => P (b, p.2)) (θ * p.1)).1 := by
        cases i <;> simp only [Pi, Bool.false_eq_true, ↓reduceIte]
        · rw [iteratedDeriv_eq_iteratedFDeriv,
            show (fun b => (P (b, p.2)).1) =
              (ContinuousLinearMap.fst ℝ ℝ ℝ) ∘ (fun b => P (b, p.2)) from rfl,
            (ContinuousLinearMap.fst ℝ ℝ ℝ).iteratedFDeriv_comp_left
              (hLine_cd_P.of_le (WithTop.coe_le_coe.mpr le_top)) le_rfl,
            iteratedDeriv_eq_iteratedFDeriv]
          rfl
        · rw [iteratedDeriv_eq_iteratedFDeriv,
            show (fun b => (P (b, p.2)).2) =
              (ContinuousLinearMap.snd ℝ ℝ ℝ) ∘ (fun b => P (b, p.2)) from rfl,
            (ContinuousLinearMap.snd ℝ ℝ ℝ).iteratedFDeriv_comp_left
              (hLine_cd_P.of_le (WithTop.coe_le_coe.mpr le_top)) le_rfl,
            iteratedDeriv_eq_iteratedFDeriv]
          rfl
      unfold rawNormal
      rw [hit_X (n + 1), hit_X n, hit_P]
      cases i <;> simp only [Bool.false_eq_true, ↓reduceIte]
      · have hc1 := congrArg Prod.fst hDil
        simpa [P, Prod.smul_def, smul_eq_mul] using hc1
      · have hc2 := congrArg Prod.snd hDil
        simpa [P, Prod.smul_def, smul_eq_mul] using hc2
    convert hMul using 1
    have hpow : θ ^ n = θ * θ ^ (n - 1) := by
      have : n = (n - 1) + 1 := by omega
      conv_lhs => rw [this, pow_succ']
    calc
      (2 / 3 : ℝ) * θ ^ (n - 1) * rawNormal n Pi (θ * p.1, p.2)
        = θ ^ (n - 1) * ((θ * p.1) * rawNormal (n + 1) Xi (θ * p.1, p.2) +
            (n : ℝ) * rawNormal n Xi (θ * p.1, p.2)) := by
          rw [← hComp_dil]; ring
      _ = (n : ℝ) * θ ^ (n - 1) * rawNormal n Xi (θ * p.1, p.2) +
            θ ^ n * (p.1 * rawNormal (n + 1) Xi (θ * p.1, p.2)) := by
          rw [hpow]; ring
  have hCont : ContinuousOn (fun θ => (2 / 3 : ℝ) * θ ^ (n - 1) * rawNormal n Pi (θ * p.1, p.2)) (Icc 0 1) := by
    intro θ hθ
    have hRP_at := (hRP_cd.contDiffAt (hQ_open.mem_nhds (hp_mem θ (by rwa [uIcc_of_le zero_le_one])))).continuousAt
    have hMap : ContinuousAt (fun t : ℝ => (t * p.1, p.2)) θ :=
      ((continuous_id.mul continuous_const).prodMk continuous_const).continuousAt
    exact ((continuousAt_const.mul (continuous_pow (n - 1)).continuousAt).mul
      (hRP_at.comp (f := fun t : ℝ => (t * p.1, p.2)) hMap)).continuousWithinAt
  have hInt := intervalIntegral.integral_eq_sub_of_hasDerivAt hDeriv
    (intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one |>.mpr hCont.integrableOn_Icc)
  have hn0 : n ≠ 0 := by omega
  simp only [one_pow, one_mul, zero_pow hn0, zero_mul, sub_zero] at hInt
  calc
    rawNormal n Xi p = ∫ θ in (0 : ℝ)..1, (2 / 3 : ℝ) * θ ^ (n - 1) * rawNormal n Pi (θ * p.1, p.2) := hInt.symm
    _ = (2 / 3 : ℝ) * normalMean (n - 1) (rawNormal n Pi) p := by
      unfold normalMean
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun θ _ => ?_
      ring

private lemma step1_dilation_gain_M {Ψ : Scalar} {L : ℝ} {U_open : Set Plane} {e : Plane}
    (hΨ : SmoothAxisRegular Ψ) (chart : TransverseChart Ψ L U_open e)
    {b₀ left right ρ₀ : ℝ} (hρ₀ : 0 < ρ₀)
    (hb : ρ₀ < b₀) (ht : left + ρ₀ < right - ρ₀)
    (hSub : Icc (-b₀, left) (b₀, right) ⊆ chart.Q_star)
    (n : ℕ) (hn : 2 ≤ n) :
    let X₁ : Scalar := fun q => (chart.X q).1
    let X₂ : Scalar := fun q => (chart.X q).2
    let P₁ : Scalar := fun q => (physicalAreaDrift Ψ (chart.X q)).1
    let P₂ : Scalar := fun q => (physicalAreaDrift Ψ (chart.X q)).2
    M (-b₀, left) (b₀, right) ρ₀ X₁ X₂ n ≤
      (1 / (n : ℝ)) * M (-b₀, left) (b₀, right) ρ₀ P₁ P₂ n := by
  intro X₁ X₂ P₁ P₂
  let l : Plane := (-b₀, left)
  let r : Plane := (b₀, right)
  have hQ_open : IsOpen chart.Q_star := by
    rw [chart.hQ_star_eq, chart.hI_star_eq]; exact isOpen_Ioo.prod isOpen_Ioo
  have hP_cd : ContDiffOn ℝ ∞ (physicalAreaDrift Ψ ∘ chart.X) chart.Q_star := by
    intro q hq
    have hqD := (chart.geom.hU_q_sub (chart.U_X_sub (by rw [chart.hU_X_eq]; exact ⟨q, hq, rfl⟩))).2
    exact (physicalAreaDrift_contDiffAt hqD.1 hΨ.1.contDiffAt).comp q
      (chart.X_smooth.contDiffAt (hQ_open.mem_nhds hq)) |>.contDiffWithinAt
  have hX₁_cd := rawNormal_contDiffOn_of_contDiffOn hQ_open
    (contDiff_fst.contDiffOn.comp chart.X_smooth fun _ _ => mem_univ _) n
  have hX₂_cd := rawNormal_contDiffOn_of_contDiffOn hQ_open
    (contDiff_snd.contDiffOn.comp chart.X_smooth fun _ _ => mem_univ _) n
  have hP₁_cd := rawNormal_contDiffOn_of_contDiffOn hQ_open
    (contDiff_fst.contDiffOn.comp hP_cd fun _ _ => mem_univ _) n
  have hP₂_cd := rawNormal_contDiffOn_of_contDiffOn hQ_open
    (contDiff_snd.contDiffOn.comp hP_cd fun _ _ => mem_univ _) n
  have hClass (Z : Scalar) (hZ : ContDiffOn ℝ ∞ Z chart.Q_star) : ClassicalH3 l r Z :=
    fun p hp => (hZ.contDiffAt (hQ_open.mem_nhds (hSub hp))).of_le (WithTop.coe_le_coe.mpr le_top)
  have hX₁ := hClass _ hX₁_cd
  have hX₂ := hClass _ hX₂_cd
  have hP₁ := hClass _ hP₁_cd
  have hP₂ := hClass _ hP₂_cd
  have hM_nonneg : 0 ≤ M l r ρ₀ P₁ P₂ n := M_nonnegative hρ₀ hP₁ hP₂
  let f_fn := fun σ => 3 * H3 (lowerInset l σ) (upperInset r σ) (normalJet σ n X₁) (normalJet σ n X₂)
  change sSup (f_fn '' Ioc 0 ρ₀) ≤ _
  have hNon : (f_fn '' Ioc 0 ρ₀).Nonempty := ⟨f_fn ρ₀, mem_image_of_mem f_fn ⟨hρ₀, le_rfl⟩⟩
  apply csSup_le hNon
  rintro _ ⟨σ, hσ, rfl⟩
  have hU_sub : insetRectangle b₀ left right σ ⊆ Icc l r := fun p hp => by
    change p.1 ∈ Ioo (-b₀ + σ) (b₀ - σ) ∧ p.2 ∈ Ioo (left + σ) (right - σ) at hp
    exact ⟨⟨by linarith [hσ.1, hp.1.1], by linarith [hσ.1, hp.2.1]⟩,
      ⟨by linarith [hσ.1, hp.1.2], by linarith [hσ.1, hp.2.2]⟩⟩
  have heq₁ : EqOn (normalJet σ n X₁) (fun p => (2 / 3 : ℝ) * normalMean (n - 1) (normalJet σ n P₁) p)
      (insetRectangle b₀ left right σ) := by
    intro p hp
    have hd := dilation_integral_eq hΨ chart hSub n hn false (hU_sub hp)
    simp only [Bool.false_eq_true, ↓reduceIte] at hd
    change rawNormal n X₁ p = (2 / 3 : ℝ) * normalMean (n - 1) (rawNormal n P₁) p at hd
    rw [weighted_eq]
    dsimp only
    rw [hd]
    unfold normalMean
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun θ _ => ?_
    rw [weighted_eq]; dsimp only; ring
  have heq₂ : EqOn (normalJet σ n X₂) (fun p => (2 / 3 : ℝ) * normalMean (n - 1) (normalJet σ n P₂) p)
      (insetRectangle b₀ left right σ) := by
    intro p hp
    have hd := dilation_integral_eq hΨ chart hSub n hn true (hU_sub hp)
    simp only [↓reduceIte] at hd
    change rawNormal n X₂ p = (2 / 3 : ℝ) * normalMean (n - 1) (rawNormal n P₂) p at hd
    rw [weighted_eq]
    dsimp only
    rw [hd]
    unfold normalMean
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun θ _ => ?_
    rw [weighted_eq]; dsimp only; ring
  have heq₁' : EqOn (fun p => (3 / 2 : ℝ) * normalJet σ n X₁ p) (normalMean (n - 1) (normalJet σ n P₁))
      (insetRectangle b₀ left right σ) := fun p hp => by
    dsimp only; rw [heq₁ hp]; ring
  have heq₂' : EqOn (fun p => (3 / 2 : ℝ) * normalJet σ n X₂ p) (normalMean (n - 1) (normalJet σ n P₂))
      (insetRectangle b₀ left right σ) := fun p hp => by
    dsimp only; rw [heq₂ hp]; ring
  have hGain_H3 := H3_normalMean_gain (hb := hσ.2.trans_lt hb) (ht := by linarith [hσ.2, ht]) (n - 1)
    (weighted_H3_at_inset hσ.1.le hP₁) (weighted_H3_at_inset hσ.1.le hP₂)
    (fun p hp => contDiffAt_const.mul (weighted_H3_at_inset hσ.1.le hX₁ p hp))
    (fun p hp => contDiffAt_const.mul (weighted_H3_at_inset hσ.1.le hX₂ p hp))
    heq₁' heq₂'
  rw [H3_const_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3 / 2)] at hGain_H3
  change (3 / 2 : ℝ) * H3 (lowerInset l σ) (upperInset r σ) (normalJet σ n X₁) (normalJet σ n X₂) ≤
    (1 / (((n - 1 : ℕ) : ℝ) + 1 / 2)) *
      H3 (lowerInset l σ) (upperInset r σ) (normalJet σ n P₁) (normalJet σ n P₂) at hGain_H3
  have hStep : H3 (lowerInset l σ) (upperInset r σ) (normalJet σ n X₁) (normalJet σ n X₂) ≤
      ((2 / 3 : ℝ) * (1 / (((n - 1 : ℕ) : ℝ) + 1 / 2))) *
        H3 (lowerInset l σ) (upperInset r σ) (normalJet σ n P₁) (normalJet σ n P₂) := by
    have h1 := mul_le_mul_of_nonneg_left hGain_H3 (by norm_num : (0 : ℝ) ≤ 2 / 3)
    linarith [h1]
  have hRatio : (2 / 3 : ℝ) * (1 / (((n - 1 : ℕ) : ℝ) + 1 / 2)) ≤ 1 / (n : ℝ) := by
    have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn
    have hnm : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
      have : 1 ≤ n := by omega
      simp [this]
    rw [hnm, div_mul_div_comm, mul_one, div_le_div_iff₀ (by linarith) (by linarith)]
    linarith
  have hMP := le_M hσ hP₁ hP₂
  have hH3_pos : 0 ≤ H3 (lowerInset l σ) (upperInset r σ) (normalJet σ n P₁) (normalJet σ n P₂) :=
    H3_nonnegative _ _ _ _
  calc
    3 * H3 (lowerInset l σ) (upperInset r σ) (normalJet σ n X₁) (normalJet σ n X₂)
      ≤ 3 * (((2 / 3 : ℝ) * (1 / (((n - 1 : ℕ) : ℝ) + 1 / 2))) *
          H3 (lowerInset l σ) (upperInset r σ) (normalJet σ n P₁) (normalJet σ n P₂)) :=
        mul_le_mul_of_nonneg_left hStep (by norm_num)
    _ ≤ 3 * ((1 / (n : ℝ)) * H3 (lowerInset l σ) (upperInset r σ) (normalJet σ n P₁) (normalJet σ n P₂)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hRatio hH3_pos) (by norm_num)
    _ = (1 / (n : ℝ)) * (3 * H3 (lowerInset l σ) (upperInset r σ) (normalJet σ n P₁) (normalJet σ n P₂)) := by ring
    _ ≤ (1 / (n : ℝ)) * M l r ρ₀ P₁ P₂ n := mul_le_mul_of_nonneg_left hMP (by positivity)

/-! ## Steps 2–3: Main Theorem — Lemma 15 (`lem:analytic`) -/

set_option maxHeartbeats 1200000 in
/-- **Lemma 15 (`lem:analytic`)**: Transverse analyticity of the fibers `b ↦ X(b, s_*)` near `b = 0`
for every `s_* ∈ I`. -/
theorem lemma15_transverse_analyticity {U Ω Ψ : Scalar} {L : ℝ} {E : EulerCap U Ψ L} {e : Plane}
    (hL : 0 < L) (hU : SmoothAxisRegular U) (hΩ : SmoothAxisRegular Ω) (hΨ : SmoothAxisRegular Ψ)
    (hEq : CriticalEquationsOn U Ω Ψ {p | 0 < p.1 ∧ radiusSquared p < L ^ 2})
    (hOut : StrictlyOutward Ψ L)
    (cc : ConfinementChart U Ψ L E e) {s_star : ℝ} (hs : s_star ∈ cc.I) :
    AnalyticAt ℝ (fun b => cc.chart.X (b, s_star)) 0 := by
  have hQ₁_open : IsOpen cc.Q₁ := by rw [cc.hQ₁_eq, cc.hI_eq]; exact isOpen_Ioo.prod isOpen_Ioo
  have hI_open : IsOpen cc.I := by rw [cc.hI_eq]; exact isOpen_Ioo
  have hQ_open : IsOpen cc.chart.Q_star := by
    rw [cc.chart.hQ_star_eq, cc.chart.hI_star_eq]; exact isOpen_Ioo.prod isOpen_Ioo
  have hs_Q₁ : (0, s_star) ∈ cc.Q₁ := by
    rw [cc.hQ₁_eq]; exact ⟨⟨neg_lt_zero.mpr cc.hb₁, cc.hb₁⟩, hs⟩
  obtain ⟨ε, hε, hBall_Q₁⟩ := Metric.mem_nhds_iff.mp (hQ₁_open.mem_nhds hs_Q₁)
  let b₀ : ℝ := ε / 2
  let left : ℝ := s_star - ε / 2
  let right : ℝ := s_star + ε / 2
  let l : Plane := (-b₀, left)
  let r : Plane := (b₀, right)
  let ρ₀ : ℝ := min (b₀ / 4) 1
  have hb₀ : 0 < b₀ := by dsimp [b₀]; positivity
  have hρ₀ : 0 < ρ₀ := lt_min (by positivity) zero_lt_one
  have hb_ρ₀ : ρ₀ < b₀ := (min_le_left _ _).trans_lt (by dsimp [b₀]; linarith)
  have ht_ρ₀ : left + ρ₀ < right - ρ₀ := by
    dsimp [left, right, b₀]
    linarith [show ρ₀ ≤ ε / 8 from (min_le_left _ _).trans (by dsimp [b₀]; linarith)]
  have hQ_sub_Q₁ : Icc l r ⊆ cc.Q₁ := by
    intro q hq
    apply hBall_Q₁
    have hq1 : |q.1| ≤ b₀ := abs_le.mpr ⟨hq.1.1, hq.2.1⟩
    have hq2 : |q.2 - s_star| ≤ b₀ := by
      have h1 : left ≤ q.2 := hq.1.2
      have h2 : q.2 ≤ right := hq.2.2
      dsimp [left, right, b₀] at *
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    change dist q (0, s_star) < ε
    rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, sub_zero]
    exact max_lt (hq1.trans_lt (by dsimp [b₀]; linarith)) (hq2.trans_lt (by dsimp [b₀]; linarith))
  have hQ_sub_Qstar : Icc l r ⊆ cc.chart.Q_star := hQ_sub_Q₁.trans cc.hQ₁_sub
  let X := cc.chart.X
  let P := physicalAreaDrift Ψ ∘ X
  let X₁ : Scalar := fun q => (X q).1
  let X₂ : Scalar := fun q => (X q).2
  let P₁ : Scalar := fun q => (P q).1
  let P₂ : Scalar := fun q => (P q).2
  -- Smoothness on `Q_star` and `Icc l r`
  have hP_cd : ContDiffOn ℝ ∞ P cc.chart.Q_star := by
    intro q hq
    have hqD := (cc.chart.geom.hU_q_sub (cc.chart.U_X_sub (by rw [cc.chart.hU_X_eq]; exact ⟨q, hq, rfl⟩))).2
    exact (physicalAreaDrift_contDiffAt hqD.1 hΨ.1.contDiffAt).comp q
      (cc.chart.X_smooth.contDiffAt (hQ_open.mem_nhds hq)) |>.contDiffWithinAt
  have hX₁_cd : ContDiffOn ℝ ∞ X₁ cc.chart.Q_star :=
    contDiff_fst.contDiffOn.comp cc.chart.X_smooth fun _ _ => mem_univ _
  have hX₂_cd : ContDiffOn ℝ ∞ X₂ cc.chart.Q_star :=
    contDiff_snd.contDiffOn.comp cc.chart.X_smooth fun _ _ => mem_univ _
  have hP₁_cd : ContDiffOn ℝ ∞ P₁ cc.chart.Q_star :=
    contDiff_fst.contDiffOn.comp hP_cd fun _ _ => mem_univ _
  have hP₂_cd : ContDiffOn ℝ ∞ P₂ cc.chart.Q_star :=
    contDiff_snd.contDiffOn.comp hP_cd fun _ _ => mem_univ _
  have hRegX₁ : ∀ n, ClassicalH3 l r (rawNormal n X₁) := fun n p hp =>
    ((rawNormal_contDiffOn_of_contDiffOn hQ_open hX₁_cd n).contDiffAt (hQ_open.mem_nhds (hQ_sub_Qstar hp))).of_le
      (WithTop.coe_le_coe.mpr le_top)
  have hRegX₂ : ∀ n, ClassicalH3 l r (rawNormal n X₂) := fun n p hp =>
    ((rawNormal_contDiffOn_of_contDiffOn hQ_open hX₂_cd n).contDiffAt (hQ_open.mem_nhds (hQ_sub_Qstar hp))).of_le
      (WithTop.coe_le_coe.mpr le_top)
  have hRegP₁ : ∀ n, ClassicalH3 l r (rawNormal n P₁) := fun n p hp =>
    ((rawNormal_contDiffOn_of_contDiffOn hQ_open hP₁_cd n).contDiffAt (hQ_open.mem_nhds (hQ_sub_Qstar hp))).of_le
      (WithTop.coe_le_coe.mpr le_top)
  have hRegP₂ : ∀ n, ClassicalH3 l r (rawNormal n P₂) := fun n p hp =>
    ((rawNormal_contDiffOn_of_contDiffOn hQ_open hP₂_cd n).contDiffAt (hQ_open.mem_nhds (hQ_sub_Qstar hp))).of_le
      (WithTop.coe_le_coe.mpr le_top)
  -- Build `PosDetChart X l r jMin jMax` and apply `uniform_inset_divCurl_H3_posDet`
  have hQ_ne : (Icc l r).Nonempty := ⟨(0, s_star), ⟨⟨by linarith, by dsimp [left]; linarith⟩, ⟨hb₀.le, by dsimp [right]; linarith⟩⟩⟩
  have hJ_cont : ContinuousOn cc.chart.J (Icc l r) := by
    intro q hq
    have hq_cd := cc.chart.X_smooth.contDiffAt (hQ_open.mem_nhds (hQ_sub_Qstar hq))
    have hDc := ((hq_cd.of_le (WithTop.coe_le_coe.mpr le_top : (1 : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞))).fderiv_right
      (by norm_num : (0 : WithTop ℕ∞) + 1 ≤ 1)).continuousAt
    have hc1 := hDc.clm_apply (continuousAt_const (y := ((1, 0) : Plane)))
    have hc2 := hDc.clm_apply (continuousAt_const (y := ((0, 1) : Plane)))
    have hDet := ((hc1.fst.mul hc2.snd).sub (hc1.snd.mul hc2.fst))
    exact (hDet.congr (Eventually.of_forall fun x => (congrFun cc.chart.hJ_eq x).symm)).continuousWithinAt
  obtain ⟨pMin, hpMin, hMin⟩ := isCompact_Icc.exists_isMinOn hQ_ne hJ_cont
  obtain ⟨pMax, hpMax, hMax⟩ := isCompact_Icc.exists_isMaxOn hQ_ne hJ_cont
  let jMin := cc.chart.J pMin
  let jMax := cc.chart.J pMax
  have hjMin : 0 < jMin := cc.chart.J_pos pMin (hQ_sub_Qstar hpMin)
  have hPosDet : PosDetChart X l r jMin jMax := by
    refine ⟨cc.chart.Q_star, hQ_open, hQ_sub_Qstar,
      cc.chart.X_smooth.of_le (WithTop.coe_le_coe.mpr le_top), ?_, hjMin, fun q hq => ?_⟩
    · intro x hx y hy hxy
      have := congrArg cc.chart.X_inv hxy
      rwa [cc.chart.left_inv x (hQ_sub_Qstar hx), cc.chart.left_inv y (hQ_sub_Qstar hy)] at this
    · have hDet_eq : (fderiv ℝ X q).det = cc.chart.J q := by
        rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix (Module.Basis.finTwoProd ℝ),
          Matrix.det_fin_two, congrFun cc.chart.hJ_eq q]
        simp [det2, LinearMap.toMatrix_apply, Module.Basis.coe_finTwoProd_repr]; ring
      rw [hDet_eq]
      exact ⟨hMin hq, hMax hq⟩
  obtain ⟨a, b, δ, m, hab, hδ, hm, hma, hpad⟩ := exists_positive_padded_box isCompact_Icc hQ_ne
    (cc.chart.X_smooth.continuousOn.mono hQ_sub_Qstar) fun q hq =>
      (cc.chart.geom.hU_q_sub (cc.chart.U_X_sub (by rw [cc.chart.hU_X_eq]; exact ⟨q, hQ_sub_Qstar hq, rfl⟩))).2.1
  have hX₃ : ∀ p ∈ Icc l r, ContDiffAt ℝ 3 X p := fun p hp =>
    (cc.chart.X_smooth.contDiffAt (hQ_open.mem_nhds (hQ_sub_Qstar hp))).of_le (WithTop.coe_le_coe.mpr le_top)
  obtain ⟨K_int, C_int, hK_int, hC₁_int, hC₂_int⟩ := finite_interior_chart_constants hX₃
  obtain ⟨A_ell, hA_ell, hInterior⟩ := uniform_inset_divCurl_H3_posDet hPosDet hab hδ hpad hX₃ hm hma hK_int hC₁_int hC₂_int
  -- Setup `M_tot n = M_P n + M_X n`, algebra constants, and Step 1 dilation gain
  let M_P := M l r ρ₀ P₁ P₂
  let M_X := M l r ρ₀ X₁ X₂
  let M_tot : ℕ → ℝ := fun n => M_P n + M_X n
  have hMP_nn (n : ℕ) : 0 ≤ M_P n := M_nonnegative hρ₀ (hRegP₁ n) (hRegP₂ n)
  have hMX_nn (n : ℕ) : 0 ≤ M_X n := M_nonnegative hρ₀ (hRegX₁ n) (hRegX₂ n)
  have hM_nn (n : ℕ) : 0 ≤ M_tot n := add_nonneg (hMP_nn n) (hMX_nn n)
  have hStep1_gain (n : ℕ) (hn : 2 ≤ n) : M_X n ≤ (1 / (n : ℝ)) * M_P n :=
    step1_dilation_gain_M hΨ cc.chart hρ₀ hb_ρ₀ ht_ρ₀ hQ_sub_Qstar n hn
  -- Uniform algebra constant on `slab l r s` for `s ∈ Ioc 0 ρ₀`
  let d := min ((upperInset r ρ₀).1 - (lowerInset l ρ₀).1) ((upperInset r ρ₀).2 - (lowerInset l ρ₀).2)
  have hd_pos : 0 < d := lt_min (by change 0 < (b₀ - ρ₀) - (-b₀ + ρ₀); linarith)
    (by change 0 < (right - ρ₀) - (left + ρ₀); linarith)
  have hWidth (s : ℝ) (hs' : s ∈ Ioc 0 ρ₀) :
      d ≤ (upperInset r s).1 - (lowerInset l s).1 ∧ d ≤ (upperInset r s).2 - (lowerInset l s).2 := by
    constructor
    · exact (min_le_left _ _).trans (by change (b₀ - ρ₀) - (-b₀ + ρ₀) ≤ (b₀ - s) - (-b₀ + s); linarith [hs'.2])
    · exact (min_le_right _ _).trans (by change (right - ρ₀) - (left + ρ₀) ≤ (right - s) - (left + s); linarith [hs'.2])
  let K_alg := Real.sqrt (448 * (1 + 1 / d) ^ 2)
  have hK_alg : 0 ≤ K_alg := Real.sqrt_nonneg _
  -- Uniform low-order chart factor and row bounds from `finite_chart_H2_constants`
  obtain ⟨Lfactor, Lrow, hLf_nn, hLr_nn, hFZero, hRowZero⟩ := finite_chart_H2_constants (σ₀ := ρ₀) hX₃
  -- Chart factors regularity and `G = 1` gain for ALL `i ≥ 1`
  have hFact_smooth : ∀ F n, ClassicalH2 l r (rawNormal n (chartFactor X F)) := by
    intro F n p hp
    have hF_cd : ContDiffOn ℝ ∞ (chartFactor X F) cc.chart.Q_star := by
      rcases F with _ | ⟨i, j⟩
      · exact hX₁_cd
      · intro q hq
        have hDf := (cc.chart.X_smooth.contDiffAt (hQ_open.mem_nhds hq)).fderiv_right
          (by simp : (∞ : WithTop ℕ∞) + 1 ≤ (∞ : WithTop ℕ∞))
        cases i <;> cases j
        · exact (contDiffAt_fst.comp q (hDf.clm_apply (contDiffAt_const (c := ((1, 0) : Plane))))).contDiffWithinAt
        · exact (contDiffAt_snd.comp q (hDf.clm_apply (contDiffAt_const (c := ((1, 0) : Plane))))).contDiffWithinAt
        · exact (contDiffAt_fst.comp q (hDf.clm_apply (contDiffAt_const (c := ((0, 1) : Plane))))).contDiffWithinAt
        · exact (contDiffAt_snd.comp q (hDf.clm_apply (contDiffAt_const (c := ((0, 1) : Plane))))).contDiffWithinAt
    exact ((rawNormal_contDiffOn_of_contDiffOn hQ_open hF_cd n).contDiffAt
      (hQ_open.mem_nhds (hQ_sub_Qstar hp))).of_le (WithTop.coe_le_coe.mpr le_top)
  have hFact_gain : ∀ s ∈ Ioc 0 ρ₀, ∀ F i, 1 ≤ i →
      H2 (lowerInset l s) (upperInset r s) (normalJet s i (chartFactor X F)) ≤
        1 * (M_tot i / (i : ℝ)) := by
    intro s hs' F i hi
    have hMX_div : M_X i ≤ M_tot i / (i : ℝ) := by
      rcases eq_or_lt_of_le hi with rfl | hi2
      · simp only [Nat.cast_one, div_one, M_tot]; linarith [hMP_nn 1]
      · have h2 : 2 ≤ i := by omega
        have hi_pos : (0 : ℝ) < (i : ℝ) := by positivity
        calc
          M_X i ≤ (1 / (i : ℝ)) * M_P i := hStep1_gain i h2
          _ = M_P i / (i : ℝ) := by ring
          _ ≤ (M_P i + M_X i) / (i : ℝ) := div_le_div_of_nonneg_right (by linarith [hMX_nn i]) hi_pos.le
    rw [one_mul]
    have hLe_MX : H2 (lowerInset l s) (upperInset r s) (normalJet s i (chartFactor X F)) ≤ M_X i := by
      have hRegX1s := weighted_H3_at_inset hs'.1.le (hRegX₁ i)
      have hRegX2s := weighted_H3_at_inset hs'.1.le (hRegX₂ i)
      have hMXs : 3 * H3 (lowerInset l s) (upperInset r s) (normalJet s i X₁) (normalJet s i X₂) ≤ M_X i :=
        le_M hs' (hRegX₁ i) (hRegX₂ i)
      rcases F with _ | ⟨j, k⟩
      · change H2 (lowerInset l s) (upperInset r s) (normalJet s i X₁) ≤ M_X i
        exact (H2_le_H3 hRegX1s hRegX2s).trans hMXs
      · have hEq_F : EqOn (normalJet s i (chartFactor X (some (j, k))))
            (D j (normalJet s i (if k then X₂ else X₁))) (slab l r s) := by
          intro p hp
          have hOp : p ∈ openRectangle l r := inset_in_openRectangle hs'.1 hp
          have hLine : (fun x => chartFactor X (some (j, k)) (x, p.2)) =ᶠ[𝓝 p.1]
              (fun x => D j (if k then X₂ else X₁) (x, p.2)) := by
            filter_upwards [isOpen_Ioo.mem_nhds hOp.1] with x hx
            have hq : (x, p.2) ∈ Icc l r := openRectangle_in_box l r ⟨hx, hOp.2⟩
            have hXd := (hX₃ (x, p.2) hq).differentiableAt (by norm_num)
            have hf1 := congrArg (fun L => L (if j then (0, 1) else (1, 0)))
              (hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ) |>.comp (x, p.2) hXd.hasFDerivAt).fderiv
            have hs1 := congrArg (fun L => L (if j then (0, 1) else (1, 0)))
              (hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ) |>.comp (x, p.2) hXd.hasFDerivAt).fderiv
            cases j <;> cases k <;> simp [chartFactor, D, first, second] at hf1 hs1 ⊢
            · exact hf1.symm
            · exact hs1.symm
            · exact hf1.symm
            · exact hs1.symm
          rw [weighted_eq, weighted_eq, D_const_mul]
          change weightFactor s i * iteratedDeriv i (fun x => chartFactor X (some (j, k)) (x, p.2)) p.1 = _
          rw [hLine.iteratedDeriv_eq]
          cases k <;> simp only [Bool.false_eq_true, ↓reduceIte]
          · exact congrArg (weightFactor s i * ·) (rawNormal_mixed_commutation hRegX₁ j i hOp)
          · exact congrArg (weightFactor s i * ·) (rawNormal_mixed_commutation hRegX₂ j i hOp)
        rw [H2_congrOn hEq_F]
        cases k <;> simp only [Bool.false_eq_true, ↓reduceIte]
        · change H2 (lowerInset l s) (upperInset r s) (D j (normalJet s i X₁)) ≤ M_X i
          exact (H2_D_le_H3 j hRegX1s hRegX2s).trans hMXs
        · change H2 (lowerInset l s) (upperInset r s) (D j (normalJet s i X₂)) ≤ M_X i
          have hsw := H2_D_le_H3 j hRegX2s hRegX1s
          rw [H3_swap] at hsw
          exact hsw.trans hMXs
    exact hLe_MX.trans hMX_div
  -- Regularity of `divRow`, `curlRow`, and elliptic system right-hand sides on `Icc l r`
  let R₁ : Scalar := fun p => (3 / 2 : ℝ) * cc.chart.J p
  let R₂ : Scalar := fun p => vorticityCoeff U cc.chart.geom.q p.2 * normalMean 0 (first X₁) p
  have hRow_smooth : ∀ row : Bool, ∀ n ij,
      ClassicalH2 l r (rawNormal n (if row then curlRow X ij else divRow X ij)) := by
    intro row n ij p hp
    have hD_cd : ContDiffOn ℝ ∞ (if row then curlRow X ij else divRow X ij) cc.chart.Q_star := by
      have hF (F : Option (Bool × Bool)) : ContDiffOn ℝ ∞ (chartFactor X F) cc.chart.Q_star := by
        rcases F with _ | ⟨a', b'⟩
        · exact hX₁_cd
        · intro q hq
          have hDf := (cc.chart.X_smooth.contDiffAt (hQ_open.mem_nhds hq)).fderiv_right
            (by simp : (∞ : WithTop ℕ∞) + 1 ≤ (∞ : WithTop ℕ∞))
          cases a' <;> cases b'
          · exact (contDiffAt_fst.comp q (hDf.clm_apply (contDiffAt_const (c := ((1, 0) : Plane))))).contDiffWithinAt
          · exact (contDiffAt_snd.comp q (hDf.clm_apply (contDiffAt_const (c := ((1, 0) : Plane))))).contDiffWithinAt
          · exact (contDiffAt_fst.comp q (hDf.clm_apply (contDiffAt_const (c := ((0, 1) : Plane))))).contDiffWithinAt
          · exact (contDiffAt_snd.comp q (hDf.clm_apply (contDiffAt_const (c := ((0, 1) : Plane))))).contDiffWithinAt
      rcases ij with ⟨a', b'⟩
      cases row <;> simp only [Bool.false_eq_true, ↓reduceIte]
      · cases a' <;> cases b'
        · exact hF (some (true, true))
        · exact (hF (some (false, true))).neg
        · exact (hF (some (true, false))).neg
        · exact hF (some (false, false))
      · cases a' <;> cases b'
        · exact (hF (some (true, false))).neg
        · exact hF (some (false, false))
        · exact (contDiffOn_const.mul (hF none)).mul (hF (some (true, true)))
        · exact (contDiffOn_const.mul (hF none)).mul (hF (some (false, true)))
    exact ((rawNormal_contDiffOn_of_contDiffOn hQ_open hD_cd n).contDiffAt
      (hQ_open.mem_nhds (hQ_sub_Qstar hp))).of_le (WithTop.coe_le_coe.mpr le_top)
  have hDivCoeff : ∀ n ij, ClassicalH2 l r (rawNormal n (divRow X ij)) := fun n ij => by
    simpa using hRow_smooth false n ij
  have hCurlCoeff : ∀ n ij, ClassicalH2 l r (rawNormal n (curlRow X ij)) := fun n ij => by
    simpa using hRow_smooth true n ij
  have hJ_cd : ContDiffOn ℝ ∞ cc.chart.J cc.chart.Q_star := by
    intro q hq
    have hDf := (cc.chart.X_smooth.contDiffAt (hQ_open.mem_nhds hq)).fderiv_right
      (by simp : (∞ : WithTop ℕ∞) + 1 ≤ (∞ : WithTop ℕ∞))
    have hDc1 := hDf.clm_apply (contDiffAt_const (c := ((1, 0) : Plane)))
    have hDc2 := hDf.clm_apply (contDiffAt_const (c := ((0, 1) : Plane)))
    have hc1 := contDiffAt_fst.comp q hDc1
    have hs1 := contDiffAt_snd.comp q hDc1
    have hc2 := contDiffAt_fst.comp q hDc2
    have hs2 := contDiffAt_snd.comp q hDc2
    exact (((hc1.mul hs2).sub (hc2.mul hs1)).congr_of_eventuallyEq
      (Eventually.of_forall fun x => by rw [congrFun cc.chart.hJ_eq x]; dsimp [det2]; ring)).contDiffWithinAt
  have hR₁_reg : ∀ n, ClassicalH2 l r (rawNormal n R₁) := fun n p hp =>
    ((rawNormal_contDiffOn_of_contDiffOn hQ_open (contDiffOn_const.mul hJ_cd) n).contDiffAt
      (hQ_open.mem_nhds (hQ_sub_Qstar hp))).of_le (WithTop.coe_le_coe.mpr le_top)
  have hSys := appendixB1_elliptic_system hL hU hΩ hΨ hEq hOut cc
  have hCurl_eq_Q₁ : EqOn (chartCurl X P₁ P₂) R₂ cc.Q₁ := by
    intro q hq
    have h3 := (hSys q hq).2.2
    have hNM : normalMean 0 (first X₁) q = ∫ θ in (0 : ℝ)..1, dilationOp θ (first X₁) q := by
      unfold normalMean dilationOp
      exact intervalIntegral.integral_congr fun θ _ => by simp
    dsimp [R₂]
    rw [hNM]
    exact h3
  have hDiv_eq_Q₁ : EqOn (chartDivergence X P₁ P₂) R₁ cc.Q₁ := fun q hq => (hSys q hq).2.1
  have hCurl_cd_Q₁ : ContDiffOn ℝ ∞ (chartCurl X P₁ P₂) cc.Q₁ := by
    intro q hq
    have hP₁_at := hP₁_cd.contDiffAt (hQ_open.mem_nhds (cc.hQ₁_sub hq))
    have hP₂_at := hP₂_cd.contDiffAt (hQ_open.mem_nhds (cc.hQ₁_sub hq))
    have hX_at := cc.chart.X_smooth.contDiffAt (hQ_open.mem_nhds (cc.hQ₁_sub hq))
    have hDc (e' : Plane) := ((hX_at.fderiv_right (by simp : (∞ : WithTop ℕ∞) + 1 ≤ (∞ : WithTop ℕ∞))).clm_apply
      (contDiffAt_const (c := e')))
    have hD (f : Scalar) (hf : ContDiffAt ℝ ∞ f q) (e' : Plane) :=
      (hf.fderiv_right (by simp : (∞ : WithTop ℕ∞) + 1 ≤ (∞ : WithTop ℕ∞))).clm_apply (contDiffAt_const (c := e'))
    have hy := contDiffAt_fst.comp q hX_at
    have hPull1 := (contDiffAt_snd.comp q (hDc (0, 1))).mul (hD P₂ hP₂_at (1, 0)) |>.sub
      ((contDiffAt_snd.comp q (hDc (1, 0))).mul (hD P₂ hP₂_at (0, 1)))
    have hPull2 := (contDiffAt_fst.comp q (hDc (1, 0))).mul (hD P₁ hP₁_at (0, 1)) |>.sub
      ((contDiffAt_fst.comp q (hDc (0, 1))).mul (hD P₁ hP₁_at (1, 0)))
    exact ((hPull2.sub (((contDiffAt_const (c := (2 : ℝ))).mul hy).mul hPull1)).congr_of_eventuallyEq
      (Eventually.of_forall fun _ => by simp [chartCurl, pullFirst, pullSecond, first, second]; ring)).contDiffWithinAt
  have hR₂_cd : ContDiffOn ℝ ∞ R₂ cc.Q₁ := hCurl_cd_Q₁.congr hCurl_eq_Q₁.symm
  have hR₂_reg : ∀ n, ClassicalH2 l r (rawNormal n R₂) := fun n p hp =>
    ((rawNormal_contDiffOn_of_contDiffOn hQ₁_open hR₂_cd n).contDiffAt
      (hQ₁_open.mem_nhds (hQ_sub_Q₁ hp))).of_le (WithTop.coe_le_coe.mpr le_top)
  -- Smoothness and constant `H²` bound for `c(s) = vorticityCoeff U cc.chart.geom.q s`
  have hCoeff_cd : ContDiffOn ℝ ∞ (fun q : Plane => vorticityCoeff U cc.chart.geom.q q.2) cc.Q₁ := by
    have hF_cd : ContDiffOn ℝ ∞ cc.F_theta cc.I := by
      intro t ht
      have ht_star := cc.hI_sub ht
      have htD := (cc.chart.geom.hU_q_sub (cc.chart.U_X_sub (by
        rw [cc.chart.hU_X_eq, cc.chart.hQ_star_eq]
        exact ⟨(0, t), ⟨⟨neg_lt_zero.mpr cc.chart.hb_star, cc.chart.hb_star⟩, ht_star⟩, rfl⟩))).2
      have hqt_pos : (0 : ℝ) < (cc.chart.geom.q t).1 := by
        rw [← cc.chart.X_init t ht_star]; exact htD.1
      have hΘ_at := angularMomentumSq_contDiffAt_off_axis hqt_pos hU.1.contDiffAt
      have hq_at := cc.chart.geom.q_smooth.contDiffAt
        (by have h1 := cc.chart.hI_star_sub ht_star; rw [cc.chart.geom.hI₀_eq] at h1 ⊢; exact isOpen_Ioo.mem_nhds h1)
      exact ((hΘ_at.comp t hq_at).congr_of_eventuallyEq
        (Eventually.of_forall fun τ => (congrFun cc.hF_eq τ))).contDiffWithinAt
    have hDF_cd : ContDiffOn ℝ ∞ (deriv cc.F_theta) cc.I :=
      hF_cd.deriv_of_isOpen hI_open (by simp : (∞ : WithTop ℕ∞) + 1 ≤ (∞ : WithTop ℕ∞))
    intro q hq
    have hqI : q.2 ∈ cc.I := by rw [cc.hQ₁_eq] at hq; exact hq.2
    have hq_star := cc.hI_sub hqI
    have hqS := cc.chart.geom.hU_q_sub (cc.chart.U_X_sub (by
      rw [cc.chart.hU_X_eq, cc.chart.hQ_star_eq]
      exact ⟨(0, q.2), ⟨⟨neg_lt_zero.mpr cc.chart.hb_star, cc.chart.hb_star⟩, hq_star⟩, rfl⟩))
    have hqD : (0 : ℝ) < (cc.chart.geom.q q.2).1 := by
      rw [← cc.chart.X_init q.2 hq_star]; exact hqS.2.1
    have hDF_at : ContDiffAt ℝ ∞ (deriv cc.F_theta) q.2 := hDF_cd.contDiffAt (hI_open.mem_nhds hqI)
    have hq1_at : ContDiffAt ℝ ∞ (fun t => (cc.chart.geom.q t).1) q.2 :=
      contDiffAt_fst.comp q.2 (cc.chart.geom.q_smooth.contDiffAt
        (by have h1 := cc.chart.hI_star_sub hq_star; rw [cc.chart.geom.hI₀_eq] at h1 ⊢; exact isOpen_Ioo.mem_nhds h1))
    have hDen_ne : (3 : ℝ) * (cc.chart.geom.q q.2).1 ≠ 0 := by positivity
    have hC1 : ContDiffAt ℝ ∞ (vorticityCoeff U cc.chart.geom.q) q.2 := by
      have hDiv := hDF_at.div (contDiffAt_const.mul hq1_at) hDen_ne
      refine hDiv.congr_of_eventuallyEq (Eventually.of_forall fun τ => ?_)
      dsimp [vorticityCoeff]
      rw [show (fun t => angularMomentumSq U (cc.chart.geom.q t)) = cc.F_theta from cc.hF_eq.symm]
    exact (hC1.comp q contDiffAt_snd).contDiffWithinAt
  have hCoeff_H2 : ClassicalH2 l r (fun q : Plane => vorticityCoeff U cc.chart.geom.q q.2) := fun q hq =>
    (hCoeff_cd.contDiffAt (hQ₁_open.mem_nhds (hQ_sub_Q₁ hq))).of_le (WithTop.coe_le_coe.mpr le_top)
  let B_c := H2 l r (fun q : Plane => vorticityCoeff U cc.chart.geom.q q.2)
  have hB_c : 0 ≤ B_c := H2_nonnegative _ _ _
  -- Step 2: Recurrence for `M_tot n = M_P n + M_X n`
  let a_seq := positivePart M_tot
  have ha_nn (i : ℕ) : 0 ≤ a_seq i := by unfold a_seq positivePart; split <;> [exact le_rfl; exact hM_nn i]
  let C_coef := 1 + 4 * K_alg * Lfactor + 2 * K_alg
  have hC_coef : 0 ≤ C_coef := by dsimp only [C_coef]; positivity
  let Cc : ℕ → ℝ := fun i => C_coef * (M_tot i / (i : ℝ) + conv a_seq a_seq i)
  have hCc_nn (i : ℕ) : 0 ≤ Cc i :=
    mul_nonneg hC_coef (add_nonneg (div_nonneg (hM_nn i) (Nat.cast_nonneg i)) (conv_nonneg ha_nn ha_nn i))
  let V : ℕ → ℝ := fun j => if j = 0 then
      H2 l r (D false P₁) + H2 l r (D true P₁) + H2 l r (D false P₂) + H2 l r (D true P₂)
    else M_tot j
  have hV_nn (j : ℕ) : 0 ≤ V j := by
    by_cases hj : j = 0
    · simp only [V, ite_eq_left hj]
      exact add_nonneg (add_nonneg (add_nonneg (H2_nonnegative _ _ _) (H2_nonnegative _ _ _))
        (H2_nonnegative _ _ _)) (H2_nonnegative _ _ _)
    · simp only [V, ite_eq_right hj]; exact hM_nn j
  have hV_high (i : ℕ) (hi : 1 ≤ i) : V i ≤ M_tot i + 0 := by
    have hne : i ≠ 0 := by omega
    simp [V, ite_eq_right hne]
  have hFixed_H2 {f : Scalar} (hf : ClassicalH2 l r f) {s : ℝ} (hs' : s ∈ Ioc 0 ρ₀) :
      H2 (lowerInset l s) (upperInset r s) f ≤ H2 l r f := by
    have hRaw : rawNormal 0 f = f := by funext q; simp [rawNormal]
    have hW0 : normalJet s 0 f = f := by
      funext q; simp [weighted_eq, weightFactor, hRaw]
    have hf' : ClassicalH2 l r (rawNormal 0 f) := by simpa only [hRaw] using hf
    simpa only [hW0, hRaw, weightFactor, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, one_mul]
      using H2_normalJet_uniform_bound hs' hf'
  have hZero_P (k : Bool) (m_idx : Bool) : ClassicalH2 l r (D k (if m_idx then P₂ else P₁)) := by
    intro q hq
    cases m_idx <;> simp only [Bool.false_eq_true, ↓reduceIte]
    · have h0 : rawNormal 0 P₁ = P₁ := by funext p; simp [rawNormal]
      exact D_smooth_loc k (h0 ▸ hRegP₁ 0 q hq)
    · have h0 : rawNormal 0 P₂ = P₂ := by funext p; simp [rawNormal]
      exact D_smooth_loc k (h0 ▸ hRegP₂ 0 q hq)
  let B_op := 8 * K_alg
  let E_op := 6 * K_alg * Lfactor + K_alg * B_c
  let J_op := 3 * K_alg
  have hB_op : 0 ≤ B_op := by dsimp only [B_op]; positivity
  have hE_op : 0 ≤ E_op := by dsimp only [E_op]; positivity
  have hJ_op : 0 ≤ J_op := by dsimp only [J_op]; positivity
  have hRows : ∀ n s, 2 ≤ n → s ∈ Ioc 0 ρ₀ →
      operatorH2 X (lowerInset l s) (upperInset r s) (normalJet s n P₁) (normalJet s n P₂) ≤
        B_op * conv (positivePart Cc) V n + E_op * (M_tot n / (n : ℝ)) +
          J_op * conv a_seq a_seq n := by
    intro n s hn hs'
    let lo := lowerInset l s
    let hi := upperInset r s
    let Ks := Real.sqrt (448 * rectangleFactor lo hi)
    have hKs : 0 ≤ Ks := Real.sqrt_nonneg _
    obtain ⟨hdx, hdy⟩ := hWidth s hs'
    have hsx : lo.1 < hi.1 := sub_pos.mp (hd_pos.trans_le hdx)
    have hsy : lo.2 < hi.2 := sub_pos.mp (hd_pos.trans_le hdy)
    have hKs_le : Ks ≤ K_alg := Real.sqrt_le_sqrt
      (mul_le_mul_of_nonneg_left (rectangleFactor_uniform hd_pos hdx hdy) (by norm_num))
    have hLine_H2 {f : Scalar} (hf : ∀ j, ClassicalH2 l r (rawNormal j f))
        {p : Plane} (hp : p ∈ slab l r s) (i : ℕ) :
        ContDiffAt ℝ i (fun x => f (x, p.2)) p.1 := by
      have hOp := inset_in_openRectangle hs'.1 hp
      have hsOn : ContDiffOn ℝ ∞ (fun x => f (x, p.2)) (Ioo l.1 r.1) := by
        apply contDiffOn_of_differentiableOn_deriv
        intro j _
        have hd : DifferentiableOn ℝ (iteratedDeriv j (fun x => f (x, p.2))) (Ioo l.1 r.1) := by
          intro x hx
          have hBox : (x, p.2) ∈ Icc l r := openRectangle_in_box l r ⟨hx, hOp.2⟩
          exact (hasDerivAt_first ((hf j _ hBox).differentiableAt (by norm_num))).differentiableAt.differentiableWithinAt
        exact hd.congr (iteratedDerivWithin_of_isOpen isOpen_Ioo)
      exact (hsOn.contDiffAt (isOpen_Ioo.mem_nhds hOp.1)).of_le (WithTop.coe_le_coe.mpr le_top)
    have hHigh (i : ℕ) (hi₁ : 1 ≤ i) (_ : i ≤ n) (ij : Bool × Bool) :
        H2 lo hi (normalJet s i (divRow X ij)) ≤ Cc i ∧
        H2 lo hi (normalJet s i (curlRow X ij)) ≤ Cc i := by
      let hNorm := classicalLocalNorm hsx hsy
      have hMem_F (F : Option (Bool × Bool)) (j : ℕ) (_ : j ≤ i) :
          hNorm.admissible (normalJet s j (chartFactor X F)) := fun p hp => by
        rw [weighted_eq]
        exact contDiffAt_const.mul (hFact_smooth F j p (slab_subset hs'.1.le hp))
      obtain ⟨hal, hbl⟩ := chart_coefficient_model hNorm hKs hLf_nn (by norm_num : (0 : ℝ) ≤ 1)
        hM_nn (fun _ => le_rfl) s i hi₁
        (fun F p hp => hLine_H2 (hFact_smooth F) hp i)
        hMem_F (hFZero s hs') (hFact_gain s hs') ij
      have hCc_s : (1 + 4 * Ks * Lfactor * 1 + 2 * Ks * 1 ^ 2) *
            (M_tot i / (i : ℝ) + conv (envelope M_tot (fun _ => 0)) (envelope M_tot (fun _ => 0)) i) ≤ Cc i := by
        have hEnv_eq : envelope M_tot (fun _ => 0) = a_seq := by
          funext j; unfold envelope a_seq positivePart; simp
        rw [hEnv_eq]
        have hNon : 0 ≤ M_tot i / (i : ℝ) + conv a_seq a_seq i :=
          add_nonneg (div_nonneg (hM_nn i) (Nat.cast_nonneg i)) (conv_nonneg ha_nn ha_nn i)
        have hCoef_le : 1 + 4 * Ks * Lfactor * 1 + 2 * Ks * 1 ^ 2 ≤ C_coef := by
          dsimp only [C_coef]
          nlinarith [mul_le_mul_of_nonneg_right hKs_le hLf_nn]
        exact mul_le_mul_of_nonneg_right hCoef_le hNon
      exact ⟨hal.trans hCc_s, hbl.trans hCc_s⟩
    have hV_s (j : ℕ) (_ : j ≤ n) (k : Bool) :
        H2 lo hi (D k (normalJet s j P₁)) ≤ V j ∧ H2 lo hi (D k (normalJet s j P₂)) ≤ V j := by
      by_cases hj : j = 0
      · subst hj
        have h0_eq (u : Scalar) : normalJet s 0 u = u := by
          funext q; simp [weighted_eq, weightFactor, rawNormal]
        simp only [V, ↓reduceIte, h0_eq]
        have hP1k : H2 lo hi (D k P₁) ≤ H2 l r (D k P₁) := hFixed_H2 (hZero_P k false) hs'
        have hP2k : H2 lo hi (D k P₂) ≤ H2 l r (D k P₂) := hFixed_H2 (hZero_P k true) hs'
        cases k
        · exact ⟨by linarith [H2_nonnegative l r (D true P₁), H2_nonnegative l r (D false P₂), H2_nonnegative l r (D true P₂)],
            by linarith [H2_nonnegative l r (D false P₁), H2_nonnegative l r (D true P₁), H2_nonnegative l r (D true P₂)]⟩
        · exact ⟨by linarith [H2_nonnegative l r (D false P₁), H2_nonnegative l r (D false P₂), H2_nonnegative l r (D true P₂)],
            by linarith [H2_nonnegative l r (D false P₁), H2_nonnegative l r (D true P₁), H2_nonnegative l r (D false P₂)]⟩
      · have hj1 : 1 ≤ j := by omega
        simp only [V, ite_eq_right hj]
        have hu := weighted_H3_at_inset hs'.1.le (hRegP₁ j)
        have hv := weighted_H3_at_inset hs'.1.le (hRegP₂ j)
        have hMPs : 3 * H3 lo hi (normalJet s j P₁) (normalJet s j P₂) ≤ M_P j :=
          le_M hs' (hRegP₁ j) (hRegP₂ j)
        have hH3_le : 3 * H3 lo hi (normalJet s j P₁) (normalJet s j P₂) ≤ M_tot j :=
          hMPs.trans (by dsimp [M_tot]; linarith [hMX_nn j])
        refine ⟨(H2_D_le_H3 k hu hv).trans hH3_le, ?_⟩
        have hsw := H2_D_le_H3 k hv hu
        rw [H3_swap] at hsw
        exact hsw.trans hH3_le
    have hZ_F : ∀ k : Bool, H2 lo hi (D k (normalJet s n (fun _ => (0 : ℝ)))) ≤ 0 ∧
        H2 lo hi (D k (normalJet s n (fun _ => (0 : ℝ)))) ≤ 0 := fun k => by
      have h0 : D k (normalJet s n (fun _ => (0 : ℝ))) = fun _ => 0 := by
        funext q
        have hN : normalJet s n (fun _ => (0 : ℝ)) = fun _ => 0 := by
          funext p; unfold normalJet normalWeight; simp
        rw [hN]; cases k <;> simp [D, first, second]
      have hZ_H2 : H2 lo hi (fun _ => (0 : ℝ)) = 0 := by
        simpa using H2_const_mul lo hi 0 (fun _ => (0 : ℝ))
      rw [h0, hZ_H2]; exact ⟨le_rfl, le_rfl⟩
    have hZero_reg : ∀ j, ClassicalH3 l r (rawNormal j (fun _ => (0 : ℝ))) := fun j q _ => by
      have h0 : rawNormal j (fun _ => (0 : ℝ)) = fun _ => 0 := by
        funext p; cases j <;> simp [rawNormal]
      rw [h0]
      exact contDiffAt_const
    have hDiv_row := actual_corrected_row_H2 n hs'.1 hsx hsy hLr_nn
      hRegP₁ hRegP₂ hZero_reg hZero_reg hDivCoeff (hR₁_reg n)
      (by rw [apply_divRow_loc]; exact hDiv_eq_Q₁.mono hQ_sub_Q₁)
      (fun ij => (hRowZero s hs' ij).1) (fun i hi hin ij => (hHigh i hi hin ij).1) hV_s hZ_F
    have hCurl_row := actual_corrected_row_H2 n hs'.1 hsx hsy hLr_nn
      hRegP₁ hRegP₂ hZero_reg hZero_reg hCurlCoeff (hR₂_reg n)
      (by rw [apply_curlRow_loc]; exact hCurl_eq_Q₁.mono hQ_sub_Q₁)
      (fun ij => (hRowZero s hs' ij).2) (fun i hi hin ij => (hHigh i hi hin ij).2) hV_s hZ_F
    have hScalarZero₁ : scalarAdd P₁ (fun _ => 0) = P₁ := funext fun _ => add_zero _
    have hScalarZero₂ : scalarAdd P₂ (fun _ => 0) = P₂ := funext fun _ => add_zero _
    rw [hScalarZero₁, hScalarZero₂] at hDiv_row hCurl_row
    rw [apply_divRow_loc] at hDiv_row
    rw [apply_curlRow_loc] at hCurl_row
    have hCw : 0 ≤ conv (positivePart Cc) V n :=
      conv_nonneg (fun j => by unfold positivePart; split <;> simp [hCc_nn]) hV_nn n
    have hKs_cw := mul_le_mul_of_nonneg_right hKs_le hCw
    -- Bound the `R₁ = (3/2) * J` source term
    have hR₁_bd : H2 lo hi (normalJet s n R₁) ≤
        J_op * conv a_seq a_seq n + (6 * K_alg * Lfactor) * (M_tot n / (n : ℝ)) := by
      let hNorm := classicalLocalNorm hsx hsy
      have hMem_F (F : Option (Bool × Bool)) (j : ℕ) (_ : j ≤ n) :
          hNorm.admissible (normalJet s j (chartFactor X F)) := fun p hp => by
        rw [weighted_eq]
        exact contDiffAt_const.mul (hFact_smooth F j p (slab_subset hs'.1.le hp))
      have hProd_bd (F₁ F₂ : Option (Bool × Bool)) :
          H2 lo hi (normalJet s n (fun p => chartFactor X F₁ p * chartFactor X F₂ p)) ≤
            Ks * (2 * Lfactor * 1 * (M_tot n / (n : ℝ)) +
              1 ^ 2 * conv (envelope M_tot (fun _ => 0)) (envelope M_tot (fun _ => 0)) n) := by
        have hp := normalized_product_norm hNorm s n
          (fun p hp => hLine_H2 (hFact_smooth F₁) hp n)
          (fun p hp => hLine_H2 (hFact_smooth F₂) hp n) (hMem_F F₁) (hMem_F F₂)
        have hm := product_gain_model hLf_nn (by norm_num : (0 : ℝ) ≤ 1) hM_nn (fun _ => le_rfl)
          (fun i => H2_nonnegative lo hi (normalJet s i (chartFactor X F₂)))
          (hFZero s hs' F₁) (hFZero s hs' F₂) (hFact_gain s hs' F₁) (hFact_gain s hs' F₂) n (by omega)
        exact hp.trans (mul_le_mul_of_nonneg_left hm hKs)
      have hJ_split : EqOn cc.chart.J
          (fun p => chartFactor X (some (false, false)) p * chartFactor X (some (true, true)) p -
            chartFactor X (some (true, false)) p * chartFactor X (some (false, true)) p) (Icc l r) := by
        intro q _
        rw [congrFun cc.chart.hJ_eq q]
        simp [chartFactor, det2]; ring
      have hR1_eq : EqOn (normalJet s n R₁) (fun p => (3 / 2 : ℝ) *
          (normalJet s n (fun q => chartFactor X (some (false, false)) q * chartFactor X (some (true, true)) q) p -
           normalJet s n (fun q => chartFactor X (some (true, false)) q * chartFactor X (some (false, true)) q) p))
          (slab l r s) := by
        intro p hp
        have hOp := inset_in_openRectangle hs'.1 hp
        have hLine : (fun x => R₁ (x, p.2)) =ᶠ[𝓝 p.1]
            (fun x => (3 / 2 : ℝ) * (chartFactor X (some (false, false)) (x, p.2) *
              chartFactor X (some (true, true)) (x, p.2) -
              chartFactor X (some (true, false)) (x, p.2) *
              chartFactor X (some (false, true)) (x, p.2))) := by
          filter_upwards [isOpen_Ioo.mem_nhds hOp.1] with x hx
          exact congrArg ((3 / 2 : ℝ) * ·) (hJ_split (openRectangle_in_box l r ⟨hx, hOp.2⟩))
        rw [weighted_eq]; dsimp only
        rw [show rawNormal n R₁ p = iteratedDeriv n (fun x => R₁ (x, p.2)) p.1 from rfl,
          hLine.iteratedDeriv_eq]
        have hf1 := hLine_H2 (hFact_smooth (some (false, false))) hp n
        have hf2 := hLine_H2 (hFact_smooth (some (true, true))) hp n
        have hf3 := hLine_H2 (hFact_smooth (some (true, false))) hp n
        have hf4 := hLine_H2 (hFact_smooth (some (false, true))) hp n
        rw [iteratedDeriv_const_mul_field, iteratedDeriv_fun_sub (hf1.mul hf2) (hf3.mul hf4)]
        simp [weighted_eq, rawNormal]; ring
      have hProd_cd (F₁ F₂ : Option (Bool × Bool)) :
          ClassicalH2 lo hi (normalJet s n (fun q => chartFactor X F₁ q * chartFactor X F₂ q)) := by
        intro p hp
        have hF_cd (F : Option (Bool × Bool)) : ContDiffOn ℝ ∞ (chartFactor X F) cc.chart.Q_star := by
          rcases F with _ | ⟨a', b'⟩
          · exact hX₁_cd
          · intro q hq
            have hDf := (cc.chart.X_smooth.contDiffAt (hQ_open.mem_nhds hq)).fderiv_right
              (by simp : (∞ : WithTop ℕ∞) + 1 ≤ (∞ : WithTop ℕ∞))
            cases a' <;> cases b'
            · exact (contDiffAt_fst.comp q (hDf.clm_apply (contDiffAt_const (c := ((1, 0) : Plane))))).contDiffWithinAt
            · exact (contDiffAt_snd.comp q (hDf.clm_apply (contDiffAt_const (c := ((1, 0) : Plane))))).contDiffWithinAt
            · exact (contDiffAt_fst.comp q (hDf.clm_apply (contDiffAt_const (c := ((0, 1) : Plane))))).contDiffWithinAt
            · exact (contDiffAt_snd.comp q (hDf.clm_apply (contDiffAt_const (c := ((0, 1) : Plane))))).contDiffWithinAt
        rw [weighted_eq]
        exact contDiffAt_const.mul (((rawNormal_contDiffOn_of_contDiffOn hQ_open
          ((hF_cd F₁).mul (hF_cd F₂)) n).contDiffAt (hQ_open.mem_nhds (hQ_sub_Qstar (slab_subset hs'.1.le hp)))).of_le
          (WithTop.coe_le_coe.mpr le_top))
      have hT1 := hProd_cd (some (false, false)) (some (true, true))
      have hT2 := hProd_cd (some (true, false)) (some (false, true))
      have hSub_eq : (fun p => (3 / 2 : ℝ) *
          (normalJet s n (fun q => chartFactor X (some (false, false)) q * chartFactor X (some (true, true)) q) p -
           normalJet s n (fun q => chartFactor X (some (true, false)) q * chartFactor X (some (false, true)) q) p)) =
          (fun p => (3 / 2 : ℝ) * (normalJet s n (fun q => chartFactor X (some (false, false)) q *
            chartFactor X (some (true, true)) q) p + (-1 : ℝ) *
            normalJet s n (fun q => chartFactor X (some (true, false)) q * chartFactor X (some (false, true)) q) p)) := by
        funext p; ring
      rw [H2_congrOn hR1_eq, hSub_eq, H2_const_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3 / 2)]
      have hTri : H2 lo hi (fun p => normalJet s n (fun q => chartFactor X (some (false, false)) q *
            chartFactor X (some (true, true)) q) p + (-1 : ℝ) *
            normalJet s n (fun q => chartFactor X (some (true, false)) q * chartFactor X (some (false, true)) q) p) ≤
          Ks * (2 * Lfactor * 1 * (M_tot n / (n : ℝ)) +
            1 ^ 2 * conv (envelope M_tot (fun _ => 0)) (envelope M_tot (fun _ => 0)) n) +
          Ks * (2 * Lfactor * 1 * (M_tot n / (n : ℝ)) +
            1 ^ 2 * conv (envelope M_tot (fun _ => 0)) (envelope M_tot (fun _ => 0)) n) := by
        calc
          H2 lo hi (fun p => normalJet s n (fun q => chartFactor X (some (false, false)) q *
                chartFactor X (some (true, true)) q) p + (-1 : ℝ) *
                normalJet s n (fun q => chartFactor X (some (true, false)) q * chartFactor X (some (false, true)) q) p)
            ≤ H2 lo hi (normalJet s n (fun q => chartFactor X (some (false, false)) q *
                chartFactor X (some (true, true)) q)) +
              H2 lo hi (fun p => (-1 : ℝ) * normalJet s n (fun q => chartFactor X (some (true, false)) q *
                chartFactor X (some (false, true)) q) p) :=
                H2_triangle hT1 (fun p hp => contDiffAt_const.mul (hT2 p hp))
          _ = H2 lo hi (normalJet s n (fun q => chartFactor X (some (false, false)) q *
                chartFactor X (some (true, true)) q)) +
              H2 lo hi (normalJet s n (fun q => chartFactor X (some (true, false)) q *
                chartFactor X (some (false, true)) q)) := by
                rw [H2_const_mul, abs_neg, abs_one, one_mul]
          _ ≤ _ := add_le_add (hProd_bd _ _) (hProd_bd _ _)
      have hEnv_eq : envelope M_tot (fun _ => 0) = a_seq := by
        funext j; unfold envelope a_seq positivePart; simp
      rw [hEnv_eq] at hTri
      have hMul_tri := mul_le_mul_of_nonneg_left hTri (by norm_num : (0 : ℝ) ≤ 3 / 2)
      have hQ_pos : 0 ≤ conv a_seq a_seq n := conv_nonneg ha_nn ha_nn n
      have hD_pos : 0 ≤ M_tot n / (n : ℝ) := div_nonneg (hM_nn n) (Nat.cast_nonneg n)
      calc
        _ ≤ (3 / 2 : ℝ) * (Ks * (2 * Lfactor * 1 * (M_tot n / (n : ℝ)) + 1 ^ 2 * conv a_seq a_seq n) +
            Ks * (2 * Lfactor * 1 * (M_tot n / (n : ℝ)) + 1 ^ 2 * conv a_seq a_seq n)) := hMul_tri
        _ = (3 * Ks) * conv a_seq a_seq n + (6 * Ks * Lfactor) * (M_tot n / (n : ℝ)) := by ring
        _ ≤ (3 * K_alg) * conv a_seq a_seq n + (6 * K_alg * Lfactor) * (M_tot n / (n : ℝ)) := by
          exact add_le_add (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hKs_le (by norm_num)) hQ_pos)
            (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hKs_le (by norm_num)) hLf_nn) hD_pos)
    -- Bound the `R₂ = c(s) * normalMean 0 (first X₁)` vorticity source term
    have hR₂_bd : H2 lo hi (normalJet s n R₂) ≤ (K_alg * B_c) * (M_tot n / (n : ℝ)) := by
      have hFirst_X₁ : ∀ j, ClassicalH2 l r (rawNormal j (first X₁)) := fun j => by
        have hEq : EqOn (first X₁) (chartFactor X (some (false, false))) cc.chart.Q_star := fun q hq => by
          have hXd := (cc.chart.X_smooth.contDiffAt (hQ_open.mem_nhds hq)).differentiableAt (by simp)
          have hf1 := congrArg (fun L => L (1, 0))
            (hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ) |>.comp q hXd.hasFDerivAt).fderiv
          exact hf1
        intro q hq
        have hq' := hQ_sub_Qstar hq
        rw [cc.chart.hQ_star_eq] at hq'
        have hqOp : (fun x => first X₁ (x, q.2)) =ᶠ[𝓝 q.1]
            (fun x => chartFactor X (some (false, false)) (x, q.2)) :=
          Filter.mem_of_superset (isOpen_Ioo.mem_nhds hq'.1) fun x hx =>
            hEq (by rw [cc.chart.hQ_star_eq]; exact ⟨hx, hq'.2⟩)
        have hf := (hFact_smooth (some (false, false)) j q hq)
        exact hf.congr_of_eventuallyEq (Filter.mem_of_superset (hQ_open.mem_nhds (hQ_sub_Qstar hq)) fun p' hp' => by
          rw [cc.chart.hQ_star_eq] at hp'
          have hL : (fun x => first X₁ (x, p'.2)) =ᶠ[𝓝 p'.1]
              (fun x => chartFactor X (some (false, false)) (x, p'.2)) :=
            Filter.mem_of_superset (isOpen_Ioo.mem_nhds hp'.1) fun x hx =>
              hEq (by rw [cc.chart.hQ_star_eq]; exact ⟨hx, hp'.2⟩)
          exact congrArg (·) (hL.iteratedDeriv_eq j))
      have hW_FX : ClassicalH2 l r (normalJet s n (first X₁)) := fun p hp => by
        rw [weighted_eq]; exact contDiffAt_const.mul (hFirst_X₁ n p hp)
      have hSrc_eq := normalized_normalMean_source (b₀ := b₀) (left := left) (right := right) (σ := s)
        (a := vorticityCoeff U cc.chart.geom.q) (w := first X₁)
        (fun j p hp => (hFirst_X₁ j p (slab_subset hs'.1.le hp)).of_le (by norm_num)) n
      rw [H2_congrOn_inset hSrc_eq]
      have hC_lo : ClassicalH2 lo hi (fun p => vorticityCoeff U cc.chart.geom.q p.2) := fun p hp =>
        hCoeff_H2 p (slab_subset hs'.1.le hp)
      have hFX_lo : ClassicalH2 lo hi (normalJet s n (first X₁)) := fun p hp =>
        hW_FX p (slab_subset hs'.1.le hp)
      have hMean_lo := normalMean_classicalH2_at_inset hs'.1 hW_FX n
      have hMean_gain := H2_normalMean_gain (hb := hs'.2.trans_lt hb_ρ₀) (ht := by linarith [hs'.2, ht_ρ₀]) n
        hFX_lo hMean_lo (fun _ _ => rfl)
      have hFX_le : H2 lo hi (normalJet s n (first X₁)) ≤ M_tot n := by
        have hEq_F : EqOn (normalJet s n (first X₁)) (D false (normalJet s n X₁)) (slab l r s) := by
          intro p hp
          have hOp := inset_in_openRectangle hs'.1 hp
          rw [weighted_eq, weighted_eq, D_const_mul]
          exact congrArg (weightFactor s n * ·) (rawNormal_mixed_commutation hRegX₁ false n hOp)
        rw [H2_congrOn hEq_F]
        have hReg1 := weighted_H3_at_inset hs'.1.le (hRegX₁ n)
        have hReg2 := weighted_H3_at_inset hs'.1.le (hRegX₂ n)
        have hMXs := le_M hs' (hRegX₁ n) (hRegX₂ n)
        exact ((H2_D_le_H3 false hReg1 hReg2).trans (by
          linarith [H3_nonnegative lo hi (normalJet s n X₁) (normalJet s n X₂)])).trans
          (by dsimp [M_tot]; linarith [hMP_nn n])
      have hC_bd : H2 lo hi (fun p => vorticityCoeff U cc.chart.geom.q p.2) ≤ B_c := hFixed_H2 hCoeff_H2 hs'
      have hGain_comb : (1 / ((n : ℝ) + 1 / 2)) * H2 lo hi (normalJet s n (first X₁)) ≤ M_tot n / (n : ℝ) := by
        have hnR : (0 : ℝ) < n := by positivity
        have hinv : (1 : ℝ) / ((n : ℝ) + 1 / 2) ≤ 1 / (n : ℝ) :=
          one_div_le_one_div_of_le hnR (by linarith)
        calc
          _ ≤ (1 / ((n : ℝ) + 1 / 2)) * M_tot n :=
            mul_le_mul_of_nonneg_left hFX_le (by positivity)
          _ ≤ (1 / (n : ℝ)) * M_tot n :=
            mul_le_mul_of_nonneg_right hinv (hM_nn n)
          _ = M_tot n / (n : ℝ) := by ring
      calc
        H2 lo hi (fun p => vorticityCoeff U cc.chart.geom.q p.2 * normalMean n (normalJet s n (first X₁)) p)
          ≤ Ks * H2 lo hi (fun p => vorticityCoeff U cc.chart.geom.q p.2) *
              H2 lo hi (normalMean n (normalJet s n (first X₁))) :=
            rectangle_H2_norm_mul hsx hsy hC_lo hMean_lo
        _ ≤ K_alg * B_c * (M_tot n / (n : ℝ)) := by
            apply mul_le_mul (mul_le_mul hKs_le hC_bd (H2_nonnegative _ _ _) hK_alg)
              (hMean_gain.trans hGain_comb) (H2_nonnegative _ _ _) (mul_nonneg hK_alg hB_c)
    unfold operatorH2
    linarith [hDiv_row, hCurl_row, hKs_cw, hR₁_bd, hR₂_bd]
  -- Combine Steps 1 & 2 into `M_tot` recurrence via `Majorant.recurrence_majorant_after_absorption`
  let Q_sc := 6 * A_ell * Real.exp 1
  let P_next := Q_sc * (B_op + ρ₀ + 1)
  let K_final := P_next * (1 + C_coef * (V 0 + 1)) + Q_sc * J_op
  let E_final := P_next * V 0 * C_coef + Q_sc * E_op + 1
  have hQ_sc : 0 ≤ Q_sc := by dsimp only [Q_sc]; positivity
  have hP_next : 0 ≤ P_next := by dsimp only [P_next]; positivity
  have hK_final : 0 ≤ K_final := by have := hV_nn 0; dsimp only [K_final]; positivity
  have hRec : ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ n, 1 ≤ n → M_tot n ≤ c * C ^ n * weight n := by
    apply recurrence_majorant_after_absorption (M := M_tot) (A := fun _ => 0)
      (K := K_final) (D := 0) (L := 0) (E := E_final) (N := 2)
      hK_final le_rfl le_rfl hM_nn (fun _ => le_rfl) (fun _ _ => by simp)
    intro n _ hn₂
    rcases n with _ | k
    · omega
    have hk : 1 ≤ k := by omega
    have hMP_bd : M_P (k + 1) ≤ P_next * (M_tot k + conv (positivePart Cc) V (k + 1)) +
        (Q_sc * E_op) * (M_tot (k + 1) / ((k + 1 : ℕ) : ℝ)) +
        (Q_sc * J_op) * conv a_seq a_seq (k + 1) := by
      let f_fn := fun σ => 3 * H3 (lowerInset l σ) (upperInset r σ) (normalJet σ (k + 1) P₁) (normalJet σ (k + 1) P₂)
      change sSup (f_fn '' Ioc 0 ρ₀) ≤ _
      have hNon : (f_fn '' Ioc 0 ρ₀).Nonempty := ⟨f_fn ρ₀, mem_image_of_mem f_fn ⟨hρ₀, le_rfl⟩⟩
      apply csSup_le hNon
      rintro _ ⟨σ, hσ, rfl⟩
      let s := (1 - 1 / ((k : ℝ) + 1)) * σ
      obtain ⟨hs₀, hsσ, _, hratio⟩ := inset_ratio hσ.1 hk
      change 0 < s at hs₀
      change s < σ at hsσ
      change (σ / s) ^ (k + 1) ≤ 2 * Real.exp 1 at hratio
      have hs' : s ∈ Ioc 0 ρ₀ := ⟨hs₀, hsσ.le.trans hσ.2⟩
      have hCut := cutoff_loss_at_next hσ zero_le_one hk (hRegP₁ k) (hRegP₂ k)
      change (1 + 1 / (σ - s)) * fieldH2 (lowerInset l s) (upperInset r s)
        (normalJet σ (k + 1) P₁) (normalJet σ (k + 1) P₂) ≤ 2 * Real.exp 1 * (ρ₀ + 1) * M_P k at hCut
      have hSc : operatorH2 X (lowerInset l s) (upperInset r s) (normalJet σ (k + 1) P₁) (normalJet σ (k + 1) P₂) =
          (σ / s) ^ (k + 1) * operatorH2 X (lowerInset l s) (upperInset r s)
            (normalJet s (k + 1) P₁) (normalJet s (k + 1) P₂) :=
        operator_H2_normal_scaling X (lowerInset l s) (upperInset r s) hσ.1.le hs₀ (k + 1) P₁ P₂
      have hRow := hRows (k + 1) s hn₂ hs'
      have hOp_nn : 0 ≤ operatorH2 X (lowerInset l s) (upperInset r s) (normalJet s (k + 1) P₁) (normalJet s (k + 1) P₂) :=
        add_nonneg (H2_nonnegative _ _ _) (H2_nonnegative _ _ _)
      have hR := (mul_le_mul_of_nonneg_right hratio hOp_nn).trans
        (mul_le_mul_of_nonneg_left hRow (by positivity : 0 ≤ 2 * Real.exp 1))
      have hInt := hInterior hs₀.le hsσ
        (u := normalJet σ (k + 1) P₁) (v := normalJet σ (k + 1) P₂)
        (fun p hp => by rw [weighted_eq σ]; exact contDiffAt_const.mul (hRegP₁ (k + 1) p (slab_subset hs₀.le hp)))
        (fun p hp => by rw [weighted_eq σ]; exact contDiffAt_const.mul (hRegP₂ (k + 1) p (slab_subset hs₀.le hp)))
      change H3 (lowerInset l σ) (upperInset r σ) (normalJet σ (k + 1) P₁) (normalJet σ (k + 1) P₂) ≤
        A_ell * (operatorH2 X (lowerInset l s) (upperInset r s) (normalJet σ (k + 1) P₁) (normalJet σ (k + 1) P₂) +
          (1 + 1 / (σ - s)) * fieldH2 (lowerInset l s) (upperInset r s) (normalJet σ (k + 1) P₁) (normalJet σ (k + 1) P₂)) at hInt
      rw [hSc] at hInt
      have hStep := mul_le_mul_of_nonneg_left
        (hInt.trans (mul_le_mul_of_nonneg_left (add_le_add hR hCut) hA_ell.le)) (by norm_num : (0 : ℝ) ≤ 3)
      have hw : 0 ≤ conv (positivePart Cc) V (k + 1) :=
        conv_nonneg (fun j => by unfold positivePart; split <;> [exact le_rfl; exact hCc_nn j]) hV_nn (k + 1)
      have hQ_nn : 0 ≤ conv a_seq a_seq (k + 1) := conv_nonneg ha_nn ha_nn (k + 1)
      have hD_nn : 0 ≤ M_tot (k + 1) / ((k + 1 : ℕ) : ℝ) := div_nonneg (hM_nn (k + 1)) (Nat.cast_nonneg _)
      have hMP_tot_k : M_P k ≤ M_tot k := by dsimp [M_tot]; linarith [hMX_nn k]
      calc
        3 * H3 (lowerInset l σ) (upperInset r σ) (normalJet σ (k + 1) P₁) (normalJet σ (k + 1) P₂)
          ≤ 3 * (A_ell * ((2 * Real.exp 1 * (B_op * conv (positivePart Cc) V (k + 1) +
              E_op * (M_tot (k + 1) / ((k + 1 : ℕ) : ℝ)) + J_op * conv a_seq a_seq (k + 1))) +
              2 * Real.exp 1 * (ρ₀ + 1) * M_P k)) := hStep
        _ = (Q_sc * B_op) * conv (positivePart Cc) V (k + 1) + (Q_sc * (ρ₀ + 1)) * M_P k +
              (Q_sc * E_op) * (M_tot (k + 1) / ((k + 1 : ℕ) : ℝ)) + (Q_sc * J_op) * conv a_seq a_seq (k + 1) := by
            dsimp only [Q_sc]; ring
        _ ≤ P_next * (M_tot k + conv (positivePart Cc) V (k + 1)) +
              (Q_sc * E_op) * (M_tot (k + 1) / ((k + 1 : ℕ) : ℝ)) + (Q_sc * J_op) * conv a_seq a_seq (k + 1) := by
            have h1 : Q_sc * B_op * conv (positivePart Cc) V (k + 1) ≤ P_next * conv (positivePart Cc) V (k + 1) := by
              refine mul_le_mul_of_nonneg_right ?_ hw
              have := mul_nonneg hQ_sc (by linarith [hρ₀] : (0 : ℝ) ≤ ρ₀ + 1)
              dsimp only [P_next]; rw [mul_add, mul_add]; linarith
            have h2 : Q_sc * (ρ₀ + 1) * M_P k ≤ P_next * M_tot k := by
              have hA := mul_le_mul_of_nonneg_left hMP_tot_k (mul_nonneg hQ_sc (by linarith [hρ₀] : (0 : ℝ) ≤ ρ₀ + 1))
              have hB : Q_sc * (ρ₀ + 1) * M_tot k ≤ P_next * M_tot k := by
                refine mul_le_mul_of_nonneg_right ?_ (hM_nn k)
                have := mul_nonneg hQ_sc hB_op
                dsimp only [P_next]; rw [mul_add, mul_add]; linarith
              linarith
            linarith
    have hMX_bd : M_X (k + 1) ≤ 1 * (M_tot (k + 1) / ((k + 1 : ℕ) : ℝ)) := by
      have hpos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
      calc
        M_X (k + 1) ≤ (1 / ((k + 1 : ℕ) : ℝ)) * M_P (k + 1) := hStep1_gain (k + 1) hn₂
        _ = M_P (k + 1) / ((k + 1 : ℕ) : ℝ) := by ring
        _ ≤ (M_P (k + 1) + M_X (k + 1)) / ((k + 1 : ℕ) : ℝ) :=
            div_le_div_of_nonneg_right (by linarith [hMX_nn (k + 1)]) hpos.le
        _ = 1 * (M_tot (k + 1) / ((k + 1 : ℕ) : ℝ)) := by dsimp [M_tot]; ring
    have hEnv_eq : envelope M_tot (fun _ => 0) = a_seq := by
      funext j; unfold envelope a_seq positivePart; simp
    have hCoef_bd : ∀ i, 1 ≤ i → Cc i ≤ C_coef * (M_tot i / (i : ℝ) +
        conv (envelope M_tot (fun _ => 0)) (envelope M_tot (fun _ => 0)) i) := fun i _ => by
      rw [hEnv_eq]
    have hComm := commutator_majorant hC_coef hM_nn (fun _ => le_rfl) hCc_nn hV_nn hV_high hCoef_bd (k + 1) (by omega)
    rw [hEnv_eq] at hComm
    have hEnv_pos : positivePart (fun i => M_tot i + 0) = a_seq := by
      funext j; unfold a_seq positivePart; simp
    dsimp only
    rw [hEnv_pos]
    change M_tot (k + 1) ≤ K_final * (M_tot k + conv a_seq a_seq (k + 1) +
        conv (conv a_seq a_seq) a_seq (k + 1)) + 0 * 0 ^ (k + 1) +
        (E_final / ((k + 1 : ℕ) : ℝ)) * M_tot (k + 1)
    have hMul_c := mul_le_mul_of_nonneg_left hComm hP_next
    have hV0_nn := hV_nn 0
    have hQ_nn : 0 ≤ conv a_seq a_seq (k + 1) := conv_nonneg ha_nn ha_nn (k + 1)
    have hT_nn : 0 ≤ conv (conv a_seq a_seq) a_seq (k + 1) := conv_nonneg (conv_nonneg ha_nn ha_nn) ha_nn (k + 1)
    have hPrev : P_next * M_tot k ≤ K_final * M_tot k := by
      refine mul_le_mul_of_nonneg_right ?_ (hM_nn k)
      have hV1 : (0 : ℝ) ≤ V 0 + 1 := by linarith [hV0_nn]
      have h1 : 0 ≤ P_next * (C_coef * (V 0 + 1)) := mul_nonneg hP_next (mul_nonneg hC_coef hV1)
      have h2 : 0 ≤ Q_sc * J_op := mul_nonneg hQ_sc hJ_op
      dsimp only [K_final]; rw [mul_add, mul_one]; linarith [h1, h2]
    have hQuad : (P_next * (V 0 * C_coef + C_coef) + Q_sc * J_op) * conv a_seq a_seq (k + 1) ≤
        K_final * conv a_seq a_seq (k + 1) := by
      refine mul_le_mul_of_nonneg_right ?_ hQ_nn
      have h1 : 0 ≤ P_next := hP_next
      have h2 : 0 ≤ P_next * (V 0 * C_coef + C_coef) :=
        mul_nonneg hP_next (add_nonneg (mul_nonneg hV0_nn hC_coef) hC_coef)
      dsimp only [K_final]
      have hEqK : P_next * (1 + C_coef * (V 0 + 1)) + Q_sc * J_op =
          P_next + (P_next * (V 0 * C_coef + C_coef) + Q_sc * J_op) := by ring
      rw [hEqK]; linarith [h1]
    have hCub : (P_next * C_coef) * conv (conv a_seq a_seq) a_seq (k + 1) ≤
        K_final * conv (conv a_seq a_seq) a_seq (k + 1) := by
      refine mul_le_mul_of_nonneg_right ?_ hT_nn
      have h1 : 0 ≤ P_next := hP_next
      have h2 : 0 ≤ P_next * (V 0 * C_coef) := mul_nonneg hP_next (mul_nonneg hV0_nn hC_coef)
      have h3 : 0 ≤ Q_sc * J_op := mul_nonneg hQ_sc hJ_op
      dsimp only [K_final]
      have hEqK : P_next * (1 + C_coef * (V 0 + 1)) + Q_sc * J_op =
          P_next + P_next * (V 0 * C_coef) + P_next * C_coef + Q_sc * J_op := by ring
      rw [hEqK]; linarith [h1, h2, h3]
    dsimp only [E_final]
    have hAdd := add_le_add hMP_bd hMX_bd
    change M_tot (k + 1) ≤ _ at hAdd
    simp only [div_eq_mul_inv] at hAdd hMul_c ⊢
    linarith [hAdd, hMul_c, hPrev, hQuad, hCub]
  -- Step 3: Factorial bound on `M_X n` and `normal_analytic_from_M`
  obtain ⟨c, C, hc, hC, hM_tot_bd⟩ := hRec
  have hp_mem : (0 : ℝ) ∈ Ioo (lowerInset l ρ₀).1 (upperInset r ρ₀).1 := by
    change -b₀ + ρ₀ < 0 ∧ 0 < b₀ - ρ₀
    exact ⟨by linarith [hb_ρ₀], by linarith [hb_ρ₀]⟩
  have ht_mem : s_star ∈ Icc (lowerInset l ρ₀).2 (upperInset r ρ₀).2 := by
    have hρ_le : ρ₀ ≤ ε / 8 := (min_le_left _ _).trans (by dsimp [b₀]; linarith)
    change left + ρ₀ ≤ s_star ∧ s_star ≤ right - ρ₀
    dsimp [left, right]
    exact ⟨by linarith, by linarith⟩
  have ht_sub : s_star ∈ Icc l.2 r.2 := ⟨by dsimp [l, left]; linarith, by dsimp [r, right]; linarith⟩
  have hI_sub : Ioo (lowerInset l ρ₀).1 (upperInset r ρ₀).1 ⊆ Ioo l.1 r.1 := fun x hx => by
    change -b₀ + ρ₀ < x ∧ x < b₀ - ρ₀ at hx
    exact ⟨by linarith [hρ₀], by linarith [hρ₀]⟩
  obtain ⟨hAn₁, hAn₂⟩ := normal_analytic_from_M (l := l) (r := r) (σ₀ := ρ₀) (u := X₁) (v := X₂)
    (p := (0, s_star)) hρ₀ hp_mem ht_mem ht_ρ₀ hRegX₁ hRegX₂
    ((normal_section_contDiffOn hRegX₁ ht_sub).mono hI_sub)
    ((normal_section_contDiffOn hRegX₂ ht_sub).mono hI_sub)
    ⟨c, C, hc, hC, fun n hn => (by dsimp [M_tot] at hM_tot_bd; linarith [hMP_nn n, hM_tot_bd n hn])⟩
  exact hAn₁.prod hAn₂

end

end CurrentEuler.AppendixB

