import Global
import StationaryArcAt
import BoundaryDriftExtension
import SmoothActualVectorFlow
import ActualEulerCap
import ActualSelectedEulerLevel
import ActualHalfDiskVacuum

/-!
# Section 2 Global Lemmas of the Current Manuscript

Formal verification of Section 2.1–2.4 global lemmas:
- Convexity and backward-invariant flow on the area half-disk `D = areaHalfDiskInterior L`
- Lemma 7 (`lem:vac`): `lemma7_vorticity_on_critical_set`
- Lemma 8 (`lem:cap`): `lemma8_part_i_dense_regular_values`, `lemma8_part_ii_regular_level_arc`
- Lemma 9 (`lem:lyapunov`): `lemma9_lyapunov_function`
- Lemma 10 (`lem:speed`): `lemma10_lyapunov_min_set`, `lemma10_backward_speed_bound`
-/

open Filter Set Function MeasureTheory Metric Topology
open scoped ContDiff NNReal ENNReal Interval

namespace CurrentEuler.Section2

open CriticalEuler
open CriticalEuler.HalfDiskFlux
open CriticalEuler.CapLevels
open CriticalEuler.PlanarSard (measure_critical_values)
open CriticalEuler.ArcEndpoints (SmoothLevelArc off_axis_closure_disk_interior smooth_factor
  factor_determinant_up_to_curved_boundary)
open CriticalEuler.Phase
open CriticalEuler.RegularStationaryArc
open CriticalEuler.BoundaryDriftExtension
open CriticalEuler.ActualEulerCap
open CriticalEuler.ActualSelectedEulerLevel
open CriticalEuler.LevelStationaryFoot
open CriticalEuler.OffAxisChartEquations
open EulerNonexistence.SmoothActualVectorFlow

noncomputable section

/-! ## Part A: Convexity and Backward-Invariant Half-Disk Flow -/

/-- The open area half-disk `D = {(y, z) : y > 0, 2y + z^2 < L^2}` is convex. -/
theorem convex_areaHalfDiskInterior (L : ℝ) : Convex ℝ (areaHalfDiskInterior L) := by
  intro x hx y hy a b ha hb hab
  refine ⟨?_, ?_⟩
  · change 0 < a * x.1 + b * y.1
    rcases ha.eq_or_lt with rfl | haPos
    · simp only [zero_mul, zero_add] at hab ⊢
      rw [hab, one_mul]
      exact hy.1
    · exact add_pos_of_pos_of_nonneg (mul_pos haPos hx.1) (mul_nonneg hb hy.1.le)
  · change 2 * (a * x.1 + b * y.1) + (a * x.2 + b * y.2) ^ 2 < L ^ 2
    have hSq : (a * x.2 + b * y.2) ^ 2 ≤ a * x.2 ^ 2 + b * y.2 ^ 2 := by
      have hSub : a * x.2 ^ 2 + b * y.2 ^ 2 - (a * x.2 + b * y.2) ^ 2 =
          a * b * (x.2 - y.2) ^ 2 := by
        calc
          a * x.2 ^ 2 + b * y.2 ^ 2 - (a * x.2 + b * y.2) ^ 2
              = (a + b) * (a * x.2 ^ 2 + b * y.2 ^ 2) - (a * x.2 + b * y.2) ^ 2 := by
                rw [hab, one_mul]
          _ = a * b * (x.2 - y.2) ^ 2 := by ring
      have hNonneg : 0 ≤ a * b * (x.2 - y.2) ^ 2 :=
        mul_nonneg (mul_nonneg ha hb) (sq_nonneg _)
      linarith
    have hxLt : 2 * x.1 + x.2 ^ 2 < L ^ 2 := hx.2
    have hyLt : 2 * y.1 + y.2 ^ 2 < L ^ 2 := hy.2
    have hComb : a * (2 * x.1 + x.2 ^ 2) + b * (2 * y.1 + y.2 ^ 2) < L ^ 2 := by
      rcases ha.eq_or_lt with rfl | haPos
      · simp only [zero_mul, zero_add] at hab ⊢
        rw [hab, one_mul]
        exact hyLt
      · have h1 : a * (2 * x.1 + x.2 ^ 2) < a * L ^ 2 := mul_lt_mul_of_pos_left hxLt haPos
        have h2 : b * (2 * y.1 + y.2 ^ 2) ≤ b * L ^ 2 := mul_le_mul_of_nonneg_left hyLt.le hb
        linarith [show a * L ^ 2 + b * L ^ 2 = L ^ 2 by linear_combination L ^ 2 * hab]
    linarith

lemma areaHalfDiskInterior_subset_areaHalfDisk {L : ℝ} :
    areaHalfDiskInterior L ⊆ areaHalfDisk L :=
  fun _ hp => ⟨hp.1.le, hp.2.le⟩

lemma closure_areaHalfDiskInterior_subset {L : ℝ} :
    closure (areaHalfDiskInterior L) ⊆ areaHalfDisk L :=
  closure_minimal areaHalfDiskInterior_subset_areaHalfDisk (halfDisk_isCompact L).isClosed

/-- A global autonomous `C^1` extension of `physicalAreaDrift ψ` on `D = areaHalfDiskInterior L`
that preserves `D` in backward time. -/
structure HalfDiskFlow (ψ : Scalar) (L : ℝ) where
  field : Plane → Plane
  flow : Plane → ℝ → Plane
  lip : ℝ≥0
  speed : ℝ≥0
  smooth : ContDiff ℝ 1 field
  lipschitz : LipschitzWith lip field
  bounded : ∀ x, ‖field x‖ ≤ speed
  agrees_on_halfDisk : EqOn field (boundaryDrift ψ) (areaHalfDisk L)
  agrees_on_interior : EqOn field (physicalAreaDrift ψ) (areaHalfDiskInterior L)
  germ_on_interior : ∀ x ∈ areaHalfDiskInterior L, field =ᶠ[𝓝 x] physicalAreaDrift ψ
  at_zero : ∀ x, flow x 0 = x
  ode : ∀ x t, HasDerivAt (flow x) (field (flow x t)) t
  add_time : ∀ x t s, flow x (t + s) = flow (flow x t) s
  backward_mem : ∀ x ∈ areaHalfDiskInterior L, ∀ t ≥ 0, flow x (-t) ∈ areaHalfDiskInterior L

theorem HalfDiskFlow.spatial_contDiff {ψ : Scalar} {L : ℝ} (F : HalfDiskFlow ψ L) (t : ℝ) :
    ContDiff ℝ 1 (fun x : Plane => F.flow x t) := by
  by_cases ht : 0 ≤ t
  · obtain ⟨P, hP, hEq⟩ :=
      actual_flow_path_contDiff ht le_rfl F.smooth F.lipschitz F.at_zero F.ode
    let tI : Icc (0 : ℝ) t := ⟨t, ht, le_rfl⟩
    have hEval : (fun x : Plane => F.flow x t) = fun x => P x tI := by
      funext x
      exact (hEq x tI).symm
    rw [hEval]
    exact (ContinuousMap.evalCLM (R := ℝ) (M := Plane) tI).contDiff.comp hP
  · have htNeg : 0 ≤ -t := by linarith
    let g' : Plane → Plane := -F.field
    let Φ' : Plane → ℝ → Plane := fun x u => F.flow x (-u)
    have hg' : ContDiff ℝ 1 g' := F.smooth.neg
    have hLip' : LipschitzWith F.lip g' := F.lipschitz.neg
    have h0' : ∀ x, Φ' x 0 = x := fun x => by simp [Φ', F.at_zero]
    have hD' : ∀ x u, HasDerivAt (Φ' x) (g' (Φ' x u)) u := fun x u => by
      have h := (F.ode x (-u)).scomp u (hasDerivAt_id u).neg
      exact h.congr_deriv (by simp [g', Φ'])
    obtain ⟨P, hP, hEq⟩ :=
      actual_flow_path_contDiff htNeg le_rfl hg' hLip' h0' hD'
    let tI : Icc (0 : ℝ) (-t) := ⟨-t, htNeg, le_rfl⟩
    have hEval : (fun x : Plane => F.flow x t) = fun x => P x tI := by
      funext x
      have h := (hEq x tI).symm
      change F.flow x (-(-t)) = P x tI at h
      simpa only [neg_neg] using h
    rw [hEval]
    exact (ContinuousMap.evalCLM (R := ℝ) (M := Plane) tI).contDiff.comp hP

private theorem exists_compact_c1_bump_agreeing {K : Set Plane} {B : Plane → Plane}
    (hK : IsCompact K) (hB : ContDiff ℝ 1 B) :
    ∃ (g : Plane → Plane) (L M : ℝ≥0), ContDiff ℝ 1 g ∧ LipschitzWith L g ∧
      (∀ p, ‖g p‖ ≤ M) ∧ EqOn g B K := by
  obtain ⟨R, _, hR⟩ := hK.isBounded.exists_pos_norm_le
  let χ : ContDiffBump (0 : Plane) := ⟨R + 1, R + 2, by positivity, by linarith⟩
  let g := fun p : Plane => χ p • B p
  have hg : ContDiff ℝ 1 g := χ.contDiff.smul hB
  have hSupp : HasCompactSupport g := χ.hasCompactSupport.smul_right
  obtain ⟨m, hm⟩ := hg.continuous.bounded_above_of_compact_support hSupp
  obtain ⟨l, hl⟩ := (hg.continuous_fderiv one_ne_zero).bounded_above_of_compact_support (hSupp.fderiv ℝ)
  let L : ℝ≥0 := ⟨max l 0, le_max_right _ _⟩
  let M : ℝ≥0 := ⟨max m 0, le_max_right _ _⟩
  have hLip : LipschitzWith L g :=
    lipschitzWith_of_nnNorm_fderiv_le (hg.differentiable one_ne_zero)
      (fun p => NNReal.coe_le_coe.mp ((hl p).trans (le_max_left _ _)))
  refine ⟨g, L, M, hg, hLip, fun p => (hm p).trans (le_max_left _ _), fun p hp => ?_⟩
  have hBall : p ∈ Metric.closedBall (0 : Plane) χ.rIn := by
    rw [Metric.mem_closedBall, dist_zero_right]
    exact (hR p hp).trans (by change R ≤ R + 1; linarith)
  change χ p • B p = B p
  rw [χ.one_of_mem_closedBall hBall, one_smul]

/-- Construct the backward-invariant `HalfDiskFlow` on `D = areaHalfDiskInterior L`. -/
theorem exists_halfDisk_backward_flow {ψ : Scalar} {L : ℝ} (hL : 0 < L)
    (hψ : SmoothAxisRegular ψ) (hOut : StrictlyOutward ψ L) :
    Nonempty (HalfDiskFlow ψ L) := by
  obtain ⟨B, hB, hBEq⟩ := exists_c1_extension_of_boundary_drift hψ
  obtain ⟨g, K, M, hg, hLip, hBound, hgEq⟩ :=
    exists_compact_c1_bump_agreeing (halfDisk_isCompact L) hB
  obtain ⟨Φ, hZero, hODE, hAdd⟩ :=
    EulerNonexistence.ScalarCenterFlow.exists_global_autonomous_flow hLip hBound
  have hHalfEq : EqOn g (boundaryDrift ψ) (areaHalfDisk L) :=
    fun p hp => (hgEq hp).trans (hBEq hp.1)
  have hIntEq : EqOn g (physicalAreaDrift ψ) (areaHalfDiskInterior L) := fun p hp =>
    (hHalfEq (areaHalfDiskInterior_subset_areaHalfDisk hp)).trans (boundaryDrift_eq_physical hψ hp.1)
  have hGerm : ∀ x ∈ areaHalfDiskInterior L, g =ᶠ[𝓝 x] physicalAreaDrift ψ := by
    intro x hx
    exact Filter.mem_of_superset ((ActualHalfDiskEnergy.interior_open L).mem_nhds hx) hIntEq
  have hBack : ∀ x ∈ areaHalfDiskInterior L, ∀ T ≥ 0, Φ x (-T) ∈ areaHalfDiskInterior L := by
    intro x hx T hT
    by_contra hxOut
    let γ : ℝ → Plane := fun t => Φ x (-t)
    have hγCont : Continuous γ :=
      continuous_iff_continuousAt.mpr fun t =>
        ((hODE x (-t)).scomp t (hasDerivAt_id t).neg).continuousAt
    let Z : Set ℝ := Icc (0 : ℝ) T ∩ γ ⁻¹' (areaHalfDiskInterior L)ᶜ
    have hZ : IsCompact Z :=
      isCompact_Icc.inter_right ((ActualHalfDiskEnergy.interior_open L).isClosed_compl.preimage hγCont)
    obtain ⟨τ, hτ, hMin⟩ := hZ.exists_isMinOn ⟨T, ⟨hT, le_rfl⟩, hxOut⟩ continuous_id.continuousOn
    have hτPos : 0 < τ := lt_of_le_of_ne hτ.1.1 (fun h0 => hτ.2 (by simpa [γ, ← h0, hZero] using hx))
    have hBefore : ∀ t ∈ Ico (0 : ℝ) τ, γ t ∈ areaHalfDiskInterior L := by
      intro t ht
      by_contra hNot
      have htZ : t ∈ Z := ⟨⟨ht.1, ht.2.le.trans hτ.1.2⟩, hNot⟩
      exact (not_lt_of_ge (hMin htZ)) ht.2
    have hTauHalf : γ τ ∈ areaHalfDisk L := by
      have hPre : Ico (0 : ℝ) τ ⊆ γ ⁻¹' areaHalfDisk L := fun s hs =>
        areaHalfDiskInterior_subset_areaHalfDisk (hBefore s hs)
      have hCl := closure_minimal hPre ((halfDisk_isCompact L).isClosed.preimage hγCont)
      rw [closure_Ico hτPos.ne] at hCl
      exact hCl ⟨hτPos.le, le_rfl⟩
    have hIccMem : ∀ t ∈ Icc (0 : ℝ) τ, γ t ∈ areaHalfDisk L := by
      intro t ht
      rcases eq_or_lt_of_le ht.2 with hEq | htLt
      · rw [hEq]
        exact hTauHalf
      · exact areaHalfDiskInterior_subset_areaHalfDisk (hBefore t ⟨ht.1, htLt⟩)
    let y : Plane := γ τ
    have hyHalf : y ∈ areaHalfDisk L := hTauHalf
    have hyNot : y ∉ areaHalfDiskInterior L := hτ.2
    rcases hyHalf.1.eq_or_lt with hy0 | hyPos
    · -- Case 1: exit at the axis `y.1 = 0`, excluded by Lipschitz Gronwall estimate
      let φ : ℝ → ℝ := fun t => (γ t).1
      let ψr : ℝ → ℝ := fun t => Real.exp ((K : ℝ) * t) * φ t
      have hφCont : ContinuousOn φ (Icc (0 : ℝ) τ) :=
        (continuous_fst.comp hγCont).continuousOn
      have hDeriv (t : ℝ) : HasDerivAt φ (-(g (γ t)).1) t := by
        have h := ((hasFDerivAt_fst (𝕜 := ℝ) (p := γ t)).comp_hasDerivAt t
          ((hODE x (-t)).scomp t (hasDerivAt_id t).neg))
        exact h.congr_deriv (by simp [γ])
      have hΨDeriv (t : ℝ) (ht : t ∈ Icc (0 : ℝ) τ) :
          HasDerivAt ψr (Real.exp ((K : ℝ) * t) * ((K : ℝ) * φ t - (g (γ t)).1)) t := by
        have hExp : HasDerivAt (fun s : ℝ => Real.exp ((K : ℝ) * s))
            ((K : ℝ) * Real.exp ((K : ℝ) * t)) t := by
          simpa [mul_comm] using (((hasDerivAt_id t).const_mul (K : ℝ)).exp)
        convert hExp.mul (hDeriv t) using 1
        ring
      have hΨNonneg (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) τ) : 0 ≤ deriv ψr t := by
        rw [(hΨDeriv t (Ioo_subset_Icc_self ht)).deriv]
        have hMem : γ t ∈ areaHalfDisk L := hIccMem t (Ioo_subset_Icc_self ht)
        have hAxisMem : ((0 : ℝ), (γ t).2) ∈ areaHalfDisk L := ⟨le_rfl, by nlinarith [hMem.2, hMem.1]⟩
        have hgAxis : (g (0, (γ t).2)).1 = 0 := by
          rw [hHalfEq hAxisMem, boundaryDrift_axis]
        have hDiffNorm : ‖g (γ t) - g (0, (γ t).2)‖ ≤ (K : ℝ) * ‖γ t - (0, (γ t).2)‖ := by
          simpa only [dist_eq_norm] using hLip.dist_le_mul (γ t) (0, (γ t).2)
        have hFstNorm : |(g (γ t)).1| ≤ (K : ℝ) * |φ t| := by
          have h1 : |(g (γ t)).1| ≤ ‖g (γ t) - g (0, (γ t).2)‖ := by
            have hEq : (g (γ t)).1 = (g (γ t) - g (0, (γ t).2)).1 := by simp [hgAxis]
            rw [hEq]
            simpa only [Real.norm_eq_abs] using norm_fst_le (g (γ t) - g (0, (γ t).2))
          have h2 : ‖γ t - (0, (γ t).2)‖ = |φ t| := by
            rw [Prod.norm_def]
            simp [φ, Real.norm_eq_abs]
          rw [h2] at hDiffNorm
          exact h1.trans hDiffNorm
        have hφNonneg : 0 ≤ φ t := hMem.1
        rw [abs_of_nonneg hφNonneg] at hFstNorm
        exact mul_nonneg (Real.exp_pos _).le (sub_nonneg.mpr (le_trans (le_abs_self _) hFstNorm))
      have hMono : MonotoneOn ψr (Icc (0 : ℝ) τ) := by
        apply monotoneOn_of_deriv_nonneg (convex_Icc 0 τ)
        · exact ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul
            hφCont)
        · rw [interior_Icc]
          exact fun t ht => (hΨDeriv t (Ioo_subset_Icc_self ht)).differentiableAt.differentiableWithinAt
        · rw [interior_Icc]
          exact hΨNonneg
      have hLe := hMono (left_mem_Icc.mpr hτPos.le) (right_mem_Icc.mpr hτPos.le) hτPos.le
      have h0Val : ψr 0 = x.1 := by simp [ψr, φ, γ, hZero]
      have hTauEq : φ τ = 0 := hy0.symm
      have hTauVal : ψr τ = 0 := by simp [ψr, hTauEq]
      linarith [hx.1]
    · -- Case 2: exit at the curved boundary `2 y.1 + y.2^2 = L^2`, excluded by strict outwardness
      have hyRad : diskRadiusSq y = L ^ 2 := by
        apply le_antisymm hyHalf.2
        by_contra! hLt
        exact hyNot ⟨hyPos, hLt⟩
      have hgPhys : g y = physicalAreaDrift ψ y :=
        (hHalfEq hyHalf).trans (boundaryDrift_eq_physical hψ hyPos)
      have hOutPos : 0 < fderiv ℝ diskRadiusSq y (g y) := by
        rw [hgPhys]
        exact area_outward_of_physical_outward hL hψ.1 hOut hyPos hyRad
      let rfn : ℝ → ℝ := fun t => diskRadiusSq (γ t)
      have hrDeriv : HasDerivAt rfn (-fderiv ℝ diskRadiusSq y (g y)) τ := by
        have h := (diskRadiusSq_hasFDerivAt y).comp_hasDerivAt τ
          ((hODE x (-τ)).scomp τ (hasDerivAt_id τ).neg)
        refine h.congr_deriv ?_
        simp only [neg_smul, one_smul, y]
        rw [map_neg, (diskRadiusSq_hasFDerivAt (γ τ)).fderiv]
      have hNegDeriv : -(fderiv ℝ diskRadiusSq y) (g y) < 0 := by linarith
      have hSlope : Tendsto (fun s : ℝ => s⁻¹ * (rfn (τ + s) - rfn τ)) (𝓝[<] 0)
          (𝓝 (-(fderiv ℝ diskRadiusSq y) (g y))) := by
        simpa [smul_eq_mul] using hrDeriv.tendsto_slope_zero_left
      have hEv : ∀ᶠ s in 𝓝 (0 : ℝ), s < 0 → s⁻¹ * (rfn (τ + s) - rfn τ) < 0 :=
        eventually_nhdsWithin_iff.mp (hSlope (Iio_mem_nhds hNegDeriv))
      obtain ⟨δ, hδ, hSpec⟩ := Metric.eventually_nhds_iff.mp hEv
      let s₀ : ℝ := -min (τ / 2) (δ / 2)
      have hs₀Neg : s₀ < 0 := by dsimp [s₀]; linarith [lt_min (half_pos hτPos) (half_pos hδ)]
      have hs₀Dist : dist s₀ 0 < δ := by
        rw [Real.dist_eq, sub_zero, abs_of_neg hs₀Neg]
        dsimp [s₀]
        linarith [min_le_right (τ / 2) (δ / 2)]
      have hRatioNeg : s₀⁻¹ * (rfn (τ + s₀) - rfn τ) < 0 := hSpec hs₀Dist hs₀Neg
      have hNumGt : 0 < rfn (τ + s₀) - rfn τ := by
        by_contra! hle
        have hInvNeg : s₀⁻¹ < 0 := inv_lt_zero.mpr hs₀Neg
        have hProdNonneg : 0 ≤ s₀⁻¹ * (rfn (τ + s₀) - rfn τ) := mul_nonneg_of_nonpos_of_nonpos hInvNeg.le hle
        linarith
      have ht₀Before : τ + s₀ ∈ Ico (0 : ℝ) τ := by
        dsimp [s₀]
        refine ⟨by linarith [min_le_left (τ / 2) (δ / 2)], by linarith [lt_min (half_pos hτPos) (half_pos hδ)]⟩
      have hTauEq : rfn τ = L ^ 2 := hyRad
      have hLt : rfn (τ + s₀) < L ^ 2 := (hBefore (τ + s₀) ht₀Before).2
      linarith
  exact ⟨⟨g, Φ, K, M, hg, hLip, hBound, hHalfEq, hIntEq, hGerm, hZero, hODE, hAdd, hBack⟩⟩

/-! ## Lemma 7 (`lem:vac`): Vorticity on the critical set -/

/-- Conservation of `Θ` along backward orbits of `HalfDiskFlow`. -/
lemma HalfDiskFlow.angularMomentum_conserved {U Ψ : Scalar} {L : ℝ}
    (_hL : 0 < L) (hU : SmoothAxisRegular U) (hΨ : SmoothAxisRegular Ψ)
    (hEq : CriticalEquationsOn U Ω Ψ {p | 0 < p.1 ∧ radiusSquared p < L ^ 2})
    (F : HalfDiskFlow Ψ L) {z : Plane} (hz : z ∈ areaHalfDiskInterior L) :
    ∀ t ≥ 0, angularMomentumSq U (F.flow z (-t)) = angularMomentumSq U z := by
  intro T hT
  let γ : ℝ → Plane := fun t => F.flow z (-t)
  have hDeriv : ∀ t ∈ uIcc (0 : ℝ) T, HasDerivAt (fun s => angularMomentumSq U (γ s)) 0 t := by
    intro t ht
    rw [uIcc_of_le hT] at ht
    have hMem : γ t ∈ areaHalfDiskInterior L := F.backward_mem z hz t ht.1
    have hQ : DifferentiableAt ℝ (angularMomentumSq U) (γ t) :=
      (angularMomentumSq_contDiffAt_off_axis hMem.1 (hU.1.contDiffAt)).differentiableAt (by simp)
    have hSwirl := (physical_equations_on_area_interior hEq hMem).1
    have hCons := physical_momentum_transport_area hU.1 hΨ.1 hMem.1 hSwirl
    have hODE' : HasDerivAt γ (-physicalAreaDrift Ψ (γ t)) t := by
      have h := (F.ode z (-t)).scomp t (hasDerivAt_id t).neg
      refine h.congr_deriv ?_
      rw [F.agrees_on_interior hMem]
      simp [γ]
    have hComp := hQ.hasFDerivAt.comp_hasDerivAt t hODE'
    exact hComp.congr_deriv (by rw [map_neg, hCons, neg_zero])
  have hCont : ContinuousOn (fun s => angularMomentumSq U (γ s)) (Icc 0 T) := by
    intro t ht
    have hMem : γ t ∈ areaHalfDiskInterior L := F.backward_mem z hz t ht.1
    have hQ : ContinuousAt (angularMomentumSq U) (γ t) :=
      (angularMomentumSq_contDiffAt_off_axis hMem.1 hU.1.contDiffAt).continuousAt
    have hγC : ContinuousAt γ t := ((F.ode z (-t)).scomp t (hasDerivAt_id t).neg).continuousAt
    exact (hQ.comp hγC).continuousWithinAt
  have hSub := (convex_Icc (0 : ℝ) T).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun s hs => (hDeriv s (by rw [uIcc_of_le hT]; exact hs)).hasDerivWithinAt)
    (fun _ _ => norm_zero.le) (left_mem_Icc.mpr hT) (right_mem_Icc.mpr hT)
  rw [zero_mul] at hSub
  have h0 : γ 0 = z := by simp [γ, F.at_zero]
  rw [h0] at hSub
  exact sub_eq_zero.mp (norm_le_zero_iff.mp hSub)

/-- Lemma 7 (`lem:vac`): Under the hypotheses of Proposition 5, if `x ∈ D` and `∇Θ(x) = 0`,
then `Ω(x) = 0`. Proved via the backward orbit and `Ω(x) = e^{-3T/2} Ω(Φ_{-T}(x))`. -/
theorem lemma7_vorticity_on_critical_set {L : ℝ} (hL : 0 < L)
    {U Ω Ψ : Scalar} (hU : SmoothAxisRegular U) (hΩ : SmoothAxisRegular Ω)
    (hΨ : SmoothAxisRegular Ψ)
    (hEq : CriticalEquationsOn U Ω Ψ {p | 0 < p.1 ∧ radiusSquared p < L ^ 2})
    (hOut : StrictlyOutward Ψ L)
    {x : Plane} (hx : x ∈ areaHalfDiskInterior L)
    (hCrit : fderiv ℝ (angularMomentumSq U) x = 0) :
    area Ω x = 0 := by
  obtain ⟨F⟩ := exists_halfDisk_backward_flow hL hΨ hOut
  have hQCons : ∀ T ≥ 0, fderiv ℝ (angularMomentumSq U) (F.flow x (-T)) = 0 := by
    intro T hT
    let y := F.flow x (-T)
    have hyD : y ∈ areaHalfDiskInterior L := F.backward_mem x hx T hT
    have hFwdAt : F.flow y T = x := by
      dsimp [y]
      rw [← F.add_time, neg_add_cancel, F.at_zero]
    have hContT : Continuous (fun z => F.flow z T) :=
      (F.spatial_contDiff T).continuous
    have hNearD : ∀ᶠ z in 𝓝 y, F.flow z T ∈ areaHalfDiskInterior L :=
      hContT.continuousAt.preimage_mem_nhds
        ((ActualHalfDiskEnergy.interior_open L).mem_nhds (by rwa [hFwdAt]))
    have hLocalEq : angularMomentumSq U =ᶠ[𝓝 y] fun z => angularMomentumSq U (F.flow z T) := by
      filter_upwards [hNearD] with z hz
      have hBack : F.flow (F.flow z T) (-T) = z := by
        rw [← F.add_time, add_neg_cancel, F.at_zero]
      have hCons := F.angularMomentum_conserved hL hU hΨ hEq hz T hT
      rw [hBack] at hCons
      exact hCons
    rw [hLocalEq.fderiv_eq]
    have hDiffFlow : DifferentiableAt ℝ (fun z => F.flow z T) y :=
      (F.spatial_contDiff T).differentiable one_ne_zero y
    have hDiffQ : DifferentiableAt ℝ (angularMomentumSq U) x :=
      (angularMomentumSq_contDiffAt_off_axis hx.1 hU.1.contDiffAt).differentiableAt (by simp)
    change fderiv ℝ (angularMomentumSq U ∘ fun z => F.flow z T) y = 0
    rw [fderiv_comp y (by rwa [hFwdAt]) hDiffFlow, hFwdAt, hCrit, ContinuousLinearMap.zero_comp]
  have hSourceZero (t : ℝ) (ht : 0 ≤ t) : second (angularMomentumSq U) (F.flow x (-t)) = 0 := by
    unfold second
    rw [hQCons t ht]
    rfl
  have hVortConst (T : ℝ) (hT : 0 ≤ T) :
      Real.exp (-(3 / 2 : ℝ) * T) * area Ω (F.flow x (-T)) = area Ω x := by
    let γ : ℝ → Plane := fun t => F.flow x (-t)
    let ϕ : ℝ → ℝ := fun t => Real.exp (-(3 / 2 : ℝ) * t) * area Ω (γ t)
    have hDeriv : ∀ t ∈ Icc (0 : ℝ) T, HasDerivAt ϕ 0 t := by
      intro t ht
      have hMem : γ t ∈ areaHalfDiskInterior L := F.backward_mem x hx t ht.1
      have hODE' : HasDerivAt γ (-physicalAreaDrift Ψ (γ t)) t := by
        have h := (F.ode x (-t)).scomp t (hasDerivAt_id t).neg
        refine h.congr_deriv ?_
        rw [F.agrees_on_interior hMem]
        simp [γ]
      have hΩDiff : DifferentiableAt ℝ (area Ω) (γ t) :=
        (area_smooth hMem.1 (hΩ.1.contDiffAt.of_le (by decide))).differentiableAt (by simp)
      have hCompΩ : HasDerivAt (fun s => area Ω (γ s)) (-areaTransport Ψ (area Ω) (γ t)) t := by
        have h := hΩDiff.hasFDerivAt.comp_hasDerivAt t hODE'
        refine h.congr_deriv ?_
        rw [map_neg, AxisymmetricRadialLift.profile_fderiv_apply]
        simp only [areaTransport, physicalAreaDrift, drift₁, drift₂]
        ring
      have hExp : HasDerivAt (fun s : ℝ => Real.exp (-(3 / 2 : ℝ) * s))
          (-(3 / 2 : ℝ) * Real.exp (-(3 / 2 : ℝ) * t)) t := by
        simpa [mul_comm] using (((hasDerivAt_id t).const_mul (-(3 / 2 : ℝ))).exp)
      have hVortEq := vorticity_in_area hMem.1
        (hU.1.differentiable (by simp) _) (hΩ.1.differentiable (by simp) _)
        (hΨ.1.differentiable (by simp) _) (physical_equations_on_area_interior hEq hMem).2.1
      rw [hSourceZero t ht.1, zero_div] at hVortEq
      convert hExp.mul hCompΩ using 1
      change 0 = -(3 / 2) * Real.exp (-(3 / 2) * t) * area Ω (γ t) +
        Real.exp (-(3 / 2) * t) * (-areaTransport Ψ (area Ω) (γ t))
      linear_combination Real.exp (-(3 / 2 : ℝ) * t) * hVortEq
    have hCont : ContinuousOn ϕ (Icc (0 : ℝ) T) := by
      intro t ht
      have hMem : γ t ∈ areaHalfDiskInterior L := F.backward_mem x hx t ht.1
      have hΩC : ContinuousAt (area Ω) (γ t) :=
        (area_smooth hMem.1 (hΩ.1.contDiffAt.of_le (by decide))).continuousAt
      have hγC : ContinuousAt γ t := ((F.ode x (-t)).scomp t (hasDerivAt_id t).neg).continuousAt
      exact ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousAt.mul
        (hΩC.comp hγC)).continuousWithinAt
    have hSub := (convex_Icc (0 : ℝ) T).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun s hs => (hDeriv s hs).hasDerivWithinAt) (fun _ _ => norm_zero.le)
      (left_mem_Icc.mpr hT) (right_mem_Icc.mpr hT)
    rw [zero_mul] at hSub
    have hVal : ϕ T = ϕ 0 := sub_eq_zero.mp (norm_le_zero_iff.mp hSub)
    simpa [ϕ, γ, F.at_zero] using hVal
  have hΩCont : ContinuousOn (area Ω) (areaHalfDisk L) := by
    have hA : Continuous (area Ω) := SmoothAreaExtension.area_continuous hΩ.1.continuous
    exact hA.continuousOn
  obtain ⟨M, hM⟩ := (halfDisk_isCompact L).bddAbove_image hΩCont.abs
  have hBound : ∀ T ≥ 0, |area Ω x| ≤ M * Real.exp (-(3 / 2 : ℝ) * T) := by
    intro T hT
    rw [← hVortConst T hT, abs_mul, abs_of_pos (Real.exp_pos _)]
    have hMem : F.flow x (-T) ∈ areaHalfDisk L :=
      areaHalfDiskInterior_subset_areaHalfDisk (F.backward_mem x hx T hT)
    have hΩM : |area Ω (F.flow x (-T))| ≤ M := hM (mem_image_of_mem _ hMem)
    nlinarith [Real.exp_pos (-(3 / 2 : ℝ) * T)]
  have hLim : Tendsto (fun T : ℝ => M * Real.exp (-(3 / 2 : ℝ) * T)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun T : ℝ => -(3 / 2 : ℝ) * T) atTop atBot :=
      (tendsto_const_mul_atBot_of_neg (by norm_num : -(3 / 2 : ℝ) < 0)).mpr tendsto_id
    simpa only [mul_zero, Function.comp_def] using
      (tendsto_const_nhds (x := M)).mul (Real.tendsto_exp_atBot.comp h1)
  have hLeZero : |area Ω x| ≤ 0 :=
    ge_of_tendsto hLim (eventually_atTop.mpr ⟨0, fun T hT => hBound T hT⟩)
  exact abs_nonpos_iff.mp hLeZero

/-! ## Lemma 8 (`lem:cap`): Level curves and stationary arcs -/

/-- The manuscript's condition for `c > 0` to be a positive regular value of `Θ` on `D`. -/
def IsPositiveRegularValue (U : Scalar) (L c : ℝ) : Prop :=
  0 < c ∧
  (∀ p ∈ diskLevel U L c, fderiv ℝ (angularMomentumSq U) p ≠ 0) ∧
  (∀ z ∈ Ioo (-L) L, angularMomentumSq U (curvedBoundary L z) = c →
    deriv (angularMomentumSq U ∘ curvedBoundary L) z ≠ 0)

/-- Lemma 8(i) (`lem:cap`): Almost every `c > 0` is a positive regular value of `Θ`, and hence
positive regular values are dense in `(0, ∞)`. -/
theorem lemma8_part_i_dense_regular_values {U : Scalar} {L : ℝ} (_hL : 0 < L)
    (hU : SmoothAxisRegular U) :
    (∀ᵐ c ∂volume.restrict (Ioi (0 : ℝ)), IsPositiveRegularValue U L c) ∧
    Dense {c : Ioi (0 : ℝ) | IsPositiveRegularValue U L c.1} := by
  let V : Set Plane := {p : Plane | 0 < p.1}
  have hV : IsOpen V := isOpen_lt continuous_const continuous_fst
  have hQV : ContDiffOn ℝ 3 (angularMomentumSq U) V := by
    intro p hp
    exact (angularMomentumSq_contDiffAt_off_axis hp hU.1.contDiffAt).contDiffWithinAt.of_le (by decide)
  let A : Set ℝ := angularMomentumSq U '' {p ∈ V | fderiv ℝ (angularMomentumSq U) p = 0}
  let g : ℝ → ℝ := angularMomentumSq U ∘ curvedBoundary L
  let C : Set ℝ := g '' {z ∈ Ioo (-L) L | deriv g z = 0}
  have hA : (volume : Measure ℝ) A = 0 := measure_critical_values hV hQV
  have hgD : ∀ z ∈ Ioo (-L) L, DifferentiableAt ℝ g z := by
    intro z hz
    have hPos : 0 < (curvedBoundary L z).1 := curvedBoundary_first_pos hz
    exact ((angularMomentumSq_contDiffAt_off_axis hPos hU.1.contDiffAt).differentiableAt
      (by simp)).comp z (curvedBoundary_hasDerivAt L z).differentiableAt
  have hC : (volume : Measure ℝ) C = 0 := by
    apply CapGeometry.measure_image_of_zero_derivative
    intro z hz
    simpa only [hz.2] using (hgD z hz.1).hasDerivAt
  have hNull : (volume : Measure ℝ) (A ∪ C) = 0 := measure_union_null hA hC
  have hGoodOfNotMem : ∀ c : ℝ, 0 < c → c ∉ A ∪ C → IsPositiveRegularValue U L c := by
    intro c hc hNot
    refine ⟨hc, ?_, ?_⟩
    · intro p hp hZero
      apply hNot
      have hPos : 0 < p.1 := by
        by_contra! hn
        have h0 : p.1 = 0 := le_antisymm hn hp.1.1
        have hc0 : angularMomentumSq U p = c := hp.2
        simp [angularMomentumSq, h0] at hc0
        linarith
      exact Or.inl ⟨p, ⟨hPos, hZero⟩, hp.2⟩
    · intro z hz he hZero
      exact hNot (Or.inr ⟨z, ⟨hz, hZero⟩, he⟩)
  have hAE : ∀ᵐ c ∂volume.restrict (Ioi (0 : ℝ)), IsPositiveRegularValue U L c := by
    have hNotAE : ∀ᵐ c, c ∉ A ∪ C := by
      rw [ae_iff]
      simpa only [Classical.not_not, Set.ofPred_mem_eq] using hNull
    have hNotRes : ∀ᵐ c ∂volume.restrict (Ioi (0 : ℝ)), c ∉ A ∪ C :=
      ae_restrict_of_ae hNotAE
    have hPosAE : ∀ᵐ c ∂volume.restrict (Ioi (0 : ℝ)), c ∈ Ioi (0 : ℝ) :=
      ae_restrict_mem measurableSet_Ioi
    exact (hPosAE.and hNotRes).mono fun c ⟨hc, hnc⟩ => hGoodOfNotMem c hc hnc
  refine ⟨hAE, ?_⟩
  rw [dense_iff_inter_open]
  intro U₀ hU₀ hNe
  obtain ⟨⟨c₀, hc₀⟩, hc₀U⟩ := hNe
  have hU₀' : IsOpen ((Subtype.val : Ioi (0 : ℝ) → ℝ) '' U₀) :=
    (IsOpen.isOpenEmbedding_subtypeVal isOpen_Ioi).isOpenMap _ hU₀
  have hc₀' : c₀ ∈ ((Subtype.val : Ioi (0 : ℝ) → ℝ) '' U₀) := ⟨⟨c₀, hc₀⟩, hc₀U, rfl⟩
  obtain ⟨r, hr, hrSub⟩ := Metric.isOpen_iff.mp hU₀' c₀ hc₀'
  have hVolPos : (0 : ℝ≥0∞) < volume (Metric.ball c₀ r ∩ Ioi (0 : ℝ)) := by
    let a := max 0 (c₀ - r / 2)
    let b := c₀ + r / 2
    have hab : a < b := by
      dsimp [a, b]
      exact max_lt (by linarith [show 0 < c₀ from hc₀]) (by linarith)
    have hIooSub : Ioo a b ⊆ Metric.ball c₀ r ∩ Ioi (0 : ℝ) := by
      intro x hx
      refine ⟨?_, lt_of_le_of_lt (le_max_left _ _) hx.1⟩
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      have hx1 : c₀ - r / 2 < x := lt_of_le_of_lt (le_max_right _ _) hx.1
      have hx2 : x < c₀ + r / 2 := hx.2
      constructor <;> linarith
    exact (by simp [Real.volume_Ioo, sub_pos.mpr hab] :
      (0 : ℝ≥0∞) < volume (Ioo a b)).trans_le (measure_mono hIooSub)
  have hExists : ((Metric.ball c₀ r ∩ Ioi (0 : ℝ)) \ (A ∪ C)).Nonempty := by
    by_contra! hEmp
    have hSub : Metric.ball c₀ r ∩ Ioi (0 : ℝ) ⊆ A ∪ C := Set.sdiff_eq_empty.mp hEmp
    have hZero : volume (Metric.ball c₀ r ∩ Ioi (0 : ℝ)) = 0 := measure_mono_null hSub hNull
    exact hVolPos.ne' hZero
  obtain ⟨c, ⟨hcBall, hcPos⟩, hcNot⟩ := hExists
  refine ⟨⟨c, hcPos⟩, ?_, hGoodOfNotMem c hcPos hcNot⟩
  obtain ⟨x, hxU, hxVal⟩ := hrSub hcBall
  have hEq : (⟨c, hcPos⟩ : Ioi (0 : ℝ)) = x := Subtype.ext hxVal.symm
  rw [hEq]
  exact hxU

lemma lemma8_density_interval {U : Scalar} {L : ℝ} (hL : 0 < L) (hU : SmoothAxisRegular U)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) :
    ∃ c ∈ Ioo a b, IsPositiveRegularValue U L c := by
  have hDense := (lemma8_part_i_dense_regular_values (L := L) hL hU).2
  let U₀ : Set (Ioi (0 : ℝ)) := (Subtype.val : Ioi (0 : ℝ) → ℝ) ⁻¹' Ioo a b
  have hU₀ : IsOpen U₀ := isOpen_Ioo.preimage continuous_subtypeVal
  let mid : ℝ := (a + b) / 2
  have hMidIoo : mid ∈ Ioo a b := ⟨by dsimp [mid]; linarith, by dsimp [mid]; linarith⟩
  have hMidPos : 0 < mid := ha.trans_lt hMidIoo.1
  obtain ⟨⟨c, hcPos⟩, hcU, hcReg⟩ := hDense.inter_open_nonempty U₀ hU₀ ⟨⟨mid, hMidPos⟩, hMidIoo⟩
  exact ⟨c, hcU, hcReg⟩

/-- Lemma 8(ii) (`lem:cap`): Each positive regular level component has a unique stationary
point `arc.curve 0`, where a stationary arc crosses it transversely, and every backward orbit
started in the interior of the component converges to `arc.curve 0`. -/
theorem lemma8_part_ii_regular_level_arc {L c : ℝ} (hL : 0 < L)
    {U Ω Ψ : Scalar} (hU : SmoothAxisRegular U) (hΨ : SmoothAxisRegular Ψ)
    (hEq : CriticalEquationsOn U Ω Ψ {p | 0 < p.1 ∧ radiusSquared p < L ^ 2})
    (hOut : StrictlyOutward Ψ L) (hReg : IsPositiveRegularValue U L c)
    {p₁ : Plane} (hp₁ : p₁ ∈ areaHalfDiskInterior L) (hq₁ : angularMomentumSq U p₁ = c)
    (F : HalfDiskFlow Ψ L) :
    let q := angularMomentumSq U
    let a := levelFactor (drift₁ Ψ) (drift₂ Ψ) q
    ∃ arc : SmoothLevelArc U a L c p₁ ∞,
      arc.left < 0 ∧ 0 < arc.right ∧
      arc.curve 0 ∈ areaHalfDiskInterior L ∧
      physicalAreaDrift Ψ (arc.curve 0) = 0 ∧
      StationaryArcAt (physicalAreaDrift Ψ) (arc.curve 0) ∧
      (∀ p ∈ connectedComponentIn (diskLevel U L c) p₁,
        physicalAreaDrift Ψ p = 0 → p = arc.curve 0) ∧
      Tendsto (F.flow p₁) atBot (𝓝 (arc.curve 0)) := by
  intro q a
  have hSwirl : ∀ p ∈ areaHalfDiskInterior L, physicalTransport Ψ U (physical p) +
      (1 - 2 * second Ψ (physical p)) * U (physical p) = 0 :=
    fun p hp => (physical_equations_on_area_interior hEq hp).1
  obtain ⟨arc, hl, hr, hStat0, hUnique, hChart, _⟩ :=
    actual_euler_regular_arc_on_disk hL hReg.1 hU.1 hΨ.1 hSwirl hOut hReg.2.1 hReg.2.2 hp₁ hq₁
  have h0Mem : (0 : ℝ) ∈ Ioo arc.left arc.right := ⟨hl, hr⟩
  have h0Int : arc.curve 0 ∈ areaHalfDiskInterior L := arc.interior 0 h0Mem
  obtain ⟨e, O, hO, hpO, hOS, _, he0, heSymm, hStatChart⟩ := hChart
  have hStatAt : StationaryArcAt (physicalAreaDrift Ψ) (arc.curve 0) :=
    ⟨e, O, hO, hpO, fun p hp => (hOS hp).2, by rw [he0],
      by rw [he0]; exact heSymm.of_le (by decide), hStatChart⟩
  have hp₁Comp : p₁ ∈ connectedComponentIn (diskLevel U L c) p₁ :=
    mem_connectedComponentIn ⟨areaHalfDiskInterior_subset_areaHalfDisk hp₁, hq₁⟩
  have hp₁Img : p₁ ∈ arc.curve '' Icc arc.left arc.right := arc.image.symm ▸ hp₁Comp
  obtain ⟨t₁, ht₁Icc, ht₁Eq⟩ := hp₁Img
  have ht₁Ioo : t₁ ∈ Ioo arc.left arc.right := by
    have hNotEnd : ¬ (t₁ = arc.left ∨ t₁ = arc.right) := by
      intro hEnd
      obtain ⟨z, _, hzEq⟩ := (arc.curved_boundary t₁ ht₁Icc).mpr hEnd
      have hRad : diskRadiusSq p₁ = L ^ 2 := by
        rw [← ht₁Eq, hzEq]
        simp only [diskRadiusSq, curvedBoundary, halfWidth]
        ring
      exact hp₁.2.ne hRad
    exact ⟨lt_of_le_of_ne ht₁Icc.1 (fun h => hNotEnd (Or.inl h.symm)),
      lt_of_le_of_ne ht₁Icc.2 (fun h => hNotEnd (Or.inr h))⟩
  let Φ : ℝ → Plane := fun s => arc.curve (t₁ * Real.exp ((3 / 2 : ℝ) * s))
  have hSub : connectedComponentIn (diskLevel U L c) p₁ ⊆ diskLevel U L c :=
    connectedComponentIn_subset _ _
  have hPos (x : Plane) (hx : x ∈ diskLevel U L c) : 0 < x.1 := by
    by_contra! hn
    have h0 : x.1 = 0 := le_antisymm hn hx.1.1
    have hq0 : angularMomentumSq U x = c := hx.2
    simp [angularMomentumSq, h0] at hq0
    linarith [hReg.1]
  have hQ (x : Plane) (hx : 0 < x.1) : ContDiffAt ℝ ∞ q x :=
    angularMomentumSq_contDiffAt_off_axis hx hU.1.contDiffAt
  have hB (x : Plane) (hx : 0 < x.1) : ContDiffAt ℝ ∞ (physicalAreaDrift Ψ) x :=
    physicalAreaDrift_contDiffAt hx hΨ.1.contDiffAt
  have hTan (x : Plane) (hx : x ∈ areaHalfDiskInterior L) :
      drift₁ Ψ x * first q x + drift₂ Ψ x * second q x = 0 :=
    angular_momentum_conserved hx.1 (hU.1.differentiable (by simp) _)
      (hΨ.1.differentiable (by simp) _) (hSwirl x hx)
  have hDiv (x : Plane) (hx : x ∈ areaHalfDiskInterior L) :
      first (drift₁ Ψ) x + second (drift₂ Ψ) x = 3 / 2 :=
    area_divergence hx.1 (hΨ.1.contDiffAt.of_le (by decide))
  have hClosedTan (x : Plane) (hx : x ∈ diskLevel U L c) :
      drift₁ Ψ x * first q x + drift₂ Ψ x * second q x = 0 := by
    let G := fun y => drift₁ Ψ y * first q y + drift₂ Ψ y * second q y
    have hCl : x ∈ closure (areaHalfDiskInterior L) := off_axis_closure_disk_interior hx.1 (hPos x hx)
    have : (𝓝[areaHalfDiskInterior L] x).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hCl
    have hxQ : ContDiffAt ℝ 2 q x := (hQ x (hPos x hx)).of_le (by decide)
    have hG : ContinuousAt G x :=
      (((hB x (hPos x hx)).fst.continuousAt.mul (first_smooth hxQ).continuousAt)).add
        (((hB x (hPos x hx)).snd.continuousAt.mul (second_smooth hxQ).continuousAt))
    have hZero : G =ᶠ[𝓝[areaHalfDiskInterior L] x] fun _ => (0 : ℝ) :=
      (eventually_mem_nhdsWithin (s := areaHalfDiskInterior L)).mono hTan
    exact tendsto_nhds_unique hG.continuousWithinAt (tendsto_const_nhds.congr' hZero.symm)
  have hBranchMem : ∀ s ≤ (0 : ℝ), t₁ * Real.exp ((3 / 2 : ℝ) * s) ∈ Ioo arc.left arc.right := by
    intro s hs
    have hExpPos : 0 < Real.exp ((3 / 2 : ℝ) * s) := Real.exp_pos _
    have hExpLe : Real.exp ((3 / 2 : ℝ) * s) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    rcases le_total t₁ 0 with htNeg | htPos
    · constructor
      · nlinarith [ht₁Ioo.1]
      · nlinarith [hr]
    · constructor
      · nlinarith [hl]
      · nlinarith [ht₁Ioo.2]
  have hΦDeriv : ∀ s ≤ (0 : ℝ), HasDerivAt Φ (physicalAreaDrift Ψ (Φ s)) s := by
    intro s hs
    let t := t₁ * Real.exp ((3 / 2 : ℝ) * s)
    have htIoo : t ∈ Ioo arc.left arc.right := hBranchMem s hs
    have htMem : arc.curve t ∈ connectedComponentIn (diskLevel U L c) p₁ := by
      rw [← arc.image]
      exact mem_image_of_mem _ (Ioo_subset_Icc_self htIoo)
    have htDisk : arc.curve t ∈ diskLevel U L c := hSub htMem
    have hA : ContDiffAt ℝ ∞ a (arc.curve t) :=
      smooth_factor (hQ _ (hPos _ htDisk)) (hB _ (hPos _ htDisk)).fst (hB _ (hPos _ htDisk)).snd
        (regular_gradient_square_ne_zero (hReg.2.1 _ htDisk))
    have hAId : fderiv ℝ a (arc.curve t) (-second q (arc.curve t), first q (arc.curve t)) = 3 / 2 := by
      have h := factor_determinant_up_to_curved_boundary htDisk.1 (hPos _ htDisk)
        (fun y _ hp => hQ y hp) (fun y _ hp => (hB y hp).fst) (fun y _ hp => (hB y hp).snd)
        hTan hDiv (regular_gradient_square_ne_zero (hReg.2.1 _ htDisk))
      rw [apply_planar_functional]
      change (-second q _) * first a _ + first q _ * second a _ = _
      change first q _ * second a _ - second q _ * first a _ = _ at h
      linarith
    exact regular_arc_branch_derivative (by simp) arc htIoo
      ((hQ _ (hPos _ htDisk)).differentiableAt (by simp))
      (hA.differentiableAt (by simp)) (hClosedTan _ htDisk) (hReg.2.1 _ htDisk) hAId
  have hFlowEq : ∀ u ≥ (0 : ℝ), F.flow p₁ (-u) = Φ (-u) := by
    intro u hu
    let γ₁ : ℝ → Plane := fun s => F.flow p₁ (-s)
    let γ₂ : ℝ → Plane := fun s => Φ (-s)
    have hD₁ : ∀ s ∈ Ico (0 : ℝ) u, HasDerivAt γ₁ (-F.field (γ₁ s)) s := by
      intro s _
      have h := (F.ode p₁ (-s)).scomp s (hasDerivAt_id s).neg
      exact h.congr_deriv (by simp [γ₁])
    have hD₂ : ∀ s ∈ Ico (0 : ℝ) u, HasDerivAt γ₂ (-F.field (γ₂ s)) s := by
      intro s hs
      have hsNonpos : -s ≤ 0 := neg_nonpos.mpr hs.1
      have hMem : γ₂ s ∈ areaHalfDiskInterior L := arc.interior _ (hBranchMem (-s) hsNonpos)
      have h := (hΦDeriv (-s) hsNonpos).scomp s (hasDerivAt_id s).neg
      refine h.congr_deriv ?_
      rw [F.agrees_on_interior hMem]
      simp [γ₂]
    have hDist := dist_le_of_trajectories_ODE (a := 0) (b := u) (v := fun _ => -F.field)
      (fun _ => F.lipschitz.neg)
      (fun s _ => ((F.ode p₁ (-s)).scomp s (hasDerivAt_id s).neg).continuousAt.continuousWithinAt)
      (fun s hs => (hD₁ s hs).hasDerivWithinAt)
      (fun s hs => by
        rcases eq_or_lt_of_le hs.2 with rfl | hsLt
        · exact ((hΦDeriv (-s) (neg_nonpos.mpr hs.1)).scomp s (hasDerivAt_id s).neg).continuousAt.continuousWithinAt
        · exact (hD₂ s ⟨hs.1, hsLt⟩).continuousAt.continuousWithinAt)
      (fun s hs => (hD₂ s hs).hasDerivWithinAt)
      (δ := 0) (by simp [γ₂, F.at_zero, Φ, ht₁Eq]) u ⟨hu, le_rfl⟩
    exact dist_le_zero.mp (by simpa only [Function.comp_apply, γ₁, γ₂, zero_mul] using hDist)
  have hLimPhi : Tendsto Φ atBot (𝓝 (arc.curve 0)) :=
    regular_arc_branch_tends_to_foot arc hl hr t₁
  have hEv : F.flow p₁ =ᶠ[atBot] Φ := by
    filter_upwards [eventually_le_atBot (0 : ℝ)] with s hs
    have hu : 0 ≤ -s := neg_nonneg.mpr hs
    simpa only [neg_neg] using hFlowEq (-s) hu
  exact ⟨arc, hl, hr, h0Int, hStat0, hStatAt, hUnique, hLimPhi.congr' hEv.symm⟩

/-! ## Lemma 9 (`lem:lyapunov`): Smooth Lyapunov function on `D` -/

private def segInt (f : Plane → Plane) (a b : Plane) : ℝ :=
  ∫ t in (0 : ℝ)..1, (f (a + t • (b - a))).1 * (b - a).1 + (f (a + t • (b - a))).2 * (b - a).2

private lemma segInt_swap (f : Plane → Plane) (a b : Plane) :
    segInt f b a = -segInt f a b := by
  unfold segInt
  have hSub : ∀ t : ℝ, b + t • (a - b) = a + (1 - t) • (b - a) := fun t => by
    ext <;> simp <;> ring
  have hDot : ∀ t : ℝ,
      (f (b + t • (a - b))).1 * (a - b).1 + (f (b + t • (a - b))).2 * (a - b).2 =
      -((f (a + (1 - t) • (b - a))).1 * (b - a).1 + (f (a + (1 - t) • (b - a))).2 * (b - a).2) := by
    intro t
    rw [hSub t]
    simp only [Prod.fst_sub, Prod.snd_sub]
    ring
  simp_rw [hDot, intervalIntegral.integral_neg]
  rw [intervalIntegral.integral_comp_sub_left
    (fun s => (f (a + s • (b - a))).1 * (b - a).1 + (f (a + s • (b - a))).2 * (b - a).2) 1]
  simp

private lemma segInt_add_of_zero_triangle {f : Plane → Plane} {a b c : Plane}
    (hTri : segInt f a b + segInt f b c - segInt f a c = 0) :
    segInt f a c - segInt f a b = segInt f b c := by
  linarith

private lemma first_eq_fderiv {u : Scalar} {p : Plane} (hu : DifferentiableAt ℝ u p) :
    first u p = fderiv ℝ u p (1, 0) := by
  have h1 : HasDerivAt (fun x : ℝ => u (x, p.2)) (fderiv ℝ u p (1, 0)) p.1 := by
    have hp : HasDerivAt (fun x : ℝ => (x, p.2)) (1, 0) p.1 := by
      simpa using (hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2)
    exact hu.hasFDerivAt.comp_hasDerivAt p.1 hp
  exact (hasDerivAt_first hu).unique h1

private lemma second_eq_fderiv {u : Scalar} {p : Plane} (hu : DifferentiableAt ℝ u p) :
    second u p = fderiv ℝ u p (0, 1) := by
  have h1 : HasDerivAt (fun z : ℝ => u (p.1, z)) (fderiv ℝ u p (0, 1)) p.2 := by
    have hp : HasDerivAt (fun z : ℝ => (p.1, z)) (0, 1) p.2 := by
      simpa using (hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2)
    exact hu.hasFDerivAt.comp_hasDerivAt p.2 hp
  exact (hasDerivAt_second hu).unique h1

private lemma green_triangle_bound {D : Set Plane} (hDConv : Convex ℝ D)
    {fN : Plane → Plane} {dfN : Plane → Plane →L[ℝ] Plane}
    (hfNDiff : ∀ x ∈ D, HasFDerivAt fN (dfN x) x) (hdfNCont : ContinuousOn dfN D)
    {curlBound : ℝ} (_hCurlNonneg : 0 ≤ curlBound)
    (hCurlBound : ∀ x ∈ D, |(dfN x (1, 0)).2 - (dfN x (0, 1)).1| ≤ curlBound)
    {v₀ v₁ v₂ : Plane} (hv₀ : v₀ ∈ D) (hv₁ : v₁ ∈ D) (hv₂ : v₂ ∈ D) :
    |segInt fN v₀ v₁ + segInt fN v₁ v₂ - segInt fN v₀ v₂| ≤
      |(v₁ - v₀).1 * (v₂ - v₀).2 - (v₁ - v₀).2 * (v₂ - v₀).1| * curlBound := by
  let p : ℝ → ℝ → Plane := fun s u => (1 - s) • (v₀ + u • (v₂ - v₀)) + s • v₁
  have hpMem : ∀ s ∈ Icc (0 : ℝ) 1, ∀ u ∈ Icc (0 : ℝ) 1, p s u ∈ D := by
    intro s hs u hu
    have hMid : v₀ + u • (v₂ - v₀) ∈ D := by
      have hEq : v₀ + u • (v₂ - v₀) = (1 - u) • v₀ + u • v₂ := by ext <;> simp <;> ring
      rw [hEq]
      exact hDConv hv₀ hv₂ (sub_nonneg.mpr hu.2) hu.1 (by ring)
    exact hDConv hMid hv₁ (sub_nonneg.mpr hs.2) hs.1 (by ring)
  let detV : ℝ := |(v₁ - v₀).1 * (v₂ - v₀).2 - (v₁ - v₀).2 * (v₂ - v₀).1|
  let ps : ℝ → ℝ → Plane := fun s u => v₁ - (v₀ + u • (v₂ - v₀))
  let pu : ℝ → ℝ → Plane := fun s u => (1 - s) • (v₂ - v₀)
  let A : ℝ → ℝ → ℝ := fun s u => (fN (p s u)).1 * (ps s u).1 + (fN (p s u)).2 * (ps s u).2
  let B : ℝ → ℝ → ℝ := fun s u => (fN (p s u)).1 * (pu s u).1 + (fN (p s u)).2 * (pu s u).2
  let Au : ℝ → ℝ → ℝ := fun s u =>
    (dfN (p s u) (pu s u)).1 * (ps s u).1 + (dfN (p s u) (pu s u)).2 * (ps s u).2 -
      ((fN (p s u)).1 * (v₂ - v₀).1 + (fN (p s u)).2 * (v₂ - v₀).2)
  let Bs : ℝ → ℝ → ℝ := fun s u =>
    (dfN (p s u) (ps s u)).1 * (pu s u).1 + (dfN (p s u) (ps s u)).2 * (pu s u).2 -
      ((fN (p s u)).1 * (v₂ - v₀).1 + (fN (p s u)).2 * (v₂ - v₀).2)
  have hp_deriv_u : ∀ s u, HasDerivAt (p s) (pu s u) u := fun s u => by
    have h1 : p s = fun u' => (1 - s) • v₀ + ((1 - s) * u') • (v₂ - v₀) + s • v₁ := by
      funext u'
      ext <;> simp [p] <;> ring
    rw [h1]
    have hU : HasDerivAt (fun u' => ((1 - s) * u') • (v₂ - v₀)) ((1 - s) • (v₂ - v₀)) u := by
      simpa using ((hasDerivAt_id u).const_mul (1 - s)).smul_const (v₂ - v₀)
    simpa [pu] using ((hasDerivAt_const u ((1 - s) • v₀)).add hU).add_const (s • v₁)
  have hp_deriv_s : ∀ s u, HasDerivAt (fun s' => p s' u) (ps s u) s := fun s u => by
    have hS1 : HasDerivAt (fun s' => (1 - s') • (v₀ + u • (v₂ - v₀)))
        ((0 - 1 : ℝ) • (v₀ + u • (v₂ - v₀))) s :=
      ((hasDerivAt_const s (1 : ℝ)).sub (hasDerivAt_id s)).smul_const (v₀ + u • (v₂ - v₀))
    have hS2 : HasDerivAt (fun s' => s' • v₁) ((1 : ℝ) • v₁) s :=
      (hasDerivAt_id s).smul_const v₁
    exact (hS1.add hS2).congr_deriv (by ext <;> simp [ps] <;> ring)
  have hADeriv : ∀ s ∈ Icc (0 : ℝ) 1, ∀ u ∈ Icc (0 : ℝ) 1,
      HasDerivAt (A s) (Au s u) u := fun s hs u hu => by
    have hF : HasDerivAt (fun u' => fN (p s u')) (dfN (p s u) (pu s u)) u :=
      (hfNDiff (p s u) (hpMem s hs u hu)).comp_hasDerivAt u (hp_deriv_u s u)
    have hPs : HasDerivAt (ps s) (-(v₂ - v₀)) u := by
      have h' := (hasDerivAt_const u v₁).sub
        ((hasDerivAt_const u v₀).add ((hasDerivAt_id u).smul_const (v₂ - v₀)))
      exact h'.congr_deriv (by rw [zero_add, one_smul, zero_sub])
    have h1 := (hasFDerivAt_fst.comp_hasDerivAt u hF).mul (hasFDerivAt_fst.comp_hasDerivAt u hPs)
    have h2 := (hasFDerivAt_snd.comp_hasDerivAt u hF).mul (hasFDerivAt_snd.comp_hasDerivAt u hPs)
    exact (h1.add h2).congr_deriv (by dsimp [Au]; ring)
  have hBDeriv : ∀ s ∈ Icc (0 : ℝ) 1, ∀ u ∈ Icc (0 : ℝ) 1,
      HasDerivAt (fun s' => B s' u) (Bs s u) s := fun s hs u hu => by
    have hF : HasDerivAt (fun s' => fN (p s' u)) (dfN (p s u) (ps s u)) s :=
      (hfNDiff (p s u) (hpMem s hs u hu)).comp_hasDerivAt s (hp_deriv_s s u)
    have hPu : HasDerivAt (fun s' => pu s' u) (-(v₂ - v₀)) s := by
      have h' := ((hasDerivAt_const s (1 : ℝ)).sub (hasDerivAt_id s)).smul_const (v₂ - v₀)
      exact h'.congr_deriv (by rw [zero_sub, neg_one_smul])
    have h1 := (hasFDerivAt_fst.comp_hasDerivAt s hF).mul (hasFDerivAt_fst.comp_hasDerivAt s hPu)
    have h2 := (hasFDerivAt_snd.comp_hasDerivAt s hF).mul (hasFDerivAt_snd.comp_hasDerivAt s hPu)
    exact (h1.add h2).congr_deriv (by dsimp [Bs]; ring)
  have hpCont : Continuous (fun q : ℝ × ℝ => p q.1 q.2) :=
    ((continuous_const.sub continuous_fst).smul
      (continuous_const.add (continuous_snd.smul continuous_const))).add
      (continuous_fst.smul continuous_const)
  have hdfN_on_sq : ContinuousOn (fun q : ℝ × ℝ => dfN (p q.1 q.2)) (Icc 0 1 ×ˢ Icc 0 1) :=
    hdfNCont.comp hpCont.continuousOn (fun q hq => hpMem q.1 hq.1 q.2 hq.2)
  have hfN_on_sq : ContinuousOn (fun q : ℝ × ℝ => fN (p q.1 q.2)) (Icc 0 1 ×ˢ Icc 0 1) := by
    have hfNCont : ContinuousOn fN D := fun x hx => ((hfNDiff x hx).continuousAt).continuousWithinAt
    exact hfNCont.comp hpCont.continuousOn (fun q hq => hpMem q.1 hq.1 q.2 hq.2)
  have hAuCont : ContinuousOn (fun q : ℝ × ℝ => Au q.1 q.2) (Icc 0 1 ×ˢ Icc 0 1) := by
    have hpsCont : Continuous (fun q : ℝ × ℝ => ps q.1 q.2) :=
      continuous_const.sub (continuous_const.add (continuous_snd.smul continuous_const))
    have hpuCont : Continuous (fun q : ℝ × ℝ => pu q.1 q.2) :=
      (continuous_const.sub continuous_fst).smul continuous_const
    have hdfpu : ContinuousOn (fun q : ℝ × ℝ => dfN (p q.1 q.2) (pu q.1 q.2)) (Icc 0 1 ×ˢ Icc 0 1) :=
      hdfN_on_sq.clm_apply hpuCont.continuousOn
    exact (((continuous_fst.comp_continuousOn hdfpu).mul (continuous_fst.comp hpsCont).continuousOn).add
      ((continuous_snd.comp_continuousOn hdfpu).mul (continuous_snd.comp hpsCont).continuousOn)).sub
      (((continuous_fst.comp_continuousOn hfN_on_sq).mul continuousOn_const).add
        ((continuous_snd.comp_continuousOn hfN_on_sq).mul continuousOn_const))
  have hBsCont : ContinuousOn (fun q : ℝ × ℝ => Bs q.1 q.2) (Icc 0 1 ×ˢ Icc 0 1) := by
    have hpsCont : Continuous (fun q : ℝ × ℝ => ps q.1 q.2) :=
      continuous_const.sub (continuous_const.add (continuous_snd.smul continuous_const))
    have hpuCont : Continuous (fun q : ℝ × ℝ => pu q.1 q.2) :=
      (continuous_const.sub continuous_fst).smul continuous_const
    have hdfps : ContinuousOn (fun q : ℝ × ℝ => dfN (p q.1 q.2) (ps q.1 q.2)) (Icc 0 1 ×ˢ Icc 0 1) :=
      hdfN_on_sq.clm_apply hpsCont.continuousOn
    exact (((continuous_fst.comp_continuousOn hdfps).mul (continuous_fst.comp hpuCont).continuousOn).add
      ((continuous_snd.comp_continuousOn hdfps).mul (continuous_snd.comp hpuCont).continuousOn)).sub
      (((continuous_fst.comp_continuousOn hfN_on_sq).mul continuousOn_const).add
        ((continuous_snd.comp_continuousOn hfN_on_sq).mul continuousOn_const))
  have hDiffPt : ∀ s ∈ Icc (0 : ℝ) 1, ∀ u ∈ Icc (0 : ℝ) 1,
      Bs s u - Au s u = (1 - s) * ((v₁ - v₀).1 * (v₂ - v₀).2 - (v₁ - v₀).2 * (v₂ - v₀).1) *
        ((dfN (p s u) (1, 0)).2 - (dfN (p s u) (0, 1)).1) := by
    intro s _ u _
    let df := dfN (p s u)
    have hDecompS : ps s u = (ps s u).1 • ((1 : ℝ), 0) + (ps s u).2 • (0, (1 : ℝ)) := by ext <;> simp
    have hDecompU : pu s u = (pu s u).1 • ((1 : ℝ), 0) + (pu s u).2 • (0, (1 : ℝ)) := by ext <;> simp
    have hdfS : df (ps s u) = (ps s u).1 • df (1, 0) + (ps s u).2 • df (0, 1) := by
      conv_lhs => rw [hDecompS]
      rw [map_add, map_smul, map_smul]
    have hdfU : df (pu s u) = (pu s u).1 • df (1, 0) + (pu s u).2 • df (0, 1) := by
      conv_lhs => rw [hDecompU]
      rw [map_add, map_smul, map_smul]
    have hDet : (ps s u).1 * (pu s u).2 - (ps s u).2 * (pu s u).1 =
        (1 - s) * ((v₁ - v₀).1 * (v₂ - v₀).2 - (v₁ - v₀).2 * (v₂ - v₀).1) := by
      dsimp only [ps, pu]
      simp only [Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add,
        Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      ring
    rw [← hDet]
    dsimp [Bs, Au]
    change (df (ps s u)).1 * (pu s u).1 + (df (ps s u)).2 * (pu s u).2 -
        ((fN (p s u)).1 * (v₂ - v₀).1 + (fN (p s u)).2 * (v₂ - v₀).2) -
        ((df (pu s u)).1 * (ps s u).1 + (df (pu s u)).2 * (ps s u).2 -
        ((fN (p s u)).1 * (v₂ - v₀).1 + (fN (p s u)).2 * (v₂ - v₀).2)) = _
    rw [hdfS, hdfU]
    simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    ring
  let μ1 : Measure ℝ := volume.restrict (Ioc (0 : ℝ) 1)
  have hSubSq : Ioc (0 : ℝ) 1 ×ˢ Ioc (0 : ℝ) 1 ⊆ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 :=
    Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self
  have hBsInt : Integrable (fun q : ℝ × ℝ => Bs q.1 q.2) (μ1.prod μ1) := by
    rw [MeasureTheory.Measure.prod_restrict]
    exact ((hBsCont.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set hSubSq).integrable
  have hAuInt : Integrable (fun q : ℝ × ℝ => Au q.1 q.2) (μ1.prod μ1) := by
    rw [MeasureTheory.Measure.prod_restrict]
    exact ((hAuCont.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set hSubSq).integrable
  have hSwap : (∫ s in (0 : ℝ)..1, ∫ u in (0 : ℝ)..1, Bs s u) =
      ∫ u in (0 : ℝ)..1, ∫ s in (0 : ℝ)..1, Bs s u := by
    simp only [intervalIntegral.integral_of_le (zero_le_one' ℝ)]
    exact MeasureTheory.integral_integral_swap hBsInt
  have hFTC_A : (∫ s in (0 : ℝ)..1, ∫ u in (0 : ℝ)..1, Au s u) =
      -(segInt fN v₀ v₁ + segInt fN v₁ v₂) := by
    have hInner : ∀ s ∈ Icc (0 : ℝ) 1, (∫ u in (0 : ℝ)..1, Au s u) = A s 1 - A s 0 := fun s hs =>
      intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun u hu => hADeriv s hs u (by simpa [uIcc_of_le zero_le_one] using hu))
        ((hAuCont.comp (continuous_const.prodMk continuous_id : Continuous (fun u => (s, u))).continuousOn
          (fun u hu => ⟨hs, by simpa [uIcc_of_le zero_le_one] using hu⟩)).intervalIntegrable_of_Icc zero_le_one)
    have hInt1 : (∫ s in (0 : ℝ)..1, A s 0) = segInt fN v₀ v₁ := by
      unfold segInt
      refine intervalIntegral.integral_congr fun s _ => ?_
      have hp0 : p s 0 = v₀ + s • (v₁ - v₀) := by ext <;> simp [p] <;> ring
      have hps0 : ps s 0 = v₁ - v₀ := by ext <;> simp [ps]
      dsimp only [A]
      rw [hp0, hps0]
    have hInt2 : (∫ s in (0 : ℝ)..1, A s 1) = -segInt fN v₁ v₂ := by
      rw [← segInt_swap fN v₁ v₂]
      unfold segInt
      refine intervalIntegral.integral_congr fun s _ => ?_
      have hp1 : p s 1 = v₂ + s • (v₁ - v₂) := by ext <;> simp [p] <;> ring
      have hps1 : ps s 1 = v₁ - v₂ := by ext <;> simp [ps]
      dsimp only [A]
      rw [hp1, hps1]
    have hACont : ∀ u ∈ Icc (0 : ℝ) 1, ContinuousOn (fun s => A s u) (Icc 0 1) := fun u hu => by
      have hpsCont : Continuous (fun s => ps s u) := continuous_const
      have hMap : ContinuousOn (fun s : ℝ => (s, u)) (Icc 0 1) :=
        (continuous_id.prodMk continuous_const).continuousOn
      have hfN_s : ContinuousOn (fun s : ℝ => fN (p s u)) (Icc 0 1) :=
        ContinuousOn.comp (f := fun s : ℝ => (s, u)) hfN_on_sq hMap (fun s hs => ⟨hs, hu⟩)
      exact ((continuous_fst.comp_continuousOn hfN_s).mul (continuous_fst.comp hpsCont).continuousOn).add
        ((continuous_snd.comp_continuousOn hfN_s).mul (continuous_snd.comp hpsCont).continuousOn)
    rw [intervalIntegral.integral_congr fun s hs => hInner s (by simpa [uIcc_of_le zero_le_one] using hs)]
    rw [intervalIntegral.integral_sub
      ((hACont 1 (right_mem_Icc.mpr zero_le_one)).intervalIntegrable_of_Icc zero_le_one)
      ((hACont 0 (left_mem_Icc.mpr zero_le_one)).intervalIntegrable_of_Icc zero_le_one)]
    rw [hInt2, hInt1]
    ring
  have hFTC_B : (∫ u in (0 : ℝ)..1, ∫ s in (0 : ℝ)..1, Bs s u) = -segInt fN v₀ v₂ := by
    have hInner : ∀ u ∈ Icc (0 : ℝ) 1, (∫ s in (0 : ℝ)..1, Bs s u) = B 1 u - B 0 u := fun u hu =>
      intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun s hs => hBDeriv s (by simpa [uIcc_of_le zero_le_one] using hs) u hu)
        ((hBsCont.comp (continuous_id.prodMk continuous_const : Continuous (fun s => (s, u))).continuousOn
          (fun s hs => ⟨by simpa [uIcc_of_le zero_le_one] using hs, hu⟩)).intervalIntegrable_of_Icc zero_le_one)
    have hB1 : ∀ u, B 1 u = 0 := fun u => by simp [B, pu]
    have hInt0 : (∫ u in (0 : ℝ)..1, B 0 u) = segInt fN v₀ v₂ := by
      unfold segInt
      refine intervalIntegral.integral_congr fun u _ => ?_
      have hp0 : p 0 u = v₀ + u • (v₂ - v₀) := by ext <;> simp [p]
      have hpu0 : pu 0 u = v₂ - v₀ := by ext <;> simp [pu]
      dsimp only [B]
      rw [hp0, hpu0]
    rw [intervalIntegral.integral_congr fun u hu => hInner u (by simpa [uIcc_of_le zero_le_one] using hu)]
    simp_rw [hB1, zero_sub, intervalIntegral.integral_neg, hInt0]
  have hDiffInt : segInt fN v₀ v₁ + segInt fN v₁ v₂ - segInt fN v₀ v₂ =
      ∫ s in (0 : ℝ)..1, ∫ u in (0 : ℝ)..1, (Bs s u - Au s u) := by
    have hSub : (∫ s in (0 : ℝ)..1, ∫ u in (0 : ℝ)..1, (Bs s u - Au s u)) =
        (∫ s in (0 : ℝ)..1, ∫ u in (0 : ℝ)..1, Bs s u) -
        (∫ s in (0 : ℝ)..1, ∫ u in (0 : ℝ)..1, Au s u) := by
      rw [← intervalIntegral.integral_sub]
      · refine intervalIntegral.integral_congr fun s hs => ?_
        have hs' : s ∈ Icc (0 : ℝ) 1 := by simpa [uIcc_of_le zero_le_one] using hs
        exact intervalIntegral.integral_sub
          ((hBsCont.comp (continuous_const.prodMk continuous_id).continuousOn
            (fun u hu => ⟨hs', hu⟩)).intervalIntegrable_of_Icc zero_le_one)
          ((hAuCont.comp (continuous_const.prodMk continuous_id).continuousOn
            (fun u hu => ⟨hs', hu⟩)).intervalIntegrable_of_Icc zero_le_one)
      · exact (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr
          (by simp_rw [intervalIntegral.integral_of_le zero_le_one]; exact hBsInt.integral_prod_left)
      · exact (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr
          (by simp_rw [intervalIntegral.integral_of_le zero_le_one]; exact hAuInt.integral_prod_left)
    rw [hSub, hSwap, hFTC_B, hFTC_A]
    ring
  rw [hDiffInt]
  have hOuter : ‖∫ s in (0 : ℝ)..1, ∫ u in (0 : ℝ)..1, (Bs s u - Au s u)‖ ≤
      ∫ _ in (0 : ℝ)..1, (detV * curlBound) := by
    refine intervalIntegral.norm_integral_le_of_norm_le zero_le_one (ae_of_all _ fun s hs => ?_)
      intervalIntegrable_const
    have hs' : s ∈ Icc (0 : ℝ) 1 := ⟨hs.1.le, hs.2⟩
    have hInnerPt : ∀ u ∈ Ioc (0 : ℝ) 1, ‖Bs s u - Au s u‖ ≤ detV * curlBound := by
      intro u hu
      have hu' : u ∈ Icc (0 : ℝ) 1 := ⟨hu.1.le, hu.2⟩
      rw [Real.norm_eq_abs, hDiffPt s hs' u hu']
      have h1s : |1 - s| ≤ 1 := by rw [abs_of_nonneg (sub_nonneg.mpr hs'.2)]; linarith [hs'.1]
      have hC := hCurlBound (p s u) (hpMem s hs' u hu')
      calc
        |(1 - s) * ((v₁ - v₀).1 * (v₂ - v₀).2 - (v₁ - v₀).2 * (v₂ - v₀).1) *
            ((dfN (p s u) (1, 0)).2 - (dfN (p s u) (0, 1)).1)|
            = |1 - s| * detV * |(dfN (p s u) (1, 0)).2 - (dfN (p s u) (0, 1)).1| := by
              simp only [abs_mul, detV]
        _ ≤ 1 * detV * curlBound := by gcongr
        _ = detV * curlBound := by rw [one_mul]
    exact (intervalIntegral.norm_integral_le_of_norm_le zero_le_one (ae_of_all _ hInnerPt)
      (intervalIntegrable_const (c := detV * curlBound))).trans_eq
      (by rw [intervalIntegral.integral_const, sub_zero, one_smul])
  have hOuterAbs : |∫ s in (0 : ℝ)..1, ∫ u in (0 : ℝ)..1, (Bs s u - Au s u)| ≤
      ∫ _ in (0 : ℝ)..1, (detV * curlBound) := by
    simpa only [Real.norm_eq_abs] using hOuter
  exact hOuterAbs.trans_eq (by rw [intervalIntegral.integral_const, sub_zero, one_smul])

private lemma continuousOn_prod_subtype {α β γ : Type*} [TopologicalSpace α] [TopologicalSpace β]
    [TopologicalSpace γ] {D B : Set α} {I : Set β} (hBD : B ⊆ D) {F : α → β → γ}
    (hF : Continuous (fun p : (↥D) × β => F p.1.1 p.2)) :
    ContinuousOn (fun q : α × β => F q.1 q.2) (B ×ˢ I) := by
  rw [continuousOn_iff_continuous_domRestrict]
  exact hF.comp (((continuous_fst.comp continuous_subtypeVal).subtype_mk (fun q => hBD q.2.1)).prodMk
    (continuous_snd.comp continuous_subtypeVal))

set_option maxHeartbeats 800000 in
/-- Lemma 9 (`lem:lyapunov`): There exists `H ∈ C¹(D)` on `D = areaHalfDiskInterior L` such that
`G · ∇H = |G|^2` on `D` and `∇H = 0` at every stationary point of `G` in `D`. -/
theorem lemma9_lyapunov_function {Ψ : Scalar} {L : ℝ} (hL : 0 < L)
    (hΨ : SmoothAxisRegular Ψ) (F : HalfDiskFlow Ψ L) :
    ∃ H : Plane → ℝ,
      ContDiffOn ℝ 1 H (areaHalfDiskInterior L) ∧
      (∀ x ∈ areaHalfDiskInterior L,
        fderiv ℝ H x (physicalAreaDrift Ψ x) =
          (physicalAreaDrift Ψ x).1 ^ 2 + (physicalAreaDrift Ψ x).2 ^ 2) ∧
      (∀ x ∈ areaHalfDiskInterior L,
        physicalAreaDrift Ψ x = 0 → fderiv ℝ H x = 0) := by
  let D : Set Plane := areaHalfDiskInterior L
  let G : Plane → Plane := physicalAreaDrift Ψ
  have hDOpen : IsOpen D := ActualHalfDiskEnergy.interior_open L
  have hDConv : Convex ℝ D := convex_areaHalfDiskInterior L
  have hGDiff : ∀ x ∈ D, ContDiffAt ℝ (2 : ℕ) G x := fun x hx =>
    (physicalAreaDrift_contDiffAt hx.1 hΨ.1.contDiffAt).of_le (by decide)
  -- Curl scalar `c = ∂_y F₁_field₂ - ∂_z F_field₁` defined globally continuously via `F.field`
  let c : Plane → ℝ := fun p =>
    fderiv ℝ (fun q => (F.field q).2) p (1, 0) - fderiv ℝ (fun q => (F.field q).1) p (0, 1)
  have hcCont : Continuous c := by
    have hDF : Continuous (fun p => fderiv ℝ F.field p) := F.smooth.continuous_fderiv one_ne_zero
    have h1 : Continuous (fun p => fderiv ℝ (fun q => (F.field q).2) p (1, 0)) := by
      have hEq : (fun p => fderiv ℝ (fun q => (F.field q).2) p (1, 0)) =
          fun p => (fderiv ℝ F.field p (1, 0)).2 := by
        funext p
        exact ((hasFDerivAt_snd.comp p (F.smooth.differentiable one_ne_zero p).hasFDerivAt).fderiv
          ▸ rfl)
      rw [hEq]
      exact continuous_snd.comp (hDF.clm_apply continuous_const)
    have h2 : Continuous (fun p => fderiv ℝ (fun q => (F.field q).1) p (0, 1)) := by
      have hEq : (fun p => fderiv ℝ (fun q => (F.field q).1) p (0, 1)) =
          fun p => (fderiv ℝ F.field p (0, 1)).1 := by
        funext p
        exact ((hasFDerivAt_fst.comp p (F.smooth.differentiable one_ne_zero p).hasFDerivAt).fderiv
          ▸ rfl)
      rw [hEq]
      exact continuous_fst.comp (hDF.clm_apply continuous_const)
    exact h1.sub h2
  let x₀ : Plane := (L ^ 2 / 4, 0)
  have hx₀D : x₀ ∈ D := ⟨by positivity, by change 2 * (L ^ 2 / 4) + (0 : ℝ) ^ 2 < L ^ 2; nlinarith [sq_pos_of_pos hL]⟩
  have hx₀Half : x₀ ∈ areaHalfDisk L := areaHalfDiskInterior_subset_areaHalfDisk hx₀D
  obtain ⟨pMax, _, hpMax⟩ := (halfDisk_isCompact L).exists_isMaxOn ⟨x₀, hx₀Half⟩ hcCont.norm.continuousOn
  let M_c : ℝ := ‖c pMax‖ + 1
  have hMcPos : 0 < M_c := by positivity
  have hcBound : ∀ x ∈ D, ∀ t ≥ 0, |c (F.flow x (-t))| ≤ M_c := by
    intro x hx t ht
    have hMem := areaHalfDiskInterior_subset_areaHalfDisk (F.backward_mem x hx t ht)
    exact (hpMax hMem).trans (by linarith)
  have hcOnD : ContDiffOn ℝ (1 : ℕ) c D := by
    intro x hx
    let c₀ : Plane → ℝ := fun p =>
      fderiv ℝ (fun q => (G q).2) p (1, 0) - fderiv ℝ (fun q => (G q).1) p (0, 1)
    have hc₀At : ContDiffAt ℝ (1 : ℕ) c₀ x := by
      have hG : ContDiffAt ℝ (2 : ℕ) G x := hGDiff x hx
      have hSnd : ContDiffAt ℝ (2 : ℕ) (fun p => (G p).2) x := contDiffAt_snd.comp x hG
      have hFst : ContDiffAt ℝ (2 : ℕ) (fun p => (G p).1) x := contDiffAt_fst.comp x hG
      have h1 : ContDiffAt ℝ (1 : ℕ) (fun p => fderiv ℝ (fun q => (G q).2) p (1, 0)) x :=
        (hSnd.fderiv_right (by norm_num)).clm_apply contDiffAt_const
      have h2 : ContDiffAt ℝ (1 : ℕ) (fun p => fderiv ℝ (fun q => (G q).1) p (0, 1)) x :=
        (hFst.fderiv_right (by norm_num)).clm_apply contDiffAt_const
      exact h1.sub h2
    have hGerm : c =ᶠ[𝓝 x] c₀ := by
      filter_upwards [(F.germ_on_interior x hx).eventuallyEq_nhds] with y hy
      dsimp [c, c₀]
      have hy1 : (fun q => (F.field q).1) =ᶠ[𝓝 y] (fun q => (G q).1) :=
        hy.fun_comp Prod.fst
      have hy2 : (fun q => (F.field q).2) =ᶠ[𝓝 y] (fun q => (G q).2) :=
        hy.fun_comp Prod.snd
      rw [hy2.fderiv_eq, hy1.fderiv_eq]
    exact (hc₀At.congr_of_eventuallyEq hGerm).contDiffWithinAt
  -- Backward flow paths on `[0, N]`
  have hFlowPath : ∀ N : ℕ, ∃ P : Plane → EulerNonexistence.SmoothActualVectorFlow.Paths Plane (N : ℝ),
      ContDiff ℝ 1 P ∧ ∀ (x : Plane) (t : Icc (0 : ℝ) (N : ℝ)), P x t = F.flow x (-t.1) := by
    intro N
    have hN0 : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
    let g' : Plane → Plane := -F.field
    let Φ' : Plane → ℝ → Plane := fun x u => F.flow x (-u)
    refine actual_flow_path_contDiff (g := g') (Φ := Φ') hN0 le_rfl F.smooth.neg F.lipschitz.neg
      (fun x => by simp [Φ', F.at_zero]) (fun x u => ?_)
    have h := (F.ode x (-u)).scomp u (hasDerivAt_id u).neg
    exact h.congr_deriv (by simp [g', Φ'])
  have hFlowJointCont : ∀ N : ℕ, Continuous (fun p : Plane × Icc (0 : ℝ) (N : ℝ) => F.flow p.1 (-p.2.1)) := by
    intro N
    obtain ⟨P, hP, hPEq⟩ := hFlowPath N
    have hEq : (fun p : Plane × Icc (0 : ℝ) (N : ℝ) => F.flow p.1 (-p.2.1)) =
        fun p => (P p.1) p.2 := by
      funext p
      exact (hPEq p.1 p.2).symm
    rw [hEq]
    exact continuous_eval.comp (hP.continuous.prodMap continuous_id)
  -- `hN N x` and its series limit `h x`
  let hN : ℕ → Plane → ℝ := fun N x =>
    ∫ t in (0 : ℝ)..(N : ℝ), Real.exp (-(3 / 2 : ℝ) * t) * c (F.flow x (-t))
  let aN : ℕ → Plane → ℝ := fun n x =>
    ∫ t in (n : ℝ)..((n : ℝ) + 1), Real.exp (-(3 / 2 : ℝ) * t) * c (F.flow x (-t))
  let h : Plane → ℝ := fun x => ∑' n : ℕ, aN n x
  have haN_cont : ∀ n : ℕ, Continuous (aN n) := by
    intro n
    let N := n + 1
    obtain ⟨P, hP, hPEq⟩ := hFlowPath N
    let clamp : ℝ → Icc (0 : ℝ) (N : ℝ) := fun t =>
      ⟨max 0 (min t N), le_max_left _ _, max_le (Nat.cast_nonneg N) (min_le_right _ _)⟩
    have hClampCont : Continuous clamp :=
      (continuous_const.max (continuous_id.min continuous_const)).subtype_mk _
    have hContInt : Continuous (fun p : Plane × ℝ =>
        Real.exp (-(3 / 2 : ℝ) * p.2) * c (P p.1 (clamp p.2))) :=
      (Real.continuous_exp.comp (continuous_const.mul continuous_snd)).mul
        (hcCont.comp (continuous_eval.comp (hP.continuous.prodMap hClampCont)))
    have haN_eq : ∀ x : Plane, aN n x = ∫ t in (n : ℝ)..((n : ℝ) + 1),
        Real.exp (-(3 / 2 : ℝ) * t) * c (P x (clamp t)) := by
      intro x
      refine intervalIntegral.integral_congr fun t ht => ?_
      rw [uIcc_of_le (by linarith : (n : ℝ) ≤ (n : ℝ) + 1)] at ht
      have htIcc : t ∈ Icc (0 : ℝ) (N : ℝ) := ⟨(Nat.cast_nonneg n).trans ht.1, by push_cast [N]; exact ht.2⟩
      have hClamp_eq : clamp t = ⟨t, htIcc⟩ := by
        ext
        simp [clamp, min_eq_left htIcc.2, max_eq_right htIcc.1]
      rw [hClamp_eq, hPEq x ⟨t, htIcc⟩]
    simp_rw [funext haN_eq]
    exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hContInt (n : ℝ) ((n : ℝ) + 1)
  have hBound_aN : ∀ (n : ℕ) (x : Plane), x ∈ D →
      ‖aN n x‖ ≤ M_c * (Real.exp (-(3 / 2 : ℝ))) ^ n := by
    intro n x hx
    have hnLe : (n : ℝ) ≤ (n : ℝ) + 1 := by linarith
    have hInt : IntervalIntegrable
        (fun t : ℝ => M_c * Real.exp (-(3 / 2 : ℝ) * n)) volume (n : ℝ) ((n : ℝ) + 1) :=
      intervalIntegrable_const
    have hPoint : ∀ t ∈ Ioc (n : ℝ) ((n : ℝ) + 1),
        ‖Real.exp (-(3 / 2 : ℝ) * t) * c (F.flow x (-t))‖ ≤ M_c * Real.exp (-(3 / 2 : ℝ) * n) := by
      intro t ht
      have ht0 : 0 ≤ t := (Nat.cast_nonneg n).trans ht.1.le
      have hExpLe : Real.exp (-(3 / 2 : ℝ) * t) ≤ Real.exp (-(3 / 2 : ℝ) * n) :=
        Real.exp_le_exp.mpr (by linarith [ht.1])
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos (-(3 / 2 : ℝ) * t))]
      calc
        Real.exp (-(3 / 2 : ℝ) * t) * |c (F.flow x (-t))|
            ≤ Real.exp (-(3 / 2 : ℝ) * n) * M_c :=
              mul_le_mul hExpLe (hcBound x hx t ht0) (abs_nonneg _) (Real.exp_pos _).le
        _ = M_c * Real.exp (-(3 / 2 : ℝ) * n) := mul_comm _ _
    have hEst := intervalIntegral.norm_integral_le_of_norm_le hnLe
      (ae_of_all _ hPoint) hInt
    refine hEst.trans_eq ?_
    rw [intervalIntegral.integral_const, add_sub_cancel_left]
    simp only [one_smul, ← Real.exp_natCast_mul]
    ring_nf
  have hGeomSummable : Summable (fun n : ℕ => M_c * (Real.exp (-(3 / 2 : ℝ))) ^ n) :=
    (summable_geometric_of_lt_one (Real.exp_pos _).le (Real.exp_lt_one_iff.mpr (by norm_num))).mul_left M_c
  have hhCont : ContinuousOn h D :=
    continuousOn_tsum (fun n => (haN_cont n).continuousOn) hGeomSummable hBound_aN
  have hhNSum : ∀ (N : ℕ) (x : Plane), hN N x = ∑ n ∈ Finset.range N, aN n x := by
    intro N x
    symm
    have hEq := intervalIntegral.sum_integral_adjacent_intervals (μ := volume)
      (a := fun k : ℕ => (k : ℝ)) (n := N)
      (f := fun t => Real.exp (-(3 / 2 : ℝ) * t) * c (F.flow x (-t)))
      (fun k _ => by
        refine Continuous.intervalIntegrable ?_ _ _
        refine (Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul (hcCont.comp ?_)
        exact continuous_iff_continuousAt.mpr fun t =>
          ((F.ode x (-t)).scomp t (hasDerivAt_id t).neg).continuousAt)
    simpa [hN, aN] using hEq
  have hNUnif : ∀ (N : ℕ) (x : Plane), x ∈ D →
      |hN N x - h x| ≤ (M_c / (1 - Real.exp (-(3 / 2 : ℝ)))) * (Real.exp (-(3 / 2 : ℝ))) ^ N := by
    intro N x hx
    have hSumm : Summable (fun n : ℕ => aN n x) :=
      Summable.of_norm_bounded hGeomSummable (fun n => hBound_aN n x hx)
    have hDiff : h x - hN N x = ∑' k : ℕ, aN (k + N) x := by
      dsimp only [h]
      rw [hhNSum N x, ← hSumm.sum_add_tsum_nat_add N]
      ring
    have hNorm : |hN N x - h x| = ‖∑' k : ℕ, aN (k + N) x‖ := by
      rw [← hDiff, Real.norm_eq_abs, abs_sub_comm]
    rw [hNorm]
    have hTailSumm : Summable (fun k : ℕ => M_c * (Real.exp (-(3 / 2 : ℝ))) ^ (k + N)) := by
      simpa [pow_add, mul_assoc] using hGeomSummable.mul_right ((Real.exp (-(3 / 2 : ℝ))) ^ N)
    calc
      ‖∑' k : ℕ, aN (k + N) x‖
          ≤ ∑' k : ℕ, ‖aN (k + N) x‖ := norm_tsum_le_tsum_norm (hSumm.comp_injective (fun _ _ h => Nat.add_right_cancel h)).norm
      _ ≤ ∑' k : ℕ, M_c * (Real.exp (-(3 / 2 : ℝ))) ^ (k + N) :=
          Summable.tsum_le_tsum (fun k => hBound_aN (k + N) x hx)
            (hSumm.comp_injective (fun _ _ h => Nat.add_right_cancel h)).norm hTailSumm
      _ = Real.exp (-(3 / 2 : ℝ)) ^ N * ∑' k : ℕ, M_c * (Real.exp (-(3 / 2 : ℝ))) ^ k := by
          rw [← tsum_mul_left]
          exact tsum_congr fun k => by rw [pow_add]; ring
      _ = (M_c / (1 - Real.exp (-(3 / 2 : ℝ)))) * (Real.exp (-(3 / 2 : ℝ))) ^ N := by
          rw [tsum_mul_left, tsum_geometric_of_lt_one (Real.exp_pos _).le (Real.exp_lt_one_iff.mpr (by norm_num)),
            div_eq_mul_inv]
          ring
  -- `hN N` is `C^1` on `D`
  have hhNDiff : ∀ N : ℕ, ∃ dhN : Plane → (Plane →L[ℝ] ℝ),
      ContinuousOn dhN D ∧ ∀ x ∈ D, HasFDerivAt (hN N) (dhN x) x := by
    intro N
    obtain ⟨P, hP, hPEq⟩ := hFlowPath N
    let clamp : ℝ → Icc (0 : ℝ) (N : ℝ) := fun t =>
      ⟨max 0 (min t N), le_max_left _ _, max_le (Nat.cast_nonneg N) (min_le_right _ _)⟩
    have hClampCont : Continuous clamp :=
      (continuous_const.max (continuous_id.min continuous_const)).subtype_mk _
    have hClamp_eq : ∀ (t : ℝ) (ht : t ∈ Icc (0 : ℝ) (N : ℝ)), clamp t = ⟨t, ht⟩ := fun t ht => by
      ext
      simp [clamp, min_eq_left ht.2, max_eq_right ht.1]
    let aTerm : Plane → ℝ → ℝ := fun x t =>
      Real.exp (-(3 / 2 : ℝ) * t) *
        fderiv ℝ c (P x (clamp t)) ((fderiv ℝ P x (1, 0)) (clamp t))
    let bTerm : Plane → ℝ → ℝ := fun x t =>
      Real.exp (-(3 / 2 : ℝ) * t) *
        fderiv ℝ c (P x (clamp t)) ((fderiv ℝ P x (0, 1)) (clamp t))
    let dhIntegrand : Plane → ℝ → (Plane →L[ℝ] ℝ) := fun x t =>
      aTerm x t • ContinuousLinearMap.fst ℝ ℝ ℝ + bTerm x t • ContinuousLinearMap.snd ℝ ℝ ℝ
    have hcFderivCont : ContinuousOn (fderiv ℝ c) D :=
      (hcOnD.continuousOn_fderivWithin hDOpen.uniqueDiffOn (by simp)).congr
        fun x hx => (fderivWithin_eq_fderiv (hDOpen.uniqueDiffOn x hx)
          ((hcOnD.differentiableOn (by simp)).differentiableAt (hDOpen.mem_nhds hx))).symm
    have hDPCont : Continuous (fderiv ℝ P) := hP.continuous_fderiv one_ne_zero
    have hPClampCont : Continuous (fun p : (↥D) × ℝ => P p.1.1 (clamp p.2)) :=
      continuous_eval.comp ((hP.continuous.comp continuous_subtypeVal).prodMap hClampCont)
    have hPClampMem : ∀ p : (↥D) × ℝ, P p.1.1 (clamp p.2) ∈ D := fun p => by
      rw [hPEq p.1.1 (clamp p.2)]
      exact F.backward_mem p.1.1 p.1.2 (clamp p.2).1 (clamp p.2).2.1
    have hFdcCont : Continuous (fun p : (↥D) × ℝ => fderiv ℝ c (P p.1.1 (clamp p.2))) :=
      hcFderivCont.comp_continuous hPClampCont hPClampMem
    have haCont : Continuous (fun p : (↥D) × ℝ => aTerm p.1.1 p.2) := by
      have hEv : Continuous (fun p : (↥D) × ℝ => (fderiv ℝ P p.1.1 (1, 0)) (clamp p.2)) :=
        continuous_eval.comp
          (((hDPCont.comp continuous_subtypeVal).clm_apply continuous_const).prodMap hClampCont)
      exact (Real.continuous_exp.comp (continuous_const.mul continuous_snd)).mul (hFdcCont.clm_apply hEv)
    have hbCont : Continuous (fun p : (↥D) × ℝ => bTerm p.1.1 p.2) := by
      have hEv : Continuous (fun p : (↥D) × ℝ => (fderiv ℝ P p.1.1 (0, 1)) (clamp p.2)) :=
        continuous_eval.comp
          (((hDPCont.comp continuous_subtypeVal).clm_apply continuous_const).prodMap hClampCont)
      exact (Real.continuous_exp.comp (continuous_const.mul continuous_snd)).mul (hFdcCont.clm_apply hEv)
    have hIntCont : Continuous (fun p : (↥D) × ℝ => dhIntegrand p.1.1 p.2) :=
      (haCont.smul continuous_const).add (hbCont.smul continuous_const)
    let dhN : Plane → (Plane →L[ℝ] ℝ) := fun x => ∫ t in (0 : ℝ)..(N : ℝ), dhIntegrand x t
    refine ⟨dhN, ?_, ?_⟩
    · rw [continuousOn_iff_continuous_domRestrict]
      exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hIntCont (0 : ℝ) (N : ℝ)
    · intro x₀ hx₀
      obtain ⟨r, hrPos, hrSub⟩ := Metric.isOpen_iff.mp hDOpen x₀ hx₀
      let B : Set Plane := Metric.closedBall x₀ (r / 2)
      have hBMem : B ∈ 𝓝 x₀ := Metric.closedBall_mem_nhds x₀ (half_pos hrPos)
      have hBD : B ⊆ D := fun y hy => hrSub (lt_of_le_of_lt hy (half_lt_self hrPos))
      let K_prod : Set (Plane × ℝ) := B ×ˢ Icc (0 : ℝ) (N : ℝ)
      have hK_compact : IsCompact K_prod := (isCompact_closedBall x₀ (r / 2)).prod isCompact_Icc
      have hK_ne : K_prod.Nonempty :=
        ⟨(x₀, 0), Metric.mem_closedBall_self (half_pos hrPos).le, left_mem_Icc.mpr (Nat.cast_nonneg N)⟩
      have hIntContK : ContinuousOn (fun q : Plane × ℝ => dhIntegrand q.1 q.2) K_prod :=
        continuousOn_prod_subtype hBD hIntCont
      obtain ⟨pB, _, hpB⟩ := hK_compact.exists_isMaxOn hK_ne hIntContK.norm
      obtain ⟨M_int, hM_int⟩ : ∃ M_int : ℝ, ∀ q ∈ K_prod, ‖dhIntegrand q.1 q.2‖ ≤ M_int :=
        ⟨‖dhIntegrand pB.1 pB.2‖, fun q hq => hpB hq⟩
      have hF_meas : ∀ᶠ x in 𝓝 x₀, AEStronglyMeasurable
          (fun t => Real.exp (-(3 / 2 : ℝ) * t) * c (F.flow x (-t)))
          (volume.restrict (Ι (0 : ℝ) (N : ℝ))) := by
        refine Eventually.of_forall fun x => Continuous.aestronglyMeasurable ?_
        refine (Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul (hcCont.comp ?_)
        exact continuous_iff_continuousAt.mpr fun t =>
          ((F.ode x (-t)).scomp t (hasDerivAt_id t).neg).continuousAt
      have hF_int : IntervalIntegrable
          (fun t => Real.exp (-(3 / 2 : ℝ) * t) * c (F.flow x₀ (-t))) volume (0 : ℝ) (N : ℝ) := by
        refine Continuous.intervalIntegrable ?_ _ _
        refine (Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul (hcCont.comp ?_)
        exact continuous_iff_continuousAt.mpr fun t =>
          ((F.ode x₀ (-t)).scomp t (hasDerivAt_id t).neg).continuousAt
      have hF'_meas : AEStronglyMeasurable (dhIntegrand x₀) (volume.restrict (Ι (0 : ℝ) (N : ℝ))) :=
        (hIntCont.comp (continuous_const.prodMk continuous_id :
          Continuous (fun t : ℝ => ((⟨x₀, hx₀⟩ : ↥D), t)))).aestronglyMeasurable
      have h_bound : ∀ᵐ t ∂volume, t ∈ Ι (0 : ℝ) (N : ℝ) → ∀ x ∈ B, ‖dhIntegrand x t‖ ≤ M_int :=
        ae_of_all _ fun t ht x hx => by
          rw [uIoc_of_le (Nat.cast_nonneg N)] at ht
          exact hM_int (x, t) ⟨hx, ⟨ht.1.le, ht.2⟩⟩
      have h_diff : ∀ᵐ t ∂volume, t ∈ Ι (0 : ℝ) (N : ℝ) →
          ∀ x ∈ B, HasFDerivAt (fun y => Real.exp (-(3 / 2 : ℝ) * t) * c (F.flow y (-t)))
            (dhIntegrand x t) x :=
        ae_of_all _ fun t ht x hx => by
          rw [uIoc_of_le (Nat.cast_nonneg N)] at ht
          have htIcc : t ∈ Icc (0 : ℝ) (N : ℝ) := ⟨ht.1.le, ht.2⟩
          have hPx : HasFDerivAt (fun y => (ContinuousMap.evalCLM ℝ ⟨t, htIcc⟩) (P y))
              ((ContinuousMap.evalCLM ℝ ⟨t, htIcc⟩).comp (fderiv ℝ P x)) x := by
            change HasFDerivAt (⇑(ContinuousMap.evalCLM ℝ ⟨t, htIcc⟩) ∘ P)
              ((ContinuousMap.evalCLM ℝ ⟨t, htIcc⟩).comp (fderiv ℝ P x)) x
            exact (ContinuousMap.evalCLM ℝ ⟨t, htIcc⟩).hasFDerivAt.comp x
              (hP.differentiable one_ne_zero x).hasFDerivAt
          have hFlowDeriv : HasFDerivAt (fun y => F.flow y (-t))
              ((ContinuousMap.evalCLM ℝ ⟨t, htIcc⟩).comp (fderiv ℝ P x)) x :=
            hPx.congr_of_eventuallyEq (Eventually.of_forall fun y => (hPEq y ⟨t, htIcc⟩).symm)
          have hcDiff : DifferentiableAt ℝ c (F.flow x (-t)) :=
            (hcOnD.differentiableOn (by simp)).differentiableAt
              (hDOpen.mem_nhds (F.backward_mem x (hBD hx) t htIcc.1))
          have hComp := (hcDiff.hasFDerivAt.comp x hFlowDeriv).const_mul (Real.exp (-(3 / 2 : ℝ) * t))
          refine hComp.congr_fderiv ?_
          apply ContinuousLinearMap.ext
          intro v
          have hDecomp : v = v.1 • ((1 : ℝ), (0 : ℝ)) + v.2 • ((0 : ℝ), (1 : ℝ)) := by
            ext <;> simp
          simp only [dhIntegrand, aTerm, bTerm, FunLike.coe_add, FunLike.coe_smul,
            Pi.add_apply, Pi.smul_apply,
            ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
            ContinuousLinearMap.comp_apply, ContinuousMap.evalCLM_apply, smul_eq_mul]
          rw [hClamp_eq t htIcc]
          symm
          calc
            (Real.exp (-(3 / 2 : ℝ) * t) * fderiv ℝ c (P x ⟨t, htIcc⟩) ((fderiv ℝ P x (1, 0)) ⟨t, htIcc⟩)) * v.1 +
                (Real.exp (-(3 / 2 : ℝ) * t) * fderiv ℝ c (P x ⟨t, htIcc⟩) ((fderiv ℝ P x (0, 1)) ⟨t, htIcc⟩)) * v.2
                = Real.exp (-(3 / 2 : ℝ) * t) * fderiv ℝ c (P x ⟨t, htIcc⟩)
                    (v.1 • ((fderiv ℝ P x (1, 0)) ⟨t, htIcc⟩) + v.2 • ((fderiv ℝ P x (0, 1)) ⟨t, htIcc⟩)) := by
                    simp only [map_add, map_smul, smul_eq_mul]
                    ring
            _ = Real.exp (-(3 / 2 : ℝ) * t) * fderiv ℝ c (F.flow x (-t)) ((fderiv ℝ P x v) ⟨t, htIcc⟩) := by
                rw [hPEq x ⟨t, htIcc⟩]
                congr 2
                conv_rhs => rw [hDecomp]
                simp only [map_add, map_smul, FunLike.coe_add, FunLike.coe_smul,
                  Pi.add_apply, Pi.smul_apply]
            _ = ((Real.exp (-(3 / 2 : ℝ) * t) •
                    (fderiv ℝ c (F.flow x (-t))).comp
                      ((ContinuousMap.evalCLM ℝ ⟨t, htIcc⟩).comp (fderiv ℝ P x))) v) := by
                simp [smul_eq_mul]
      exact intervalIntegral.hasFDerivAt_integral_of_dominated_of_fderiv_le hBMem hF_meas hF_int
        hF'_meas h_bound intervalIntegrable_const h_diff
  -- Transport identity on `D`
  have hTransport : ∀ (N : ℕ) (dhN : Plane → (Plane →L[ℝ] ℝ)),
      (∀ x ∈ D, HasFDerivAt (hN N) (dhN x) x) →
      ∀ x ∈ D, (3 / 2 : ℝ) * hN N x + dhN x (G x) =
        c x - Real.exp (-(3 / 2 : ℝ) * (N : ℝ)) * c (F.flow x (-(N : ℝ))) := by
    intro N dhN hdhN x hx
    let k : ℝ → ℝ := fun s => Real.exp ((3 / 2 : ℝ) * s) * hN N (F.flow x s)
    let φ : ℝ → ℝ := fun u => Real.exp (-(3 / 2 : ℝ) * u) * c (F.flow x (-u))
    have hFlow0 : HasDerivAt (F.flow x) (G x) 0 := by
      have h := F.ode x 0
      rw [F.at_zero, F.agrees_on_interior hx] at h
      exact h
    have hExpDeriv : HasDerivAt (fun s : ℝ => Real.exp ((3 / 2 : ℝ) * s)) (3 / 2 : ℝ) 0 := by
      simpa using (((hasDerivAt_id (0 : ℝ)).const_mul (3 / 2 : ℝ)).exp)
    have hCompDeriv : HasDerivAt (fun s => hN N (F.flow x s)) (dhN x (G x)) 0 := by
      have hx0 : HasFDerivAt (hN N) (dhN x) (F.flow x 0) := by rw [F.at_zero]; exact hdhN x hx
      exact hx0.comp_hasDerivAt 0 hFlow0
    have hkDeriv1 : HasDerivAt k ((3 / 2 : ℝ) * hN N x + dhN x (G x)) 0 :=
      (hExpDeriv.mul hCompDeriv).congr_deriv (by rw [F.at_zero, mul_zero, Real.exp_zero]; ring)
    have hkEq : ∀ s : ℝ, k s =
        (∫ u in (0 : ℝ)..((N : ℝ) - s), φ u) - (∫ u in (0 : ℝ)..(-s), φ u) := by
      intro s
      have hIntegrand : ∀ t : ℝ,
          Real.exp ((3 / 2 : ℝ) * s) * (Real.exp (-(3 / 2 : ℝ) * t) * c (F.flow (F.flow x s) (-t))) =
            φ (t - s) := by
        intro t
        have hFlowAdd : F.flow (F.flow x s) (-t) = F.flow x (-(t - s)) := by
          rw [← F.add_time]
          congr 1
          ring
        rw [hFlowAdd]
        dsimp [φ]
        rw [← mul_assoc, ← Real.exp_add]
        congr 2
        ring
      have hk1 : k s = ∫ t in (0 : ℝ)..(N : ℝ), φ (t - s) := by
        dsimp [k, hN]
        rw [← intervalIntegral.integral_const_mul]
        exact intervalIntegral.integral_congr (fun t _ => hIntegrand t)
      rw [hk1, intervalIntegral.integral_comp_sub_right φ s]
      have hφCont : Continuous φ := by
        refine (Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul (hcCont.comp ?_)
        exact continuous_iff_continuousAt.mpr fun u =>
          ((F.ode x (-u)).scomp u (hasDerivAt_id u).neg).continuousAt
      have hSplit := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
        (hφCont.intervalIntegrable (-s) 0) (hφCont.intervalIntegrable 0 ((N : ℝ) - s))
      rw [intervalIntegral.integral_symm 0 (-s)] at hSplit
      simp only [zero_sub] at hSplit ⊢
      linarith
    have hφCont : Continuous φ := by
      refine (Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul (hcCont.comp ?_)
      exact continuous_iff_continuousAt.mpr fun u =>
        ((F.ode x (-u)).scomp u (hasDerivAt_id u).neg).continuousAt
    have hPhi1 : HasDerivAt (fun s => ∫ u in (0 : ℝ)..((N : ℝ) - s), φ u) (-φ (N : ℝ)) 0 := by
      have hR := intervalIntegral.integral_hasDerivAt_right
        (hφCont.intervalIntegrable 0 (N : ℝ))
        hφCont.stronglyMeasurable.stronglyMeasurableAtFilter
        hφCont.continuousAt
      have hR' : HasDerivAt (fun u => ∫ x in (0 : ℝ)..u, φ x) (φ ((N : ℝ) - 0)) ((N : ℝ) - 0) := by
        simpa using hR
      have hs : HasDerivAt (fun s : ℝ => (N : ℝ) - s) (-1 : ℝ) 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).const_sub (N : ℝ)
      exact (hR'.comp 0 hs).congr_deriv (by simp)
    have hPhi2 : HasDerivAt (fun s => ∫ u in (0 : ℝ)..(-s), φ u) (-φ 0) 0 := by
      have hR := intervalIntegral.integral_hasDerivAt_right
        (hφCont.intervalIntegrable 0 0)
        hφCont.stronglyMeasurable.stronglyMeasurableAtFilter
        hφCont.continuousAt
      have hR' : HasDerivAt (fun u => ∫ x in (0 : ℝ)..u, φ x) (φ (-0)) (-0) := by
        simpa using hR
      have hs : HasDerivAt (fun s : ℝ => -s) (-1 : ℝ) 0 := (hasDerivAt_id (0 : ℝ)).neg
      exact (hR'.comp 0 hs).congr_deriv (by simp)
    have hkDeriv2 : HasDerivAt k (φ 0 - φ (N : ℝ)) 0 := by
      refine (hPhi1.sub hPhi2).congr_of_eventuallyEq (Eventually.of_forall hkEq) |>.congr_deriv ?_
      ring
    have hEq := hkDeriv1.unique hkDeriv2
    dsimp [φ] at hEq
    simpa [F.at_zero] using hEq
  -- Triangle integral vanishes for `f(x) = (G₁ + h G₂, G₂ - h G₁)`
  let f : Plane → Plane := fun x => ((G x).1 + h x * (G x).2, (G x).2 - h x * (G x).1)
  have hTriZero : ∀ v₀ ∈ D, ∀ v₁ ∈ D, ∀ v₂ ∈ D,
      segInt f v₀ v₁ + segInt f v₁ v₂ - segInt f v₀ v₂ = 0 := by
    intro v₀ hv₀ v₁ hv₁ v₂ hv₂
    let fN : ℕ → Plane → Plane := fun N x => ((G x).1 + hN N x * (G x).2, (G x).2 - hN N x * (G x).1)
    let detV : ℝ := |(v₁ - v₀).1 * (v₂ - v₀).2 - (v₁ - v₀).2 * (v₂ - v₀).1|
    have hBoundN : ∀ N : ℕ,
        |segInt (fN N) v₀ v₁ + segInt (fN N) v₁ v₂ - segInt (fN N) v₀ v₂| ≤
          detV * (Real.exp (-(3 / 2 : ℝ) * (N : ℝ)) * M_c) := by
      intro N
      obtain ⟨dhN, hdhNCont, hdhNDiff⟩ := hhNDiff N
      let dfN : Plane → (Plane →L[ℝ] Plane) := fun x =>
        (fderiv ℝ (fun q => (G q).1) x + hN N x • fderiv ℝ (fun q => (G q).2) x +
            (G x).2 • dhN x).prod
          (fderiv ℝ (fun q => (G q).2) x - hN N x • fderiv ℝ (fun q => (G q).1) x -
            (G x).1 • dhN x)
      have hdfNDiff : ∀ x ∈ D, HasFDerivAt (fN N) (dfN x) x := fun x hx => by
        have hGx := (hGDiff x hx).differentiableAt (by simp)
        have hG1 : HasFDerivAt (fun q => (G q).1) (fderiv ℝ (fun q => (G q).1) x) x :=
          (hasFDerivAt_fst.comp x hGx.hasFDerivAt).differentiableAt.hasFDerivAt
        have hG2 : HasFDerivAt (fun q => (G q).2) (fderiv ℝ (fun q => (G q).2) x) x :=
          (hasFDerivAt_snd.comp x hGx.hasFDerivAt).differentiableAt.hasFDerivAt
        have hH := hdhNDiff x hx
        have hc1' : HasFDerivAt (fun q => (G q).1 + hN N q * (G q).2)
            (fderiv ℝ (fun q => (G q).1) x + hN N x • fderiv ℝ (fun q => (G q).2) x +
              (G x).2 • dhN x) x := by
          refine (hG1.add (hH.mul hG2)).congr_fderiv ?_
          apply ContinuousLinearMap.ext
          intro w
          simp [smul_eq_mul]
          ring
        have hc2' : HasFDerivAt (fun q => (G q).2 - hN N q * (G q).1)
            (fderiv ℝ (fun q => (G q).2) x - hN N x • fderiv ℝ (fun q => (G q).1) x -
              (G x).1 • dhN x) x := by
          refine (hG2.sub (hH.mul hG1)).congr_fderiv ?_
          apply ContinuousLinearMap.ext
          intro w
          simp [smul_eq_mul]
          ring
        exact hc1'.prodMk hc2'
      have hCurlBound : ∀ x ∈ D,
          |(dfN x (1, 0)).2 - (dfN x (0, 1)).1| ≤ Real.exp (-(3 / 2 : ℝ) * (N : ℝ)) * M_c := by
        intro x hx
        have hGx := (hGDiff x hx).differentiableAt (by simp)
        have hD1x : DifferentiableAt ℝ (drift₁ Ψ) x :=
          ((hasFDerivAt_fst.comp x hGx.hasFDerivAt).differentiableAt :
            DifferentiableAt ℝ (fun q => (G q).1) x)
        have hD2x : DifferentiableAt ℝ (drift₂ Ψ) x :=
          ((hasFDerivAt_snd.comp x hGx.hasFDerivAt).differentiableAt :
            DifferentiableAt ℝ (fun q => (G q).2) x)
        have hDiv : fderiv ℝ (fun q => (G q).1) x (1, 0) +
            fderiv ℝ (fun q => (G q).2) x (0, 1) = 3 / 2 := by
          have h1 : fderiv ℝ (fun q => (G q).1) x (1, 0) = first (drift₁ Ψ) x :=
            (first_eq_fderiv hD1x).symm
          have h2 : fderiv ℝ (fun q => (G q).2) x (0, 1) = second (drift₂ Ψ) x :=
            (second_eq_fderiv hD2x).symm
          rw [h1, h2]
          exact area_divergence hx.1 (hΨ.1.contDiffAt.of_le (by decide))
        have hcEq : fderiv ℝ (fun q => (G q).2) x (1, 0) -
            fderiv ℝ (fun q => (G q).1) x (0, 1) = c x := by
          have hGerm := F.germ_on_interior x hx
          have h1 : (fun q => (F.field q).1) =ᶠ[𝓝 x] (fun q => (G q).1) := hGerm.fun_comp Prod.fst
          have h2 : (fun q => (F.field q).2) =ᶠ[𝓝 x] (fun q => (G q).2) := hGerm.fun_comp Prod.snd
          dsimp [c]
          rw [h2.fderiv_eq, h1.fderiv_eq]
        have hLinear : (G x).1 * dhN x (1, 0) + (G x).2 * dhN x (0, 1) = dhN x (G x) := by
          have hDecomp : G x = (G x).1 • ((1 : ℝ), 0) + (G x).2 • (0, (1 : ℝ)) := by
            ext <;> simp
          conv_rhs => rw [hDecomp]
          rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
        have hTr := hTransport N dhN hdhNDiff x hx
        have hDfn1 : (dfN x (1, 0)).2 = fderiv ℝ (fun q => (G q).2) x (1, 0) -
            hN N x * fderiv ℝ (fun q => (G q).1) x (1, 0) - (G x).1 * dhN x (1, 0) := by
          simp [dfN, smul_eq_mul]
        have hDfn2 : (dfN x (0, 1)).1 = fderiv ℝ (fun q => (G q).1) x (0, 1) +
            hN N x * fderiv ℝ (fun q => (G q).2) x (0, 1) + (G x).2 * dhN x (0, 1) := by
          simp [dfN, smul_eq_mul]
        have hCurlEq : (dfN x (1, 0)).2 - (dfN x (0, 1)).1 =
            Real.exp (-(3 / 2 : ℝ) * (N : ℝ)) * c (F.flow x (-(N : ℝ))) := by
          rw [hDfn1, hDfn2]
          linear_combination hcEq - hN N x * hDiv - hTr - hLinear
        rw [hCurlEq, abs_mul, abs_of_pos (Real.exp_pos _)]
        exact mul_le_mul_of_nonneg_left (hcBound x hx N (Nat.cast_nonneg N)) (Real.exp_pos _).le
      have hGCont : ContinuousOn G D := fun x hx => (hGDiff x hx).continuousAt.continuousWithinAt
      have hdfNCont : ContinuousOn dfN D := by
        have hG1Cont : ContinuousOn (fderiv ℝ (fun q => (G q).1)) D := by
          have h1 : ContDiffOn ℝ (2 : ℕ) (fun q => (G q).1) D := fun x hx =>
            (contDiffAt_fst.comp x (hGDiff x hx)).contDiffWithinAt
          exact (h1.continuousOn_fderivWithin hDOpen.uniqueDiffOn (by simp)).congr
            fun x hx => (fderivWithin_eq_fderiv (hDOpen.uniqueDiffOn x hx)
              ((h1.differentiableOn (by simp)).differentiableAt (hDOpen.mem_nhds hx))).symm
        have hG2Cont : ContinuousOn (fderiv ℝ (fun q => (G q).2)) D := by
          have h2 : ContDiffOn ℝ (2 : ℕ) (fun q => (G q).2) D := fun x hx =>
            (contDiffAt_snd.comp x (hGDiff x hx)).contDiffWithinAt
          exact (h2.continuousOn_fderivWithin hDOpen.uniqueDiffOn (by simp)).congr
            fun x hx => (fderivWithin_eq_fderiv (hDOpen.uniqueDiffOn x hx)
              ((h2.differentiableOn (by simp)).differentiableAt (hDOpen.mem_nhds hx))).symm
        have hhNCont : ContinuousOn (hN N) D := fun x hx =>
          ((hdhNDiff x hx).continuousAt).continuousWithinAt
        have hc1Cont := hG1Cont.add ((hhNCont.smul hG2Cont).add
          ((continuous_snd.comp_continuousOn hGCont).smul hdhNCont))
        have hc2Cont := (hG2Cont.sub (hhNCont.smul hG1Cont)).sub
          ((continuous_fst.comp_continuousOn hGCont).smul hdhNCont)
        exact ((ContinuousLinearMap.prodL ℝ (E := Plane) (F := ℝ) (G := ℝ)).continuous.comp_continuousOn
          (hc1Cont.prodMk hc2Cont)).congr fun x _ => by
            apply ContinuousLinearMap.ext
            intro v
            apply Prod.ext
            all_goals
              dsimp only [dfN]
              simp only [ContinuousLinearMap.prodL_apply, ContinuousLinearMap.prod_apply,
                FunLike.coe_add, FunLike.coe_sub, FunLike.coe_smul,
                Pi.add_apply, Pi.sub_apply, Pi.smul_apply,
                Function.comp_apply, smul_eq_mul, ← add_assoc]
              rfl
      exact green_triangle_bound hDConv hdfNDiff hdfNCont (by positivity) hCurlBound hv₀ hv₁ hv₂
    have hSegLim : ∀ a ∈ D, ∀ b ∈ D,
        Tendsto (fun N : ℕ => segInt (fN N) a b) atTop (𝓝 (segInt f a b)) := by
      intro a ha b hb
      let seg : ℝ → Plane := fun t => a + t • (b - a)
      have hSegCont : Continuous seg := continuous_const.add (continuous_id.smul continuous_const)
      have hSegMem : ∀ t ∈ Icc (0 : ℝ) 1, seg t ∈ D := fun t ht => by
        have hEq : seg t = (1 - t) • a + t • b := by ext <;> simp [seg] <;> ring
        rw [hEq]
        exact hDConv ha hb (sub_nonneg.mpr ht.2) ht.1 (by ring)
      have hGSegCont : ContinuousOn (fun t => G (seg t)) (Icc 0 1) := by
        have hGContD : ContinuousOn G D := fun x hx => (hGDiff x hx).continuousAt.continuousWithinAt
        exact hGContD.comp hSegCont.continuousOn hSegMem
      obtain ⟨tG, _, htG⟩ := isCompact_Icc.exists_isMaxOn ⟨0, left_mem_Icc.mpr zero_le_one⟩
        hGSegCont.norm
      let M_G : ℝ := ‖G (seg tG)‖
      let L_ab : ℝ := (|(b - a).1| + |(b - a).2|) * M_G
      have hEst : ∀ N : ℕ, |segInt (fN N) a b - segInt f a b| ≤
          ((M_c / (1 - Real.exp (-(3 / 2 : ℝ)))) * (Real.exp (-(3 / 2 : ℝ))) ^ N) * L_ab := by
        intro N
        have hfN_cont : ContinuousOn (fun t => fN N (seg t)) (Icc 0 1) := by
          obtain ⟨_, _, hdhNDiff⟩ := hhNDiff N
          have hhNContD : ContinuousOn (hN N) D := fun x hx =>
            (hdhNDiff x hx).continuousAt.continuousWithinAt
          have hGContD : ContinuousOn G D := fun x hx => (hGDiff x hx).continuousAt.continuousWithinAt
          have hfNContD : ContinuousOn (fN N) D :=
            ((continuous_fst.comp_continuousOn hGContD).add
              (hhNContD.mul (continuous_snd.comp_continuousOn hGContD))).prodMk
              ((continuous_snd.comp_continuousOn hGContD).sub
              (hhNContD.mul (continuous_fst.comp_continuousOn hGContD)))
          exact hfNContD.comp hSegCont.continuousOn hSegMem
        have hf_cont : ContinuousOn (fun t => f (seg t)) (Icc 0 1) := by
          have hGContD : ContinuousOn G D := fun x hx => (hGDiff x hx).continuousAt.continuousWithinAt
          have hfD : ContinuousOn f D :=
            ((continuous_fst.comp_continuousOn hGContD).add
              (hhCont.mul (continuous_snd.comp_continuousOn hGContD))).prodMk
              ((continuous_snd.comp_continuousOn hGContD).sub
              (hhCont.mul (continuous_fst.comp_continuousOn hGContD)))
          exact hfD.comp hSegCont.continuousOn hSegMem
        have hInt1 : IntervalIntegrable (fun t => (fN N (seg t)).1 * (b - a).1 + (fN N (seg t)).2 * (b - a).2)
            volume 0 1 :=
          (((continuous_fst.comp_continuousOn hfN_cont).mul continuousOn_const).add
            ((continuous_snd.comp_continuousOn hfN_cont).mul continuousOn_const)).intervalIntegrable_of_Icc
            zero_le_one
        have hInt2 : IntervalIntegrable (fun t => (f (seg t)).1 * (b - a).1 + (f (seg t)).2 * (b - a).2)
            volume 0 1 :=
          (((continuous_fst.comp_continuousOn hf_cont).mul continuousOn_const).add
            ((continuous_snd.comp_continuousOn hf_cont).mul continuousOn_const)).intervalIntegrable_of_Icc
            zero_le_one
        rw [segInt, segInt, ← intervalIntegral.integral_sub hInt1 hInt2]
        have hBoundPt : ∀ t ∈ Ioc (0 : ℝ) 1,
            ‖((fN N (seg t)).1 * (b - a).1 + (fN N (seg t)).2 * (b - a).2) -
                ((f (seg t)).1 * (b - a).1 + (f (seg t)).2 * (b - a).2)‖ ≤
              (M_c / (1 - Real.exp (-(3 / 2 : ℝ)))) * (Real.exp (-(3 / 2 : ℝ))) ^ N * L_ab := by
          intro t ht
          have htIcc : t ∈ Icc (0 : ℝ) 1 := ⟨ht.1.le, ht.2⟩
          have hSubEq : ((fN N (seg t)).1 * (b - a).1 + (fN N (seg t)).2 * (b - a).2) -
              ((f (seg t)).1 * (b - a).1 + (f (seg t)).2 * (b - a).2) =
              (hN N (seg t) - h (seg t)) * ((G (seg t)).2 * (b - a).1 - (G (seg t)).1 * (b - a).2) := by
            dsimp [fN, f]
            ring
          rw [Real.norm_eq_abs, hSubEq, abs_mul]
          have h1 : |hN N (seg t) - h (seg t)| ≤
              (M_c / (1 - Real.exp (-(3 / 2 : ℝ)))) * (Real.exp (-(3 / 2 : ℝ))) ^ N :=
            hNUnif N (seg t) (hSegMem t htIcc)
          have hG1 : |(G (seg t)).1| ≤ M_G := (norm_fst_le _).trans (htG htIcc)
          have hG2 : |(G (seg t)).2| ≤ M_G := (norm_snd_le _).trans (htG htIcc)
          have h2 : |(G (seg t)).2 * (b - a).1 - (G (seg t)).1 * (b - a).2| ≤ L_ab := by
            calc
              |(G (seg t)).2 * (b - a).1 - (G (seg t)).1 * (b - a).2|
                  ≤ |(G (seg t)).2 * (b - a).1| + |(G (seg t)).1 * (b - a).2| := abs_sub _ _
              _ = |(G (seg t)).2| * |(b - a).1| + |(G (seg t)).1| * |(b - a).2| := by
                  simp only [abs_mul]
              _ ≤ M_G * |(b - a).1| + M_G * |(b - a).2| := by gcongr
              _ = L_ab := by dsimp [L_ab]; ring
          exact mul_le_mul h1 h2 (abs_nonneg _) (by
            have hDen : 0 < 1 - Real.exp (-(3 / 2 : ℝ)) :=
              sub_pos.mpr (Real.exp_lt_one_iff.mpr (by norm_num))
            positivity)
        have hBoundInt := intervalIntegral.norm_integral_le_of_norm_le zero_le_one
          (ae_of_all _ hBoundPt) (intervalIntegrable_const (μ := volume))
        rw [Real.norm_eq_abs] at hBoundInt
        exact hBoundInt.trans_eq (by rw [intervalIntegral.integral_const, sub_zero, one_smul])
      have hZeroLim : Tendsto (fun N : ℕ =>
          ((M_c / (1 - Real.exp (-(3 / 2 : ℝ)))) * (Real.exp (-(3 / 2 : ℝ))) ^ N) * L_ab)
          atTop (𝓝 0) := by
        have hPow : Tendsto (fun N : ℕ => (Real.exp (-(3 / 2 : ℝ))) ^ N) atTop (𝓝 0) :=
          tendsto_pow_atTop_nhds_zero_of_lt_one (Real.exp_pos _).le (Real.exp_lt_one_iff.mpr (by norm_num))
        simpa using (hPow.const_mul (M_c / (1 - Real.exp (-(3 / 2 : ℝ))))).mul_const L_ab
      exact tendsto_iff_norm_sub_tendsto_zero.mpr
        (squeeze_zero (fun _ => norm_nonneg _) (fun N => (Real.norm_eq_abs _).symm ▸ hEst N) hZeroLim)
    have hDiffLim : Tendsto (fun N : ℕ => segInt (fN N) v₀ v₁ + segInt (fN N) v₁ v₂ - segInt (fN N) v₀ v₂)
        atTop (𝓝 (segInt f v₀ v₁ + segInt f v₁ v₂ - segInt f v₀ v₂)) :=
      ((hSegLim v₀ hv₀ v₁ hv₁).add (hSegLim v₁ hv₁ v₂ hv₂)).sub (hSegLim v₀ hv₀ v₂ hv₂)
    have hZeroNorm : Tendsto (fun N : ℕ => |segInt (fN N) v₀ v₁ + segInt (fN N) v₁ v₂ - segInt (fN N) v₀ v₂|)
        atTop (𝓝 0) := by
      have hExpZero : Tendsto (fun N : ℕ => detV * (Real.exp (-(3 / 2 : ℝ) * (N : ℝ)) * M_c))
          atTop (𝓝 0) := by
        have hPow : Tendsto (fun N : ℕ => (Real.exp (-(3 / 2 : ℝ))) ^ N) atTop (𝓝 0) :=
          tendsto_pow_atTop_nhds_zero_of_lt_one (Real.exp_pos _).le (Real.exp_lt_one_iff.mpr (by norm_num))
        have hEq : (fun N : ℕ => detV * (Real.exp (-(3 / 2 : ℝ) * (N : ℝ)) * M_c)) =
            fun N : ℕ => detV * ((Real.exp (-(3 / 2 : ℝ))) ^ N * M_c) := by
          funext N
          rw [← Real.exp_natCast_mul]
          ring_nf
        rw [hEq]
        simpa using ((hPow.mul_const M_c).const_mul detV)
      exact squeeze_zero (fun _ => abs_nonneg _) hBoundN hExpZero
    exact abs_eq_zero.mp (tendsto_nhds_unique (hDiffLim.abs) hZeroNorm)
  let H : Plane → ℝ := fun x => segInt f x₀ x
  let dH_map : Plane → (Plane →L[ℝ] ℝ) := fun x =>
    (f x).1 • ContinuousLinearMap.fst ℝ ℝ ℝ + (f x).2 • ContinuousLinearMap.snd ℝ ℝ ℝ
  have hGContD : ContinuousOn G D := fun x hx => (hGDiff x hx).continuousAt.continuousWithinAt
  have hfContD : ContinuousOn f D :=
    ((continuous_fst.comp_continuousOn hGContD).add
      (hhCont.mul (continuous_snd.comp_continuousOn hGContD))).prodMk
      ((continuous_snd.comp_continuousOn hGContD).sub
      (hhCont.mul (continuous_fst.comp_continuousOn hGContD)))
  have hHDeriv : ∀ x ∈ D, HasFDerivAt H (dH_map x) x := by
    intro x hx
    rw [hasFDerivAt_iff_isLittleO_nhds_zero]
    rw [Asymptotics.isLittleO_iff]
    intro ε hε
    have hfAt : ContinuousAt f x := (hfContD.continuousAt (hDOpen.mem_nhds hx))
    obtain ⟨r₁, hr₁Pos, hr₁Sub⟩ := Metric.isOpen_iff.mp hDOpen x hx
    obtain ⟨r₂, hr₂Pos, hr₂Bound⟩ := Metric.continuousAt_iff.mp hfAt (ε / 2) (half_pos hε)
    let r : ℝ := min r₁ r₂
    have hrPos : 0 < r := lt_min hr₁Pos hr₂Pos
    filter_upwards [Metric.ball_mem_nhds (0 : Plane) hrPos] with y hy
    have hyBall1 : x + y ∈ Metric.ball x r₁ := by
      rw [Metric.mem_ball, dist_self_add_left]
      exact lt_of_lt_of_le (mem_ball_zero_iff.mp hy) (min_le_left _ _)
    have hxyD : x + y ∈ D := hr₁Sub hyBall1
    have hDiffEq : H (x + y) - H x - dH_map x y =
        ∫ t in (0 : ℝ)..1,
          ((f (x + t • y) - f x).1 * y.1 + (f (x + t • y) - f x).2 * y.2) := by
      have hTri : H (x + y) - H x = segInt f x (x + y) :=
        segInt_add_of_zero_triangle (hTriZero x₀ hx₀D x hx (x + y) hxyD)
      rw [hTri]
      have hSegCont : ContinuousOn (fun t : ℝ => f (x + t • y)) (Icc (0 : ℝ) 1) := by
        refine hfContD.comp (continuous_const.add (continuous_id.smul continuous_const)).continuousOn
          fun (t : ℝ) ht => ?_
        have hEq : x + t • y = (1 - t) • x + t • (x + y) := by ext <;> simp <;> ring
        rw [hEq]
        exact hDConv hx hxyD (sub_nonneg.mpr ht.2) ht.1 (by ring)
      have hInt1 : IntervalIntegrable (fun t => (f (x + t • y)).1 * y.1 + (f (x + t • y)).2 * y.2)
          volume 0 1 :=
        (((continuous_fst.comp_continuousOn hSegCont).mul (continuousOn_const (c := y.1))).add
          ((continuous_snd.comp_continuousOn hSegCont).mul (continuousOn_const (c := y.2)))).intervalIntegrable_of_Icc
          zero_le_one
      have hMapEq : dH_map x y = ∫ _ in (0 : ℝ)..1, ((f x).1 * y.1 + (f x).2 * y.2) := by
        rw [intervalIntegral.integral_const, sub_zero, one_smul]
        simp [dH_map]
      rw [segInt, hMapEq]
      simp only [add_sub_cancel_left]
      rw [← intervalIntegral.integral_sub hInt1 intervalIntegrable_const]
      refine intervalIntegral.integral_congr fun t _ => ?_
      simp only [Prod.fst_sub, Prod.snd_sub]
      ring
    rw [Real.norm_eq_abs, hDiffEq]
    have hBoundPt : ∀ t ∈ Ioc (0 : ℝ) 1,
        ‖(f (x + t • y) - f x).1 * y.1 + (f (x + t • y) - f x).2 * y.2‖ ≤ ε * ‖y‖ := by
      intro t ht
      have ht01 : t ∈ Icc (0 : ℝ) 1 := ⟨ht.1.le, ht.2⟩
      have hDist : dist (x + t • y) x < r₂ := by
        rw [dist_self_add_left, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht01.1]
        calc
          t * ‖y‖ ≤ 1 * ‖y‖ := mul_le_mul_of_nonneg_right ht01.2 (norm_nonneg y)
          _ = ‖y‖ := one_mul _
          _ < r := mem_ball_zero_iff.mp hy
          _ ≤ r₂ := min_le_right _ _
      have hfClose : ‖f (x + t • y) - f x‖ < ε / 2 := by
        simpa only [dist_eq_norm] using hr₂Bound hDist
      have h1 : |(f (x + t • y) - f x).1| ≤ ε / 2 := (norm_fst_le _).trans hfClose.le
      have h2 : |(f (x + t • y) - f x).2| ≤ ε / 2 := (norm_snd_le _).trans hfClose.le
      have hy1 : |y.1| ≤ ‖y‖ := norm_fst_le y
      have hy2 : |y.2| ≤ ‖y‖ := norm_snd_le y
      rw [Real.norm_eq_abs]
      calc
        |(f (x + t • y) - f x).1 * y.1 + (f (x + t • y) - f x).2 * y.2|
            ≤ |(f (x + t • y) - f x).1 * y.1| + |(f (x + t • y) - f x).2 * y.2| := abs_add_le _ _
        _ = |(f (x + t • y) - f x).1| * |y.1| + |(f (x + t • y) - f x).2| * |y.2| := by
            simp only [abs_mul]
        _ ≤ (ε / 2) * ‖y‖ + (ε / 2) * ‖y‖ := by gcongr
        _ = ε * ‖y‖ := by ring
    have hBoundInt := intervalIntegral.norm_integral_le_of_norm_le zero_le_one
      (ae_of_all _ hBoundPt) (intervalIntegrable_const (μ := volume))
    rw [Real.norm_eq_abs] at hBoundInt
    exact hBoundInt.trans_eq (by rw [intervalIntegral.integral_const, sub_zero, one_smul])
  have hHC1 : ContDiffOn ℝ 1 H D := by
    rw [show (1 : WithTop ℕ∞) = (0 : ℕ) + 1 by norm_num]
    rw [contDiffOn_succ_iff_fderiv_of_isOpen hDOpen]
    refine ⟨fun x hx => (hHDeriv x hx).differentiableAt.differentiableWithinAt, ?_, ?_⟩
    · simp
    · rw [show (0 : ℕ) = (0 : WithTop ℕ∞) from rfl, contDiffOn_zero]
      have hdHCont : ContinuousOn dH_map D :=
        ((continuous_fst.comp_continuousOn hfContD).smul continuousOn_const).add
          ((continuous_snd.comp_continuousOn hfContD).smul continuousOn_const)
      exact hdHCont.congr fun x hx => (hHDeriv x hx).fderiv
  refine ⟨H, hHC1, ?_, ?_⟩
  · intro x hx
    rw [(hHDeriv x hx).fderiv]
    simp only [dH_map, f, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul]
    ring
  · intro x hx hGx
    rw [(hHDeriv x hx).fderiv]
    have hfx : f x = 0 := by
      dsimp [f]
      have hGx' : G x = 0 := hGx
      rw [hGx']
      simp
    simp [dH_map, hfx]

/-! ## Lemma 10 (`lem:speed`): Minimizing set `M` and backward speed bound -/

/-- A point `p` is a nonisolated stationary point of `G` if `G p = 0` and `p` is an accumulation
point of `{q | G q = 0}`. -/
def NonisolatedStationary (G : Plane → Plane) (p : Plane) : Prop :=
  G p = 0 ∧ p ∈ closure ({q | G q = 0} \ {p})

/-- The set `K` of nonisolated stationary points of `physicalAreaDrift Ψ` in `D = areaHalfDiskInterior L`. -/
def nonisolatedSet (Ψ : Scalar) (L : ℝ) : Set Plane :=
  {p ∈ areaHalfDiskInterior L | NonisolatedStationary (physicalAreaDrift Ψ) p}

/-- Euclidean squared norm on `Plane`. -/
def sqNorm (v : Plane) : ℝ := v.1 ^ 2 + v.2 ^ 2

lemma stationaryArcAt_nonisolated {G : Plane → Plane} {p : Plane}
    (hp : G p = 0) (hStat : StationaryArcAt G p) :
    NonisolatedStationary G p := by
  refine ⟨hp, Metric.mem_closure_iff.mpr fun r hr => ?_⟩
  obtain ⟨e, O, hO, hpO, hOS, he0, heSymm, hStatChart⟩ := hStat
  have hTargetOpen : IsOpen (e.target ∩ e.symm ⁻¹' (O ∩ Metric.ball p r)) :=
    e.continuousOn_symm.isOpen_inter_preimage e.open_target (hO.inter Metric.isOpen_ball)
  have hepMem : e p ∈ e.target ∩ e.symm ⁻¹' (O ∩ Metric.ball p r) := by
    refine ⟨e.map_source (hOS hpO), ?_⟩
    change e.symm (e p) ∈ O ∩ Metric.ball p r
    rw [e.left_inv (hOS hpO)]
    exact ⟨hpO, Metric.mem_ball_self hr⟩
  obtain ⟨δ, hδPos, hδSub⟩ := Metric.isOpen_iff.mp hTargetOpen (e p) hepMem
  let y : Plane := ((e p).1 + δ / 2, (e p).2)
  have hyDist : dist y (e p) < δ := by
    rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
    simp only [y, add_sub_cancel_left, sub_self, abs_zero]
    exact max_lt (by rw [abs_of_pos (half_pos hδPos)]; exact half_lt_self hδPos) hδPos
  have hyMem := hδSub (Metric.mem_ball.mpr hyDist)
  let q : Plane := e.symm y
  have hqO : q ∈ O := hyMem.2.1
  have hqBall : dist p q < r := (Metric.mem_ball'.mp hyMem.2.2)
  have heq : e q = y := e.right_inv hyMem.1
  have hqNe : q ≠ p := by
    intro hEq
    have := congrArg (fun z => (e z).1) hEq
    rw [heq] at this
    dsimp [y] at this
    linarith
  have hGq : G q = 0 := (hStatChart q hqO).mpr (by rw [heq]; exact he0)
  exact ⟨q, ⟨hGq, hqNe⟩, hqBall⟩

/-- Lemma 10(a) (`lem:speed`): On a cap `E`, `K ∩ closure E.domain ⊆ D` is compact and nonempty,
intersects `frontier E.domain` only at `E.foot`, and `H` attains a minimum `m` on it with
nonempty compact minimizing set `M`. -/
theorem lemma10_lyapunov_min_set {U Ψ : Scalar} {L : ℝ} (hΨ : SmoothAxisRegular Ψ)
    (E : EulerCap U Ψ L) {H : Plane → ℝ} (hHCont : ContinuousOn H (areaHalfDiskInterior L)) :
    let K := nonisolatedSet Ψ L
    (K ∩ closure E.domain ⊆ areaHalfDiskInterior L) ∧
    IsCompact (K ∩ closure E.domain) ∧
    (K ∩ closure E.domain).Nonempty ∧
    (K ∩ frontier E.domain = {E.foot}) ∧
    ∃ m : ℝ, (∀ x ∈ K ∩ closure E.domain, m ≤ H x) ∧
      ({x ∈ K ∩ closure E.domain | H x = m}).Nonempty ∧
      IsCompact {x ∈ K ∩ closure E.domain | H x = m} := by
  intro K
  let D := areaHalfDiskInterior L
  let G := physicalAreaDrift Ψ
  have hKSub : K ⊆ D := fun _ hx => hx.1
  have hFootInD : E.foot ∈ D := by
    obtain ⟨_, O, _, hFootO, hOSub, _, _, _, _⟩ := E.foot_chart
    exact (hOSub hFootO).1
  have hFootStatAt : StationaryArcAt G E.foot := by
    obtain ⟨e, O, hO, hFootO, hOSub, _, heFoot, heSymm, hStatChart⟩ := E.foot_chart
    refine ⟨e, O, hO, hFootO, fun p hp => (hOSub hp).2, by rw [heFoot], ?_, hStatChart⟩
    rw [heFoot]
    exact heSymm.of_le (by decide)
  have hFootK : E.foot ∈ K := ⟨hFootInD, stationaryArcAt_nonisolated E.foot_stationary hFootStatAt⟩
  have hFootMem : E.foot ∈ K ∩ closure E.domain := ⟨hFootK, frontier_subset_closure E.foot_frontier⟩
  have hInter : K ∩ frontier E.domain = {E.foot} := by
    ext x
    refine ⟨fun hx => E.only_boundary_stationary x hx.2 hx.1.2.1, fun hx => ?_⟩
    rw [hx]
    exact ⟨hFootK, E.foot_frontier⟩
  have hGContPos : ContinuousOn G {p : Plane | 0 < p.1} := fun p hp =>
    (physicalAreaDrift_contDiffAt hp hΨ.1.contDiffAt).continuousAt.continuousWithinAt
  have hClSubPos : closure E.domain ⊆ {p : Plane | 0 < p.1} := fun p hp =>
    E.positive_lower_radius.trans_le (E.closure_strip hp).1
  have hStatClSubD : ∀ p ∈ closure E.domain, G p = 0 → p ∈ D := by
    intro p hp hGp
    rw [closure_eq_interior_union_frontier, E.open_domain.interior_eq] at hp
    rcases hp with hpInt | hpFr
    · exact E.domain_interior hpInt
    · rw [E.only_boundary_stationary p hpFr hGp]
      exact hFootInD
  have hKCClosed : IsClosed (K ∩ closure E.domain) := by
    rw [← closure_eq_iff_isClosed]
    refine subset_antisymm ?_ subset_closure
    intro p hp
    have hpClE : p ∈ closure E.domain :=
      isClosed_closure.closure_subset_iff.mpr inter_subset_right hp
    have hGp : G p = 0 := by
      rw [Metric.mem_closure_iff] at hp
      by_contra hNe
      have hPos : 0 < dist (G p) 0 := dist_pos.mpr hNe
      obtain ⟨r, hrPos, hrSub⟩ := Metric.continuousOn_iff.mp hGContPos p (hClSubPos hpClE)
        (dist (G p) 0) hPos
      obtain ⟨q, hqK, hqDist⟩ := hp r hrPos
      have hqPos : 0 < q.1 := hClSubPos hqK.2
      have hGDist := hrSub q hqPos (dist_comm p q ▸ hqDist)
      have hGq : G q = 0 := hqK.1.2.1
      rw [hGq, dist_comm] at hGDist
      exact hGDist.false
    have hpD : p ∈ D := hStatClSubD p hpClE hGp
    have hpAcc : p ∈ closure ({q | G q = 0} \ {p}) := by
      rw [Metric.mem_closure_iff] at hp ⊢
      intro r hr
      obtain ⟨q, hqK, hqDist⟩ := hp r hr
      by_cases hqp : q = p
      · subst hqp
        exact Metric.mem_closure_iff.mp hqK.1.2.2 r hr
      · exact ⟨q, ⟨hqK.1.2.1, hqp⟩, hqDist⟩
    exact ⟨⟨hpD, hGp, hpAcc⟩, hpClE⟩
  have hECompact : IsCompact (closure E.domain) :=
    (halfDisk_isCompact L).of_isClosed_subset isClosed_closure
      (closure_minimal (E.domain_interior.trans areaHalfDiskInterior_subset_areaHalfDisk)
        (halfDisk_isCompact L).isClosed)
  have hKCCompact : IsCompact (K ∩ closure E.domain) :=
    hECompact.of_isClosed_subset hKCClosed inter_subset_right
  have hHOnKC : ContinuousOn H (K ∩ closure E.domain) :=
    hHCont.mono (inter_subset_left.trans hKSub)
  obtain ⟨xMin, hxMinMem, hxMin⟩ := hKCCompact.exists_isMinOn ⟨E.foot, hFootMem⟩ hHOnKC
  let m : ℝ := H xMin
  let M : Set Plane := {x ∈ K ∩ closure E.domain | H x = m}
  have hMEq : M = (K ∩ closure E.domain) ∩ H ⁻¹' {m} := rfl
  have hMClosed : IsClosed M := by
    rw [hMEq]
    exact hHOnKC.preimage_isClosed_of_isClosed hKCClosed isClosed_singleton
  have hMCompact : IsCompact M :=
    hKCCompact.of_isClosed_subset hMClosed fun _ hx => hx.1
  exact ⟨inter_subset_left.trans hKSub, hKCCompact, ⟨E.foot, hFootMem⟩, hInter, m,
    fun x hx => hxMin hx, ⟨xMin, hxMinMem, rfl⟩, hMCompact⟩

/-- Lemma 10(b) (`lem:speed`): On a cap `E`, there is a constant `L_G > 0` depending only on `Ψ, L`
such that every `x ∈ E.domain` on a positive regular level satisfies `|G(Φ_t^G(x))|^2 ≤ 2 L_G (H(x) - m)`
for all `t ≤ 0`. -/
theorem lemma10_backward_speed_bound {L : ℝ} (hL : 0 < L) {U Ω Ψ : Scalar}
    (hU : SmoothAxisRegular U) (hΨ : SmoothAxisRegular Ψ)
    (hEq : CriticalEquationsOn U Ω Ψ {p | 0 < p.1 ∧ radiusSquared p < L ^ 2})
    (hOut : StrictlyOutward Ψ L) (F : HalfDiskFlow Ψ L) (E : EulerCap U Ψ L)
    {H : Plane → ℝ} (hH : ContDiffOn ℝ 1 H (areaHalfDiskInterior L))
    (hLyap : ∀ x ∈ areaHalfDiskInterior L,
      fderiv ℝ H x (physicalAreaDrift Ψ x) = sqNorm (physicalAreaDrift Ψ x))
    (_hStatZero : ∀ x ∈ areaHalfDiskInterior L,
      physicalAreaDrift Ψ x = 0 → fderiv ℝ H x = 0)
    {m : ℝ} (hm : ∀ x ∈ nonisolatedSet Ψ L ∩ closure E.domain, m ≤ H x) :
    ∃ L_G : ℝ, 0 < L_G ∧
      ∀ x ∈ E.domain, IsPositiveRegularValue U L (angularMomentumSq U x) →
        ∀ t ≤ (0 : ℝ), sqNorm (physicalAreaDrift Ψ (F.flow x t)) ≤ 2 * L_G * (H x - m) := by
  let D := areaHalfDiskInterior L
  let G := physicalAreaDrift Ψ
  have hDOpen : IsOpen D := ActualHalfDiskEnergy.interior_open L
  obtain ⟨B, hB, hBEq⟩ := exists_c1_extension_of_boundary_drift hΨ
  let x₀ : Plane := (L ^ 2 / 4, 0)
  have hx₀Half : x₀ ∈ areaHalfDisk L :=
    ⟨by positivity, by change 2 * (L ^ 2 / 4) + (0 : ℝ) ^ 2 ≤ L ^ 2; nlinarith [sq_pos_of_pos hL]⟩
  obtain ⟨pB, _, hpB⟩ := (halfDisk_isCompact L).exists_isMaxOn ⟨x₀, hx₀Half⟩
    (hB.continuous_fderiv one_ne_zero).norm.continuousOn
  let M_DB : ℝ := 1 + ‖fderiv ℝ B pB‖
  have hMDB_pos : 0 < M_DB := by positivity
  let L_G : ℝ := 2 * M_DB
  have hLG_pos : 0 < L_G := by positivity
  have hDG_bound : ∀ y ∈ D, ‖fderiv ℝ G y (G y)‖ ≤ M_DB * ‖G y‖ := by
    intro y hy
    have hEqOn : B =ᶠ[𝓝 y] G := by
      filter_upwards [hDOpen.mem_nhds hy] with z hz
      exact (hBEq hz.1.le).trans (boundaryDrift_eq_physical hΨ hz.1)
    rw [← hEqOn.fderiv_eq, ← hEqOn.eq_of_nhds]
    exact ((fderiv ℝ B y).le_opNorm _).trans (mul_le_mul_of_nonneg_right
      ((hpB (areaHalfDiskInterior_subset_areaHalfDisk hy)).trans (by linarith)) (norm_nonneg _))
  refine ⟨L_G, hLG_pos, fun x hxE hxReg t ht => ?_⟩
  have hxD : x ∈ D := E.domain_interior hxE
  -- `F.flow x (-u) = E.flow.flow x (-u) ∈ E.domain` for all `u ≥ 0`
  have hFlowInCap : ∀ u ≥ (0 : ℝ), F.flow x (-u) ∈ E.domain := by
    intro u hu
    have hEqFlow : F.flow x (-u) = E.flow.flow x (-u) := by
      let γ₁ : ℝ → Plane := fun s => F.flow x (-s)
      let γ₂ : ℝ → Plane := fun s => E.flow.flow x (-s)
      have hD₁ : ∀ s ∈ Ico (0 : ℝ) u, HasDerivAt γ₁ (-F.field (γ₁ s)) s := fun s _ => by
        have h := (F.ode x (-s)).scomp s (hasDerivAt_id s).neg
        exact h.congr_deriv (by simp [γ₁])
      have hD₂ : ∀ s ∈ Ico (0 : ℝ) u, HasDerivAt γ₂ (-F.field (γ₂ s)) s := fun s hs => by
        have hMemE : γ₂ s ∈ E.domain := E.flow.backward x hxE s hs.1
        have hMemD : γ₂ s ∈ D := E.domain_interior hMemE
        have hG₁ : F.field (γ₂ s) = G (γ₂ s) := F.agrees_on_interior hMemD
        have hG₂ : E.flow.field (γ₂ s) = G (γ₂ s) :=
          (E.flow_germ_strip (γ₂ s) (E.closure_strip (subset_closure hMemE))).eq_of_nhds
        have h := (E.flow.ode x (-s)).scomp s (hasDerivAt_id s).neg
        refine h.congr_deriv ?_
        rw [hG₁, hG₂]
        simp [γ₂]
      have hDist := dist_le_of_trajectories_ODE (a := 0) (b := u) (v := fun _ => -F.field)
        (fun _ => F.lipschitz.neg)
        (fun s _ => ((F.ode x (-s)).scomp s (hasDerivAt_id s).neg).continuousAt.continuousWithinAt)
        (fun s hs => (hD₁ s hs).hasDerivWithinAt)
        (fun s _ => ((E.flow.ode x (-s)).scomp s (hasDerivAt_id s).neg).continuousAt.continuousWithinAt)
        (fun s hs => (hD₂ s hs).hasDerivWithinAt)
        (δ := 0) (by simp [F.at_zero, E.flow.at_zero]) u ⟨hu, le_rfl⟩
      exact dist_le_zero.mp (by simpa only [Function.comp_apply, γ₁, γ₂, zero_mul] using hDist)
    rw [hEqFlow]
    exact E.flow.backward x hxE u hu
  -- Backward convergence to `p_x = arc.curve 0 ∈ nonisolatedSet Ψ L ∩ closure E.domain ⊆ D`
  obtain ⟨arc, _, _, hp_xD, hGp_x, hStatArc, _, hLim⟩ :=
    lemma8_part_ii_regular_level_arc hL hU hΨ hEq hOut hxReg hxD rfl F
  let p_x : Plane := arc.curve 0
  have hp_xK : p_x ∈ nonisolatedSet Ψ L := ⟨hp_xD, stationaryArcAt_nonisolated hGp_x hStatArc⟩
  have hp_xCl : p_x ∈ closure E.domain := by
    refine mem_closure_of_tendsto hLim ?_
    filter_upwards [eventually_le_atBot (0 : ℝ)] with s hs
    have hEqS : F.flow x s = F.flow x (-(-s)) := by ring_nf
    rw [hEqS]
    exact hFlowInCap (-s) (neg_nonneg.mpr hs)
  have hm_le : m ≤ H p_x := hm p_x ⟨hp_xK, hp_xCl⟩
  -- Derivative of `H (F.flow x s)` and `sqNorm (G (F.flow x s))` for `s ≤ 0`
  have hHOrbitDeriv : ∀ s ≤ (0 : ℝ),
      HasDerivAt (fun r => H (F.flow x r)) (sqNorm (G (F.flow x s))) s := by
    intro s hs
    have hsD : F.flow x s ∈ D := by
      have hEqS : F.flow x s = F.flow x (-(-s)) := by ring_nf
      rw [hEqS]
      exact F.backward_mem x hxD (-s) (neg_nonneg.mpr hs)
    have hHD : DifferentiableAt ℝ H (F.flow x s) :=
      (hH.differentiableOn (by simp)).differentiableAt (hDOpen.mem_nhds hsD)
    have hFlowDeriv : HasDerivAt (F.flow x) (G (F.flow x s)) s := by
      have h := F.ode x s
      rw [F.agrees_on_interior hsD] at h
      exact h
    have hComp := hHD.hasFDerivAt.comp_hasDerivAt s hFlowDeriv
    exact hComp.congr_deriv (hLyap (F.flow x s) hsD)
  have hSqOrbitDeriv : ∀ s ≤ (0 : ℝ),
      ∃ d_sq : ℝ, HasDerivAt (fun r => sqNorm (G (F.flow x r))) d_sq s ∧
        |d_sq| ≤ 2 * L_G * sqNorm (G (F.flow x s)) := by
    intro s hs
    have hsD : F.flow x s ∈ D := by
      have hEqS : F.flow x s = F.flow x (-(-s)) := by ring_nf
      rw [hEqS]
      exact F.backward_mem x hxD (-s) (neg_nonneg.mpr hs)
    let y : Plane := F.flow x s
    have hGD : DifferentiableAt ℝ G y :=
      ((physicalAreaDrift_contDiffAt hsD.1 hΨ.1.contDiffAt).differentiableAt (by simp))
    have hFlowDeriv : HasDerivAt (F.flow x) (G y) s := by
      have h := F.ode x s
      rw [F.agrees_on_interior hsD] at h
      exact h
    have hGOrbit : HasDerivAt (fun r => G (F.flow x r)) (fderiv ℝ G y (G y)) s :=
      hGD.hasFDerivAt.comp_hasDerivAt s hFlowDeriv
    have h1 := (hasFDerivAt_fst.comp_hasDerivAt s hGOrbit).pow 2
    have h2 := (hasFDerivAt_snd.comp_hasDerivAt s hGOrbit).pow 2
    let d_sq : ℝ := 2 * (G y).1 ^ (2 - 1) * (fderiv ℝ G y (G y)).1 +
      2 * (G y).2 ^ (2 - 1) * (fderiv ℝ G y (G y)).2
    refine ⟨d_sq, ?_, ?_⟩
    · exact (h1.add h2).congr_deriv (by dsimp [d_sq])
    · have hdEq : d_sq = 2 * ((G y).1 * (fderiv ℝ G y (G y)).1 + (G y).2 * (fderiv ℝ G y (G y)).2) := by
        dsimp [d_sq]
        ring
      rw [hdEq, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      have hA : |(G y).1 * (fderiv ℝ G y (G y)).1| ≤ |(G y).1| * (M_DB * ‖G y‖) := by
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left ((norm_fst_le _).trans (hDG_bound y hsD)) (abs_nonneg _)
      have hB : |(G y).2 * (fderiv ℝ G y (G y)).2| ≤ |(G y).2| * (M_DB * ‖G y‖) := by
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left ((norm_snd_le _).trans (hDG_bound y hsD)) (abs_nonneg _)
      have hSumNorm : |(G y).1| + |(G y).2| ≥ ‖G y‖ := by
        rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
        exact max_le (le_add_of_nonneg_right (abs_nonneg _)) (le_add_of_nonneg_left (abs_nonneg _))
      have hSqIneq : (|(G y).1| + |(G y).2|) ^ 2 ≤ 2 * sqNorm (G y) := by
        dsimp [sqNorm]
        nlinarith [sq_nonneg (|(G y).1| - |(G y).2|), sq_abs (G y).1, sq_abs (G y).2]
      calc
        2 * |(G y).1 * (fderiv ℝ G y (G y)).1 + (G y).2 * (fderiv ℝ G y (G y)).2|
            ≤ 2 * (|(G y).1 * (fderiv ℝ G y (G y)).1| + |(G y).2 * (fderiv ℝ G y (G y)).2|) := by
              gcongr; exact abs_add_le _ _
        _ ≤ 2 * (|(G y).1| * (M_DB * ‖G y‖) + |(G y).2| * (M_DB * ‖G y‖)) := by gcongr
        _ = 2 * M_DB * ((|(G y).1| + |(G y).2|) * ‖G y‖) := by ring
        _ ≤ 2 * M_DB * (|(G y).1| + |(G y).2|) ^ 2 := by
              gcongr
              calc
                (|(G y).1| + |(G y).2|) * ‖G y‖
                    ≤ (|(G y).1| + |(G y).2|) * (|(G y).1| + |(G y).2|) :=
                      mul_le_mul_of_nonneg_left hSumNorm (by positivity)
                _ = (|(G y).1| + |(G y).2|) ^ 2 := by ring
        _ ≤ 2 * M_DB * (2 * sqNorm (G y)) := by gcongr
        _ = 2 * L_G * sqNorm (G y) := by dsimp [L_G]; ring
  -- Integral bounds over `[-T, t]` and `[-T, 0]` for `T ≥ -t + 1`
  have hBoundT : ∀ T ≥ -t + 1,
      sqNorm (G (F.flow x t)) - sqNorm (G (F.flow x (-T))) ≤
        2 * L_G * (H x - H (F.flow x (-T))) := by
    intro T hT
    have hNegT_le_t : -T ≤ t := by linarith
    have hT0 : 0 ≤ T := by linarith
    have hContOrb : Continuous (F.flow x) :=
      continuous_iff_continuousAt.mpr fun s => (F.ode x s).continuousAt
    have hSqOrbCont : ContinuousOn (fun s => sqNorm (G (F.flow x s))) (Icc (-T) 0) := by
      intro s hs
      have hsD : F.flow x s ∈ D := by
        have hEqS : F.flow x s = F.flow x (-(-s)) := by ring_nf
        rw [hEqS]
        exact F.backward_mem x hxD (-s) (neg_nonneg.mpr hs.2)
      have hGContAt : ContinuousAt G (F.flow x s) :=
        (physicalAreaDrift_contDiffAt hsD.1 hΨ.1.contDiffAt).continuousAt
      exact (((continuousAt_fst.comp (hGContAt.comp hContOrb.continuousAt)).pow 2).add
        ((continuousAt_snd.comp (hGContAt.comp hContOrb.continuousAt)).pow 2)).continuousWithinAt
    have hSqInt_0 : IntervalIntegrable (fun s => sqNorm (G (F.flow x s))) volume (-T) 0 :=
      hSqOrbCont.intervalIntegrable_of_Icc (by linarith)
    have hSqInt_t : IntervalIntegrable (fun s => sqNorm (G (F.flow x s))) volume (-T) t :=
      (hSqOrbCont.mono (Icc_subset_Icc_right ht)).intervalIntegrable_of_Icc hNegT_le_t
    have hHInt : (∫ s in (-T)..0, sqNorm (G (F.flow x s))) = H x - H (F.flow x (-T)) := by
      have hEq := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun s hs => hHOrbitDeriv s (by rw [uIcc_of_le (by linarith : -T ≤ 0)] at hs; exact hs.2))
        hSqInt_0
      simpa [F.at_zero] using hEq
    -- Upper bound `sqNorm(G(F.flow x t)) - sqNorm(G(F.flow x (-T)))` via mean-value integral
    let d_sq_fn : ℝ → ℝ := fun s =>
      2 * ((G (F.flow x s)).1 * (fderiv ℝ G (F.flow x s) (G (F.flow x s))).1 +
        (G (F.flow x s)).2 * (fderiv ℝ G (F.flow x s) (G (F.flow x s))).2)
    have hdDeriv : ∀ s ∈ uIcc (-T) t,
        HasDerivAt (fun r => sqNorm (G (F.flow x r))) (d_sq_fn s) s := by
      intro s hs
      rw [uIcc_of_le hNegT_le_t] at hs
      have hsNonpos : s ≤ 0 := hs.2.trans ht
      have hsD : F.flow x s ∈ D := by
        have hEqS : F.flow x s = F.flow x (-(-s)) := by ring_nf
        rw [hEqS]
        exact F.backward_mem x hxD (-s) (neg_nonneg.mpr hsNonpos)
      have hGD : DifferentiableAt ℝ G (F.flow x s) :=
        ((physicalAreaDrift_contDiffAt hsD.1 hΨ.1.contDiffAt).differentiableAt (by simp))
      have hFlowDeriv : HasDerivAt (F.flow x) (G (F.flow x s)) s := by
        have h := F.ode x s
        rw [F.agrees_on_interior hsD] at h
        exact h
      have hGOrbit := hGD.hasFDerivAt.comp_hasDerivAt s hFlowDeriv
      have h1 := (hasFDerivAt_fst.comp_hasDerivAt s hGOrbit).pow 2
      have h2 := (hasFDerivAt_snd.comp_hasDerivAt s hGOrbit).pow 2
      exact (h1.add h2).congr_deriv (by dsimp [d_sq_fn]; ring)
    have hdCont : ContinuousOn d_sq_fn (Icc (-T) t) := by
      intro s hs
      have hsNonpos : s ≤ 0 := hs.2.trans ht
      have hsD : F.flow x s ∈ D := by
        have hEqS : F.flow x s = F.flow x (-(-s)) := by ring_nf
        rw [hEqS]
        exact F.backward_mem x hxD (-s) (neg_nonneg.mpr hsNonpos)
      have hGContAt : ContinuousAt G (F.flow x s) :=
        (physicalAreaDrift_contDiffAt hsD.1 hΨ.1.contDiffAt).continuousAt
      have hDFContAt : ContinuousAt (fderiv ℝ G) (F.flow x s) :=
        ((physicalAreaDrift_contDiffAt hsD.1 hΨ.1.contDiffAt).continuousAt_fderiv (by simp))
      have hFlowAt : ContinuousAt (F.flow x) s := hContOrb.continuousAt
      have hProd : ContinuousAt (fun r => (G (F.flow x r), fderiv ℝ G (F.flow x r) (G (F.flow x r)))) s :=
        (hGContAt.comp hFlowAt).prodMk ((hDFContAt.comp hFlowAt).clm_apply (hGContAt.comp hFlowAt))
      have hPolCont : Continuous (fun q : Plane × Plane => 2 * (q.1.1 * q.2.1 + q.1.2 * q.2.2)) := by
        fun_prop
      exact (hPolCont.continuousAt.comp hProd).continuousWithinAt
    have hdIntEq : sqNorm (G (F.flow x t)) - sqNorm (G (F.flow x (-T))) =
        ∫ s in (-T)..t, d_sq_fn s :=
      (intervalIntegral.integral_eq_sub_of_hasDerivAt hdDeriv
        (hdCont.intervalIntegrable_of_Icc hNegT_le_t)).symm
    have hdLe : ∫ s in (-T)..t, d_sq_fn s ≤ ∫ s in (-T)..t, 2 * L_G * sqNorm (G (F.flow x s)) := by
      refine intervalIntegral.integral_mono_on hNegT_le_t (hdCont.intervalIntegrable_of_Icc hNegT_le_t)
        (hSqInt_t.const_mul (2 * L_G)) fun s hs => ?_
      have hsNonpos : s ≤ 0 := hs.2.trans ht
      obtain ⟨d_sq, hdS, hdB⟩ := hSqOrbitDeriv s hsNonpos
      have hEqD : d_sq = d_sq_fn s :=
        hdS.unique (hdDeriv s (by rw [uIcc_of_le hNegT_le_t]; exact hs))
      rw [← hEqD]
      exact (le_abs_self d_sq).trans hdB
    have hMonoInt : ∫ s in (-T)..t, sqNorm (G (F.flow x s)) ≤
        ∫ s in (-T)..0, sqNorm (G (F.flow x s)) := by
      have hInt_t0 : 0 ≤ ∫ s in t..0, sqNorm (G (F.flow x s)) :=
        intervalIntegral.integral_nonneg ht fun s _ => by dsimp [sqNorm]; positivity
      have hAdd := intervalIntegral.integral_add_adjacent_intervals hSqInt_t
        ((hSqOrbCont.mono (Icc_subset_Icc_left hNegT_le_t)).intervalIntegrable_of_Icc ht)
      linarith
    calc
      sqNorm (G (F.flow x t)) - sqNorm (G (F.flow x (-T)))
          = ∫ s in (-T)..t, d_sq_fn s := hdIntEq
      _ ≤ 2 * L_G * ∫ s in (-T)..t, sqNorm (G (F.flow x s)) := by
            rw [← intervalIntegral.integral_const_mul]
            exact hdLe
      _ ≤ 2 * L_G * ∫ s in (-T)..0, sqNorm (G (F.flow x s)) := by gcongr
      _ = 2 * L_G * (H x - H (F.flow x (-T))) := by rw [hHInt]
  -- Pass `T → ∞` using `F.flow x (-T) → p_x`, `G p_x = 0`, `H p_x ≥ m`
  have hLimNeg : Tendsto (fun T : ℝ => F.flow x (-T)) atTop (𝓝 p_x) :=
    hLim.comp tendsto_neg_atTop_atBot
  have hGLim : Tendsto (fun T : ℝ => sqNorm (G (F.flow x (-T)))) atTop (𝓝 0) := by
    have hGContAt : ContinuousAt G p_x :=
      (physicalAreaDrift_contDiffAt hp_xD.1 hΨ.1.contDiffAt).continuousAt
    have hSqLim : Tendsto (fun T : ℝ => sqNorm (G (F.flow x (-T)))) atTop (𝓝 (sqNorm (G p_x))) :=
      (((continuousAt_fst.comp hGContAt).pow 2).add
        ((continuousAt_snd.comp hGContAt).pow 2)).tendsto.comp hLimNeg
    have hGp_x' : G p_x = 0 := hGp_x
    rw [hGp_x'] at hSqLim
    simpa [sqNorm] using hSqLim
  have hHLim : Tendsto (fun T : ℝ => H (F.flow x (-T))) atTop (𝓝 (H p_x)) :=
    (hH.continuousOn.continuousAt (hDOpen.mem_nhds hp_xD)).tendsto.comp hLimNeg
  have hLHSLim : Tendsto (fun T : ℝ => sqNorm (G (F.flow x t)) - sqNorm (G (F.flow x (-T))))
      atTop (𝓝 (sqNorm (G (F.flow x t)))) := by
    simpa using tendsto_const_nhds.sub hGLim
  have hRHSLim : Tendsto (fun T : ℝ => 2 * L_G * (H x - H (F.flow x (-T))))
      atTop (𝓝 (2 * L_G * (H x - H p_x))) :=
    (tendsto_const_nhds.sub hHLim).const_mul (2 * L_G)
  have hFinal : sqNorm (G (F.flow x t)) ≤ 2 * L_G * (H x - H p_x) :=
    le_of_tendsto_of_tendsto hLHSLim hRHSLim
      ((eventually_ge_atTop (-t + 1)).mono fun T hT => hBoundT T hT)
  exact hFinal.trans (by nlinarith [hm_le, hLG_pos])

end

end CurrentEuler.Section2
