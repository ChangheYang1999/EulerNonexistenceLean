import Section2Global
import Section2Manifold
import Section3Confinement
import AppendixBAnalytic
import InletAnalyticWall
import VacuumWallDirichletComparison
import InletWallFlattening
import Geometry

/-!
# Section 3.4: Analytic Fibers, Continuation into Vacuum, and Local Minimizers

Formalizes the analytic continuation into vacuum strips and the completion of Proposition 11
(`prop:local-min`) in Section 3.4 of `main.tex`:
- `lemma16_vacuum_continuation`: Lemma 16 (`lem:cont`, continuation into vacuum).
- `confinement_I_subset_S`: Exclusion of vacuum strips (`I ⊆ S`).
- `proposition11_local_min`: Proposition 11 (`Prop11LocalMinStatement`).
-/

open Filter Function Metric Set
open scoped Topology ContDiff

namespace CurrentEuler.Section3

open CriticalEuler
open CriticalEuler.HalfDiskFlux
open CriticalEuler.ActualEulerCap
open CriticalEuler.CompactIntervalPatches (AmbientIntervalChart)
open CriticalEuler.CapLevels
open CriticalEuler.Flow (xBasis zBasis determinant_entries)
open CriticalEuler.Geometry (analytic_stationary_half_arc_in_flattened_wall)
open CriticalEuler.OffAxisChartEquations (physicalAreaDrift physicalAreaDrift_contDiffAt)
open CriticalEuler.InletAnalyticWall (physical_inlet_wall_stream_trace)
open CriticalEuler.InletWallFlattening (positiveFirst positiveSecond wallSwap
  analytic_wall_flattening_for_actual_chart)
open CriticalEuler.VacuumWallDirichletComparison (physical_vacuum_wall_stream_comparison
  physical_drift_comparison_from_stream)
open CriticalEuler.StationaryWallRecenter (fiberSide)
open CurrentEuler.Section2
open CurrentEuler.AppendixB

noncomputable section

private lemma mem_domain_of_mem_Q₁ {U Ψ : Scalar} {L : ℝ} {E : EulerCap U Ψ L} {e : Plane}
    (cc : ConfinementChart U Ψ L E e) {p : Plane} (hp : p ∈ cc.Q₁) :
    cc.chart.X p ∈ E.domain ∧ cc.chart.X p ∈ areaHalfDiskInterior L := by
  have hQstar : p ∈ cc.chart.Q_star := cc.hQ₁_sub hp
  have hUX : cc.chart.X p ∈ cc.chart.U_X := by
    rw [cc.chart.hU_X_eq]
    exact ⟨p, hQstar, rfl⟩
  exact cc.chart.geom.hU_q_sub (cc.chart.U_X_sub hUX)

private lemma mem_domain_of_q {U Ψ : Scalar} {L : ℝ} {E : EulerCap U Ψ L} {e : Plane}
    (cc : ConfinementChart U Ψ L E e) {s : ℝ} (hs : s ∈ cc.I) :
    cc.chart.geom.q s ∈ areaHalfDiskInterior L :=
  (cc.chart.geom.hU_q_sub (cc.chart.geom.q_mem s (cc.chart.hI_star_sub (cc.hI_sub hs)))).2

private lemma angularMomentumSq_deriv_zero_off_S {U Ψ : Scalar} {L : ℝ}
    {E : EulerCap U Ψ L} {e : Plane}
    (hU : SmoothAxisRegular U)
    (cc : ConfinementChart U Ψ L E e) {p : Plane} (hp : p ∈ cc.Q₁) (hpS : p.2 ∉ cc.chart.geom.S) :
    fderiv ℝ (angularMomentumSq U) (cc.chart.X p) = 0 := by
  have hS_closed_in_I : closure cc.chart.geom.S ∩ cc.I = cc.chart.geom.S ∩ cc.I := by
    ext t
    refine ⟨fun ⟨ht_cl, ht_I⟩ => ⟨?_, ht_I⟩, fun ⟨ht_S, ht_I⟩ => ⟨subset_closure ht_S, ht_I⟩⟩
    have ht_I₀ : t ∈ cc.chart.geom.I₀ := cc.chart.hI_star_sub (cc.hI_sub ht_I)
    have hMem : t ∈ closure cc.chart.geom.S ∩ cc.chart.geom.I₀ := ⟨ht_cl, ht_I₀⟩
    rwa [cc.chart.geom.S_rel_closed] at hMem
  have hOpen_diff : IsOpen (cc.I \ cc.chart.geom.S) := by
    have hEq : cc.I \ cc.chart.geom.S = cc.I ∩ (closure cc.chart.geom.S)ᶜ := by
      ext t
      refine ⟨fun ⟨htI, hntS⟩ => ⟨htI, fun hcl => hntS ?_⟩,
        fun ⟨htI, hncl⟩ => ⟨htI, fun hS => hncl (subset_closure hS)⟩⟩
      have h1 : t ∈ closure cc.chart.geom.S ∩ cc.I := ⟨hcl, htI⟩
      rw [hS_closed_in_I] at h1
      exact h1.1
    rw [hEq, cc.hI_eq]
    exact isOpen_Ioo.inter isClosed_closure.isOpen_compl
  have hQ₁_open : IsOpen cc.Q₁ := by
    rw [cc.hQ₁_eq, cc.hI_eq]
    exact isOpen_Ioo.prod isOpen_Ioo
  have hOpen_strip : IsOpen (cc.Q₁ ∩ (fun q : Plane => q.2) ⁻¹' (cc.I \ cc.chart.geom.S)) :=
    hQ₁_open.inter (hOpen_diff.preimage continuous_snd)
  have hp_mem : p ∈ cc.Q₁ ∩ (fun q : Plane => q.2) ⁻¹' (cc.I \ cc.chart.geom.S) := by
    refine ⟨hp, ?_, hpS⟩
    rw [cc.hQ₁_eq] at hp
    exact hp.2
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp hOpen_strip p hp_mem
  let B : Set Plane := Ioo (p.1 - r / 2) (p.1 + r / 2) ×ˢ Ioo (p.2 - r / 2) (p.2 + r / 2)
  have hB_open : IsOpen B := isOpen_Ioo.prod isOpen_Ioo
  have hpB : p ∈ B := ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  have hB_sub_strip : B ⊆ cc.Q₁ ∩ (fun q : Plane => q.2) ⁻¹' (cc.I \ cc.chart.geom.S) := fun q hq => by
    apply hr_sub
    change dist q p < r
    rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq, abs_lt, abs_lt]
    exact ⟨⟨by linarith [hq.1.1], by linarith [hq.1.2]⟩, ⟨by linarith [hq.2.1], by linarith [hq.2.2]⟩⟩
  have hF_const : ∀ t ∈ Ioo (p.2 - r / 2) (p.2 + r / 2), cc.F_theta t = cc.F_theta p.2 := by
    have hDiff_on : DifferentiableOn ℝ cc.F_theta (Ioo (p.2 - r / 2) (p.2 + r / 2)) := by
      intro τ hτ
      have hqt : (p.1, τ) ∈ B := ⟨⟨by linarith, by linarith⟩, hτ⟩
      have htI : τ ∈ cc.I := (hB_sub_strip hqt).2.1
      have htD := mem_domain_of_q cc htI
      have hΘ_at := angularMomentumSq_contDiffAt_off_axis htD.1 hU.1.contDiffAt
      have hI₀_open : IsOpen cc.chart.geom.I₀ := by rw [cc.chart.geom.hI₀_eq]; exact isOpen_Ioo
      have hq_at := cc.chart.geom.q_smooth.contDiffAt
        (hI₀_open.mem_nhds (cc.chart.hI_star_sub (cc.hI_sub htI)))
      have hc : ContDiffAt ℝ ∞ cc.F_theta τ :=
        (hΘ_at.comp τ hq_at).congr_of_eventuallyEq (Eventually.of_forall fun u => (congrFun cc.hF_eq u))
      exact (hc.differentiableAt (by simp)).differentiableWithinAt
    have hDer_on : ∀ τ ∈ Ioo (p.2 - r / 2) (p.2 + r / 2),
        fderivWithin ℝ cc.F_theta (Ioo (p.2 - r / 2) (p.2 + r / 2)) τ = 0 := by
      intro τ hτ
      have hqt : (p.1, τ) ∈ B := ⟨⟨by linarith, by linarith⟩, hτ⟩
      have htDiff := (hB_sub_strip hqt).2
      have hderiv0 : deriv cc.F_theta τ = 0 := cc.F_deriv_zero_off_S τ htDiff
      rw [fderivWithin_of_isOpen isOpen_Ioo hτ]
      have hfd : fderiv ℝ cc.F_theta τ = 0 := by
        ext
        simp [hderiv0]
      rw [hfd]
    intro t ht
    exact (convex_Ioo (p.2 - r / 2) (p.2 + r / 2)).is_const_of_fderivWithin_eq_zero
      hDiff_on hDer_on ht ⟨by linarith, by linarith⟩
  have hImg_open : IsOpen (cc.chart.U_X ∩ cc.chart.X_inv ⁻¹' B) :=
    cc.chart.X_inv_smooth.continuousOn.isOpen_inter_preimage cc.chart.U_X_open hB_open
  have hXp_mem : cc.chart.X p ∈ cc.chart.U_X ∩ cc.chart.X_inv ⁻¹' B := by
    refine ⟨?_, ?_⟩
    · rw [cc.chart.hU_X_eq]; exact ⟨p, cc.hQ₁_sub hp, rfl⟩
    · change cc.chart.X_inv (cc.chart.X p) ∈ B
      rw [cc.chart.left_inv p (cc.hQ₁_sub hp)]
      exact hpB
  have hConst_nhds : angularMomentumSq U =ᶠ[𝓝 (cc.chart.X p)] fun _ => cc.F_theta p.2 := by
    filter_upwards [hImg_open.mem_nhds hXp_mem] with x hx
    have hXinv_mem : cc.chart.X_inv x ∈ cc.Q₁ := (hB_sub_strip hx.2).1
    have hx_eq : cc.chart.X (cc.chart.X_inv x) = x := cc.chart.right_inv x hx.1
    rw [← hx_eq, cc.theta_eq_F _ hXinv_mem]
    exact hF_const (cc.chart.X_inv x).2 hx.2.2
  exact hConst_nhds.fderiv_eq.trans (by simp)

/-- Lemma 16 (`lem:cont`, Continuation into vacuum): A gap `s₀ + σ t ∈ I \ S` (`0 < t < δ`,
`σ ∈ {±1}`) adjacent to a point `s₀ ∈ I ∩ S` is impossible. -/
theorem lemma16_vacuum_continuation {U Ω Ψ : Scalar} {L : ℝ} {E : EulerCap U Ψ L} {e : Plane}
    (hL : 0 < L) (hU : SmoothAxisRegular U) (hΩ : SmoothAxisRegular Ω) (hΨ : SmoothAxisRegular Ψ)
    (hEq : CriticalEquationsOn U Ω Ψ {p | 0 < p.1 ∧ radiusSquared p < L ^ 2})
    (hOut : StrictlyOutward Ψ L)
    (cc : ConfinementChart U Ψ L E e)
    {s₀ σ : ℝ} (hs₀ : s₀ ∈ cc.I ∩ cc.chart.geom.S) (hσ : σ * σ = 1)
    (hGap : ∃ δ > 0, ∀ t ∈ Ioo (0 : ℝ) δ, s₀ + σ * t ∈ cc.I \ cc.chart.geom.S) : False := by
  obtain ⟨δ, hδ_pos, hGap_sub⟩ := hGap
  have hσ_ne : σ ≠ 0 := by intro h0; rw [h0, mul_zero] at hσ; norm_num at hσ
  have hs₀_star : s₀ ∈ cc.chart.I_star := cc.hI_sub hs₀.1
  have hs₀_S_star : s₀ ∈ cc.chart.geom.S ∩ cc.chart.I_star := ⟨hs₀.2, hs₀_star⟩
  have hI_open : IsOpen cc.I := by rw [cc.hI_eq]; exact isOpen_Ioo
  have hQ₁_open : IsOpen cc.Q₁ := by rw [cc.hQ₁_eq, cc.hI_eq]; exact isOpen_Ioo.prod isOpen_Ioo
  have hQstar_open : IsOpen cc.chart.Q_star := by
    rw [cc.chart.hQ_star_eq, cc.chart.hI_star_eq]; exact isOpen_Ioo.prod isOpen_Ioo
  let Y : Plane → Plane := fun p => cc.chart.X (σ * p.1, s₀ + σ * p.2)
  let Aσ : Plane →L[ℝ] Plane :=
    (σ • ContinuousLinearMap.fst ℝ ℝ ℝ).prod (σ • ContinuousLinearMap.snd ℝ ℝ ℝ)
  have hMap_cont : Continuous (fun p : Plane => (σ * p.1, s₀ + σ * p.2)) :=
    (continuous_const.mul continuous_fst).prodMk (continuous_const.add (continuous_const.mul continuous_snd))
  have hs₀_Q₁ : ((0 : ℝ), s₀) ∈ cc.Q₁ := by
    rw [cc.hQ₁_eq]
    exact ⟨⟨neg_lt_zero.mpr cc.hb₁, cc.hb₁⟩, hs₀.1⟩
  have hs₀_Qstar : ((0 : ℝ), s₀) ∈ cc.chart.Q_star := cc.hQ₁_sub hs₀_Q₁
  have hPre_Q₁ : ∀ᶠ p : Plane in 𝓝 ((0, 0) : Plane), (σ * p.1, s₀ + σ * p.2) ∈ cc.Q₁ :=
    hMap_cont.continuousAt.preimage_mem_nhds (hQ₁_open.mem_nhds (by simpa using hs₀_Q₁))
  have hPre_Qstar : ∀ᶠ p : Plane in 𝓝 ((0, 0) : Plane), (σ * p.1, s₀ + σ * p.2) ∈ cc.chart.Q_star :=
    hPre_Q₁.mono fun _ hp => cc.hQ₁_sub hp
  have hY : ContDiffAt ℝ ∞ Y (0, 0) := by
    have hX_at := cc.chart.X_smooth.contDiffAt (hQstar_open.mem_nhds hs₀_Qstar)
    have hAff : ContDiffAt ℝ ∞ (fun p : Plane => (σ * p.1, s₀ + σ * p.2)) (0, 0) :=
      (contDiffAt_const.mul contDiffAt_fst).prodMk
        (contDiffAt_const.add (contDiffAt_const.mul contDiffAt_snd))
    exact (by simpa using hX_at : ContDiffAt ℝ ∞ cc.chart.X (σ * 0, s₀ + σ * 0)).comp (0, 0) hAff
  have hY_fd : HasFDerivAt Y ((fderiv ℝ cc.chart.X ((0 : ℝ), s₀)).comp Aσ) (0, 0) := by
    have hX_fd : HasFDerivAt cc.chart.X (fderiv ℝ cc.chart.X ((0 : ℝ), s₀)) (σ * 0, s₀ + σ * 0) := by
      simpa using ((cc.chart.X_smooth.contDiffAt (hQstar_open.mem_nhds hs₀_Qstar)).differentiableAt
        (by simp)).hasFDerivAt
    have hL_fd : HasFDerivAt (fun p : Plane => (σ * p.1, s₀ + σ * p.2)) Aσ (0, 0) := by
      have h1 : HasFDerivAt (fun p : Plane => σ * p.1) (σ • ContinuousLinearMap.fst ℝ ℝ ℝ) (0, 0) := by
        simpa using (hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ)).const_mul σ
      have h2 : HasFDerivAt (fun p : Plane => s₀ + σ * p.2) (σ • ContinuousLinearMap.snd ℝ ℝ ℝ) (0, 0) := by
        simpa using ((hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ)).const_mul σ).const_add s₀
      exact h1.prodMk h2
    exact hX_fd.comp (0, 0) hL_fd
  have hDet : (fderiv ℝ Y (0, 0)).det = 1 := by
    rw [hY_fd.fderiv, determinant_entries]
    have hAx : Aσ xBasis = σ • xBasis := by ext <;> simp [Aσ, xBasis]
    have hAz : Aσ zBasis = σ • zBasis := by ext <;> simp [Aσ, zBasis]
    change (((fderiv ℝ cc.chart.X (0, s₀)) (Aσ xBasis)).1 *
        ((fderiv ℝ cc.chart.X (0, s₀)) (Aσ zBasis)).2 -
      ((fderiv ℝ cc.chart.X (0, s₀)) (Aσ zBasis)).1 *
        ((fderiv ℝ cc.chart.X (0, s₀)) (Aσ xBasis)).2) = 1
    rw [hAx, hAz, map_smul, map_smul]
    simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    have hJ1 := cc.chart.J_init s₀ hs₀_star
    rw [congrFun cc.chart.hJ_eq (0, s₀)] at hJ1
    change det2 ((fderiv ℝ cc.chart.X (0, s₀)) xBasis) ((fderiv ℝ cc.chart.X (0, s₀)) zBasis) = 1 at hJ1
    dsimp [det2] at hJ1
    calc
      σ * ((fderiv ℝ cc.chart.X (0, s₀)) xBasis).1 * (σ * ((fderiv ℝ cc.chart.X (0, s₀)) zBasis).2) -
          σ * ((fderiv ℝ cc.chart.X (0, s₀)) zBasis).1 * (σ * ((fderiv ℝ cc.chart.X (0, s₀)) xBasis).2)
        = (σ * σ) * (((fderiv ℝ cc.chart.X (0, s₀)) xBasis).1 * ((fderiv ℝ cc.chart.X (0, s₀)) zBasis).2 -
            ((fderiv ℝ cc.chart.X (0, s₀)) xBasis).2 * ((fderiv ℝ cc.chart.X (0, s₀)) zBasis).1) := by ring
      _ = 1 * 1 := by rw [hσ, hJ1]
      _ = 1 := one_mul 1
  have hWall : AnalyticAt ℝ (fun b => Y (b, 0)) 0 := by
    have hAn := lemma15_transverse_analyticity hL hU hΩ hΨ hEq hOut cc hs₀.1
    have hMul : AnalyticAt ℝ (fun b : ℝ => σ * b) 0 := analyticAt_const.mul analyticAt_id
    have hComp := hAn.comp_of_eq hMul (by simp)
    refine hComp.congr (Eventually.of_forall fun b => ?_)
    simp [Y]
  have hAbsσ : |σ| = 1 := by
    have : σ ^ 2 = 1 := by nlinarith [hσ]
    exact sq_eq_one_iff.mp this |>.elim (fun h => by simp [h]) (fun h => by simp [h])
  have hInv : ∀ᶠ b : ℝ in 𝓝 0,
      physicalAreaDrift Ψ (Y (b, 0)) = ((3 / 2 : ℝ) * b) • deriv (fun t => Y (t, 0)) b := by
    have hb_nhds : ∀ᶠ b : ℝ in 𝓝 (0 : ℝ), |b| < cc.chart.b_star :=
      (continuous_abs.continuousAt.eventually_lt continuousAt_const (by simpa using cc.chart.hb_star))
    filter_upwards [hb_nhds] with b hb
    have hσb : σ * b ∈ Ioo (-cc.chart.b_star) cc.chart.b_star := by
      apply abs_lt.mp
      rw [abs_mul, hAbsσ, one_mul]
      exact hb
    have hFib := cc.chart.stationary_fiber s₀ hs₀_S_star (σ * b) hσb
    have hq_mem : (σ * b, s₀) ∈ cc.chart.Q_star := by
      rw [cc.chart.hQ_star_eq]; exact ⟨hσb, hs₀_star⟩
    have hLine_cd : ContDiffAt ℝ 1 (fun τ => cc.chart.X (τ, s₀)) (σ * b) :=
      ((cc.chart.X_smooth.contDiffAt (hQstar_open.mem_nhds hq_mem)).comp (σ * b)
        (contDiffAt_id.prodMk contDiffAt_const)).of_le (by decide)
    have hLine_hd : HasDerivAt (fun τ => cc.chart.X (τ, s₀))
        (deriv (fun τ => cc.chart.X (τ, s₀)) (σ * b)) (σ * b) :=
      (hLine_cd.differentiableAt (by decide)).hasDerivAt
    have hScale_hd : HasDerivAt (fun t : ℝ => σ * t) σ b := by
      simpa using (hasDerivAt_id b).const_mul σ
    have hDeriv_eq : deriv (fun t => Y (t, 0)) b = σ • deriv (fun τ => cc.chart.X (τ, s₀)) (σ * b) := by
      have hComp := HasDerivAt.scomp (g₁ := fun τ => cc.chart.X (τ, s₀)) b hLine_hd hScale_hd
      have hFunEq : (fun t => Y (t, 0)) = (fun τ => cc.chart.X (τ, s₀)) ∘ (fun t => σ * t) := by
        funext t; simp [Y]
      rw [hFunEq]
      exact hComp.deriv
    have hY0 : Y (b, 0) = cc.chart.X (σ * b, s₀) := by simp [Y]
    rw [hY0, hFib, hDeriv_eq, smul_smul]
    congr 1
    ring
  let W_dom : Set Plane := areaHalfDiskInterior L
  have hW_open : IsOpen W_dom := by
    change IsOpen ({p : Plane | 0 < p.1} ∩ {p : Plane | 2 * p.1 + p.2 ^ 2 < L ^ 2})
    exact (isOpen_lt continuous_const continuous_fst).inter
      (isOpen_lt ((continuous_const.mul continuous_fst).add (continuous_snd.pow 2)) continuous_const)
  have hYW : Y (0, 0) ∈ W_dom := by
    have hY00 : Y (0, 0) = cc.chart.geom.q s₀ := by
      change cc.chart.X (σ * 0, s₀ + σ * 0) = _
      simp only [mul_zero, add_zero]
      exact cc.chart.X_init s₀ hs₀_star
    rw [hY00]
    exact mem_domain_of_q cc hs₀.1
  have hψ : ∀ q ∈ W_dom, 0 < q.1 ∧ ContDiffAt ℝ ∞ Ψ (physical q) := fun q hq =>
    ⟨hq.1, hΨ.1.contDiffAt⟩
  have hΓ : Tendsto (fun t : ℝ => (t, (0 : ℝ))) (𝓝 0) (𝓝 ((0, 0) : Plane)) :=
    (continuous_id.prodMk continuous_const).continuousAt
  have hWnear : ∀ᶠ t : ℝ in 𝓝 0, Y (t, 0) ∈ W_dom :=
    hΓ.eventually (hY.continuousAt.eventually (hW_open.mem_nhds hYW))
  have hD : ∀ᶠ t : ℝ in 𝓝 0, DifferentiableAt ℝ (stream Ψ) (Y (t, 0)) := by
    filter_upwards [hWnear] with t ht
    have hP := VacuumWallConformal.physical_area_to_radial_analyticAt ((hψ _ ht).1)
    have h := (((hψ _ ht).2).differentiableAt (by norm_num)).comp _ hP.differentiableAt
    exact ((differentiableAt_const (2 : ℝ)).mul differentiableAt_fst).mul h
  have hTrace : AnalyticAt ℝ (fun b => stream Ψ (Y (b, 0))) 0 :=
    physical_inlet_wall_stream_trace hWall hD hInv
  have hPoisson : ∀ q ∈ W_dom, -axisymmetricLaplacian Ψ (physical q) = area Ω q := by
    intro q hq
    have hPhys : physical q ∈ {p : Plane | 0 < p.1 ∧ radiusSquared p < L ^ 2} := by
      refine ⟨radius_pos hq.1, ?_⟩
      change (radius q.1) ^ 2 + q.2 ^ 2 < L ^ 2
      rw [radius_sq hq.1]
      exact hq.2
    exact (hEq (physical q) hPhys).2.2
  have hZero : ∀ᶠ p in 𝓝[fiberSide 0 1] ((0, 0) : Plane), area Ω (Y p) = 0 := by
    have hY_W : ∀ᶠ p in 𝓝 ((0, 0) : Plane), Y p ∈ W_dom :=
      hY.continuousAt.eventually (hW_open.mem_nhds hYW)
    have hp2_lt : ∀ᶠ p : Plane in 𝓝 ((0, 0) : Plane), p.2 < δ :=
      continuous_snd.continuousAt.eventually_lt continuousAt_const (by simpa using hδ_pos)
    filter_upwards [eventually_mem_nhdsWithin, nhdsWithin_le_nhds hPre_Q₁,
      nhdsWithin_le_nhds hY_W, nhdsWithin_le_nhds hp2_lt] with p hpSide hpQ₁ hpW hpδ
    have hp2_pos : 0 < p.2 := by simpa [fiberSide] using hpSide
    have hp_not_S : (σ * p.1, s₀ + σ * p.2).2 ∉ cc.chart.geom.S :=
      (hGap_sub p.2 ⟨hp2_pos, hpδ⟩).2
    have hCrit := angularMomentumSq_deriv_zero_off_S hU cc hpQ₁ hp_not_S
    exact lemma7_vorticity_on_critical_set hL hU hΩ hΨ hEq hOut hpW hCrit
  obtain ⟨Pext, hPA, hPE⟩ := physical_vacuum_wall_stream_comparison (a := (0 : ℝ)) (e := (1 : ℝ))
    (by norm_num) (hY.of_le (WithTop.coe_le_coe.mpr le_top)) hDet hW_open hYW hψ hPoisson hWall hTrace hZero
  have hPE' : ∀ᶠ p in 𝓝[positiveSecond] ((0, 0) : Plane), stream Ψ =ᶠ[𝓝 (Y p)] Pext := by
    simpa [fiberSide, positiveSecond] using hPE
  obtain ⟨C, hCA, hCE⟩ := physical_drift_comparison_from_stream hPA hPE'
  obtain ⟨X_flat, H_flat, hXA, hX₀, hXwall, hH, hH₀, hHD, hRight, hSide⟩ :=
    analytic_wall_flattening_for_actual_chart (hY.of_le (WithTop.coe_le_coe.mpr le_top)) hDet hWall
  let G := physicalAreaDrift Ψ
  let W : Plane → Plane := G ∘ X_flat
  let C_flat : Plane → Plane := C ∘ X_flat
  have hG_cd : ContDiffAt ℝ ∞ G (Y (0, 0)) := physicalAreaDrift_contDiffAt hYW.1 (hΨ.1.contDiffAt)
  have hW_cd : ContDiffAt ℝ ∞ W (0, 0) :=
    (by rwa [← hX₀] at hG_cd : ContDiffAt ℝ ∞ G (X_flat (0, 0))).comp (0, 0) hXA.contDiffAt
  have hC_an : AnalyticAt ℝ C_flat (0, 0) := hCA.comp_of_eq hXA hX₀
  have hs₀_S_mem : s₀ ∈ {s ∈ cc.chart.geom.I₀ | NonisolatedStationary (physicalAreaDrift Ψ) (cc.chart.geom.q s)} := by
    simpa only [← cc.chart.geom.hS_eq] using hs₀.2
  have hW₀ : W (0, 0) = 0 := by
    change G (X_flat (0, 0)) = 0
    rw [hX₀]
    have hY00 : Y (0, 0) = cc.chart.geom.q s₀ := by
      change cc.chart.X (σ * 0, s₀ + σ * 0) = _
      simp only [mul_zero, add_zero]
      exact cc.chart.X_init s₀ hs₀_star
    rw [hY00]
    exact hs₀_S_mem.2.1
  have hWD : fderiv ℝ W (0, 0) zBasis ≠ 0 := by
    have hLineW : (fun y : ℝ => W (0, y)) = fun y => G (Y (y, 0)) := by
      funext y; change G (X_flat (0, y)) = G (Y (y, 0)); rw [hXwall y]
    have hChain : HasDerivAt (fun y : ℝ => W (0, y)) (fderiv ℝ W (0, 0) zBasis) 0 := by
      have hZ : HasDerivAt (fun y : ℝ => ((0 : ℝ), y)) zBasis 0 := by
        simpa [zBasis] using (hasFDerivAt_prodMk_right (𝕜 := ℝ) (0 : ℝ) (0 : ℝ)).hasDerivAt
      exact (hW_cd.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt 0 hZ
    have hWall_cd : ContDiffAt ℝ 2 (fun y => Y (y, 0)) 0 :=
      (hWall.contDiffAt).of_le (by exact_mod_cast le_top)
    have hγ_deriv : HasDerivAt (fun y : ℝ => ((3 / 2 : ℝ) * y) • deriv (fun t => Y (t, 0)) y)
        ((3 / 2 : ℝ) • deriv (fun t => Y (t, 0)) 0) 0 := by
      have h1 : HasDerivAt (fun y : ℝ => (3 / 2 : ℝ) * y) (3 / 2 : ℝ) 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).const_mul (3 / 2 : ℝ)
      have h2 : DifferentiableAt ℝ (fun t => deriv (fun τ => Y (τ, 0)) t) 0 :=
        (hWall.deriv).differentiableAt
      have hsm := h1.fun_smul h2.hasDerivAt
      exact hsm.congr_deriv (by simp)
    have hInv_eq : (fun y => W (0, y)) =ᶠ[𝓝 0]
        fun y => ((3 / 2 : ℝ) * y) • deriv (fun t => Y (t, 0)) y := by
      rw [hLineW]; exact hInv
    have hDer_eq : fderiv ℝ W (0, 0) zBasis = (3 / 2 : ℝ) • deriv (fun t => Y (t, 0)) 0 := by
      rw [← hChain.deriv, hInv_eq.deriv_eq, hγ_deriv.deriv]
    have hγ0_eq : deriv (fun t => Y (t, 0)) 0 = fderiv ℝ Y (0, 0) xBasis := by
      have hZ : HasDerivAt (fun t : ℝ => (t, (0 : ℝ))) xBasis 0 := by
        simpa [xBasis] using (hasFDerivAt_prodMk_left (𝕜 := ℝ) (0 : ℝ) (0 : ℝ)).hasDerivAt
      have hComp : HasDerivAt (fun t : ℝ => Y (t, (0 : ℝ))) (fderiv ℝ Y (0, 0) xBasis) 0 :=
        HasFDerivAt.comp_hasDerivAt (f := fun t : ℝ => (t, (0 : ℝ))) 0
          (hY.differentiableAt (by simp)).hasFDerivAt hZ
      exact hComp.deriv
    rw [hDer_eq, hγ0_eq]
    intro hZero
    have hX0 : fderiv ℝ Y (0, 0) xBasis = 0 := by
      have := congrArg ((2 / 3 : ℝ) • ·) hZero
      simpa [smul_smul] using this
    have hDet_eq := determinant_entries (fderiv ℝ Y ((0, 0) : Plane))
    rw [hX0, hDet] at hDet_eq
    simp at hDet_eq
  have hAgree : W =ᶠ[𝓝[positiveFirst] (0, 0)] C_flat := by
    have h2 : ∀ᶠ p in 𝓝[positiveFirst] ((0, 0) : Plane), G (Y (H_flat p)) = C (Y (H_flat p)) :=
      hSide.eventually hCE
    filter_upwards [nhdsWithin_le_nhds hRight, h2] with p hp1 hp2
    have hp1' : Y (H_flat p) = X_flat p := hp1
    change G (X_flat p) = C (X_flat p)
    rw [← hp1', hp2]
  have hAcc : ∀ ε > 0, ∃ p : Plane, p ≠ (0, 0) ∧ dist p (0, 0) < ε ∧ W p = 0 := by
    have hX_fd : HasFDerivAt X_flat ((fderiv ℝ Y (0, 0)).comp (wallSwap : Plane →L[ℝ] Plane)) (0, 0) := by
      have hYf : HasFDerivAt Y (fderiv ℝ Y (H_flat (0, 0))) (H_flat (0, 0)) := by
        rw [hH₀]; exact (hY.differentiableAt (by simp)).hasFDerivAt
      have hComp : HasFDerivAt (Y ∘ H_flat) ((fderiv ℝ Y (H_flat (0, 0))).comp (wallSwap : Plane →L[ℝ] Plane)) (0, 0) :=
        hYf.comp (0, 0) hHD
      rw [hH₀] at hComp
      exact hComp.congr_of_eventuallyEq hRight.symm
    have hX_det2 : det2 ((fderiv ℝ X_flat (0, 0)) (1, 0)) ((fderiv ℝ X_flat (0, 0)) (0, 1)) ≠ 0 := by
      rw [hX_fd.fderiv]
      have hWx : (wallSwap : Plane →L[ℝ] Plane) (1, 0) = zBasis := by ext <;> simp [zBasis]
      have hWz : (wallSwap : Plane →L[ℝ] Plane) (0, 1) = xBasis := by ext <;> simp [xBasis]
      change det2 (fderiv ℝ Y (0, 0) ((wallSwap : Plane →L[ℝ] Plane) (1, 0)))
        (fderiv ℝ Y (0, 0) ((wallSwap : Plane →L[ℝ] Plane) (0, 1))) ≠ 0
      rw [hWx, hWz]
      have hD1 := determinant_entries (fderiv ℝ Y ((0, 0) : Plane))
      rw [hDet] at hD1
      intro h0
      dsimp [det2] at h0
      linarith
    let L_eq : Plane ≃L[ℝ] Plane := planeLinearEquivOfDet hX_det2
    have hL_coe : (L_eq : Plane →L[ℝ] Plane) = fderiv ℝ X_flat (0, 0) := rfl
    have hX_str : HasStrictFDerivAt X_flat (L_eq : Plane →L[ℝ] Plane) (0, 0) := by
      rw [hL_coe]
      exact hXA.hasStrictFDerivAt
    let fEquiv := hX_str.localInverse X_flat L_eq (0, 0)
    have hInv_at := hX_str.to_localInverse
    have hInv_cont : ContinuousAt fEquiv (X_flat (0, 0)) := hInv_at.continuousAt
    have hInv_right : ∀ᶠ y in 𝓝 (X_flat (0, 0)), X_flat (fEquiv y) = y := hX_str.eventually_right_inverse
    intro ε hε
    obtain ⟨δ₁, hδ₁_pos, hδ₁_ball⟩ := Metric.continuousAt_iff.mp hInv_cont ε hε
    obtain ⟨δ₂, hδ₂_pos, hδ₂_sub⟩ := Metric.mem_nhds_iff.mp hInv_right
    have hY00 : Y (0, 0) = cc.chart.geom.q s₀ := by
      change cc.chart.X (σ * 0, s₀ + σ * 0) = _
      simp only [mul_zero, add_zero]; exact cc.chart.X_init s₀ hs₀_star
    have hNoniso : NonisolatedStationary G (X_flat (0, 0)) := by
      rw [hX₀, hY00]; exact hs₀_S_mem.2
    obtain ⟨z, hz_mem, hz_dist⟩ := Metric.mem_closure_iff.mp hNoniso.2 (min δ₁ δ₂) (lt_min hδ₁_pos hδ₂_pos)
    have hz_dist' : dist z (X_flat (0, 0)) < min δ₁ δ₂ := by simpa only [dist_comm] using hz_dist
    have hz_ball1 : dist z (X_flat (0, 0)) < δ₁ := lt_of_lt_of_le hz_dist' (min_le_left _ _)
    have hz_ball2 : z ∈ Metric.ball (X_flat (0, 0)) δ₂ := lt_of_lt_of_le hz_dist' (min_le_right _ _)
    have hz_ne : z ≠ X_flat (0, 0) := hz_mem.2
    have hz_zero : G z = 0 := hz_mem.1
    refine ⟨fEquiv z, ?_, ?_, ?_⟩
    · intro h0
      have hXr : X_flat (fEquiv z) = z := hδ₂_sub hz_ball2
      rw [h0] at hXr
      exact hz_ne hXr.symm
    · rw [← hX_str.localInverse_apply_image]
      exact hδ₁_ball hz_ball1
    · change G (X_flat (fEquiv z)) = 0
      rw [hδ₂_sub hz_ball2, hz_zero]
  let dVec := fderiv ℝ W ((0, 0) : Plane) zBasis
  obtain ⟨E_rot, hE_rot⟩ : ∃ E_rot : Plane ≃L[ℝ] Plane, (E_rot dVec).1 ≠ 0 := by
    by_cases h₁ : dVec.1 = 0
    · refine ⟨wallSwap, ?_⟩
      intro h₂; exact hWD (Prod.ext h₁ h₂)
    · exact ⟨ContinuousLinearEquiv.refl ℝ Plane, h₁⟩
  let L_proj : Plane →L[ℝ] ℝ := (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (E_rot : Plane →L[ℝ] Plane)
  have hU_flat : ContDiffAt ℝ ∞ (E_rot ∘ W) (0, 0) := E_rot.contDiff.contDiffAt.comp _ hW_cd
  have hV_flat : AnalyticAt ℝ (E_rot ∘ C_flat) (0, 0) := ((E_rot : Plane →L[ℝ] Plane).analyticAt _).comp hC_an
  have hU₀ : (E_rot ∘ W) (0, 0) = 0 := by simp [hW₀]
  have hIntro : fderiv ℝ (fun p => ((E_rot ∘ W) p).1) (0, 0) zBasis = (E_rot dVec).1 := by
    have hd := L_proj.hasFDerivAt.comp (0, 0) (hW_cd.differentiableAt (by simp)).hasFDerivAt
    change fderiv ℝ (L_proj ∘ W) (0, 0) zBasis = _
    rw [hd.fderiv]; rfl
  have hSmoothZeroes : ∀ ε > 0, ∃ p : Plane, p ≠ (0, 0) ∧ dist p (0, 0) < ε ∧ (E_rot ∘ W) p = 0 := by
    intro ε hε; obtain ⟨p, hp, hd, hw⟩ := hAcc ε hε; exact ⟨p, hp, hd, by simp [hw]⟩
  obtain ⟨v, hv₀, hvA, hvZ⟩ := analytic_stationary_half_arc_in_flattened_wall
    hU_flat hV_flat hU₀ (hIntro ▸ hE_rot) (hAgree.mono fun p hp => congrArg E_rot hp) hSmoothZeroes
  have hvZ' : ∀ᶠ x in 𝓝[>] (0 : ℝ), W (x, v x) = 0 := hvZ.mono fun x hx => by
    apply E_rot.injective; rw [map_zero]; exact hx
  let φ : ℝ → Plane := fun x => H_flat (x, v x)
  have hφ_cont : ContinuousAt φ 0 := by
    have hV_cont : ContinuousAt (fun x : ℝ => (x, v x)) 0 :=
      continuous_id.continuousAt.prodMk hvA.continuousAt
    refine hH.continuousAt.comp_of_eq hV_cont ?_
    simp [hv₀]
  have hφ0 : φ 0 = (0, 0) := by simp [φ, hv₀, hH₀]
  have hφ_tend0 : Tendsto φ (𝓝 0) (𝓝 ((0, 0) : Plane)) := hφ0 ▸ hφ_cont.tendsto
  have hφ_deriv : HasDerivAt (fun x => (φ x).2) 1 0 := by
    have hV_hd : HasDerivAt (fun x : ℝ => (x, v x)) (1, deriv v 0) 0 :=
      (hasDerivAt_id 0).prodMk hvA.differentiableAt.hasDerivAt
    have hH_hd : HasFDerivAt H_flat (wallSwap : Plane →L[ℝ] Plane) (0, v 0) := by rw [hv₀]; exact hHD
    have hSnd : HasFDerivAt (fun p : Plane => (H_flat p).2)
        ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (wallSwap : Plane →L[ℝ] Plane)) (0, v 0) :=
      (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp _ hH_hd
    have hres := (hSnd.comp_hasDerivAt 0 hV_hd).congr_deriv (show ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (wallSwap : Plane →L[ℝ] Plane)) (1, deriv v 0) = 1 from rfl)
    exact hres
  have hφ_pos : ∀ᶠ x in 𝓝[>] (0 : ℝ), 0 < (φ x).2 := by
    have hLim := (hφ_deriv.tendsto_slope_zero).mono_left
      (nhdsWithin_mono _ (fun x hx => ne_of_gt hx) : 𝓝[>] (0 : ℝ) ≤ 𝓝[≠] 0)
    have hPosSlope : ∀ᶠ x in 𝓝[>] (0 : ℝ), 0 < x⁻¹ • ((φ (0 + x)).2 - (φ 0).2) :=
      hLim (Ioi_mem_nhds one_pos)
    have hφ0_2 : (φ 0).2 = 0 := by simp [φ, hv₀, hH₀]
    filter_upwards [hPosSlope, self_mem_nhdsWithin] with x hx hxp
    simp only [zero_add, hφ0_2, sub_zero, smul_eq_mul] at hx
    exact (mul_pos_iff_of_pos_left (inv_pos.mpr hxp)).mp hx
  have hφ_Q₁ : ∀ᶠ x in 𝓝 (0 : ℝ), (σ * (φ x).1, s₀ + σ * (φ x).2) ∈ cc.Q₁ :=
    hφ_tend0.eventually hPre_Q₁
  have hφ_agree : ∀ᶠ x in 𝓝 (0 : ℝ), Y (φ x) = X_flat (x, v x) := by
    have hV0 : Tendsto (fun x : ℝ => (x, v x)) (𝓝 0) (𝓝 ((0, 0) : Plane)) := by
      simpa [hv₀] using (continuous_id.continuousAt.prodMk hvA.continuousAt).tendsto
    exact hV0.eventually hRight
  have hAll : ∀ᶠ x in 𝓝[>] (0 : ℝ),
      0 < (φ x).2 ∧ (φ x).2 < δ ∧ (σ * (φ x).1, s₀ + σ * (φ x).2) ∈ cc.Q₁ ∧
        Y (φ x) = X_flat (x, v x) ∧ W (x, v x) = 0 ∧ ContinuousAt (fun τ => (φ τ).2) x := by
    have hContV : ∀ᶠ x in 𝓝 (0 : ℝ), ContDiffAt ℝ 2 H_flat (x, v x) ∧ AnalyticAt ℝ v x :=
      ((by simpa [hv₀] using (continuous_id.continuousAt.prodMk hvA.continuousAt).tendsto :
        Tendsto (fun x : ℝ => (x, v x)) (𝓝 0) (𝓝 ((0, 0) : Plane))).eventually
        (hH.eventually (by norm_num))).and hvA.eventually_analyticAt
    filter_upwards [hφ_pos, nhdsWithin_le_nhds (hφ_tend0.eventually
        (continuous_snd.continuousAt.eventually_lt continuousAt_const (by simpa using hδ_pos))),
      nhdsWithin_le_nhds hφ_Q₁, nhdsWithin_le_nhds hφ_agree, hvZ', nhdsWithin_le_nhds hContV]
      with x hx1 hx2 hx3 hx4 hx5 hx6
    refine ⟨hx1, hx2, hx3, hx4, hx5, ?_⟩
    exact continuousAt_snd.comp (hx6.1.continuousAt.comp_of_eq
      (continuous_id.continuousAt.prodMk hx6.2.continuousAt) rfl)
  obtain ⟨d_x, hd_x_pos, hd_x⟩ := Metric.mem_nhdsWithin_iff.mp hAll
  let x₀ := d_x / 2
  have hx₀_pos : 0 < x₀ := half_pos hd_x_pos
  have hx₀_Ioc : ∀ x ∈ Ioc 0 x₀, x ∈ Metric.ball (0 : ℝ) d_x ∩ Ioi 0 := fun x hx =>
    ⟨by rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hx.1]; dsimp [x₀] at hx; linarith [hx.2, hd_x_pos],
     hx.1⟩
  have hCont_Icc : ContinuousOn (fun x => (φ x).2) (Icc 0 x₀) := by
    intro x hx
    rcases eq_or_lt_of_le hx.1 with rfl | hpos
    · exact (continuousAt_snd.comp hφ_cont).continuousWithinAt
    · exact (hd_x (hx₀_Ioc x ⟨hpos, hx.2⟩)).2.2.2.2.2.continuousWithinAt
  have hImage := intermediate_value_Icc hx₀_pos.le hCont_Icc
  have hφ0_eq : (φ 0).2 = 0 := by simp [φ, hv₀, hH₀]
  rw [hφ0_eq] at hImage
  let t₁ := (φ x₀).2
  have ht₁_pos : 0 < t₁ := (hd_x (hx₀_Ioc x₀ ⟨hx₀_pos, le_rfl⟩)).1
  let r_gap := min t₁ δ
  have hr_gap_pos : 0 < r_gap := lt_min ht₁_pos hδ_pos
  have hZero_q : ∀ t ∈ Ioo (0 : ℝ) r_gap, G (cc.chart.geom.q (s₀ + σ * t)) = 0 := by
    intro t ht
    have ht_mem : t ∈ Icc (0 : ℝ) t₁ := ⟨ht.1.le, ht.2.le.trans (min_le_left _ _)⟩
    obtain ⟨x, hx_mem, hxt⟩ := hImage ht_mem
    have hx_pos : 0 < x := by
      rcases eq_or_lt_of_le hx_mem.1 with rfl | hpos
      · have h0t : (0 : ℝ) = t := by simpa [hφ0_eq] using hxt
        linarith [ht.1, h0t]
      · exact hpos
    have hxD := hd_x (hx₀_Ioc x ⟨hx_pos, hx_mem.2⟩)
    have hGY : G (Y (φ x)) = 0 := by rw [hxD.2.2.2.1]; exact hxD.2.2.2.2.1
    have hQ₁_mem : (σ * (φ x).1, s₀ + σ * t) ∈ cc.Q₁ := by rw [← hxt]; exact hxD.2.2.1
    have hUX_mem : cc.chart.X (σ * (φ x).1, s₀ + σ * t) ∈ cc.chart.geom.U_q :=
      cc.chart.U_X_sub (by rw [cc.chart.hU_X_eq]; exact ⟨_, cc.hQ₁_sub hQ₁_mem, rfl⟩)
    have hG_X : G (cc.chart.X (σ * (φ x).1, s₀ + σ * t)) = 0 := by
      change G (Y ((φ x).1, t)) = 0
      rw [← hxt]
      exact hGY
    have hg0 : cc.chart.geom.g (cc.chart.X (σ * (φ x).1, s₀ + σ * t)) = 0 :=
      cc.chart.geom.g_zero_of_G_zero _ hUX_mem hG_X
    have hb0 : σ * (φ x).1 = 0 :=
      (cc.chart.g_zero_eq_axis (σ * (φ x).1, s₀ + σ * t) (cc.hQ₁_sub hQ₁_mem)).mp hg0
    have hq_eq : cc.chart.X (σ * (φ x).1, s₀ + σ * t) = cc.chart.geom.q (s₀ + σ * t) := by
      rw [hb0, cc.chart.X_init]
      exact cc.hI_sub (hGap_sub t ⟨ht.1, ht.2.trans_le (min_le_right _ _)⟩).1
    rw [← hq_eq]
    exact hG_X
  have ht_mid : r_gap / 2 ∈ Ioo (0 : ℝ) r_gap := ⟨half_pos hr_gap_pos, half_lt_self hr_gap_pos⟩
  have ht_notS : s₀ + σ * (r_gap / 2) ∉ cc.chart.geom.S :=
    (hGap_sub (r_gap / 2) ⟨ht_mid.1, ht_mid.2.trans_le (min_le_right _ _)⟩).2
  apply ht_notS
  rw [cc.chart.geom.hS_eq]
  refine ⟨cc.chart.hI_star_sub (cc.hI_sub (hGap_sub (r_gap / 2)
    ⟨ht_mid.1, ht_mid.2.trans_le (min_le_right _ _)⟩).1), hZero_q _ ht_mid, ?_⟩
  rw [Metric.mem_closure_iff]
  intro ε hε
  have hI₀_open : IsOpen cc.chart.geom.I₀ := by rw [cc.chart.geom.hI₀_eq]; exact isOpen_Ioo
  have hCont_q : ContinuousAt cc.chart.geom.q (s₀ + σ * (r_gap / 2)) :=
    cc.chart.geom.q_smooth.continuousOn.continuousAt
      (hI₀_open.mem_nhds (cc.chart.hI_star_sub (cc.hI_sub
        (hGap_sub (r_gap / 2) ⟨ht_mid.1, ht_mid.2.trans_le (min_le_right _ _)⟩).1)))
  obtain ⟨η, hη_pos, hη_ball⟩ := Metric.continuousAt_iff.mp hCont_q ε hε
  let δ' := min (r_gap / 4) (η / 2)
  have hδ'_pos : 0 < δ' := lt_min (by positivity) (by positivity)
  let t' := r_gap / 2 + δ'
  have ht'_mem : t' ∈ Ioo (0 : ℝ) r_gap := by
    dsimp [t']
    refine ⟨by linarith [hr_gap_pos, hδ'_pos], ?_⟩
    have : δ' ≤ r_gap / 4 := min_le_left _ _
    linarith [hr_gap_pos]
  refine ⟨cc.chart.geom.q (s₀ + σ * t'), ⟨hZero_q t' ht'_mem, fun hEq => ?_⟩, ?_⟩
  · have hInj := cc.chart.geom.q_inj
      (cc.chart.hI_star_sub (cc.hI_sub (hGap_sub t' ⟨ht'_mem.1, ht'_mem.2.trans_le (min_le_right _ _)⟩).1))
      (cc.chart.hI_star_sub (cc.hI_sub (hGap_sub (r_gap / 2) ⟨ht_mid.1, ht_mid.2.trans_le (min_le_right _ _)⟩).1))
      hEq
    have hEq_t : σ * (t' - r_gap / 2) = 0 := by linarith
    rcases mul_eq_zero.mp hEq_t with h0 | h0
    · exact hσ_ne h0
    · dsimp [t'] at h0; linarith [hδ'_pos]
  · rw [dist_comm]
    apply hη_ball
    rw [Real.dist_eq]
    have hDist_eq : s₀ + σ * t' - (s₀ + σ * (r_gap / 2)) = σ * δ' := by simp [t']; ring
    rw [hDist_eq, abs_mul, hAbsσ, one_mul, abs_of_pos hδ'_pos]
    exact lt_of_le_of_lt (min_le_right _ _) (half_lt_self hη_pos)

/-- Every parameter in the confinement interval `cc.I` belongs to `S` (`cc.I ⊆ cc.chart.geom.S`). -/
theorem confinement_I_subset_S {U Ω Ψ : Scalar} {L : ℝ} {E : EulerCap U Ψ L} {e : Plane}
    (hL : 0 < L) (hU : SmoothAxisRegular U) (hΩ : SmoothAxisRegular Ω) (hΨ : SmoothAxisRegular Ψ)
    (hEq : CriticalEquationsOn U Ω Ψ {p | 0 < p.1 ∧ radiusSquared p < L ^ 2})
    (hOut : StrictlyOutward Ψ L)
    (cc : ConfinementChart U Ψ L E e) :
    cc.I ⊆ cc.chart.geom.S := by
  intro s hs
  by_contra hs_notS
  have hS_closed_in_I₀ : closure cc.chart.geom.S ∩ cc.chart.geom.I₀ = cc.chart.geom.S :=
    cc.chart.geom.S_rel_closed
  have h0S : (0 : ℝ) ∈ cc.chart.geom.S := cc.chart.geom.zero_S
  have h0I : (0 : ℝ) ∈ cc.I := by rw [cc.hI_eq]; exact ⟨neg_lt_zero.mpr cc.hs₁, cc.hs₁⟩
  have hs_ne0 : s ≠ 0 := fun h0 => hs_notS (h0 ▸ h0S)
  rcases lt_or_gt_of_ne hs_ne0 with hs_neg | hs_pos
  · let A : Set ℝ := cc.chart.geom.S ∩ Icc s 0
    have hA_ne : A.Nonempty := ⟨0, h0S, hs_neg.le, le_rfl⟩
    have hA_bdd : BddBelow A := ⟨s, fun t ht => ht.2.1⟩
    let s₀ := sInf A
    have hs₀_cl : s₀ ∈ closure cc.chart.geom.S := by
      rw [Metric.mem_closure_iff]
      intro ε hε
      obtain ⟨t, htA, hlt⟩ := exists_lt_of_csInf_lt hA_ne (by linarith : s₀ < s₀ + ε)
      have hge : s₀ ≤ t := csInf_le hA_bdd htA
      exact ⟨t, htA.1, by simp only [Real.dist_eq]; rw [abs_lt]; exact ⟨by linarith, by linarith⟩⟩
    have hs₀_ge : s ≤ s₀ := le_csInf hA_ne fun _ ht => ht.2.1
    have hs₀_le0 : s₀ ≤ 0 := csInf_le hA_bdd ⟨h0S, hs_neg.le, le_rfl⟩
    have hs₀_I : s₀ ∈ cc.I := by
      rw [cc.hI_eq] at hs h0I ⊢
      exact ⟨hs.1.trans_le hs₀_ge, hs₀_le0.trans_lt h0I.2⟩
    have hs₀_S : s₀ ∈ cc.chart.geom.S := by
      rw [← hS_closed_in_I₀]
      exact ⟨hs₀_cl, cc.chart.hI_star_sub (cc.hI_sub hs₀_I)⟩
    have hs_lt_s₀ : s < s₀ := lt_of_le_of_ne hs₀_ge (fun hEq => hs_notS (hEq ▸ hs₀_S))
    refine lemma16_vacuum_continuation hL hU hΩ hΨ hEq hOut cc ⟨hs₀_I, hs₀_S⟩
      (σ := -1) (by norm_num) ⟨s₀ - s, sub_pos.mpr hs_lt_s₀, fun t ht => ?_⟩
    have ht_mem : s₀ + (-1 : ℝ) * t ∈ Ioo s s₀ := ⟨by linarith [ht.2], by linarith [ht.1]⟩
    refine ⟨?_, fun htS => ?_⟩
    · rw [cc.hI_eq] at hs h0I ⊢
      exact ⟨by linarith [hs.1, ht_mem.1], by linarith [ht_mem.2, hs₀_le0, h0I.2]⟩
    · have hA_mem : s₀ + (-1 : ℝ) * t ∈ A := ⟨htS, ht_mem.1.le, ht_mem.2.le.trans hs₀_le0⟩
      have := csInf_le hA_bdd hA_mem
      linarith [ht.1]
  · let A : Set ℝ := cc.chart.geom.S ∩ Icc 0 s
    have hA_ne : A.Nonempty := ⟨0, h0S, le_rfl, hs_pos.le⟩
    have hA_bdd : BddAbove A := ⟨s, fun t ht => ht.2.2⟩
    let s₀ := sSup A
    have hs₀_cl : s₀ ∈ closure cc.chart.geom.S := by
      rw [Metric.mem_closure_iff]
      intro ε hε
      obtain ⟨t, htA, hlt⟩ := exists_lt_of_lt_csSup hA_ne (by linarith : s₀ - ε < s₀)
      have hle : t ≤ s₀ := le_csSup hA_bdd htA
      exact ⟨t, htA.1, by simp only [Real.dist_eq]; rw [abs_lt]; exact ⟨by linarith, by linarith⟩⟩
    have hs₀_ge0 : 0 ≤ s₀ := le_csSup hA_bdd ⟨h0S, le_rfl, hs_pos.le⟩
    have hs₀_le : s₀ ≤ s := csSup_le hA_ne fun _ ht => ht.2.2
    have hs₀_I : s₀ ∈ cc.I := by
      rw [cc.hI_eq] at hs h0I ⊢
      exact ⟨h0I.1.trans_le hs₀_ge0, hs₀_le.trans_lt hs.2⟩
    have hs₀_S : s₀ ∈ cc.chart.geom.S := by
      rw [← hS_closed_in_I₀]
      exact ⟨hs₀_cl, cc.chart.hI_star_sub (cc.hI_sub hs₀_I)⟩
    have hs₀_lt_s : s₀ < s := lt_of_le_of_ne hs₀_le (fun hEq => hs_notS (hEq.symm ▸ hs₀_S))
    refine lemma16_vacuum_continuation hL hU hΩ hΨ hEq hOut cc ⟨hs₀_I, hs₀_S⟩
      (σ := 1) (by norm_num) ⟨s - s₀, sub_pos.mpr hs₀_lt_s, fun t ht => ?_⟩
    have ht_mem : s₀ + (1 : ℝ) * t ∈ Ioo s₀ s := ⟨by linarith [ht.1], by linarith [ht.2]⟩
    refine ⟨?_, fun htS => ?_⟩
    · rw [cc.hI_eq] at hs h0I ⊢
      exact ⟨h0I.1.trans_le hs₀_ge0 |>.trans ht_mem.1, ht_mem.2.trans hs.2⟩
    · have hA_mem : s₀ + (1 : ℝ) * t ∈ A := ⟨htS, hs₀_ge0.trans ht_mem.1.le, ht_mem.2.le⟩
      have := le_csSup hA_bdd hA_mem
      linarith [ht.1]

/-- Proposition 11 (`prop:local-min`, `Prop11LocalMinStatement`): Near every interior minimizer
`e ∈ M ∩ A`, the stationary set `{G = 0}` is a `C^1` embedded arc in `E.domain`. -/
theorem proposition11_local_min : Prop11LocalMinStatement := by
  intro U Ω Ψ L hL hU hΩ hΨ hEq hOut F E H hH hLyap hStatZero m hm e he
  obtain ⟨L_G, hLG_pos, hSpeed⟩ :=
    lemma10_backward_speed_bound hL hU hΨ hEq hOut F E hH hLyap hStatZero hm
  obtain ⟨cc⟩ := lemma14_confinement hL hU hΨ hEq hOut F E hH.continuousOn hLG_pos hSpeed
    he.2 he.1.1.1.2 he.1.2
  have hI_sub_S : cc.I ⊆ cc.chart.geom.S :=
    confinement_I_subset_S hL hU hΩ hΨ hEq hOut cc
  have hQ₁_open : IsOpen cc.Q₁ := by
    rw [cc.hQ₁_eq, cc.hI_eq]
    exact isOpen_Ioo.prod isOpen_Ioo
  have hWin_eq : cc.chart.X '' cc.Q₁ = cc.chart.U_X ∩ cc.chart.X_inv ⁻¹' cc.Q₁ := by
    ext x
    constructor
    · rintro ⟨p, hp, rfl⟩
      exact ⟨by rw [cc.chart.hU_X_eq]; exact ⟨p, cc.hQ₁_sub hp, rfl⟩,
        by change cc.chart.X_inv (cc.chart.X p) ∈ cc.Q₁; rwa [cc.chart.left_inv p (cc.hQ₁_sub hp)]⟩
    · rintro ⟨hxU, hxPre⟩
      exact ⟨cc.chart.X_inv x, hxPre, cc.chart.right_inv x hxU⟩
  have hWin_open : IsOpen (cc.chart.X '' cc.Q₁) := by
    rw [hWin_eq]
    exact cc.chart.X_inv_smooth.continuousOn.isOpen_inter_preimage cc.chart.U_X_open hQ₁_open
  have h0Q₁ : ((0 : ℝ), (0 : ℝ)) ∈ cc.Q₁ := by
    rw [cc.hQ₁_eq, cc.hI_eq]
    exact ⟨⟨neg_lt_zero.mpr cc.hb₁, cc.hb₁⟩, ⟨neg_lt_zero.mpr cc.hs₁, cc.hs₁⟩⟩
  have he_win : e ∈ cc.chart.X '' cc.Q₁ := by
    refine ⟨(0, 0), h0Q₁, ?_⟩
    rw [cc.chart.X_init 0 (cc.hI_sub (by rw [cc.hI_eq]; exact ⟨neg_lt_zero.mpr cc.hs₁, cc.hs₁⟩)),
      cc.chart.geom.q_zero]
  have hI₀_open : IsOpen cc.chart.geom.I₀ := by rw [cc.chart.geom.hI₀_eq]; exact isOpen_Ioo
  let J : AmbientIntervalChart {p | physicalAreaDrift Ψ p = 0} ⟨e, he.1.1.1.2.1⟩ :=
    { coord := cc.I
      window := cc.chart.X '' cc.Q₁
      curve := cc.chart.geom.q
      window_open := hWin_open
      center_in_window := he_win
      coord_convex := by rw [cc.hI_eq]; exact convex_Ioo _ _
      coord_nontrivial := by
        rw [cc.hI_eq]
        exact ⟨0, ⟨neg_lt_zero.mpr cc.hs₁, cc.hs₁⟩, cc.s₁ / 2,
          ⟨by linarith [cc.hs₁], by linarith [cc.hs₁]⟩, by linarith [cc.hs₁]⟩
      embedded := by
        let qU : cc.I → cc.chart.geom.U_q := fun t =>
          ⟨cc.chart.geom.q t.1, cc.chart.geom.q_mem t.1 (cc.chart.hI_star_sub (cc.hI_sub t.2))⟩
        let sU : cc.chart.geom.U_q → ℝ := fun x => cc.chart.geom.s_coord x.1
        have hqU_cont : Continuous qU :=
          Continuous.subtype_mk ((cc.chart.geom.q_smooth.continuousOn.mono
            (fun t ht => cc.chart.hI_star_sub (cc.hI_sub ht))).comp_continuous
            continuous_subtypeVal fun t => t.2) _
        have hsU_cont : Continuous sU :=
          (continuousOn_iff_continuous_domRestrict.mp cc.chart.geom.s_coord_cont)
        have hComp_eq : sU ∘ qU = (Subtype.val : cc.I → ℝ) := by
          funext t
          exact cc.chart.geom.s_coord_q t.1 (cc.chart.hI_star_sub (cc.hI_sub t.2))
        have hqU_emb : Topology.IsEmbedding qU := by
          have hSubEmb : Topology.IsEmbedding (sU ∘ qU) := by
            rw [hComp_eq]; exact Topology.IsEmbedding.subtypeVal
          exact hSubEmb.of_comp hqU_cont hsU_cont
        exact Topology.IsEmbedding.subtypeVal.comp hqU_emb
      trace_eq := by
        ext x
        constructor
        · rintro ⟨t, ht, rfl⟩
          have htS := hI_sub_S ht
          rw [cc.chart.geom.hS_eq] at htS
          refine ⟨htS.2.1, ⟨(0, t), ?_, ?_⟩⟩
          · rw [cc.hQ₁_eq]; exact ⟨⟨neg_lt_zero.mpr cc.hb₁, cc.hb₁⟩, ht⟩
          · exact cc.chart.X_init t (cc.hI_sub ht)
        · rintro ⟨hx0, ⟨p, hp, rfl⟩⟩
          have hpQstar : p ∈ cc.chart.Q_star := cc.hQ₁_sub hp
          have hpUq : cc.chart.X p ∈ cc.chart.geom.U_q :=
            cc.chart.U_X_sub (by rw [cc.chart.hU_X_eq]; exact ⟨p, hpQstar, rfl⟩)
          have hb0 : p.1 = 0 :=
            (cc.chart.g_zero_eq_axis p hpQstar).mp (cc.chart.geom.g_zero_of_G_zero _ hpUq hx0)
          have hp2I : p.2 ∈ cc.I := by rw [cc.hQ₁_eq] at hp; exact hp.2
          refine ⟨p.2, hp2I, ?_⟩
          have hp_eq : p = (0, p.2) := Prod.ext hb0 rfl
          rw [hp_eq, cc.chart.X_init p.2 (cc.hI_sub hp2I)]
      smooth := fun t ht =>
        (cc.chart.geom.q_smooth.contDiffAt
          (hI₀_open.mem_nhds (cc.chart.hI_star_sub (cc.hI_sub ht)))).of_le
          (by exact_mod_cast le_top)
      regular := fun t ht =>
        cc.chart.geom.q_deriv_ne t (cc.chart.hI_star_sub (cc.hI_sub ht)) }
  refine ⟨cc.s₁, J, cc.hs₁, ?_, cc.hI_eq, cc.chart.geom.q_zero⟩
  rintro x ⟨p, hp, rfl⟩
  exact (mem_domain_of_mem_Q₁ cc hp).1

end

end CurrentEuler.Section3
