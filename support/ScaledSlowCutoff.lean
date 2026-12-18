import Mathlib

open Set Filter Metric
open scoped ContDiff Topology NNReal

namespace EulerNonexistence.ScaledSlowCutoff

noncomputable section

variable {X E : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [HasContDiffBump X]
  [FiniteDimensional ℝ X] [NormedAddCommGroup E] [NormedSpace ℝ E]

private def baseCutoff (X : Type*) [Zero X] : ContDiffBump (0 : X) :=
  ⟨1,2,zero_lt_one,one_lt_two⟩

/-- A fixed smooth bump scaled to the radius r. Its unit core has radius r
and its closed support is contained in the ball of radius 2r. -/
def scaledCutoff (r : ℝ) (x : X) : ℝ := baseCutoff X (r⁻¹ • x)

omit [FiniteDimensional ℝ X] in
theorem scaledCutoff_contDiff (r : ℝ) {n : ENat} :
    ContDiff ℝ n (scaledCutoff (X := X) r) :=
  (baseCutoff X).contDiff.comp (contDiff_const.smul contDiff_id)

omit [FiniteDimensional ℝ X] in
theorem scaledCutoff_nonneg (r : ℝ) (x : X) : 0 ≤ scaledCutoff r x := (baseCutoff X).nonneg

omit [FiniteDimensional ℝ X] in
theorem scaledCutoff_le_one (r : ℝ) (x : X) : scaledCutoff r x ≤ 1 := (baseCutoff X).le_one

omit [FiniteDimensional ℝ X] in
theorem scaledCutoff_one {r : ℝ} (hr : 0 < r) {x : X} (hx : ‖x‖ ≤ r) :
    scaledCutoff r x = 1 := by
  apply (baseCutoff X).one_of_mem_closedBall
  rw [mem_closedBall,dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr hr.le)]
  change r⁻¹ * ‖x‖ ≤ 1
  rw [← div_eq_inv_mul,div_le_one hr]
  exact hx

omit [FiniteDimensional ℝ X] in
theorem scaledCutoff_zero {r : ℝ} (hr : 0 < r) {x : X} (hx : 2*r ≤ ‖x‖) :
    scaledCutoff r x = 0 := by
  apply (baseCutoff X).zero_of_le_dist
  rw [dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr hr.le)]
  change 2 ≤ r⁻¹ * ‖x‖
  rw [← div_eq_inv_mul,le_div_iff₀ hr]
  exact hx

omit [FiniteDimensional ℝ X] in
theorem scaledCutoff_eventually_one {r : ℝ} (hr : 0 < r) {x : X} (hx : ‖x‖ < r) :
    scaledCutoff (X := X) r =ᶠ[𝓝 x] (fun _ => 1) := by
  have h : x ∈ ball (0 : X) r := by simpa only [mem_ball,dist_zero_right] using hx
  filter_upwards [isOpen_ball.mem_nhds h] with y hy
  exact scaledCutoff_one hr ((by simpa only [mem_ball,dist_zero_right] using hy : ‖y‖ < r).le)

omit [FiniteDimensional ℝ X] in
theorem scaledCutoff_eventually_zero {r : ℝ} (hr : 0 < r) {x : X} (hx : 2*r < ‖x‖) :
    scaledCutoff (X := X) r =ᶠ[𝓝 x] (fun _ => 0) := by
  have h : x ∈ (closedBall (0 : X) (2*r))ᶜ := by
    simpa only [mem_compl_iff,mem_closedBall,dist_zero_right,not_le] using hx
  filter_upwards [isClosed_closedBall.isOpen_compl.mem_nhds h] with y hy
  exact scaledCutoff_zero hr (le_of_lt (by simpa only [mem_compl_iff,mem_closedBall,dist_zero_right,not_le] using hy))

omit [NormedSpace ℝ X] [HasContDiffBump X] [FiniteDimensional ℝ X] [NormedSpace ℝ E] in
/-- Compact support and continuity yield a uniform global bound, including
outside the actual support where the value is zero. -/
theorem exists_bound_of_continuous_compactSupport {f : X → E} (hf : Continuous f)
    (hF : HasCompactSupport f) :
    ∃ C ≥ 0, ∀ x, ‖f x‖ ≤ C := by
  obtain ⟨C,hC⟩ := hF.exists_bound_of_continuousOn (hf.continuousOn (s := tsupport f))
  refine ⟨max C 0,le_max_right _ _,fun x => ?_⟩
  by_cases hx : x ∈ tsupport f
  · exact (hC x hx).trans (le_max_left _ _)
  · rw [image_eq_zero_of_notMem_tsupport hx,norm_zero]
    exact le_max_right _ _

/-- The derivative of the scaled bump has the exact reciprocal scale bound. -/
theorem exists_scaledCutoff_derivative_bound :
    ∃ C ≥ 0, ∀ r > 0, ∀ x : X, ‖fderiv ℝ (scaledCutoff r) x‖ ≤ C/r := by
  let F : X → ℝ := baseCutoff X
  have hFC : ContDiff ℝ 1 F := (baseCutoff X).contDiff
  have hFD : Continuous (fderiv ℝ F) := hFC.continuous_fderiv (by norm_num)
  have hFS : HasCompactSupport F := (baseCutoff X).hasCompactSupport
  obtain ⟨C,hC,hCbound⟩ := exists_bound_of_continuous_compactSupport hFD (hFS.fderiv (𝕜 := ℝ))
  refine ⟨C,hC,fun r hr x => ?_⟩
  let L := r⁻¹ • ContinuousLinearMap.id ℝ X
  have hL : ‖L‖ ≤ r⁻¹ := by
    rw [show L = r⁻¹ • ContinuousLinearMap.id ℝ X from rfl,norm_smul,
      Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr hr.le)]
    exact (mul_le_mul_of_nonneg_left ContinuousLinearMap.norm_id_le (inv_nonneg.mpr hr.le)).trans_eq (mul_one _)
  change ‖fderiv ℝ (F ∘ L) x‖ ≤ _
  rw [fderiv_comp x (hFC.differentiable one_ne_zero (L x)) L.differentiableAt,L.fderiv]
  calc
    _ ≤ ‖fderiv ℝ F (L x)‖*‖L‖ := ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ C*r⁻¹ := mul_le_mul (hCbound (L x)) hL (norm_nonneg _) hC
    _ = _ := (div_eq_mul_inv _ _).symm

/-- Cut off a finite-order local function on a closed support ball. -/
theorem cutoff_smul_contDiff_compactSupport {U : Set X} (hU : IsOpen U)
    {r : ℝ} (hr : 0 < r) (hSub : closedBall (0 : X) (2*r) ⊆ U)
    {n : ENat} {R : X → E} (hR : ContDiffOn ℝ n R U) :
    ContDiff ℝ n (fun x => scaledCutoff r x • R x) ∧
      HasCompactSupport (fun x => scaledCutoff r x • R x) := by
  have hSupp : Function.support (fun x => scaledCutoff r x • R x) ⊆ closedBall (0 : X) (2*r) := by
    intro x hx
    by_contra! hn
    have hlt : 2*r < ‖x‖ := by simpa only [mem_closedBall,dist_zero_right,not_le] using hn
    exact hx (by simp [scaledCutoff_zero hr hlt.le])
  refine ⟨contDiff_iff_contDiffAt.mpr ?_,
    (isCompact_closedBall (0 : X) (2*r)).of_isClosed_subset isClosed_closure (closure_minimal hSupp isClosed_closedBall)⟩
  intro x
  by_cases hx : x ∈ closedBall (0 : X) (2*r)
  · exact (scaledCutoff_contDiff r).contDiffAt.smul (hR.contDiffAt (hU.mem_nhds (hSub hx)))
  · apply (contDiffAt_const : ContDiffAt ℝ n (fun _ : X => (0 : E)) x).congr_of_eventuallyEq
    filter_upwards [scaledCutoff_eventually_zero hr (by simpa only [mem_closedBall,dist_zero_right,not_le] using hx)]
      with y hy
    simp [hy]

/-- A residual whose value and derivative vanish at the center can be
extended by a small-radius cutoff while preserving any prescribed bound
on its global derivative. The same radius works for all smaller cutoffs. -/
theorem cutoff_flat_residual_uniform {U : Set X} (hU : IsOpen U) (hU₀ : (0 : X) ∈ U)
    {n : ENat} (hn : 1 ≤ n) {R : X → E} (hR : ContDiffOn ℝ n R U)
    (hR₀ : R 0 = 0) (hDR₀ : fderiv ℝ R 0 = 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, closedBall (0 : X) (2*δ) ⊆ U ∧ ∀ r, 0 < r → r ≤ δ →
      ContDiff ℝ n (fun x => scaledCutoff r x • R x) ∧
      HasCompactSupport (fun x => scaledCutoff r x • R x) ∧
      (∀ x, ‖fderiv ℝ (fun y => scaledCutoff r y • R y) x‖ ≤ ε) := by
  obtain ⟨C,hC,hχ⟩ := exists_scaledCutoff_derivative_bound (X := X)
  let η := ε/(1+2*C)
  have hη : 0 < η := div_pos hε (by positivity)
  have hR₁ : ContDiffOn ℝ 1 R U := hR.of_le (WithTop.coe_le_coe.mpr hn)
  have hDC : ContinuousAt (fderiv ℝ R) (0 : X) :=
    ((hR₁.contDiffAt (hU.mem_nhds hU₀)).fderiv_right (by norm_num : 0+1 ≤ (1 : WithTop ENat))).continuousAt
  have hSmall : ∀ᶠ x in 𝓝 (0 : X), ‖fderiv ℝ R x‖ < η := by
    have h := hDC (ball_mem_nhds (fderiv ℝ R 0) hη)
    rw [hDR₀] at h
    change ∀ᶠ x in 𝓝 (0 : X), fderiv ℝ R x ∈ ball 0 η at h
    simpa only [mem_ball,dist_zero_right] using h
  have hBoth : U ∩ {x | ‖fderiv ℝ R x‖ < η} ∈ 𝓝 (0 : X) :=
    inter_mem (hU.mem_nhds hU₀) hSmall
  obtain ⟨d,hd,hBall⟩ := Metric.mem_nhds_iff.mp hBoth
  let δ := d/4
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hCδ : closedBall (0 : X) (2*δ) ⊆ U ∩ {x | ‖fderiv ℝ R x‖ < η} :=
    (closedBall_subset_ball (by dsimp [δ]; linarith)).trans hBall
  refine ⟨δ,hδ,hCδ.trans inter_subset_left,fun r hr hrδ => ?_⟩
  have hIn := (closedBall_subset_closedBall (mul_le_mul_of_nonneg_left hrδ (by norm_num : (0:ℝ) ≤ 2))).trans hCδ
  obtain ⟨hReg,hSupport⟩ := cutoff_smul_contDiff_compactSupport hU hr (hIn.trans inter_subset_left) hR
  refine ⟨hReg,hSupport,fun x => ?_⟩
  by_cases hx : x ∈ closedBall (0 : X) (2*r)
  · have hD (y : X) (hy : y ∈ closedBall (0 : X) (2*r)) :
        DifferentiableAt ℝ R y := (hR₁.contDiffAt (hU.mem_nhds (hIn hy).1)).differentiableAt one_ne_zero
    have hηB (y : X) (hy : y ∈ closedBall (0 : X) (2*r)) : ‖fderiv ℝ R y‖ ≤ η := (hIn hy).2.le
    have hRx : ‖R x‖ ≤ η*‖x‖ := by
      have hh := Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le
        (fun y hy => (hD y hy).hasFDerivAt.hasFDerivWithinAt) hηB
        (convex_closedBall (0 : X) (2*r)) (mem_closedBall_self (by positivity)) hx
      simpa only [hR₀,sub_zero] using hh
    have hx' : ‖x‖ ≤ 2*r := by simpa only [mem_closedBall,dist_zero_right] using hx
    have hχD : DifferentiableAt ℝ (scaledCutoff (X := X) r) x :=
      (scaledCutoff_contDiff (n := 1) r).differentiable one_ne_zero x
    rw [fderiv_fun_smul hχD (hD x hx)]
    calc
      _ ≤ ‖scaledCutoff r x • fderiv ℝ R x‖ + ‖(fderiv ℝ (scaledCutoff r) x).smulRight (R x)‖ :=
        norm_add_le _ _
      _ = scaledCutoff r x * ‖fderiv ℝ R x‖ + ‖fderiv ℝ (scaledCutoff r) x‖*‖R x‖ := by
        rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (scaledCutoff_nonneg r x),ContinuousLinearMap.norm_smulRight_apply]
      _ ≤ 1*η + (C/r)*(η*(2*r)) := by
        exact add_le_add
          (mul_le_mul (scaledCutoff_le_one r x) (hηB x hx) (norm_nonneg _) (by norm_num))
          (mul_le_mul (hχ r hr x) (hRx.trans (mul_le_mul_of_nonneg_left hx' hη.le))
            (norm_nonneg _) (by positivity))
      _ = ε := by
        dsimp [η]
        field_simp [hr.ne',show 1+2*C ≠ 0 by positivity]
  · have hlt : 2*r < ‖x‖ := by simpa only [mem_closedBall,dist_zero_right,not_le] using hx
    have hz : (fun y => scaledCutoff r y • R y) =ᶠ[𝓝 x] (fun _ => (0 : E)) := by
      filter_upwards [scaledCutoff_eventually_zero hr hlt] with y hy
      simp [hy]
    rw [hz.fderiv_eq]
    simpa using hε.le

end

end EulerNonexistence.ScaledSlowCutoff
