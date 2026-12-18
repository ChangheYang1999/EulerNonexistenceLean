import AxisymmetricRadialLift

/-! Finite regularity of the actual area-coordinate pullback at the physical axis. -/

open Function Filter Set
open scoped ContDiff Topology Asymptotics

namespace CriticalEuler.SmoothAreaExtension

theorem radius_continuous : Continuous radius :=
  Real.continuous_sqrt.comp (continuous_const.mul continuous_id)

theorem area_continuous {u : Scalar} (hu : Continuous u) : Continuous (area u) :=
  hu.comp (radius_continuous.comp continuous_fst |>.prodMk continuous_snd)

private theorem radius_eq_zero_of_nonpos {s : ℝ} (hs : s ≤ 0) : radius s = 0 :=
  Real.sqrt_eq_zero_of_nonpos (by linarith)

private theorem scd_even_factor {u : Scalar} (hu : ContDiff ℝ 3 u)
    (he : ∀ r z, u (-r,z) = u (r,z)) :
    ∃ b : Scalar, ContDiff ℝ 1 b ∧ ∀ p, u p = u (0,p.2)+p.1^2*b p := by
  obtain ⟨a,ha,hA,hA₀⟩ :=
    CenterDriftFactorization.normal_difference_factor (n := 2) (by exact_mod_cast hu)
  obtain ⟨b,hb,hB,_⟩ :=
    CenterDriftFactorization.normal_difference_factor (n := 1) (by exact_mod_cast ha)
  have ha₀ (z : ℝ) : a (0,z) = 0 := by
    rw [hA₀]
    have h := AxisymmetricRadialLift.first_odd (hu.differentiable (by norm_num)) he 0 z
    simp only [neg_zero] at h
    linarith
  refine ⟨b,by exact_mod_cast hb,fun p => ?_⟩
  rw [hA p, hB p, ha₀ p.2, zero_add]
  ring

private theorem hasFDerivAt_axis_product {u : Scalar} (hu : Continuous u)
    {p : Plane} (hp : p.1 = 0) :
    HasFDerivAt (fun q : Plane => q.1 * u q)
      ((u p) • ContinuousLinearMap.fst ℝ ℝ ℝ) p := by
  rw [hasFDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro ε hε
  have ht := (hu.continuousAt (x := p)).tendsto (Metric.ball_mem_nhds (u p) hε)
  filter_upwards [ht] with q hq
  have hq' : ‖u q-u p‖ < ε := by
    simpa only [mem_preimage,Metric.mem_ball,dist_eq_norm] using hq
  have hE : q.1 * u q-p.1*u p-(u p • ContinuousLinearMap.fst ℝ ℝ ℝ) (q-p) =
      q.1*(u q-u p) := by
    simp [hp,sub_eq_add_neg]
    ring
  rw [hE,norm_mul,mul_comm]
  have hF : ‖q.1‖ ≤ ‖q-p‖ := by
    exact (by simpa only [Prod.fst_sub,hp,sub_zero] using norm_fst_le (q-p))
  exact mul_le_mul hq'.le hF (norm_nonneg _) hε.le

private theorem hasFDerivAt_axis_trace {u : Scalar} (hu : Differentiable ℝ u) (p : Plane) :
    HasFDerivAt (fun q : Plane => u (0,q.2))
      (second u (0,p.2) • ContinuousLinearMap.snd ℝ ℝ ℝ) p := by
  exact (hasDerivAt_second (hu (0,p.2))).comp_hasFDerivAt p
    (hasFDerivAt_snd (𝕜 := ℝ) (p := p))

/-- A physical C³ profile even in the signed radius has a global C¹ area
extension agreeing with the physical pullback on the closed nonnegative half-plane. -/
theorem exists_area_extension {u : Scalar} (hu : ContDiff ℝ 3 u)
    (he : ∀ r z, u (-r,z) = u (r,z)) :
    ∃ F : Scalar, ContDiff ℝ 1 F ∧ ∀ p, 0 ≤ p.1 → F p = area u p := by
  obtain ⟨b,hb,hB⟩ := scd_even_factor hu he
  let g : Scalar := fun q => q.1*(2*area b q)
  let a : Scalar := fun q => u (0,q.2)
  let F : Scalar := a+g
  let D : Plane → (Plane →L[ℝ] ℝ) := fun p =>
    (2*area b p+radius p.1*area (first b) p) • ContinuousLinearMap.fst ℝ ℝ ℝ +
      (2*p.1*area (second b) p) • ContinuousLinearMap.snd ℝ ℝ ℝ
  have hBC := area_continuous hb.continuous
  have hb₁ := hb.differentiable one_ne_zero
  have hD (p : Plane) : HasFDerivAt g (D p) p := by
    rcases lt_trichotomy p.1 0 with hn | h0 | hp
    · have hRad : radius p.1 = 0 := radius_eq_zero_of_nonpos hn.le
      have hNeg : (fun q : Plane => q.1 * (2*b (0,q.2))) =ᶠ[𝓝 p] g := by
        filter_upwards [(isOpen_lt continuous_fst continuous_const).mem_nhds hn] with q hq
        have hRq := radius_eq_zero_of_nonpos (show q.1 < 0 from hq).le
        simp [g,area,physical,hRq]
      apply HasFDerivAt.congr_of_eventuallyEq _ hNeg.symm
      have h := (hasFDerivAt_fst (𝕜 := ℝ) (p := p)).mul
        ((hasFDerivAt_axis_trace hb₁ p).const_mul 2)
      convert h using 1
      simp only [D,area,physical,hRad,zero_mul,add_zero]
      apply ContinuousLinearMap.ext
      intro v
      change (2*b (0,p.2))*v.1+(2*p.1*second b (0,p.2))*v.2 =
        p.1*(2*(second b (0,p.2)*v.2))+(2*b (0,p.2))*v.1
      ring
    · have hCont : Continuous (fun q : Plane => 2*area b q) := continuous_const.mul hBC
      have h := hasFDerivAt_axis_product hCont h0
      have hRad : radius 0 = 0 := radius_eq_zero_of_nonpos le_rfl
      simpa only [g,D,h0,hRad,mul_zero,zero_mul,add_zero,zero_smul] using h
    · have hbD : DifferentiableAt ℝ (area b) p :=
        (hb₁ (physical p)).comp p ((physical_smooth hp).differentiableAt (by norm_num))
      have h := (hasFDerivAt_fst (𝕜 := ℝ) (p := p)).mul (hbD.hasFDerivAt.const_mul 2)
      have hDg : HasFDerivAt g _ p := h
      convert hDg using 1
      apply ContinuousLinearMap.ext
      intro v
      change (2*area b p+radius p.1*first b (physical p))*v.1+
          (2*p.1*second b (physical p))*v.2 =
        p.1*(2*(fderiv ℝ (area b) p v))+2*area b p*v.1
      rw [AxisymmetricRadialLift.profile_fderiv_apply (area b) p v,
        first_area hp (hb₁ (physical p)),second_area hp (hb₁ (physical p))]
      have hR : radius p.1 ≠ 0 := (radius_pos hp).ne'
      field_simp [hR]
      linear_combination (first b (physical p)*v.1)*(radius_sq hp)
  have hG : ContDiff ℝ 1 g := by
    rw [contDiff_one_iff_fderiv]
    refine ⟨fun p => (hD p).differentiableAt,?_⟩
    rw [show fderiv ℝ g = D from funext fun p => (hD p).fderiv]
    have hbD : Continuous (fderiv ℝ b) := hb.continuous_fderiv one_ne_zero
    have h₁ : Continuous (first b) := hbD.clm_apply continuous_const
    have h₂ : Continuous (second b) := hbD.clm_apply continuous_const
    unfold D
    exact (((continuous_const.mul hBC).add ((radius_continuous.comp continuous_fst).mul
      (area_continuous h₁))).smul continuous_const).add
        (((continuous_const.mul continuous_fst).mul (area_continuous h₂)).smul continuous_const)
  have hA : ContDiff ℝ 1 a :=
    (hu.of_le (by norm_num : (1 : WithTop ENat) ≤ 3)).comp (contDiff_const.prodMk contDiff_snd)
  refine ⟨F,hA.add hG,fun p hp => ?_⟩
  change u (0,p.2)+p.1*(2*b (physical p)) = u (physical p)
  rw [hB (physical p)]
  change _ = u (0,p.2)+(radius p.1)^2*b (physical p)
  rw [show (radius p.1)^2 = 2*p.1 from Real.sq_sqrt (by linarith)]
  ring

theorem smooth_to_three {u : Scalar} (hu : SmoothAxisRegular u) : ContDiff ℝ 3 u :=
  hu.1.of_le (by
    change ((3 : ENat) : WithTop ENat) ≤ ((⊤ : ENat) : WithTop ENat)
    exact WithTop.coe_le_coe.mpr le_top)

theorem smooth_to_four {u : Scalar} (hu : SmoothAxisRegular u) : ContDiff ℝ 4 u :=
  hu.1.of_le (by
    change ((4 : ENat) : WithTop ENat) ≤ ((⊤ : ENat) : WithTop ENat)
    exact WithTop.coe_le_coe.mpr le_top)

theorem first_contDiff_of_smooth {u : Scalar} (hu : SmoothAxisRegular u) :
    ContDiff ℝ 3 (first u) :=
  ((smooth_to_four hu).fderiv_right (by norm_num : (3 : WithTop ENat)+1 ≤ 4)).clm_apply
    contDiff_const

theorem second_contDiff_of_smooth {u : Scalar} (hu : SmoothAxisRegular u) :
    ContDiff ℝ 3 (second u) :=
  ((smooth_to_four hu).fderiv_right (by norm_num : (3 : WithTop ENat)+1 ≤ 4)).clm_apply
    contDiff_const

end CriticalEuler.SmoothAreaExtension
