import ChartGainAssembly

open Set Filter
open scoped Topology ContDiff

namespace CriticalEuler.OffAxisChartEquations

open ChartElliptic ChartGainAssembly AnalyticClosure InteriorElliptic RectangleNorms

noncomputable section

private theorem first_germ {u v : Scalar} {p : Plane} (h : u =ᶠ[𝓝 p] v) :
    first u =ᶠ[𝓝 p] first v :=
  (h.fderiv (𝕜 := ℝ)).mono fun _ hq => congrArg (fun A : Plane →L[ℝ] ℝ => A (1,0)) hq

private theorem second_germ {u v : Scalar} {p : Plane} (h : u =ᶠ[𝓝 p] v) :
    second u =ᶠ[𝓝 p] second v :=
  (h.fderiv (𝕜 := ℝ)).mono fun _ hq => congrArg (fun A : Plane →L[ℝ] ℝ => A (0,1)) hq

/-- Local ambient C² regularity suffices for the pre-existing physical curl
calculation. Use a cutoff preserving the whole C² germ at the actual point. -/
theorem area_curl_of_local_profile {psi omega : Scalar} {p : Plane} (hp : 0 < p.1)
    (hpsi : ContDiffAt ℝ 2 psi (physical p))
    (hPoisson : -axisymmetricLaplacian psi (physical p) = omega (physical p)) :
    second (drift₁ psi) p - 2 * p.1 * first (drift₂ psi) p = 2 * p.1 * area omega p := by
  let P := {q : Plane | ContDiffAt ℝ 2 psi q}
  have hP : P ∈ 𝓝 (physical p) := hpsi.eventually (by norm_num)
  obtain ⟨χ,hχP,_,hχ,_,hχOne⟩ := exists_contDiff_tsupport_subset (n := (2 : ENat)) hP
  let η (q : Plane) := Real.smoothTransition (4*χ q-2)
  let Ψ (q : Plane) := η q * psi q
  have hη : ContDiff ℝ 2 η := by unfold η; fun_prop
  have hΨ : ContDiff ℝ 2 Ψ := by
    apply contDiff_iff_contDiffAt.mpr
    intro q
    by_cases hq : q ∈ P
    · exact hη.contDiffAt.mul hq
    · have hχZero := notMem_tsupport_iff_eventuallyEq.mp (show q ∉ tsupport χ from fun h => hq (hχP h))
      apply (contDiffAt_const : ContDiffAt ℝ 2 (fun _ : Plane => (0 : ℝ)) q).congr_of_eventuallyEq
      filter_upwards [hχZero] with z hz
      change χ z = 0 at hz
      simp only [Ψ,η,hz,mul_zero,zero_sub,Real.smoothTransition.zero_of_nonpos (by norm_num : -(2:ℝ) ≤ 0),zero_mul]
  have hNear : ∀ᶠ q in 𝓝 (physical p), (3/4 : ℝ) < χ q :=
    (hχ.continuous.continuousAt : ContinuousAt χ (physical p)).preimage_mem_nhds
      (Ioi_mem_nhds (a := (3/4 : ℝ)) (by rw [hχOne]; norm_num))
  have hGerm : Ψ =ᶠ[𝓝 (physical p)] psi := by
    filter_upwards [hNear] with q hq
    simp only [Ψ,η,Real.smoothTransition.one_of_one_le (show 1 ≤ 4*χ q-2 by linarith),one_mul]
  have hLap : axisymmetricLaplacian Ψ (physical p) = axisymmetricLaplacian psi (physical p) := by
    unfold axisymmetricLaplacian
    rw [(first_germ (first_germ hGerm)).eq_of_nhds,(first_germ hGerm).eq_of_nhds,
      (second_germ (second_germ hGerm)).eq_of_nhds]
  have hArea : area Ψ =ᶠ[𝓝 p] area psi := hGerm.comp_tendsto ((physical_smooth hp).continuousAt)
  have hStream : stream Ψ =ᶠ[𝓝 p] stream psi :=
    hArea.mono fun q hq => congrArg (fun z => 2*q.1*z) hq
  have hD₁ : drift₁ Ψ =ᶠ[𝓝 p] drift₁ psi :=
    (second_germ hStream).mono fun q hq => congrArg (q.1 - ·) hq
  have hD₂ : drift₂ Ψ =ᶠ[𝓝 p] drift₂ psi :=
    (first_germ hStream).mono fun q hq => congrArg (q.2/2 + ·) hq
  have hPoisson' : -axisymmetricLaplacian Ψ (physical p) = omega (physical p) := by rwa [hLap]
  have h := area_curl hp hΨ hPoisson'
  rw [(second_germ hD₁).eq_of_nhds,(first_germ hD₂).eq_of_nhds] at h
  exact h

/-- The actual two-component drift expressed in the area plane. -/
def physicalAreaDrift (psi : Scalar) (p : Plane) : Plane :=
  (drift₁ psi p,drift₂ psi p)

private theorem physical_smooth_order {n : WithTop ENat} {p : Plane} (hp : 0 < p.1) :
    ContDiffAt ℝ n physical p := by
  have hlinear : ContDiffAt ℝ n (fun q : Plane => 2 * q.1) p := by fun_prop
  have hsqrt : ContDiffAt ℝ n Real.sqrt (2*p.1) := Real.contDiffAt_sqrt (by positivity)
  exact (hsqrt.comp p hlinear).prodMk contDiffAt_snd

/-- Smoothness of the actual area-coordinate drift is a local off-axis
consequence of smoothness of the physical stream function. -/
theorem physicalAreaDrift_contDiffAt {psi : Scalar} {p : Plane}
    (hp : 0 < p.1) (hpsi : ContDiffAt ℝ ∞ psi (physical p)) :
    ContDiffAt ℝ ∞ (physicalAreaDrift psi) p := by
  have hLinear : ContDiffAt ℝ ∞ (fun q : Plane => 2*q.1) p := by fun_prop
  have hStream : ContDiffAt ℝ ∞ (stream psi) p :=
    hLinear.mul (hpsi.comp p (physical_smooth_order hp))
  have hS₁ : ContDiffAt ℝ ∞ (first (stream psi)) p :=
    (hStream.fderiv_right (by simp : (∞ : WithTop ENat)+1 ≤ ∞)).clm_apply contDiffAt_const
  have hS₂ : ContDiffAt ℝ ∞ (second (stream psi)) p :=
    (hStream.fderiv_right (by simp : (∞ : WithTop ENat)+1 ≤ ∞)).clm_apply contDiffAt_const
  have hZ : ContDiffAt ℝ ∞ (fun q : Plane => q.2/2) p := by fun_prop
  exact (contDiffAt_fst.sub hS₂).prodMk (hZ.add hS₁)

/-- The pulled-back angular momentum has ambient C³ from the same finite
regularity of the chart and local physical swirl. -/
theorem pulled_angularMomentum_contDiffAt {U : Scalar} {Y : Plane → Plane} {p : Plane}
    (hp : 0 < (Y p).1) (hY : ContDiffAt ℝ 3 Y p)
    (hU : ContDiffAt ℝ 3 U (physical (Y p))) :
    ContDiffAt ℝ 3 (angularMomentumSq U ∘ Y) p := by
  have hCoefficient : ContDiffAt ℝ 3 (fun q : Plane => 4*q.1^2) (Y p) := by fun_prop
  exact (hCoefficient.mul ((hU.comp (Y p) (physical_smooth_order hp)).pow 2)).comp p hY

/-- The normalized divergence and curl equations in the coordinates of an
actual unit-area chart, obtained from the physical stream and Poisson equation. -/
theorem physical_chart_divCurl {l r : Plane} {Y : Plane → Plane} {psi omega : Scalar}
    (chart : AreaChart Y l r)
    (hPositive : ∀ p ∈ Icc l r, 0 < (Y p).1)
    (hPsi : ∀ p ∈ Icc l r, ContDiffAt ℝ 2 psi (physical (Y p)))
    (hPoisson : ∀ p ∈ Icc l r,
      -axisymmetricLaplacian psi (physical (Y p)) = omega (physical (Y p))) :
    EqOn (chartDivergence Y (chartComponent (physicalAreaDrift psi ∘ Y) false)
      (chartComponent (physicalAreaDrift psi ∘ Y) true)) (fun _ => 3/2) (openRectangle l r) ∧
    EqOn (chartCurl Y (chartComponent (physicalAreaDrift psi ∘ Y) false)
      (chartComponent (physicalAreaDrift psi ∘ Y) true))
      (fun p => 2*(Y p).1*area omega (Y p)) (openRectangle l r) := by
  have hJ : openRectangle l r ⊆ Icc l r :=
    fun _ hp => ⟨⟨hp.1.1.le,hp.2.1.le⟩,⟨hp.1.2.le,hp.2.2.le⟩⟩
  have hPoint (p : Plane) (hp : p ∈ openRectangle l r) :
      chartDivergence Y (chartComponent (physicalAreaDrift psi ∘ Y) false)
        (chartComponent (physicalAreaDrift psi ∘ Y) true) p = 3/2 ∧
      chartCurl Y (chartComponent (physicalAreaDrift psi ∘ Y) false)
        (chartComponent (physicalAreaDrift psi ∘ Y) true) p = 2*(Y p).1*area omega (Y p) := by
    have hp' := hJ hp
    have hY := (chart.smooth.contDiffAt
      (chart.open_domain.mem_nhds (chart.contains_rect hp'))).differentiableAt (by norm_num)
    have hDet := chart.determinant_one p hp'
    have hS := stream_smooth (hPositive p hp') (hPsi p hp')
    have hd₁ : DifferentiableAt ℝ (drift₁ psi) (Y p) :=
      differentiableAt_fst.sub ((second_smooth hS).differentiableAt one_ne_zero)
    have hLinear : DifferentiableAt ℝ (fun q : Plane => q.2/(2 : ℝ)) (Y p) := by
      simp only [div_eq_mul_inv]
      exact (differentiableAt_snd (𝕜 := ℝ) (p := Y p)).mul_const _
    have hd₂ : DifferentiableAt ℝ (drift₂ psi) (Y p) :=
      hLinear.add ((first_smooth hS).differentiableAt one_ne_zero)
    constructor
    · change pullFirst Y (drift₁ psi ∘ Y) p + pullSecond Y (drift₂ psi ∘ Y) p = _
      rw [pullFirst_comp hY hd₁ hDet,pullSecond_comp hY hd₂ hDet]
      exact area_divergence (hPositive p hp') (hPsi p hp')
    · change pullSecond Y (drift₁ psi ∘ Y) p - 2*(Y p).1*pullFirst Y (drift₂ psi ∘ Y) p = _
      rw [pullSecond_comp hY hd₁ hDet,pullFirst_comp hY hd₂ hDet]
      exact area_curl_of_local_profile (hPositive p hp') (hPsi p hp') (hPoisson p hp')
  exact ⟨fun p hp => (hPoint p hp).1,fun p hp => (hPoint p hp).2⟩

/-- The coefficient of the centered normal mean in the Bernoulli source. -/
def centerBernoulliCoefficient (Y : Plane → Plane) (Q : Scalar) (t : ℝ) : ℝ :=
  deriv (fun z => Q (0,z)) t / (3*(Y (0,t)).1)

/-- The coefficient agrees with the chart's tangential directional derivative. -/
theorem centerBernoulliCoefficient_eq_second {Y : Plane → Plane} {Q : Scalar} {t : ℝ}
    (hQ : DifferentiableAt ℝ Q (0,t)) :
    centerBernoulliCoefficient Y Q t = second Q (0,t) / (3*(Y (0,t)).1) := by
  unfold centerBernoulliCoefficient
  rw [(hasDerivAt_second hQ).deriv]

/-- The inlet and the uncorrected source require only two full derivatives
of the Bernoulli coefficient. A finite C³ center trace gives them. -/
theorem centerBernoulliCoefficient_classicalH2 {b₀ left right : ℝ}
    {Y : Plane → Plane} {Q : Scalar} (hb₀ : 0 ≤ b₀)
    (hY : ∀ p ∈ Icc (-b₀,left) (b₀,right), ContDiffAt ℝ 2 Y p)
    (hQ : ∀ p ∈ Icc (-b₀,left) (b₀,right), ContDiffAt ℝ 3 Q p)
    (hPositive : ∀ p ∈ Icc (-b₀,left) (b₀,right), 0 < (Y p).1) :
    ClassicalH2 (-b₀,left) (b₀,right) (fun p => centerBernoulliCoefficient Y Q p.2) := by
  intro p hp
  have hm : (0,p.2) ∈ Icc (-b₀,left) (b₀,right) :=
    ⟨⟨by linarith,hp.1.2⟩,⟨hb₀,hp.2.2⟩⟩
  have hline {n : WithTop ENat} : ContDiffAt ℝ n (fun t : ℝ => ((0 : ℝ),t)) p.2 :=
    contDiffAt_const.prodMk contDiffAt_id
  have hTrace : ContDiffAt ℝ (2+1) (fun t => Q (0,t)) p.2 := (hQ (0,p.2) hm).comp p.2 hline
  have hNum : ContDiffAt ℝ 2 (deriv (fun t => Q (0,t))) p.2 := hTrace.derivWithin le_rfl
  have hYZ : ContDiffAt ℝ 2 (fun t => (Y (0,t)).1) p.2 :=
    (contDiffAt_fst.comp (0,p.2) (hY (0,p.2) hm)).comp p.2 hline
  have hDen : ContDiffAt ℝ 2 (fun t => 3*(Y (0,t)).1) p.2 := contDiffAt_const.mul hYZ
  have hDen' : (3 : ℝ)*(Y (0,p.2)).1 ≠ 0 := mul_ne_zero (by norm_num) (hPositive (0,p.2) hm).ne'
  exact (hNum.div hDen hDen').comp p contDiffAt_snd

end

end CriticalEuler.OffAxisChartEquations
