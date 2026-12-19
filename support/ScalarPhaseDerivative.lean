import ScalarCenterFlow
import NormalPullback

/-! Initial-label differentiability of the constructed scalar phase, via exact secant evolution. -/

open Set Filter MeasureTheory
open scoped Topology NNReal Interval

namespace EulerNonexistence.ScalarPhaseDerivative

open ScalarCenterFlow

private noncomputable def secantRate (g : ℝ → ℝ) (Φ : ℝ → ℝ → ℝ) (x y t : ℝ) : ℝ :=
  slope g (Φ x t) (Φ y t)

private theorem secantRate_continuous
    {g : ℝ → ℝ} {K : ℝ≥0} (hLip : LipschitzWith K g) {Φ : ℝ → ℝ → ℝ}
    (h₀ : ∀ x, Φ x 0 = x) (hD : ∀ x u, HasDerivAt (Φ x) (g (Φ x u)) u)
    (hAdd : ∀ x u v, Φ x (u + v) = Φ (Φ x u) v)
    {x y : ℝ} (hne : y ≠ x) : Continuous (secantRate g Φ x y) := by
  have hC (a : ℝ) : Continuous (Φ a) :=
    continuous_iff_continuousAt.mpr fun u ↦ (hD a u).continuousAt
  unfold secantRate
  simp_rw [slope_def_field]
  exact ((hLip.continuous.comp (hC y)).sub (hLip.continuous.comp (hC x))).div
    ((hC y).sub (hC x))
    (fun t ↦ sub_ne_zero.mpr ((real_autonomous_flow_strictMono h₀ hD hAdd t).injective.ne hne))

private theorem norm_slope_le_lipschitz {g : ℝ → ℝ} {K : ℝ≥0}
    (h : LipschitzWith K g) (x y : ℝ) : ‖slope g x y‖ ≤ K := by
  by_cases hx : y = x
  · simp [hx]
  have hdist := h.dist_le_mul y x
  simp only [Real.dist_eq] at hdist
  rw [slope_def_field, Real.norm_eq_abs, abs_div]
  exact (div_le_iff₀ (abs_pos.mpr (sub_ne_zero.mpr hx))).mpr (by simpa only [mul_comm] using hdist)

/-- An actual finite-time phase secant is the exponential integral of the drift secant
along the two trajectories. This identity precedes any spatial differentiability. -/
theorem autonomous_flow_secant_formula
    {g : ℝ → ℝ} {K : ℝ≥0} (hLip : LipschitzWith K g) {Φ : ℝ → ℝ → ℝ}
    (h₀ : ∀ x, Φ x 0 = x) (hD : ∀ x u, HasDerivAt (Φ x) (g (Φ x u)) u)
    (hAdd : ∀ x u v, Φ x (u + v) = Φ (Φ x u) v)
    {x y u : ℝ} (hne : y ≠ x) (hu : 0 ≤ u) :
    slope (fun a ↦ Φ a u) x y =
      Real.exp (∫ t in (0 : ℝ)..u, slope g (Φ x t) (Φ y t)) := by
  let r := fun t : ℝ ↦ slope (fun a ↦ Φ a t) x y
  let c := secantRate g Φ x y
  let a := fun t ↦ -c t
  have hr₀ : r 0 = 1 := by
    simp [r, slope_def_field, h₀, sub_ne_zero.mpr hne]
  have hD₀ (t : ℝ) : HasDerivAt r (c t * r t) t := by
    have hne' : Φ y t - Φ x t ≠ 0 := sub_ne_zero.mpr
      ((real_autonomous_flow_strictMono h₀ hD hAdd t).injective.ne hne)
    have hv : (g (Φ y t) - g (Φ x t)) / (y - x) = c t * r t := by
      simp only [c, r, secantRate, slope_def_field]
      field_simp [hne', sub_ne_zero.mpr hne]
    have hd := ((hD y t).sub (hD x t)).div_const (y - x)
    rw [hv] at hd
    exact (hd.congr_of_eventuallyEq (Eventually.of_forall fun s ↦ by
      simp only [r, slope_def_field, Pi.sub_apply]))
  have hAc : Continuous (a ∘ id) := (secantRate_continuous hLip h₀ hD hAdd hne).neg
  have hR := NormalPullback.phase_variational_eq_normalContraction (γ := id) hu hAc hr₀
    (fun t _ ↦ by simpa [a] using hD₀ t)
  change r u = _ 
  rw [hR]
  simp [CenterOrbit.normalContraction, a, c, secantRate, intervalIntegral.integral_neg]

private theorem time_map_lipschitz_bound
    {g : ℝ → ℝ} {K : ℝ≥0} (hLip : LipschitzWith K g) {Φ : ℝ → ℝ → ℝ}
    (h₀ : ∀ x, Φ x 0 = x) (hD : ∀ x t, HasDerivAt (Φ x) (g (Φ x t)) t)
    {t : ℝ} (ht : 0 ≤ t) :
    LipschitzWith (Real.toNNReal (Real.exp ((K : ℝ) * t))) (fun x ↦ Φ x t) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  have h := autonomous_flow_distance_upper hLip h₀ hD x y ht
  rw [mul_comm] at h
  simpa only [Real.coe_toNNReal _ (Real.exp_pos _).le] using h

private theorem time_map_tendsto_punctured
    {g : ℝ → ℝ} {K : ℝ≥0} (hLip : LipschitzWith K g) {Φ : ℝ → ℝ → ℝ}
    (h₀ : ∀ x, Φ x 0 = x) (hD : ∀ x u, HasDerivAt (Φ x) (g (Φ x u)) u)
    (hAdd : ∀ x u v, Φ x (u + v) = Φ (Φ x u) v) (x : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    Tendsto (fun y ↦ Φ y t) (𝓝[≠] x) (𝓝[≠] (Φ x t)) := by
  have hc := time_map_lipschitz_bound hLip h₀ hD ht
  apply tendsto_nhdsWithin_iff.mpr
  refine ⟨hc.continuous.continuousAt.mono_left nhdsWithin_le_nhds, ?_⟩
  filter_upwards [self_mem_nhdsWithin] with y hy
  exact fun heq ↦ hy ((real_autonomous_flow_strictMono h₀ hD hAdd t).injective heq)


/-- Differentiability of the spatial time map follows by passing the exact secant formula
to the limit. The derivatives of the drift are needed only along the given trajectory. -/
theorem autonomous_flow_hasDerivAt_label
    {g : ℝ → ℝ} {K : ℝ≥0} (hLip : LipschitzWith K g) {Φ : ℝ → ℝ → ℝ}
    (h₀ : ∀ x, Φ x 0 = x) (hD : ∀ x u, HasDerivAt (Φ x) (g (Φ x u)) u)
    (hAdd : ∀ x u v, Φ x (u + v) = Φ (Φ x u) v)
    {x u : ℝ} (hu : 0 ≤ u) {rate : ℝ → ℝ}
    (hRate : ∀ t ∈ Icc 0 u, HasDerivAt g (rate t) (Φ x t)) :
    HasDerivAt (fun y ↦ Φ y u) (Real.exp (∫ t in (0 : ℝ)..u, rate t)) x := by
  let C := fun y : ℝ ↦ secantRate g Φ x y
  have hMeas : ∀ᶠ y in 𝓝[≠] x, AEStronglyMeasurable (C y) (volume.restrict (Ι 0 u)) := by
    filter_upwards [self_mem_nhdsWithin] with y hy
    exact (secantRate_continuous hLip h₀ hD hAdd hy).aestronglyMeasurable
  have hDom : ∀ᶠ y in 𝓝[≠] x, ∀ᵐ t ∂(volume : Measure ℝ), t ∈ Ι 0 u → ‖C y t‖ ≤ (K : ℝ) :=
    Eventually.of_forall fun y ↦ Eventually.of_forall fun t _ ↦ norm_slope_le_lipschitz hLip _ _
  have hPt : ∀ᵐ t ∂(volume : Measure ℝ), t ∈ Ι 0 u →
      Tendsto (fun y ↦ C y t) (𝓝[≠] x) (𝓝 (rate t)) := by
    apply Eventually.of_forall
    intro t ht
    rw [uIoc_of_le hu] at ht
    exact (hRate t ⟨ht.1.le, ht.2⟩).tendsto_slope.comp
      (time_map_tendsto_punctured hLip h₀ hD hAdd x ht.1.le)
  have hInt : Tendsto (fun y ↦ ∫ t in (0 : ℝ)..u, C y t) (𝓝[≠] x)
      (𝓝 (∫ t in (0 : ℝ)..u, rate t)) :=
    intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ ↦ (K : ℝ))
      hMeas hDom (intervalIntegrable_const) hPt
  apply hasDerivAt_iff_tendsto_slope.mpr
  apply (Real.continuous_exp.continuousAt.tendsto.comp hInt).congr'
  filter_upwards [self_mem_nhdsWithin] with y hy
  exact (autonomous_flow_secant_formula hLip h₀ hD hAdd hy hu).symm

private theorem trapped_point_in_interior
    {f : ℝ → ℝ} {left right : ℝ} {K : ℝ≥0} (h : left ≤ right)
    (hLip : LipschitzOnWith K f (Icc left right)) (hl : f left ≤ 0) (hr : 0 ≤ f right)
    {Φ : ℝ → ℝ → ℝ} (h₀ : ∀ x, Φ x 0 = x)
    (hD : ∀ x t, HasDerivAt (Φ x) (clampedBackward f h (Φ x t)) t)
    (hAdd : ∀ x s t, Φ x (s + t) = Φ (Φ x s) t)
    {x t : ℝ} (hx : x ∈ Ioo left right) (ht : 0 ≤ t) : Φ x t ∈ Ioo left right := by
  have hIn := trapped_center_flow_maps_inset h hLip hl hr h₀ hD hAdd (σ := 0) (by norm_num) ht
  simpa only [zero_mul, add_zero, sub_zero] using hIn (by simpa only [add_zero, sub_zero] using hx)

/-- The center time map of the actual trapped backward flow has the claimed label derivative
at every interior initial point, using only the original first derivative of the drift. -/
theorem trapped_backward_flow_hasDerivAt_label
    {f df : ℝ → ℝ} {left right : ℝ} {K : ℝ≥0} (h : left ≤ right)
    (hf : ∀ x ∈ Icc left right, HasDerivAt f (df x) x)
    (hLip : LipschitzOnWith K f (Icc left right))
    (hl : f left ≤ 0) (hr : 0 ≤ f right)
    {Φ : ℝ → ℝ → ℝ} (h₀ : ∀ x, Φ x 0 = x)
    (hD : ∀ x u, HasDerivAt (Φ x) (clampedBackward f h (Φ x u)) u)
    (hAdd : ∀ x u v, Φ x (u + v) = Φ (Φ x u) v)
    {x u : ℝ} (hx : x ∈ Ioo left right) (hu : 0 ≤ u) :
    HasDerivAt (fun y ↦ Φ y u) (CenterOrbit.normalContraction df (Φ x) u) x := by
  let g := clampedBackward f h
  have hg : LipschitzWith K g := clampedBackward_lipschitz h hLip
  have hBase (t : ℝ) (ht : 0 ≤ t) : Φ x t ∈ Ioo left right :=
    trapped_point_in_interior h hLip hl hr h₀ hD hAdd hx ht
  have hG (t : ℝ) (ht : t ∈ Icc 0 u) : HasDerivAt g (-df (Φ x t)) (Φ x t) := by
    have hp := hBase t ht.1
    apply ((hf _ (Ioo_subset_Icc_self hp)).neg).congr_of_eventuallyEq
    filter_upwards [Icc_mem_nhds hp.1 hp.2] with y hy
    exact clampedBackward_eq h hy
  have hPhi := autonomous_flow_hasDerivAt_label hg h₀ hD hAdd hu hG
  simpa only [CenterOrbit.normalContraction, intervalIntegral.integral_neg] using hPhi

/-- The global trapped phase exists and satisfies the exact interior spatial derivative
formula, with the same center drift as in the original differential equation. -/
theorem exists_trapped_backward_center_flow_with_derivative
    {f df : ℝ → ℝ} {left right : ℝ} {K : ℝ≥0} (h : left ≤ right)
    (hf : ∀ x ∈ Icc left right, HasDerivAt f (df x) x)
    (hBound : ∀ x ∈ Icc left right, ‖df x‖ ≤ K)
    (hl : f left ≤ 0) (hr : 0 ≤ f right) :
    ∃ Φ : ℝ → ℝ → ℝ, (∀ x, Φ x 0 = x) ∧
      (∀ x u, HasDerivAt (Φ x) (clampedBackward f h (Φ x u)) u) ∧
      (∀ x u v, Φ x (u + v) = Φ (Φ x u) v) ∧
      (∀ x ∈ Icc left right, ∀ u ≥ 0, Φ x u ∈ Icc left right ∧
        HasDerivAt (Φ x) (-f (Φ x u)) u) ∧
      (∀ x ∈ Ioo left right, ∀ u ≥ 0,
        HasDerivAt (fun y ↦ Φ y u) (CenterOrbit.normalContraction df (Φ x) u) x) := by
  obtain ⟨Φ, h₀, hD, hAdd, hTrap⟩ := exists_trapped_backward_center_flow h hf hBound hl hr
  refine ⟨Φ, h₀, hD, hAdd, fun x hx ↦ (hTrap x hx).1, fun x hx u hu ↦ ?_⟩
  exact trapped_backward_flow_hasDerivAt_label h hf (interval_lipschitz_of_derivative_bound hf hBound)
    hl hr h₀ hD hAdd hx hu


private theorem continuous_trapped_observable
    {f v : ℝ → ℝ} {left right : ℝ} {K : ℝ≥0} (h : left ≤ right)
    (hLip : LipschitzOnWith K f (Icc left right)) (hl : f left ≤ 0) (hr : 0 ≤ f right)
    {Φ : ℝ → ℝ → ℝ} (h₀ : ∀ x, Φ x 0 = x)
    (hD : ∀ x t, HasDerivAt (Φ x) (clampedBackward f h (Φ x t)) t)
    (hAdd : ∀ x s t, Φ x (s + t) = Φ (Φ x s) t)
    (hv : ContinuousOn v (Icc left right))
    {x u : ℝ} (hx : x ∈ Ioo left right) :
    ContinuousOn (v ∘ Φ x) (Icc 0 u) := by
  have hC : Continuous (Φ x) := continuous_iff_continuousAt.mpr fun t ↦ (hD x t).continuousAt
  apply hv.comp hC.continuousOn
  exact fun t ht ↦ Ioo_subset_Icc_self (trapped_point_in_interior h hLip hl hr h₀ hD hAdd hx ht.1)

/-- Under the stated second derivative bounds, the finite-time longitudinal rate integral is
differentiable in the actual initial point. -/
theorem integral_driftDerivative_hasDerivAt_label
    {f df ddf : ℝ → ℝ} {left right : ℝ} {K M : ℝ≥0} (h : left ≤ right)
    (hf : ∀ x ∈ Icc left right, HasDerivAt f (df x) x)
    (hdf : ∀ x ∈ Icc left right, HasDerivAt df (ddf x) x)
    (hddfC : ContinuousOn ddf (Icc left right)) (hBound : ∀ x ∈ Icc left right, ‖ddf x‖ ≤ (M : ℝ))
    (hLip : LipschitzOnWith K f (Icc left right))
    (hl : f left ≤ 0) (hr : 0 ≤ f right)
    {Φ : ℝ → ℝ → ℝ} (h₀ : ∀ x, Φ x 0 = x)
    (hD : ∀ x t, HasDerivAt (Φ x) (clampedBackward f h (Φ x t)) t)
    (hAdd : ∀ x s t, Φ x (s + t) = Φ (Φ x s) t)
    {x u : ℝ} (hx : x ∈ Ioo left right) (hu : 0 ≤ u) :
    HasDerivAt (fun y ↦ ∫ t in (0 : ℝ)..u, df (Φ y t))
      (∫ t in (0 : ℝ)..u, ddf (Φ x t) * CenterOrbit.normalContraction df (Φ x) t) x := by
  let F := fun y : ℝ ↦ df ∘ Φ y
  let G := fun y t : ℝ ↦ ddf (Φ y t) * CenterOrbit.normalContraction df (Φ y) t
  let ν := (volume : Measure ℝ).restrict (Ioc (0 : ℝ) u)
  let V := Ioo left right
  have hdfC : ContinuousOn df (Icc left right) :=
    fun p hp ↦ (hdf p hp).continuousAt.continuousWithinAt
  have hF (y : ℝ) (hy : y ∈ V) : ContinuousOn (F y) (Icc 0 u) :=
    continuous_trapped_observable h hLip hl hr h₀ hD hAdd hdfC hy
  have hFint (y : ℝ) (hy : y ∈ V) : IntervalIntegrable (F y) volume 0 u :=
    (hF y hy).intervalIntegrable_of_Icc hu
  have hFmeas : ∀ᶠ y in 𝓝 x, AEStronglyMeasurable (F y) ν := by
    filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy
    simpa only [ν, uIoc_of_le hu] using (hFint y hy).aestronglyMeasurable_restrict_uIoc
  have hInteg : Integrable (F x) ν :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hu).mp (hFint x hx)
  have hddfΦ : ContinuousOn (ddf ∘ Φ x) (Icc 0 u) :=
    continuous_trapped_observable h hLip hl hr h₀ hD hAdd hddfC hx
  have hIntC : ContinuousOn (fun s ↦ ∫ t in (0 : ℝ)..s, F x t) (Icc 0 u) := by
    rw [← uIcc_of_le hu]
    exact intervalIntegral.continuousOn_primitive_interval (by
      rw [uIcc_of_le hu]
      exact (hF x hx).integrableOn_Icc)
  have hG_C : ContinuousOn (G x) (Icc 0 u) :=
    hddfΦ.mul (Real.continuous_exp.comp_continuousOn hIntC.neg)
  have hGmeas : AEStronglyMeasurable (G x) ν := by
    simpa only [ν, uIoc_of_le hu] using
      (hG_C.intervalIntegrable_of_Icc hu).aestronglyMeasurable_restrict_uIoc
  have hGDiff (y : ℝ) (hy : y ∈ V) (t : ℝ) (ht : t ∈ Ioc 0 u) :
      HasDerivAt (fun y ↦ F y t) (G y t) y := by
    have hBase := trapped_point_in_interior h hLip hl hr h₀ hD hAdd hy ht.1.le
    have hd := trapped_backward_flow_hasDerivAt_label h hf hLip hl hr h₀ hD hAdd hy ht.1.le
    have hcomp := (hdf _ (Ioo_subset_Icc_self hBase)).comp y hd
    convert hcomp using 1
    rfl
  have hBoundG : ∀ᵐ t ∂ν, ∀ y ∈ V, ‖G y t‖ ≤ (M : ℝ) * Real.exp ((K : ℝ) * u) := by
    have hAE : ∀ᵐ t ∂ν, t ∈ Ioc 0 u := ae_restrict_mem measurableSet_Ioc
    filter_upwards [hAE] with t ht
    intro y hy
    have hBase := trapped_point_in_interior h hLip hl hr h₀ hD hAdd hy ht.1.le
    have hd := trapped_backward_flow_hasDerivAt_label h hf hLip hl hr h₀ hD hAdd hy ht.1.le
    have hΦBound := hd.le_of_lipschitz
      (time_map_lipschitz_bound (clampedBackward_lipschitz h hLip) h₀ hD ht.1.le)
    have hphase : ‖CenterOrbit.normalContraction df (Φ y) t‖ ≤ Real.exp ((K : ℝ) * u) := by
      rw [Real.coe_toNNReal _ (Real.exp_pos _).le] at hΦBound
      exact hΦBound.trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.2 K.2))
    change ‖ddf (Φ y t) * CenterOrbit.normalContraction df (Φ y) t‖ ≤ _
    rw [norm_mul]
    exact mul_le_mul (hBound _ (Ioo_subset_Icc_self hBase)) hphase (norm_nonneg _) M.2
  have hDiff : ∀ᵐ t ∂ν, ∀ y ∈ V, HasDerivAt (fun y ↦ F y t) (G y t) y := by
    have hAE : ∀ᵐ t ∂ν, t ∈ Ioc 0 u := ae_restrict_mem measurableSet_Ioc
    filter_upwards [hAE] with t ht
    exact fun y hy ↦ hGDiff y hy t ht
  have h := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F := F) (F' := G) (μ := ν) (bound := fun _ ↦ (M : ℝ) * Real.exp ((K : ℝ) * u))
      (isOpen_Ioo.mem_nhds hx) hFmeas hInteg hGmeas hBoundG (integrable_const _) hDiff).2
  simpa only [F, G, Function.comp_apply, ν, intervalIntegral.integral_of_le hu] using h


private theorem normal_multiplier_exponential
    {a : ℝ} {df γ : ℝ → ℝ} {u : ℝ} (h : IntervalIntegrable (df ∘ γ) volume 0 u) :
    CenterOrbit.normalContraction (fun p ↦ a - df p) γ u =
      Real.exp (-a * u + (∫ t in (0 : ℝ)..u, df (γ t))) := by
  unfold CenterOrbit.normalContraction
  have he := intervalIntegral.integral_sub (intervalIntegrable_const (a := (0 : ℝ))
    (b := u) (μ := volume) (c := a)) h
  change (∫ t in 0..u, a - df (γ t)) =
    (∫ _ in 0..u, a) - ∫ t in 0..u, df (γ t) at he
  rw [he]
  congr 1
  simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
  ring

/-- The actual normal scaling and center phase have the exact cancelling determinant.
The second drift derivative is used only for the shear derivative of the normal multiplier. -/
theorem actual_backward_chart_hasFDerivAt_det
    {f df ddf : ℝ → ℝ} {left right : ℝ} {K M : ℝ≥0} (h : left ≤ right)
    (hf : ∀ x ∈ Icc left right, HasDerivAt f (df x) x)
    (hdf : ∀ x ∈ Icc left right, HasDerivAt df (ddf x) x)
    (hddfC : ContinuousOn ddf (Icc left right)) (hBound : ∀ x ∈ Icc left right, ‖ddf x‖ ≤ (M : ℝ))
    (hLip : LipschitzOnWith K f (Icc left right)) (hl : f left ≤ 0) (hr : 0 ≤ f right)
    {Φ : ℝ → ℝ → ℝ} (h₀ : ∀ x, Φ x 0 = x)
    (hD : ∀ x t, HasDerivAt (Φ x) (clampedBackward f h (Φ x t)) t)
    (hAdd : ∀ x s t, Φ x (s + t) = Φ (Φ x s) t)
    {u : ℝ} (hu : 0 ≤ u) :
    let β := fun x ↦ CenterOrbit.normalContraction (fun p ↦ 3 / 2 - df p) (Φ x) u
    let β' := fun x ↦ β x * (∫ t in (0 : ℝ)..u,
      ddf (Φ x t) * CenterOrbit.normalContraction df (Φ x) t)
    let φ := fun x ↦ Φ x u
    let φ' := fun x ↦ CenterOrbit.normalContraction df (Φ x) u
    ∀ p : NormalPullback.Plane, p.2 ∈ Ioo left right →
      HasFDerivAt (NormalPullback.triangular β φ) (NormalPullback.triangularDerivative β β' φ' p) p ∧
      (NormalPullback.triangularDerivative β β' φ' p).det = Real.exp (-(3 * u / 2)) := by
  dsimp only
  intro p hp
  let β := fun x ↦ CenterOrbit.normalContraction (fun p ↦ 3 / 2 - df p) (Φ x) u
  let β' := fun x ↦ β x * (∫ t in (0 : ℝ)..u,
    ddf (Φ x t) * CenterOrbit.normalContraction df (Φ x) t)
  let φ := fun x ↦ Φ x u
  let φ' := fun x ↦ CenterOrbit.normalContraction df (Φ x) u
  let I := fun x ↦ ∫ t in (0 : ℝ)..u, df (Φ x t)
  have hdfC : ContinuousOn df (Icc left right) :=
    fun x hx ↦ (hdf x hx).continuousAt.continuousWithinAt
  have hEq (x : ℝ) (hx : x ∈ Ioo left right) : β x = Real.exp (-(3 / 2) * u + I x) :=
    normal_multiplier_exponential ((continuous_trapped_observable h hLip hl hr h₀ hD
      hAdd hdfC hx).intervalIntegrable_of_Icc hu)
  have hBeta : HasDerivAt β (β' p.2) p.2 := by
    have hI := integral_driftDerivative_hasDerivAt_label h hf hdf hddfC hBound
      hLip hl hr h₀ hD hAdd hp hu
    have hB := (hI.const_add (-(3 / 2) * u)).exp
    have heq : β =ᶠ[𝓝 p.2] (fun x ↦ Real.exp (-(3 / 2) * u + I x)) := by
      filter_upwards [isOpen_Ioo.mem_nhds hp] with x hx using hEq x hx
    simpa only [β', hEq _ hp] using hB.congr_of_eventuallyEq heq
  have hPhi : HasDerivAt φ (φ' p.2) p.2 :=
    trapped_backward_flow_hasDerivAt_label h hf hLip hl hr h₀ hD hAdd hp hu
  refine ⟨NormalPullback.triangular_hasFDerivAt p hBeta hPhi, ?_⟩
  change (NormalPullback.triangularDerivative β β' φ' p).det = _
  rw [NormalPullback.triangularDerivative_det, hEq _ hp]
  change Real.exp (-(3 / 2) * u + I p.2) * Real.exp (-I p.2) = _
  rw [← Real.exp_add]
  congr 1
  ring


/-- The exact weighted area pullback loss for the actual triangular chart map. No spatial
Jacobian or center inset for the time map is assumed. -/
theorem actual_backward_chart_inset_L2_pullback
    {f df ddf : ℝ → ℝ} {left right b₀ σ u : ℝ} {K M : ℝ≥0} (h : left ≤ right)
    (hf : ∀ x ∈ Icc left right, HasDerivAt f (df x) x)
    (hdf : ∀ x ∈ Icc left right, HasDerivAt df (ddf x) x)
    (hddfC : ContinuousOn ddf (Icc left right))
    (hBound : ∀ x ∈ Icc left right, ‖ddf x‖ ≤ (M : ℝ))
    (hFirstBound : ∀ x ∈ Icc left right, ‖df x‖ ≤ (K : ℝ))
    (hK : (K : ℝ) ≤ 3 / 2) (hl : f left ≤ 0) (hr : 0 ≤ f right)
    {Φ : ℝ → ℝ → ℝ} (h₀ : ∀ x, Φ x 0 = x)
    (hD : ∀ x t, HasDerivAt (Φ x) (clampedBackward f h (Φ x t)) t)
    (hAdd : ∀ x s t, Φ x (s + t) = Φ (Φ x s) t)
    (hσ : 0 ≤ σ) (hu : 0 ≤ u) (w : NormalPullback.Plane → ℝ) :
    let β := fun x ↦ CenterOrbit.normalContraction (fun p ↦ 3 / 2 - df p) (Φ x) u
    let P := NormalPullback.triangular β (fun x ↦ Φ x u)
    let R := NormalPullback.insetRectangle b₀ left right σ
    let S := NormalPullback.insetRectangle b₀ left right (σ * Real.exp (-(K : ℝ) * u))
    eLpNorm (w ∘ P) 2 (volume.restrict R) ≤
      ENNReal.ofReal (Real.exp (3 * u / 4)) * eLpNorm w 2 (volume.restrict S) := by
  dsimp only
  let β := fun x ↦ CenterOrbit.normalContraction (fun p ↦ 3 / 2 - df p) (Φ x) u
  let P := NormalPullback.triangular β (fun x ↦ Φ x u)
  let R := NormalPullback.insetRectangle b₀ left right σ
  let k := Real.exp (-(K : ℝ) * u)
  let S := NormalPullback.insetRectangle b₀ left right (σ * k)
  let J := fun p ↦ fderiv ℝ P p
  have hφ : LipschitzOnWith K f (Icc left right) :=
    interval_lipschitz_of_derivative_bound hf hFirstBound
  have hF := actual_backward_chart_hasFDerivAt_det h hf hdf hddfC hBound hφ hl hr h₀ hD hAdd hu
  have hIn (p : NormalPullback.Plane) (hp : p ∈ R) : p.2 ∈ Ioo left right :=
    ⟨by linarith only [hσ, hp.2.1], by linarith only [hσ, hp.2.2]⟩
  have hDeriv (p : NormalPullback.Plane) (hp : p ∈ R) : HasFDerivAt P (J p) p := by
    have hHas := (hF p (hIn p hp)).1
    change HasFDerivAt P _ p at hHas
    change HasFDerivAt P (fderiv ℝ P p) p
    rw [hHas.fderiv]
    exact hHas
  have hDet (p : NormalPullback.Plane) (hp : p ∈ R) : (J p).det = Real.exp (-(3 * u / 2)) := by
    obtain ⟨hd, he⟩ := hF p (hIn p hp)
    change HasFDerivAt P _ p at hd
    change (fderiv ℝ P p).det = _
    rwa [hd.fderiv]
  have hβpos (x : ℝ) : 0 < β x := Real.exp_pos _
  have hβOne (x : ℝ) (hx : x ∈ Ioo left right) : β x ≤ 1 := by
    unfold β CenterOrbit.normalContraction
    rw [← Real.exp_zero]
    apply Real.exp_le_exp.mpr
    apply neg_nonpos.mpr
    apply intervalIntegral.integral_nonneg hu
    intro t ht
    have hIn := trapped_point_in_interior h hφ hl hr h₀ hD hAdd hx ht.1
    have hdfK := hFirstBound _ (Ioo_subset_Icc_self hIn)
    rw [Real.norm_eq_abs] at hdfK
    exact sub_nonneg.mpr ((le_abs_self _).trans (hdfK.trans hK))
  have hmono := real_autonomous_flow_strictMono h₀ hD hAdd u
  have hInj : InjOn P R := by
    intro p hp q hq hEq
    have h₂ : p.2 = q.2 := hmono.injective (congrArg Prod.snd hEq)
    have h₁ : β p.2 * p.1 = β q.2 * q.1 := congrArg Prod.fst hEq
    rw [← h₂] at h₁
    exact Prod.ext (mul_left_cancel₀ (hβpos _).ne' h₁) h₂
  have hInY := trapped_center_flow_maps_inset h hφ hl hr h₀ hD hAdd hσ hu
  have hk : k ≤ 1 := by
    rw [← Real.exp_zero]
    apply Real.exp_le_exp.mpr
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr K.2) hu
  have hMap : MapsTo P R S := by
    intro p hp
    refine ⟨?_, hInY hp.2⟩
    have hp₁ : |p.1| < b₀ - σ := abs_lt.mpr ⟨by linarith only [hp.1.1], hp.1.2⟩
    have hb : |β p.2 * p.1| ≤ |p.1| := by
      rw [abs_mul, abs_of_pos (hβpos _)]
      exact mul_le_mul_of_nonneg_right (hβOne _ (hIn p hp)) (abs_nonneg _)
        |>.trans_eq (one_mul _)
    have hσk : σ * k ≤ σ := mul_le_of_le_one_right hσ hk
    have hm := abs_lt.mp ((hb.trans_lt hp₁).trans_le (sub_le_sub_left hσk b₀))
    change -b₀ + σ * k < β p.2 * p.1 ∧ β p.2 * p.1 < b₀ - σ * k
    exact ⟨by linarith only [hm.1], hm.2⟩
  change eLpNorm (w ∘ P) 2 (volume.restrict R) ≤
      ENNReal.ofReal (Real.exp (3 * u / 4)) * eLpNorm w 2 (volume.restrict S)
  have hRmeas : MeasurableSet R := measurableSet_Ioo.prod measurableSet_Ioo
  rw [NormalPullback.eLpNorm_two_backward_of_det (s := R) hRmeas
    hInj (fun p hp ↦ (hDeriv p hp).hasFDerivWithinAt) hDet w]
  gcongr
  exact hMap.image_subset


/-- The autonomous flow is jointly continuous on every nonnegative finite time slab.
The spatial Grönwall estimate gives the same Lipschitz constant on the whole slab. -/
theorem autonomous_flow_continuousOn_timeSlab
    {g : ℝ → ℝ} {K : ℝ≥0} (hLip : LipschitzWith K g) {Φ : ℝ → ℝ → ℝ}
    (h₀ : ∀ x, Φ x 0 = x) (hD : ∀ x t, HasDerivAt (Φ x) (g (Φ x t)) t)
    (U : ℝ) :
    ContinuousOn (fun p : ℝ × ℝ ↦ Φ p.1 p.2) (univ ×ˢ Icc 0 U) := by
  let C := Real.toNNReal (Real.exp ((K : ℝ) * U))
  apply continuousOn_prod_of_continuousOn_lipschitzOnWith _ C
  · intro x _
    exact (continuous_iff_continuousAt.mpr fun t ↦ (hD x t).continuousAt).continuousOn
  · intro t ht
    apply LipschitzOnWith.of_dist_le_mul
    intro x _ y _
    have hlip := autonomous_flow_distance_upper hLip h₀ hD x y ht.1
    have hExp : Real.exp ((K : ℝ) * t) ≤ Real.exp ((K : ℝ) * U) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.2 K.2)
    rw [show (C : ℝ) = Real.exp ((K : ℝ) * U) from Real.coe_toNNReal _ (Real.exp_pos _).le, mul_comm]
    exact hlip.trans (mul_le_mul_of_nonneg_left hExp dist_nonneg)

end EulerNonexistence.ScalarPhaseDerivative

#print axioms EulerNonexistence.ScalarPhaseDerivative.autonomous_flow_secant_formula
#print axioms EulerNonexistence.ScalarPhaseDerivative.autonomous_flow_hasDerivAt_label
#print axioms EulerNonexistence.ScalarPhaseDerivative.trapped_backward_flow_hasDerivAt_label
#print axioms EulerNonexistence.ScalarPhaseDerivative.exists_trapped_backward_center_flow_with_derivative
#print axioms EulerNonexistence.ScalarPhaseDerivative.integral_driftDerivative_hasDerivAt_label
#print axioms EulerNonexistence.ScalarPhaseDerivative.actual_backward_chart_hasFDerivAt_det
#print axioms EulerNonexistence.ScalarPhaseDerivative.actual_backward_chart_inset_L2_pullback
#print axioms EulerNonexistence.ScalarPhaseDerivative.autonomous_flow_continuousOn_timeSlab
