import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic

open Filter Set Topology MeasureTheory

namespace EulerNonexistence.Inlet

/-- The flat center drift is sublinear at a stationary endpoint. -/
theorem rate_over_endpoint_tendsto
    {f : ℝ → ℝ} (hf : HasDerivAt f 0 0) (h0 : f 0 = 0) :
    Tendsto (fun t => |f t| / t) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have hlim := hf.tendsto_slope.mono_left (nhdsGT_le_nhdsNE (0 : ℝ))
  have ha : Tendsto (fun t => |slope f 0 t|) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa using hlim.abs
  apply ha.congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  have hpos : 0 < t := ht
  rw [slope_def_field, h0, sub_zero, sub_zero, abs_div, abs_of_pos hpos]

/-- The flight time from the inlet grows faster than the negative
logarithm of the distance to the endpoint. -/
theorem inlet_time_over_log_tendsto
    {r : ℝ → ℝ} {ti : ℝ} (hti : 0 < ti)
    (hc : ContinuousOn r (Ioc (0 : ℝ) ti))
    (hpos : ∀ x ∈ Ioc (0 : ℝ) ti, 0 < r x)
    (hsmall : Tendsto (fun t => r t / t) (𝓝[>] (0 : ℝ)) (𝓝 0)) :
    Tendsto (fun t => (∫ s in t..ti, (r s)⁻¹) / (-Real.log t)) (𝓝[>] (0 : ℝ)) atTop := by
  refine tendsto_atTop.mpr (fun K => ?_)
  let A : ℝ := 2 * (max K 0 + 1)
  have hA : 0 < A := by
    dsimp [A]
    linarith [le_max_right K (0 : ℝ)]
  have hK : K ≤ A / 2 := by
    dsimp [A]
    linarith [le_max_left K (0 : ℝ)]
  obtain ⟨d, hd, hsmallD⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp
    (hsmall.eventually_lt_const (inv_pos.mpr hA))
  have hd' : 0 < d := hd
  let delta := min d ti / 2
  have hdPos : 0 < delta := by dsimp [delta]; positivity
  have hdeltaD : delta < d := by
    dsimp [delta]
    linarith [min_le_left d ti]
  have hdeltaTi : delta < ti := by
    dsimp [delta]
    linarith [min_le_right d ti]
  have hEventually : Ioo (0 : ℝ) delta ∈ 𝓝[>] (0 : ℝ) :=
    mem_nhdsGT_iff_exists_Ioo_subset.mpr ⟨delta, hdPos, subset_rfl⟩
  have hlog : Tendsto (fun t => -Real.log t) (𝓝[>] (0 : ℝ)) atTop :=
    tendsto_neg_atTop_iff.mpr Real.tendsto_log_nhdsGT_zero
  have hBigLog := (tendsto_atTop.mp hlog) (2 * |Real.log delta| + 1)
  have hInvInt {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (hb : b ≤ ti) :
      IntervalIntegrable (fun s => (r s)⁻¹) volume a b := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hab]
    have hsub : Icc a b ⊆ Ioc (0 : ℝ) ti :=
      fun _ hx => ⟨ha.trans_le hx.1, hx.2.trans hb⟩
    exact (hc.mono hsub).inv₀ (fun x hx => (hpos x (hsub hx)).ne')
  filter_upwards [hEventually, hBigLog] with t ht hLogT
  have htd : t ≤ delta := ht.2.le
  have hdt : delta ≤ ti := hdeltaTi.le
  have htdi := hInvInt ht.1 htd hdt
  have hdti := hInvInt hdPos hdt le_rfl
  have hInvA : IntervalIntegrable (fun s : ℝ => A * s⁻¹) volume t delta := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le htd]
    exact continuousOn_const.mul (continuousOn_id.inv₀ (fun x hx => (ht.1.trans_le hx.1).ne'))
  have hcmp : (∫ x in t..delta, A * x⁻¹) ≤ ∫ x in t..delta, (r x)⁻¹ := by
    apply intervalIntegral.integral_mono_on htd hInvA htdi
    intro x hx
    have hxpos : 0 < x := ht.1.trans_le hx.1
    have hrpos := hpos x ⟨hxpos, hx.2.trans hdt⟩
    have hs : r x / x < A⁻¹ := hsmallD ⟨hxpos, hx.2.trans_lt hdeltaD⟩
    have hs' := (div_le_iff₀ hxpos).mp hs.le
    have hs'' : A * r x ≤ x := by
      calc
        _ ≤ A * (A⁻¹ * x) := mul_le_mul_of_nonneg_left hs' hA.le
        _ = x := by field_simp
    rw [← div_eq_mul_inv, inv_eq_one_div]
    exact (div_le_div_iff₀ hxpos hrpos).mpr (by simpa using hs'')
  have hTail : 0 ≤ ∫ x in delta..ti, (r x)⁻¹ := by
    apply intervalIntegral.integral_nonneg hdt
    intro x hx
    exact inv_nonneg.mpr (hpos x ⟨hdPos.trans_le hx.1, hx.2⟩).le
  have hTime : A * (Real.log delta - Real.log t) ≤ ∫ s in t..ti, (r s)⁻¹ := by
    rw [intervalIntegral.integral_const_mul, integral_inv_of_pos ht.1 hdPos,
      Real.log_div hdPos.ne' ht.1.ne'] at hcmp
    rw [← intervalIntegral.integral_add_adjacent_intervals htdi hdti]
    linarith
  have hLogPos : 0 < -Real.log t := by
    linarith [abs_nonneg (Real.log delta)]
  refine hK.trans ((le_div_iff₀ hLogPos).mpr ?_)
  have hLogComp : (-Real.log t) / 2 ≤ Real.log delta - Real.log t := by
    linarith [neg_abs_le (Real.log delta)]
  calc
    A / 2 * (-Real.log t) = A * ((-Real.log t) / 2) := by ring
    _ ≤ A * (Real.log delta - Real.log t) := mul_le_mul_of_nonneg_left hLogComp hA.le
    _ ≤ _ := hTime

/-- A positive exponential decay rate in flight time dominates every
fixed power of the spatial endpoint distance. -/
theorem exponential_flatness
    {tau : ℝ → ℝ} {c : ℝ} (hc : 0 < c) (N : ℕ)
    (h : Tendsto (fun t => tau t / (-Real.log t)) (𝓝[>] (0 : ℝ)) atTop) :
    Tendsto (fun t => Real.exp (-c * tau t) / t ^ N) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have hevent : Ioo (0 : ℝ) 1 ∈ 𝓝[>] (0 : ℝ) :=
    mem_nhdsGT_iff_exists_Ioo_subset.mpr ⟨1, by simp, subset_rfl⟩
  refine squeeze_zero' ?_ ?_ (tendsto_id.mono_left nhdsWithin_le_nhds)
  · filter_upwards [hevent] with t ht
    exact div_nonneg (Real.exp_pos _).le (pow_pos ht.1 N).le
  · have hBig := (tendsto_atTop.mp h) (((N : ℝ) + 1) / c)
    filter_upwards [hevent, hBig] with t ht hRate
    have hLogPos : 0 < -Real.log t := neg_pos.mpr (Real.log_neg ht.1 ht.2)
    have hRate' := (le_div_iff₀ hLogPos).mp hRate
    have hRate'' : ((N : ℝ) + 1) * (-Real.log t) ≤ c * tau t := by
      have hh := mul_le_mul_of_nonneg_left hRate' hc.le
      convert hh using 1
      field_simp
    have hE : Real.exp (-c * tau t) ≤ Real.exp (((N : ℝ) + 1) * Real.log t) :=
      Real.exp_le_exp.mpr (by linarith)
    have hpow : 0 < t ^ N := pow_pos ht.1 _
    calc
      _ ≤ Real.exp (((N : ℝ) + 1) * Real.log t) / t ^ N :=
        (div_le_div_iff_of_pos_right hpow).mpr hE
      _ = t := by
        rw [← Nat.cast_succ, Real.exp_natCast_mul, Real.exp_log ht.1, pow_succ]
        field_simp

/-- The inverse of the nonzero scalar center speed grows at most
exponentially along a forward inlet trajectory. -/
theorem inverse_rate_along_forward_trajectory
    {f df gamma : ℝ → ℝ} {time eps : ℝ} (ht : 0 ≤ time)
    (hf : ∀ x, HasDerivAt f (df x) x)
    (hgamma : ∀ s, HasDerivAt gamma (f (gamma s)) s)
    (hnz : ∀ s ∈ Icc (0 : ℝ) time, f (gamma s) ≠ 0)
    (hdf : ∀ s ∈ Icc (0 : ℝ) time, -eps ≤ df (gamma s)) :
    |f (gamma time)|⁻¹ ≤ |f (gamma 0)|⁻¹ * Real.exp (eps * time) := by
  rcases ht.eq_or_lt with hzero | htime
  · simp [← hzero]
  have hLogD (s : ℝ) (hs : s ∈ Icc (0 : ℝ) time) :
      HasDerivAt (fun v => Real.log (f (gamma v))) (df (gamma s)) s := by
    have hder := (Real.hasDerivAt_log (hnz s hs)).comp s ((hf (gamma s)).comp s (hgamma s))
    apply hder.congr_deriv
    field_simp [hnz s hs]
  have hcont : ContinuousOn (fun v => Real.log (f (gamma v))) (Icc (0 : ℝ) time) :=
    fun s hs => (hLogD s hs).continuousAt.continuousWithinAt
  obtain ⟨z, hz, hratio⟩ := exists_hasDerivAt_eq_slope (fun v => Real.log (f (gamma v)))
    (fun v => df (gamma v)) htime hcont (fun s hs => hLogD s (Ioo_subset_Icc_self hs))
  rw [sub_zero] at hratio
  have hcmp : -eps ≤ (Real.log (f (gamma time)) - Real.log (f (gamma 0))) / time := by
    rw [← hratio]
    exact hdf z (Ioo_subset_Icc_self hz)
  have hdiff := (le_div_iff₀ htime).mp hcmp
  have hexp := Real.exp_le_exp.mpr
    (show -Real.log (f (gamma time)) ≤ -Real.log (f (gamma 0)) + eps * time by linarith)
  simpa only [Real.exp_add, Real.exp_neg, Real.exp_log_eq_abs (hnz _ ⟨htime.le, le_rfl⟩),
    Real.exp_log_eq_abs (hnz _ ⟨le_rfl, htime.le⟩)] using hexp

/-- A fixed number of inverse-speed factors still allows flatness if
the net exponential decay rate remains positive. -/
theorem inverse_weighted_exponential_flatness
    {r tau : ℝ → ℝ} {a eps A : ℝ} (m N : ℕ)
    (hd : 0 < a - (m : ℝ) * eps)
    (h : Tendsto (fun t => tau t / (-Real.log t)) (𝓝[>] (0 : ℝ)) atTop)
    (hpos : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < r t)
    (hr : ∀ᶠ t in 𝓝[>] (0 : ℝ), (r t)⁻¹ ≤ A * Real.exp (eps * tau t)) :
    Tendsto (fun t => ((r t)⁻¹)^m * Real.exp (-a * tau t) / t^N)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have he := exponential_flatness hd N h
  have houter : Tendsto
      (fun t => A ^ m * (Real.exp (-(a - (m : ℝ) * eps) * tau t) / t ^ N))
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa using tendsto_const_nhds.mul he
  refine squeeze_zero' ?_ ?_ houter
  · filter_upwards [hpos, self_mem_nhdsWithin] with t ht ht'
    have htpos : 0 < t := ht'
    positivity
  · filter_upwards [hpos, hr, self_mem_nhdsWithin] with t ht hRate ht'
    have htpos : 0 < t := ht'
    have hpow := pow_le_pow_left₀ (inv_nonneg.mpr ht.le) hRate m
    have heq : Real.exp (↑m * (eps * tau t) + -a * tau t) =
        Real.exp (-(a - (m : ℝ) * eps) * tau t) := by congr 1; ring
    calc
      _ ≤ (A * Real.exp (eps * tau t)) ^ m * Real.exp (-a * tau t) / t ^ N := by
        exact (div_le_div_iff_of_pos_right (pow_pos htpos N)).mpr
          (mul_le_mul_of_nonneg_right hpow (Real.exp_pos _).le)
      _ = _ := by
        rw [mul_pow, ← Real.exp_natCast_mul, mul_assoc, ← Real.exp_add, heq, mul_div_assoc]

/-- A cutoff changing at scale `ti` preserves the small derivative
bound of the center drift. -/
theorem cutoff_derivative_bound
    {chi f : ℝ → ℝ} {x dchi df ti C eps : ℝ}
    (hti : 0 < ti) (hC : 0 ≤ C)
    (hchi : HasDerivAt chi dchi x) (hf : HasDerivAt f df x)
    (hchi0 : |chi x| ≤ 1) (hchi1 : |dchi| ≤ C / ti)
    (hf0 : |f x| ≤ eps * ti) (hf1 : |df| ≤ eps) :
    |deriv (fun t => chi t * f t) x| ≤ (C + 1) * eps := by
  have h1 : |dchi * f x| ≤ C * eps := by
    rw [abs_mul]
    calc
      _ ≤ (C / ti) * (eps * ti) :=
        mul_le_mul hchi1 hf0 (abs_nonneg _) (div_nonneg hC hti.le)
      _ = _ := by field_simp
  have h2 : |chi x * df| ≤ eps := by
    rw [abs_mul]
    simpa using mul_le_mul hchi0 hf1 (abs_nonneg _) zero_le_one
  have hd : deriv (fun t => chi t * f t) x = dchi * f x + chi x * df :=
    (hchi.mul hf).deriv
  rw [hd]
  exact (abs_add_le _ _).trans (by linarith)

/-- Verification of the stationary-side source relation by integrating
the stationary vorticity derivative from the center. -/
theorem stationary_side_source
    {s sb omega : ℝ → ℝ} {b qt : ℝ}
    (hs : ∀ x ∈ uIcc (0 : ℝ) b, HasDerivAt s (sb x) x)
    (hnz : ∀ x ∈ uIcc (0 : ℝ) b, s x ≠ 0)
    (hVort : ∀ x ∈ uIcc (0 : ℝ) b,
      HasDerivAt (fun y => (3 / 2 : ℝ) * y * omega y) ((qt / 4) * sb x / (s x) ^ 2) x) :
    (3 / 2 : ℝ) * b * omega b = qt / 4 * (1 / s 0 - 1 / s b) := by
  have hDer (x : ℝ) (hx : x ∈ uIcc (0 : ℝ) b) :
      HasDerivAt (fun y => (qt / 4) * ((s 0)⁻¹ - (s y)⁻¹))
        ((qt / 4) * sb x / (s x) ^ 2) x := by
    have he := ((hasDerivAt_const x (s 0)⁻¹).sub ((hs x hx).inv (hnz x hx))).const_mul (qt / 4)
    apply he.congr_deriv
    ring
  have hd (x : ℝ) (hx : x ∈ uIcc (0 : ℝ) b) :
      HasDerivAt (fun y => (3 / 2 : ℝ) * y * omega y - (qt / 4) * ((s 0)⁻¹ - (s y)⁻¹)) 0 x := by
    exact ((hVort x hx).sub (hDer x hx)).congr_deriv (sub_self _)
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    (intervalIntegrable_const (c := (0 : ℝ)))
  simpa [sub_eq_zero, one_div] using hFTC.symm

/-- The signed integral in the inlet coordinates has derivative `1/f`
away from a center root. -/
theorem inlet_time_hasDerivAt
    {f : ℝ → ℝ} {ti t : ℝ}
    (hf : Continuous f) (hnz : f t ≠ 0)
    (hInt : IntervalIntegrable (fun x => (f x)⁻¹) volume ti t) :
    HasDerivAt (fun u => ∫ x in ti..u, (f x)⁻¹) (f t)⁻¹ t := by
  apply intervalIntegral.integral_hasDerivAt_right hInt
  · exact hf.measurable.inv.aestronglyMeasurable.stronglyMeasurableAtFilter
  · exact hf.continuousAt.inv₀ hnz

/-- On the negative-drift inlet, the signed forward time equals the
integral of the inverse speed over the interval in increasing order. -/
theorem inlet_time_eq_integral_speed
    {f : ℝ → ℝ} {ti t : ℝ}
    (hf : ∀ x ∈ uIcc t ti, f x < 0) :
    (∫ x in ti..t, (f x)⁻¹) = ∫ x in t..ti, (|f x|)⁻¹ := by
  rw [intervalIntegral.integral_symm t ti, ← intervalIntegral.integral_neg]
  apply intervalIntegral.integral_congr
  intro x hx
  change -(f x)⁻¹ = (|f x|)⁻¹
  rw [abs_of_neg (hf x hx), inv_neg]

/-- The inlet label is the normal coordinate times this scalar factor. -/
noncomputable def inletLabelScale (tau f : ℝ → ℝ) (fi t : ℝ) : ℝ :=
  Real.exp (-(3 / 2 : ℝ) * tau t) * f t / fi

theorem inlet_label_scale_hasDerivAt
    {tau f : ℝ → ℝ} {fi t df : ℝ}
    (hTau : HasDerivAt tau (f t)⁻¹ t) (hF : HasDerivAt f df t)
    (hnz : f t ≠ 0) :
    HasDerivAt (inletLabelScale tau f fi)
      (Real.exp (-(3 / 2 : ℝ) * tau t) * (df - 3 / 2) / fi) t := by
  apply (((hTau.const_mul (-(3 / 2 : ℝ))).exp.mul hF).div_const fi).congr_deriv
  field_simp
  ring

/-- The transport coordinate identities `T tau = 1` and `T v = 0`,
including at the center where the inlet label is zero. -/
theorem inlet_label_transport
    {tau f : ℝ → ℝ} {fi t b df : ℝ}
    (hTau : HasDerivAt tau (f t)⁻¹ t) (hF : HasDerivAt f df t)
    (hnz : f t ≠ 0) :
    f t * deriv tau t = 1 ∧
      f t * deriv (fun x => b * inletLabelScale tau f fi x) t +
        (3 / 2 - df) * b * deriv (fun x => x * inletLabelScale tau f fi t) b = 0 := by
  constructor
  · rw [hTau.deriv, mul_inv_cancel₀ hnz]
  have ht : deriv (fun x => b * inletLabelScale tau f fi x) t =
      b * (Real.exp (-(3 / 2 : ℝ) * tau t) * (df - 3 / 2) / fi) :=
    ((inlet_label_scale_hasDerivAt (fi := fi) hTau hF hnz).const_mul b).deriv
  have hb : deriv (fun x => x * inletLabelScale tau f fi t) b = inletLabelScale tau f fi t := by
    simpa only [one_mul, id_eq] using ((hasDerivAt_id b).mul_const (inletLabelScale tau f fi t)).deriv
  rw [ht, hb, inletLabelScale]
  ring

/-- Algebraic area normalization of the inlet Jacobian after applying
the physical flow-Jacobian factor and the inlet flux normalization. -/
theorem inlet_area_jacobian
    (tau f fi : ℝ) (hf : f ≠ 0) (hfi : fi ≠ 0) :
    Real.exp ((3 / 2 : ℝ) * tau) * (Real.exp (-(3 / 2 : ℝ) * tau) * f / fi) *
      f⁻¹ * fi = 1 := by
  have he : Real.exp ((3 / 2 : ℝ) * tau) * Real.exp (-(3 / 2 : ℝ) * tau) = 1 := by
    rw [← Real.exp_add, show (3 / 2 : ℝ) * tau + -(3 / 2 : ℝ) * tau = 0 by ring,
      Real.exp_zero]
  calc
    _ = Real.exp ((3 / 2 : ℝ) * tau) * Real.exp (-(3 / 2 : ℝ) * tau) := by
      field_simp
    _ = _ := he

end EulerNonexistence.Inlet
