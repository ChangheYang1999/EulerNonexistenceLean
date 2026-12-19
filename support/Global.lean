import PhysicalArea

/-! Outward half-disk exhaustion and the vanishing of the remaining stream function. -/

open Filter Set SignType
open scoped Topology ContDiff

namespace CriticalEuler

noncomputable section

def radiusSquared (p : Plane) : ℝ := p.1 ^ 2 + p.2 ^ 2

def physicalGradientLength (psi : Scalar) (p : Plane) : ℝ :=
  Real.sqrt (first psi p ^ 2 + second psi p ^ 2)

def outwardComponent (psi : Scalar) (L : ℝ) (p : Plane) : ℝ :=
  (p.1 * physicalDrift₁ psi p + p.2 * physicalDrift₂ psi p) / L

/-- The directional derivative of 2S + Z² has the sign of the physical outward speed. -/
theorem area_outward_derivative {psi : Scalar} {p : Plane} {L : ℝ} (hp : 0 < p.1)
    (hL : 0 < L) (hpsi : DifferentiableAt ℝ psi (physical p)) :
    2 * drift₁ psi p + 2 * p.2 * drift₂ psi p =
      2 * L * outwardComponent psi L (physical p) := by
  rw [drift₁_eq hp hpsi, drift₂_eq hp hpsi]
  unfold outwardComponent
  change 2 * (radius p.1 * physicalDrift₁ psi (physical p)) +
      2 * p.2 * physicalDrift₂ psi (physical p) =
    2 * L * ((radius p.1 * physicalDrift₁ psi (physical p) +
      p.2 * physicalDrift₂ psi (physical p)) / L)
  field_simp

def FarFieldSmall (f : Scalar) : Prop :=
  ∀ ε > 0, ∃ L > 0, ∀ p : Plane, 0 ≤ p.1 → L ^ 2 ≤ radiusSquared p → |f p| < ε

lemma outward_component_bound {psi : Scalar} {p : Plane} {L : ℝ}
    (hL : 0 < L) (hR : 0 ≤ p.1) (hr : radiusSquared p = L ^ 2) :
    L / 2 - 2 * |psi p| - L * physicalGradientLength psi p ≤
      outwardComponent psi L p := by
  have hr' : p.1 ^ 2 + p.2 ^ 2 = L ^ 2 := hr
  have hZ : |p.2| ≤ L := by
    by_contra! hn
    nlinarith [sq_abs p.2, sq_nonneg p.1]
  have hR' : p.1 ≤ L := by
    by_contra! hn
    nlinarith [sq_nonneg p.2]
  let a := first psi p
  let b := second psi p
  let cross := p.2 * a - p.1 * b
  let g := physicalGradientLength psi p
  have hg2 : g ^ 2 = a ^ 2 + b ^ 2 := Real.sq_sqrt (by positivity)
  have hg : 0 ≤ g := Real.sqrt_nonneg _
  have hs : cross ^ 2 + (p.1 * a + p.2 * b) ^ 2 = (L * g) ^ 2 := by
    rw [mul_pow, hg2, ← hr']
    dsimp [cross]
    ring
  have hcross : |cross| ≤ L * g := by
    by_contra! hn
    nlinarith [sq_abs cross, mul_nonneg hL.le hg, sq_nonneg (p.1 * a + p.2 * b)]
  have h1 : -(2 * |psi p|) ≤ 2 * p.2 / L * psi p := by
    have hh : |2 * p.2 / L * psi p| ≤ 2 * |psi p| := by
      rw [abs_mul, abs_div, abs_mul, abs_of_pos hL]
      norm_num
      apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
      exact (div_le_iff₀ hL).2 (by linarith)
    exact (neg_le_neg hh).trans (neg_abs_le _)
  have h2 : -(L * g) ≤ p.1 / L * cross := by
    have hh : |p.1 / L * cross| ≤ L * g := by
      rw [abs_mul, abs_div, abs_of_nonneg hR, abs_of_pos hL]
      calc
        _ ≤ 1 * |cross| := mul_le_mul_of_nonneg_right
          ((div_le_one hL).2 hR') (abs_nonneg _)
        _ ≤ L * g := by simpa using hcross
    exact (neg_le_neg hh).trans (neg_abs_le _)
  have he : outwardComponent psi L p =
      L / 2 + 2 * p.2 / L * psi p + p.1 / L * cross := by
    dsimp [outwardComponent, physicalDrift₁, physicalDrift₂, cross, a, b]
    field_simp
    nlinarith only [hr']
  rw [he]
  change L / 2 - 2 * |psi p| - L * g ≤ _
  linarith

theorem eventually_outward {psi : Scalar} (hpsi : FarFieldSmall psi)
    (hgrad : FarFieldSmall (physicalGradientLength psi)) :
    ∃ L₀ > 0, ∀ L ≥ L₀, ∀ p : Plane, 0 < p.1 → radiusSquared p = L ^ 2 →
      0 < outwardComponent psi L p := by
  obtain ⟨L₁, hL₁, h₁⟩ := hpsi (1 / 16) (by norm_num)
  obtain ⟨L₂, hL₂, h₂⟩ := hgrad (1 / 4) (by norm_num)
  refine ⟨max (max L₁ L₂) 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _), ?_⟩
  intro L hL p hp hr
  have hlarge : 1 ≤ L := (le_max_right _ _).trans hL
  have hpos : 0 < L := zero_lt_one.trans_le hlarge
  have h1L := (le_max_left L₁ L₂).trans ((le_max_left _ (1 : ℝ)).trans hL)
  have h2L := (le_max_right L₁ L₂).trans ((le_max_left _ (1 : ℝ)).trans hL)
  have h₁' := h₁ p hp.le (by rw [hr]; nlinarith)
  have h₂' := h₂ p hp.le (by rw [hr]; nlinarith)
  have hg0 : 0 ≤ physicalGradientLength psi p := Real.sqrt_nonneg _
  rw [abs_of_nonneg hg0] at h₂'
  have hprod := mul_lt_mul_of_pos_left h₂' hpos
  linarith [outward_component_bound (psi := psi) hpos hp.le hr]

/-- The global swirl/vorticity conclusion follows from the half-disk statement. -/
theorem exhaustion_conclusion {U omega psi : Scalar} (hpsi : FarFieldSmall psi)
    (hgrad : FarFieldSmall (physicalGradientLength psi))
    (hdisk : ∀ L > 0,
      (∀ p : Plane, 0 < p.1 → radiusSquared p = L ^ 2 →
        0 < outwardComponent psi L p) →
      ∀ p : Plane, 0 ≤ p.1 → radiusSquared p < L ^ 2 → U p = 0 ∧ omega p = 0) :
    ∀ p : Plane, 0 ≤ p.1 → U p = 0 ∧ omega p = 0 := by
  obtain ⟨L₀, hL₀, hout⟩ := eventually_outward hpsi hgrad
  intro p hp
  let L := max L₀ (Real.sqrt (radiusSquared p) + 1)
  have hL : 0 < L := hL₀.trans_le (le_max_left _ _)
  apply hdisk L hL (hout L (le_max_left _ _)) p hp
  have hrad : 0 ≤ radiusSquared p := by unfold radiusSquared; positivity
  have hsq := Real.sq_sqrt hrad
  have hl : Real.sqrt (radiusSquared p) + 1 ≤ L := le_max_right _ _
  nlinarith [Real.sqrt_nonneg (radiusSquared p)]

private lemma local_max_second_derivative {f : ℝ → ℝ} {x : ℝ}
    (hm : IsLocalMax f x) (hc : Continuous f) : deriv (deriv f) x ≤ 0 := by
  by_contra! hpos
  have hp := eventually_nhdsWithin_sign_eq_of_deriv_pos hpos hm.deriv_eq_zero
  have hpair : ∀ᶠ y in 𝓝 x, sign (deriv f y) = sign (y - x) ∧ f y ≤ f x :=
    hp.and hm
  obtain ⟨δ, hδ, hlocal⟩ := Metric.eventually_nhds_iff.mp hpair
  let y := x + δ / 2
  have hxy : x < y := by dsimp [y]; linarith
  have hderiv : ∀ z ∈ interior (Icc x y), 0 < deriv f z := by
    rw [interior_Icc]
    intro z hz
    have hd : dist z x < δ := by
      rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hz.1)]
      have hupper := hz.2
      change z < x + δ / 2 at hupper
      linarith
    have hs := (hlocal hd).1
    rwa [sign_pos (sub_pos.mpr hz.1), sign_eq_one_iff] at hs
  have hstrict := strictMonoOn_of_deriv_pos (convex_Icc x y) hc.continuousOn hderiv
    (left_mem_Icc.mpr hxy.le) (right_mem_Icc.mpr hxy.le) hxy
  have hdy : dist y x < δ := by
    rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hxy)]
    dsimp [y]
    linarith
  exact (not_lt_of_ge (hlocal hdy).2) hstrict

private lemma quadratic_at_max {f f₁ f₂ : ℝ → ℝ} {x e d : ℝ}
    (h₁ : ∀ r, HasDerivAt f (f₁ r) r) (h₂ : ∀ r, HasDerivAt f₁ (f₂ r) r)
    (hmax : IsLocalMax (fun r => f r + e * (r ^ 2 + d)) x) :
    f₁ x = -(2 * e * x) ∧ f₂ x ≤ -(2 * e) := by
  let test := fun r => f r + e * (r ^ 2 + d)
  have htest (r : ℝ) : HasDerivAt test (f₁ r + 2 * e * r) r := by
    have hp : HasDerivAt (fun r => e * (r ^ 2 + d)) (2 * e * r) r := by
      convert (((hasDerivAt_pow 2 r).add_const d).const_mul e) using 1
      ring
    exact (h₁ r).add hp
  have heq : deriv test = fun r => f₁ r + 2 * e * r :=
    funext fun r => (htest r).deriv
  have hlin : HasDerivAt (fun r => 2 * e * r) (2 * e) x := by
    simpa using (hasDerivAt_id x).const_mul (2 * e)
  have hd : HasDerivAt (fun r => f₁ r + 2 * e * r) (f₂ x + 2 * e) x := (h₂ x).add hlin
  have hd' : deriv (deriv test) x = f₂ x + 2 * e := by
    rw [heq]
    exact hd.deriv
  have hh : Continuous test := continuous_iff_continuousAt.2 fun r => (htest r).continuousAt
  have hfirst := hmax.hasDerivAt_eq_zero (htest x)
  have hsecond := local_max_second_derivative hmax hh
  rw [hd'] at hsecond
  exact ⟨by linarith, by linarith⟩

private lemma axis_limit {psi : Scalar} {z : ℝ} (hpsi : ContDiff ℝ 2 psi)
    (hzero : first psi (0, z) = 0)
    (hharm : ∀ p : Plane, 0 < p.1 → axisymmetricLaplacian psi p = 0) :
    4 * first (first psi) (0, z) + second (second psi) (0, z) = 0 := by
  have hc₁ : ContDiff ℝ 1 (first psi) := contDiff_iff_contDiffAt.2
    fun _ => first_smooth hpsi.contDiffAt
  have hc₂ : ContDiff ℝ 1 (second psi) := contDiff_iff_contDiffAt.2
    fun _ => second_smooth hpsi.contDiffAt
  have hcont₁ : Continuous (first (first psi)) :=
    (hc₁.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hcont₂ : Continuous (second (second psi)) :=
    (hc₂.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hline : Continuous (fun r : ℝ => (r, z)) := continuous_id.prodMk continuous_const
  have hlim₁ := (hcont₁.comp hline).continuousAt (x := (0 : ℝ))
  have hlim₂ := (hcont₂.comp hline).continuousAt (x := (0 : ℝ))
  have hslope := (hasDerivAt_first (hc₁.differentiable one_ne_zero (0, z))).tendsto_slope_zero_right
  have hlim₃ : Tendsto (fun r : ℝ => first psi (r, z) / r) (𝓝[>] 0)
      (𝓝 (first (first psi) (0, z))) := by
    simpa [hzero, div_eq_mul_inv, mul_comm] using hslope
  have hlimit := (hlim₁.tendsto.mono_left nhdsWithin_le_nhds).add
    ((tendsto_const_nhds (x := (3 : ℝ))).mul hlim₃) |>.add
    (hlim₂.tendsto.mono_left nhdsWithin_le_nhds)
  have he : (fun r : ℝ => first (first psi) (r, z) + 3 * (first psi (r, z) / r) +
      second (second psi) (r, z)) =ᶠ[𝓝[>] 0] fun _ => 0 := by
    filter_upwards [self_mem_nhdsWithin] with r hr
    have h := hharm (r, z) hr
    simpa [axisymmetricLaplacian, div_eq_mul_inv, mul_left_comm, mul_comm, mul_assoc] using h
  have hzeroLim := tendsto_nhds_unique_of_eventuallyEq hlimit tendsto_const_nhds he
  dsimp only [Function.comp_apply] at hzeroLim
  linarith

private theorem no_positive_harmonic_profile {psi : Scalar}
    (hpsi : ContDiff ℝ 2 psi) (heven : ∀ r z : ℝ, psi (-r, z) = psi (r, z))
    (hdecay : FarFieldSmall psi)
    (hharm : ∀ p : Plane, 0 < p.1 → axisymmetricLaplacian psi p = 0)
    (p : Plane) : psi p ≤ 0 := by
  by_contra! hpositive
  obtain ⟨L₀, hL₀, hdec⟩ := hdecay (psi p / 2) (by positivity)
  let L := max L₀ (Real.sqrt (radiusSquared p) + 1)
  have hL : 0 < L := hL₀.trans_le (le_max_left _ _)
  have hrad : 0 ≤ radiusSquared p := by unfold radiusSquared; positivity
  have hLsq : L₀ ^ 2 ≤ L ^ 2 := by nlinarith [le_max_left L₀ (Real.sqrt (radiusSquared p) + 1)]
  have hinterior : radiusSquared p < L ^ 2 := by
    have hs := Real.sq_sqrt hrad
    have hl : Real.sqrt (radiusSquared p) + 1 ≤ L := le_max_right _ _
    nlinarith [Real.sqrt_nonneg (radiusSquared p)]
  let e := psi p / (4 * L ^ 2)
  have he : 0 < e := by dsimp [e]; positivity
  let test := fun q => psi q + e * radiusSquared q
  let D : Set Plane := {q | radiusSquared q ≤ L ^ 2}
  have hradCont : Continuous radiusSquared := by unfold radiusSquared; fun_prop
  have hD : IsCompact D := by
    apply (isCompact_closedBall (0 : Plane) L).of_isClosed_subset (isClosed_le hradCont continuous_const)
    intro q hq
    change q.1 ^ 2 + q.2 ^ 2 ≤ L ^ 2 at hq
    rw [Metric.mem_closedBall, Prod.dist_eq, max_le_iff]
    constructor <;> simp only [Prod.fst_zero, Prod.snd_zero, Real.dist_eq, sub_zero]
    · by_contra! hn
      nlinarith [sq_abs q.1, sq_nonneg q.2]
    · by_contra! hn
      nlinarith [sq_abs q.2, sq_nonneg q.1]
  have hpD : p ∈ D := hinterior.le
  have htestC : Continuous test := hpsi.continuous.add (continuous_const.mul hradCont)
  obtain ⟨y, hyD, hmax⟩ := hD.exists_isMaxOn ⟨p, hpD⟩ htestC.continuousOn
  let q : Plane := (|y.1|, y.2)
  have hq : 0 ≤ q.1 := abs_nonneg _
  have hrq : radiusSquared q = radiusSquared y := by simp [radiusSquared, q, sq_abs]
  have hqD : q ∈ D := by
    change radiusSquared q ≤ L ^ 2
    rw [hrq]
    exact hyD
  have hqtest : test q = test y := by
    rw [show test q = psi q + e * radiusSquared q from rfl, hrq]
    change psi (|y.1|, y.2) + e * radiusSquared y = psi y + e * radiusSquared y
    rcases le_total 0 y.1 with h | h
    · rw [abs_of_nonneg h]
    · rw [abs_of_nonpos h, heven]
  have hqmax : IsMaxOn test D q := by
    intro a ha
    rw [hqtest]
    exact hmax ha
  have hqint : radiusSquared q < L ^ 2 := by
    refine lt_of_le_of_ne hqD ?_
    intro hb
    have hd := hdec q hq (hb ▸ hLsq)
    have hlow := hqmax hpD
    change psi p + e * radiusSquared p ≤ psi q + e * radiusSquared q at hlow
    rw [hb] at hlow
    have heq : e * L ^ 2 = psi p / 4 := by
      dsimp [e]
      field_simp
    rw [heq] at hlow
    linarith [le_abs_self (psi q), mul_nonneg he.le hrad]
  have hopen : IsOpen {x : Plane | radiusSquared x < L ^ 2} :=
    isOpen_lt hradCont continuous_const
  have hn : D ∈ 𝓝 q := mem_of_superset (hopen.mem_nhds hqint)
    (fun x hx => show radiusSquared x ≤ L ^ 2 from hx.le)
  have hlocal := hqmax.isLocalMax hn
  have hmaxR : IsLocalMax (fun r : ℝ => psi (r, q.2) + e * (r ^ 2 + q.2 ^ 2)) q.1 :=
    hlocal.comp_continuous (g := fun r : ℝ => (r, q.2))
      (continuous_id.prodMk continuous_const).continuousAt
  have hmaxZ : IsLocalMax (fun z : ℝ => psi (q.1, z) + e * (z ^ 2 + q.1 ^ 2)) q.2 := by
    simpa only [Function.comp_def, test, radiusSquared, add_comm] using
      hlocal.comp_continuous (g := fun z : ℝ => (q.1, z))
        (continuous_const.prodMk continuous_id).continuousAt
  have ⟨hr₁, hr₂⟩ := quadratic_at_max (fun r =>
    hasDerivAt_first (hpsi.differentiable (by norm_num) (r, q.2)))
    (fun r => hasDerivAt_first
      ((first_smooth (hpsi.contDiffAt (x := (r, q.2)))).differentiableAt one_ne_zero)) hmaxR
  have ⟨_, hz₂⟩ := quadratic_at_max (fun z =>
    hasDerivAt_second (hpsi.differentiable (by norm_num) (q.1, z)))
    (fun z => hasDerivAt_second
      ((second_smooth (hpsi.contDiffAt (x := (q.1, z)))).differentiableAt one_ne_zero)) hmaxZ
  change first psi q = -(2 * e * q.1) at hr₁
  change first (first psi) q ≤ -(2 * e) at hr₂
  change second (second psi) q ≤ -(2 * e) at hz₂
  rcases hq.eq_or_lt with haxis | hoff
  · have hqeq : q = (0, q.2) := Prod.ext haxis.symm rfl
    have hzero : first psi (0, q.2) = 0 := by
      rw [← hqeq, hr₁, ← haxis]
      ring
    have ha := axis_limit hpsi hzero hharm
    rw [← hqeq] at ha
    linarith
  · have h := hharm q hoff
    unfold axisymmetricLaplacian at h
    rw [hr₁] at h
    have hcancel : 3 / q.1 * -(2 * e * q.1) = -(6 * e) := by
      field_simp
      norm_num
    linarith

/-- A proof directly on the physical half-plane, using a quadratic barrier and the axis limit. -/
theorem decaying_harmonic_profile_zero {psi : Scalar}
    (hpsi : ContDiff ℝ 2 psi) (heven : ∀ r z : ℝ, psi (-r, z) = psi (r, z))
    (hdecay : FarFieldSmall psi)
    (hharm : ∀ p : Plane, 0 < p.1 → axisymmetricLaplacian psi p = 0)
    (p : Plane) : psi p = 0 := by
  have hp₁ := no_positive_harmonic_profile hpsi heven hdecay hharm p
  have hneg : ∀ q : Plane, 0 < q.1 → axisymmetricLaplacian (-psi) q = 0 := by
    have hf₁ : first (-psi) = -first psi :=
      funext fun q => by simp [first, fderiv_neg]
    have hf₂ : second (-psi) = -second psi :=
      funext fun q => by simp [second, fderiv_neg]
    intro q hq
    unfold axisymmetricLaplacian
    rw [hf₁, hf₂]
    simp only [first, second, fderiv_neg, FunLike.coe_neg, Pi.neg_apply] at ⊢
    change -first (first psi) q + 3 / q.1 * -first psi q -
      second (second psi) q = 0
    have he := hharm q hq
    unfold axisymmetricLaplacian at he
    linear_combination -he
  have hnegdec : FarFieldSmall (-psi) := by simpa [FarFieldSmall] using hdecay
  have hp₂ := no_positive_harmonic_profile hpsi.neg
    (fun r z => by simp [heven r z]) hnegdec hneg p
  change -psi p ≤ 0 at hp₂
  linarith

def SmoothAxisRegular (u : Scalar) : Prop :=
  ContDiff ℝ ∞ u ∧ ∀ r z : ℝ, u (-r, z) = u (r, z)

def CriticalEquationsOn (U omega psi : Scalar) (D : Set Plane) : Prop :=
  ∀ p ∈ D,
    physicalTransport psi U p + (1 - 2 * second psi p) * U p = 0 ∧
    physicalTransport psi omega p + (3 / 2) * omega p = second (U ^ 2) p ∧
    -axisymmetricLaplacian psi p = omega p

def StrictlyOutward (psi : Scalar) (L : ℝ) : Prop :=
  ∀ p : Plane, 0 < p.1 → radiusSquared p = L ^ 2 → 0 < outwardComponent psi L p

def HalfDiskNonexistence : Prop :=
  ∀ (U omega psi : Scalar), SmoothAxisRegular U → SmoothAxisRegular omega →
    SmoothAxisRegular psi → ∀ L > 0,
    CriticalEquationsOn U omega psi {p | 0 < p.1 ∧ radiusSquared p < L ^ 2} →
    StrictlyOutward psi L →
    ∀ p : Plane, 0 ≤ p.1 → radiusSquared p < L ^ 2 → U p = 0 ∧ omega p = 0

def CriticalNonexistence : Prop :=
  ∀ (U omega psi : Scalar), SmoothAxisRegular U → SmoothAxisRegular omega →
    SmoothAxisRegular psi →
    CriticalEquationsOn U omega psi {p | 0 < p.1} →
    FarFieldSmall psi → FarFieldSmall (physicalGradientLength psi) →
    ∀ p : Plane, 0 ≤ p.1 → U p = 0 ∧ omega p = 0 ∧ psi p = 0

/-- The half-disk result is an explicit input here. The global implication uses only
    the far-field bound and the homogeneous stream-function equation. -/
theorem critical_nonexistence_from_half_disk
    (hdisk : HalfDiskNonexistence) : CriticalNonexistence := by
  intro U omega psi hU ho hp heqs hd hg p hR
  have ht := exhaustion_conclusion (U := U) (omega := omega) hd hg (fun L hL hout =>
    hdisk U omega psi hU ho hp L hL (fun q hq => heqs q hq.1) hout)
  have hpsi : ContDiff ℝ 2 psi := hp.1.of_le (by decide)
  obtain ⟨hu, hv⟩ := ht p hR
  refine ⟨hu, hv, decaying_harmonic_profile_zero hpsi hp.2 hd ?_ p⟩
  intro q hq
  have h := (heqs q hq).2.2
  rw [(ht q hq.le).2, neg_eq_zero] at h
  exact h

end

end CriticalEuler
