import Mathlib

/-! Coordinate and conservation identities for critical axisymmetric self-similar Euler. -/

open Filter Set
open scoped Topology ContDiff

namespace CriticalEuler

abbrev Plane := ℝ × ℝ
abbrev Scalar := Plane → ℝ

noncomputable section

def first (u : Scalar) : Scalar := fun p => fderiv ℝ u p (1, 0)
def second (u : Scalar) : Scalar := fun p => fderiv ℝ u p (0, 1)

lemma hasDerivAt_first {u : Scalar} {p : Plane} (h : DifferentiableAt ℝ u p) :
    HasDerivAt (fun x : ℝ => u (x, p.2)) (first u p) p.1 := by
  have hline := (hasFDerivAt_prodMk_left (𝕜 := ℝ) p.1 p.2).hasDerivAt
  exact h.hasFDerivAt.comp_hasDerivAt p.1 hline

lemma hasDerivAt_second {u : Scalar} {p : Plane} (h : DifferentiableAt ℝ u p) :
    HasDerivAt (fun z : ℝ => u (p.1, z)) (second u p) p.2 := by
  have hline := (hasFDerivAt_prodMk_right (𝕜 := ℝ) p.1 p.2).hasDerivAt
  exact h.hasFDerivAt.comp_hasDerivAt p.2 hline

lemma first_smooth {u : Scalar} {p : Plane} (h : ContDiffAt ℝ 2 u p) :
    ContDiffAt ℝ 1 (first u) p := by
  unfold first
  exact (h.fderiv_right (by norm_num : 1 + 1 ≤ (2 : WithTop ℕ∞))).clm_apply
    contDiffAt_const

lemma second_smooth {u : Scalar} {p : Plane} (h : ContDiffAt ℝ 2 u p) :
    ContDiffAt ℝ 1 (second u) p := by
  unfold second
  exact (h.fderiv_right (by norm_num : 1 + 1 ≤ (2 : WithTop ℕ∞))).clm_apply
    contDiffAt_const

lemma first_second {u : Scalar} {p : Plane} (h : ContDiffAt ℝ 2 u p) :
    first (second u) p = second (first u) p := by
  have hd := (h.fderiv_right (by norm_num : 1 + 1 ≤ (2 : WithTop ℕ∞))).differentiableAt
    one_ne_zero
  have hs := h.isSymmSndFDerivAt (by simp)
  have ha : fderiv ℝ (second u) p =
      (ContinuousLinearMap.apply ℝ ℝ ((0, 1) : Plane)).comp
        (fderiv ℝ (fderiv ℝ u) p) := by
    exact ((ContinuousLinearMap.apply ℝ ℝ ((0, 1) : Plane)).hasFDerivAt.comp p
      hd.hasFDerivAt).fderiv
  have hb : fderiv ℝ (first u) p =
      (ContinuousLinearMap.apply ℝ ℝ ((1, 0) : Plane)).comp
        (fderiv ℝ (fderiv ℝ u) p) := by
    exact ((ContinuousLinearMap.apply ℝ ℝ ((1, 0) : Plane)).hasFDerivAt.comp p
      hd.hasFDerivAt).fderiv
  dsimp only [first, second] at ha hb ⊢
  rw [ha, hb]
  exact hs (1, 0) (0, 1)

def radius (s : ℝ) : ℝ := Real.sqrt (2 * s)
def physical (p : Plane) : Plane := (radius p.1, p.2)
def area (u : Scalar) (p : Plane) : ℝ := u (physical p)

lemma radius_pos {s : ℝ} (hs : 0 < s) : 0 < radius s :=
  Real.sqrt_pos.2 (by positivity)

lemma radius_sq {s : ℝ} (hs : 0 < s) : radius s ^ 2 = 2 * s :=
  Real.sq_sqrt (by positivity)

lemma radius_deriv {s : ℝ} (hs : 0 < s) :
    HasDerivAt radius (1 / radius s) s := by
  have h := (Real.hasDerivAt_sqrt (show 2 * s ≠ 0 by positivity)).comp s
    ((hasDerivAt_id s).const_mul 2)
  change HasDerivAt (fun x => Real.sqrt (2 * x)) (1 / radius s) s
  exact h.congr_deriv (by
    unfold radius
    field_simp [ne_of_gt (radius_pos hs), radius])

lemma physical_smooth {p : Plane} (hp : 0 < p.1) : ContDiffAt ℝ 2 physical p := by
  have hlinear : ContDiffAt ℝ 2 (fun q : Plane => 2 * q.1) p := by fun_prop
  have hsqrt : ContDiffAt ℝ 2 Real.sqrt (2 * p.1) :=
    Real.contDiffAt_sqrt (by positivity)
  exact (hsqrt.comp p hlinear).prodMk (by fun_prop)

lemma area_smooth {u : Scalar} {p : Plane} (hp : 0 < p.1)
    (hu : ContDiffAt ℝ 2 u (physical p)) : ContDiffAt ℝ 2 (area u) p :=
  hu.comp p (physical_smooth hp)

lemma first_area {u : Scalar} {p : Plane} (hp : 0 < p.1)
    (hu : DifferentiableAt ℝ u (physical p)) :
    first (area u) p = first u (physical p) / radius p.1 := by
  have ha := hu.comp p ((physical_smooth hp).differentiableAt (by norm_num))
  have h := (hasDerivAt_first hu).comp p.1 (radius_deriv hp)
  exact (hasDerivAt_first ha).unique (by
    exact (h.congr_deriv (by ring)).congr_of_eventuallyEq (Eventually.of_forall fun _ => rfl))

lemma second_area {u : Scalar} {p : Plane} (hp : 0 < p.1)
    (hu : DifferentiableAt ℝ u (physical p)) :
    second (area u) p = second u (physical p) := by
  have ha := hu.comp p ((physical_smooth hp).differentiableAt (by norm_num))
  exact (hasDerivAt_second ha).unique (hasDerivAt_second hu)

def angularMomentumSq (U : Scalar) : Scalar :=
  fun p => 4 * p.1 ^ 2 * (area U p) ^ 2

def stream (psi : Scalar) : Scalar :=
  fun p => 2 * p.1 * area psi p

def drift₁ (psi : Scalar) : Scalar := fun p => p.1 - second (stream psi) p
def drift₂ (psi : Scalar) : Scalar := fun p => p.2 / 2 + first (stream psi) p

def physicalDrift₁ (psi : Scalar) : Scalar :=
  fun p => p.1 * (1 / 2 - second psi p)

def physicalDrift₂ (psi : Scalar) : Scalar :=
  fun p => p.2 / 2 + 2 * psi p + p.1 * first psi p

def physicalTransport (psi u : Scalar) (p : Plane) : ℝ :=
  physicalDrift₁ psi p * first u p + physicalDrift₂ psi p * second u p

def areaTransport (psi u : Scalar) (p : Plane) : ℝ :=
  drift₁ psi p * first u p + drift₂ psi p * second u p

lemma stream_smooth {psi : Scalar} {p : Plane} (hp : 0 < p.1)
    (hpsi : ContDiffAt ℝ 2 psi (physical p)) : ContDiffAt ℝ 2 (stream psi) p := by
  exact (show ContDiffAt ℝ 2 (fun q : Plane => 2 * q.1) p by fun_prop).mul
    (area_smooth hp hpsi)

lemma first_stream {psi : Scalar} {p : Plane} (hp : 0 < p.1)
    (hpsi : DifferentiableAt ℝ psi (physical p)) :
    first (stream psi) p = 2 * area psi p + radius p.1 * first psi (physical p) := by
  have ha := hpsi.comp p ((physical_smooth hp).differentiableAt (by norm_num))
  have hd := (show DifferentiableAt ℝ (fun q : Plane => 2 * q.1) p by fun_prop).mul ha
  have hprod := ((hasDerivAt_id p.1).const_mul 2).mul (hasDerivAt_first ha)
  have he := (hasDerivAt_first hd).unique hprod
  simp only [id_eq, mul_one] at he
  change first (stream psi) p =
    2 * area psi p + (2 * p.1) * first (area psi) p at he
  rw [he, first_area hp hpsi, ← radius_sq hp]
  field_simp [ne_of_gt (radius_pos hp)]

lemma second_stream {psi : Scalar} {p : Plane} (hp : 0 < p.1)
    (hpsi : DifferentiableAt ℝ psi (physical p)) :
    second (stream psi) p = 2 * p.1 * second psi (physical p) := by
  have ha := hpsi.comp p ((physical_smooth hp).differentiableAt (by norm_num))
  have hd := (show DifferentiableAt ℝ (fun q : Plane => 2 * q.1) p by fun_prop).mul ha
  have hprod := (hasDerivAt_second ha).const_mul (2 * p.1)
  have he := (hasDerivAt_second hd).unique hprod
  change second (stream psi) p = 2 * p.1 * second (area psi) p at he
  rwa [second_area hp hpsi] at he

lemma drift₁_eq {psi : Scalar} {p : Plane} (hp : 0 < p.1)
    (hpsi : DifferentiableAt ℝ psi (physical p)) :
    drift₁ psi p = radius p.1 * physicalDrift₁ psi (physical p) := by
  rw [drift₁, second_stream hp hpsi]
  unfold physicalDrift₁ physical
  change p.1 - 2 * p.1 * second psi (physical p) =
    radius p.1 * (radius p.1 * (1 / 2 - second psi (physical p)))
  calc
    _ = (2 * p.1) * (1 / 2 - second psi (physical p)) := by ring
    _ = _ := by rw [← radius_sq hp]; ring

lemma drift₂_eq {psi : Scalar} {p : Plane} (hp : 0 < p.1)
    (hpsi : DifferentiableAt ℝ psi (physical p)) :
    drift₂ psi p = physicalDrift₂ psi (physical p) := by
  rw [drift₂, first_stream hp hpsi]
  unfold physicalDrift₂ area physical
  ring

theorem transport_agrees {psi u : Scalar} {p : Plane} (hp : 0 < p.1)
    (hpsi : DifferentiableAt ℝ psi (physical p)) (hu : DifferentiableAt ℝ u (physical p)) :
    areaTransport psi (area u) p = physicalTransport psi u (physical p) := by
  rw [areaTransport, physicalTransport, drift₁_eq hp hpsi, drift₂_eq hp hpsi,
    first_area hp hu, second_area hp hu]
  field_simp [ne_of_gt (radius_pos hp)]

theorem area_divergence {psi : Scalar} {p : Plane} (hp : 0 < p.1)
    (hpsi : ContDiffAt ℝ 2 psi (physical p)) :
    first (drift₁ psi) p + second (drift₂ psi) p = 3 / 2 := by
  have h := stream_smooth hp hpsi
  have h₁ := (second_smooth h).differentiableAt one_ne_zero
  have h₂ := (first_smooth h).differentiableAt one_ne_zero
  have d₁ := (hasDerivAt_id p.1).sub (hasDerivAt_first h₁)
  have d₂ := ((hasDerivAt_id p.2).div_const 2).add (hasDerivAt_second h₂)
  have h₁' := (show DifferentiableAt ℝ (drift₁ psi) p from
    differentiableAt_fst.sub h₁)
  have hlin : DifferentiableAt ℝ (fun q : Plane => q.2 / (2 : ℝ)) p := by
    simp only [div_eq_mul_inv]
    exact (differentiableAt_snd (𝕜 := ℝ) (p := p)).mul_const _
  have h₂' : DifferentiableAt ℝ (drift₂ psi) p := hlin.add h₂
  rw [(hasDerivAt_first h₁').unique d₁, (hasDerivAt_second h₂').unique d₂,
    first_second h]
  ring

theorem angular_momentum_conserved {U psi : Scalar} {p : Plane} (hp : 0 < p.1)
    (hU : DifferentiableAt ℝ U (physical p)) (hpsi : DifferentiableAt ℝ psi (physical p))
    (h : physicalTransport psi U (physical p) +
      (1 - 2 * second psi (physical p)) * U (physical p) = 0) :
    areaTransport psi (angularMomentumSq U) p = 0 := by
  have hu := hU.comp p ((physical_smooth hp).differentiableAt (by norm_num))
  have hq : DifferentiableAt ℝ (angularMomentumSq U) p :=
    (show DifferentiableAt ℝ (fun q : Plane => 4 * q.1 ^ 2) p by fun_prop).mul
      (hu.pow 2)
  have hq₁ := (((hasDerivAt_id p.1).pow 2).const_mul 4).mul
    ((hasDerivAt_first hu).pow 2)
  have hq₂ := (((hasDerivAt_second hu).pow 2).const_mul (4 * p.1 ^ 2))
  have hd : drift₁ psi p = p.1 * (1 - 2 * second psi (physical p)) := by
    rw [drift₁, second_stream hp hpsi]
    ring
  have hprod := transport_agrees hp hpsi hU
  have hrewrite : drift₁ psi p * first (area U) p +
      drift₂ psi p * second (area U) p =
        -(1 - 2 * second psi (physical p)) * area U p := by
    change areaTransport psi (area U) p = _
    rw [hprod]
    simpa only [area, neg_mul] using eq_neg_of_add_eq_zero_left h
  rw [areaTransport, (hasDerivAt_first hq).unique hq₁, (hasDerivAt_second hq).unique hq₂]
  calc
    _ = 8 * p.1 * drift₁ psi p * area U p ^ 2 +
        8 * p.1 ^ 2 * area U p *
          (drift₁ psi p * first (area U) p + drift₂ psi p * second (area U) p) := by
      simp only [id_eq, Pi.pow_apply]
      rw [show U ∘ physical = area U from rfl]
      ring
    _ = 0 := by
      rw [hrewrite, hd]
      ring

private def radialStreamDerivative (psi : Scalar) : Scalar :=
  fun p => 2 * psi p + p.1 * first psi p

lemma first_first_stream {psi : Scalar} {p : Plane} (hp : 0 < p.1)
    (hpsi : ContDiff ℝ 2 psi) :
    first (first (stream psi)) p =
      3 / radius p.1 * first psi (physical p) + first (first psi) (physical p) := by
  have he : first (stream psi) =ᶠ[𝓝 p] area (radialStreamDerivative psi) := by
    filter_upwards [(isOpen_lt continuous_const continuous_fst).mem_nhds (show p ∈ {q : Plane | 0 < q.1} from hp)] with q (hq : 0 < q.1)
    exact first_stream hq (hpsi.contDiffAt.differentiableAt (by norm_num))
  change fderiv ℝ (first (stream psi)) p (1, 0) = _
  rw [he.fderiv_eq]
  change first (area (radialStreamDerivative psi)) p = _
  have hd := (hpsi.contDiffAt (x := physical p)).differentiableAt (by norm_num)
  have hdf := (first_smooth (hpsi.contDiffAt (x := physical p))).differentiableAt one_ne_zero
  have hlinear : DifferentiableAt ℝ (fun x : Plane => 2 * psi x) (physical p) :=
    hd.const_mul 2
  have hr : DifferentiableAt ℝ (radialStreamDerivative psi) (physical p) :=
    hlinear.add (differentiableAt_fst.mul hdf)
  rw [first_area hp hr, (hasDerivAt_first hr).unique
    (((hasDerivAt_first hd).const_mul 2).add
      ((hasDerivAt_id (radius p.1)).mul (hasDerivAt_first hdf)))]
  change (2 * first psi (physical p) +
    (1 * first psi (physical p) + radius p.1 * first (first psi) (physical p))) /
    radius p.1 = _
  field_simp [ne_of_gt (radius_pos hp)]
  ring

lemma second_second_stream {psi : Scalar} {p : Plane} (hp : 0 < p.1)
    (hpsi : ContDiff ℝ 2 psi) :
    second (second (stream psi)) p = 2 * p.1 * second (second psi) (physical p) := by
  have he : second (stream psi) =ᶠ[𝓝 p] (fun q => 2 * q.1 * area (second psi) q) := by
    filter_upwards [(isOpen_lt continuous_const continuous_fst).mem_nhds (show p ∈ {q : Plane | 0 < q.1} from hp)] with q (hq : 0 < q.1)
    exact second_stream hq (hpsi.contDiffAt.differentiableAt (by norm_num))
  change fderiv ℝ (second (stream psi)) p (0, 1) = _
  rw [he.fderiv_eq]
  change second (fun q => 2 * q.1 * area (second psi) q) p = _
  have hdf := (second_smooth (hpsi.contDiffAt (x := physical p))).differentiableAt one_ne_zero
  have ha := hdf.comp p ((physical_smooth hp).differentiableAt (by norm_num))
  have hd := (show DifferentiableAt ℝ (fun q : Plane => 2 * q.1) p by fun_prop).mul ha
  change second ((fun q : Plane => 2 * q.1) * (second psi ∘ physical)) p = _
  rw [(hasDerivAt_second hd).unique ((hasDerivAt_second ha).const_mul (2 * p.1))]
  rw [show second psi ∘ physical = area (second psi) from rfl, second_area hp hdf]

def axisymmetricLaplacian (psi : Scalar) : Scalar :=
  fun p => first (first psi) p + 3 / p.1 * first psi p + second (second psi) p

theorem poisson_in_area {psi omega : Scalar} {p : Plane} (hp : 0 < p.1)
    (hpsi : ContDiff ℝ 2 psi) (hpoisson : -axisymmetricLaplacian psi (physical p) =
      omega (physical p)) :
    2 * p.1 * first (first (stream psi)) p + second (second (stream psi)) p =
      -(2 * p.1) * area omega p := by
  rw [first_first_stream hp hpsi, second_second_stream hp hpsi, area, ← hpoisson]
  unfold axisymmetricLaplacian
  change _ = -(2 * p.1) * -(first (first psi) (physical p) +
    3 / radius p.1 * first psi (physical p) + second (second psi) (physical p))
  ring

theorem area_curl {psi omega : Scalar} {p : Plane} (hp : 0 < p.1)
    (hpsi : ContDiff ℝ 2 psi) (hpoisson : -axisymmetricLaplacian psi (physical p) =
      omega (physical p)) :
    second (drift₁ psi) p - 2 * p.1 * first (drift₂ psi) p = 2 * p.1 * area omega p := by
  have hs := stream_smooth hp hpsi.contDiffAt
  have hd₁ := (second_smooth hs).differentiableAt one_ne_zero
  have hd₂ := (first_smooth hs).differentiableAt one_ne_zero
  have hlin : DifferentiableAt ℝ (fun q : Plane => q.2 / (2 : ℝ)) p := by
    simp only [div_eq_mul_inv]
    exact (differentiableAt_snd (𝕜 := ℝ) (p := p)).mul_const _
  have h₁ : DifferentiableAt ℝ (drift₁ psi) p := differentiableAt_fst.sub hd₁
  have h₂ : DifferentiableAt ℝ (drift₂ psi) p := hlin.add hd₂
  rw [(hasDerivAt_second h₁).unique ((hasDerivAt_const p.2 p.1).sub
      (hasDerivAt_second hd₁)),
    (hasDerivAt_first h₂).unique
      (((hasDerivAt_const p.1 p.2).div_const 2).add (hasDerivAt_first hd₂))]
  obtain h := poisson_in_area hp hpsi hpoisson
  linarith

theorem vorticity_in_area {U omega psi : Scalar} {p : Plane} (hp : 0 < p.1)
    (hU : DifferentiableAt ℝ U (physical p))
    (homega : DifferentiableAt ℝ omega (physical p))
    (hpsi : DifferentiableAt ℝ psi (physical p))
    (hvort : physicalTransport psi omega (physical p) + (3 / 2) * omega (physical p)
      = second (fun q => U q ^ 2) (physical p)) :
    areaTransport psi (area omega) p + (3 / 2) * area omega p =
      second (angularMomentumSq U) p / (4 * p.1 ^ 2) := by
  rw [transport_agrees hp hpsi homega]
  change physicalTransport psi omega (physical p) + (3 / 2) * omega (physical p) = _
  rw [hvort]
  have hu := hU.comp p ((physical_smooth hp).differentiableAt (by norm_num))
  have hq : DifferentiableAt ℝ (angularMomentumSq U) p :=
    (show DifferentiableAt ℝ (fun q : Plane => 4 * q.1 ^ 2) p by fun_prop).mul (hu.pow 2)
  rw [(hasDerivAt_second hq).unique
      (((hasDerivAt_second hu).pow 2).const_mul (4 * p.1 ^ 2))]
  change second (U ^ 2) (physical p) = _
  rw [(hasDerivAt_second (hU.pow 2)).unique ((hasDerivAt_second hU).pow 2)]
  rw [show U ∘ physical = area U from rfl, second_area hp hU]
  change _ = (4 * p.1 ^ 2 * (2 * U (physical p) ^ (2 - 1) * second U (physical p))) / _
  field_simp [ne_of_gt hp]
  ring

end

end CriticalEuler
