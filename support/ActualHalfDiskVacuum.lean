import ActualHalfDiskEnergy
import ScaledSlowCutoff

/-! Genuine constant-level vacuum and recovery of zero vorticity after zero swirl. -/

open Set Filter Function MeasureTheory
open scoped ContDiff Topology Interval

namespace CriticalEuler.ActualHalfDiskVacuum

open HalfDiskFlux ActualHalfDiskEnergy SmoothAreaExtension

/-- On an actual outward Euler half-disk, vorticity vanishes on the closure
of every open constant-angular-momentum region. No axis flux or cutoff data
are required as inputs. -/
theorem actual_vorticity_zero_on_closure_of_open_constant_level {L : ℝ} (hL : 0 < L)
    {U omega psi : Scalar} (hU : SmoothAxisRegular U) (hΩ : SmoothAxisRegular omega)
    (hψ : SmoothAxisRegular psi)
    (hEuler : CriticalEquationsOn U omega psi {p | 0 < p.1 ∧ radiusSquared p < L^2})
    (hOut : StrictlyOutward psi L)
    {O : Set Plane} (hO : IsOpen O) (hOD : O ⊆ areaHalfDiskInterior L)
    {c : ℝ} (hc : ∀ p ∈ O, angularMomentumSq U p = c) :
    ∀ p ∈ closure O, area omega p = 0 := by
  let χ : ℝ → ℝ := EulerNonexistence.ScaledSlowCutoff.scaledCutoff (1/2)
  let χn (n : ℕ) : ℝ → ℝ := fun r => Vacuum.truncationWeight χ r c n
  have hχ : ContDiff ℝ 1 χ :=
    EulerNonexistence.ScaledSlowCutoff.scaledCutoff_contDiff (1/2) (n := 1)
  have hχ₀ : χ 0 = 1 :=
    EulerNonexistence.ScaledSlowCutoff.scaledCutoff_one (by norm_num) (by simp)
  have hχR (r : ℝ) : 0 ≤ χ r ∧ χ r ≤ 1 :=
    ⟨EulerNonexistence.ScaledSlowCutoff.scaledCutoff_nonneg (1/2) r,
      EulerNonexistence.ScaledSlowCutoff.scaledCutoff_le_one (1/2) r⟩
  have hχS (r : ℝ) (hr : 1 ≤ |r|) : χ r = 0 := by
    apply EulerNonexistence.ScaledSlowCutoff.scaledCutoff_zero (by norm_num)
    simpa [Real.norm_eq_abs] using hr
  let flux (n : ℕ) := weightedOuterFlux L U omega psi (χn n)
  have hΩC := area_continuous hΩ.1.continuous
  have hQ := angularMomentumSq_continuous hU.1.continuous
  have hSource := source_continuous hU
  let dz : Scalar := fun p => 4*p.1^2*vorticitySource U p
  have hDZ : Continuous dz :=
    (continuous_const.mul (continuous_fst.pow 2)).mul hSource
  have hUD := (smooth_to_three hU).differentiable (by norm_num)
  have hDry (p : Plane) (hp : p ∈ areaHalfDiskInterior L) (hz : dz p = 0) :
      vorticitySource U p = 0 := by
    change 4*p.1^2*vorticitySource U p = 0 at hz
    exact (mul_eq_zero.mp hz).resolve_left (by have h := hp.1; positivity)
  have hE : IntegrableOn (fun p => (area omega p)^2) (areaHalfDiskInterior L) :=
    interior_integrable_of_continuous L hL.le (hΩC.pow 2)
  have hS : IntegrableOn (fun p => 2*area omega p*vorticitySource U p) (areaHalfDiskInterior L) :=
    interior_integrable_of_continuous L hL.le ((continuous_const.mul hΩC).mul hSource)
  apply Vacuum.vorticity_zero_on_closure_of_open_constant_level
    (interior_open L).measurableSet hO hOD hc hΩC.continuousOn hQ.measurable hDZ.measurable
    (fun p _ => vertical_angularMomentumSq_source hUD p) hDry hE hS
    hχ.continuous.measurable hχ₀ hχR hχS
    (fun n => actual_weighted_flux_nonnegative hL hψ hOut (fun r => (hχR _).1))
    (flux := flux)
  intro n
  have hd : ContDiff ℝ 1 (χn n) := hχ.comp (by fun_prop)
  have h := actual_half_disk_weighted_identity hL hU hΩ hψ hEuler hd
  simpa [χn,flux,vorticityWeight] using h

theorem actual_vorticity_zero_of_locally_constant_level {L : ℝ} (hL : 0 < L)
    {U omega psi : Scalar} (hU : SmoothAxisRegular U) (hΩ : SmoothAxisRegular omega)
    (hψ : SmoothAxisRegular psi)
    (hEuler : CriticalEquationsOn U omega psi {p | 0 < p.1 ∧ radiusSquared p < L^2})
    (hOut : StrictlyOutward psi L)
    {p : Plane} (hp : p ∈ areaHalfDiskInterior L)
    (hLevel : ∀ᶠ q in 𝓝 p, angularMomentumSq U q = angularMomentumSq U p) :
    area omega p = 0 := by
  obtain ⟨V,hV,hVo,hpV⟩ := mem_nhds_iff.mp hLevel
  have ht : p ∈ closure (V ∩ areaHalfDiskInterior L) := subset_closure ⟨hpV,hp⟩
  exact actual_vorticity_zero_on_closure_of_open_constant_level hL hU hΩ hψ hEuler hOut
    (hVo.inter (interior_open L)) inter_subset_right (fun q hq => hV hq.1) p ht

/-- The open area half-disk is dense up to both its curved boundary and axis. -/
theorem areaHalfDisk_subset_closure_interior {L : ℝ} (hL : 0 < L) :
    areaHalfDisk L ⊆ closure (areaHalfDiskInterior L) := by
  intro p hp
  let C : ℝ → Plane := fun t => (t*p.1+(1-t)*(L^2/4),t*p.2)
  have hC : Continuous C := by unfold C; fun_prop
  have hpC : C 1 = p := by simp [C]
  have hLim : Tendsto C (𝓝[<] (1 : ℝ)) (𝓝 p) := by
    rw [← hpC]
    exact hC.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hCint (t : ℝ) (ht₀ : 0 < t) (ht₁ : t < 1) : C t ∈ areaHalfDiskInterior L := by
    have hp₁ : 0 ≤ p.1 := hp.1
    have hp₂ : 2*p.1+p.2^2 ≤ L^2 := hp.2
    have hR : 0 < L^2/4 := by positivity
    have hMid : 0 < (1-t)*(L^2/4) := mul_pos (sub_pos.mpr ht₁) hR
    have hz : (t*p.2)^2 ≤ t*p.2^2 := by
      have hz' := mul_nonneg (mul_nonneg ht₀.le (sub_nonneg.mpr ht₁.le)) (sq_nonneg p.2)
      nlinarith
    have hD := mul_le_mul_of_nonneg_left hp₂ ht₀.le
    have hMargin := mul_pos (sub_pos.mpr ht₁) (show 0 < L^2/2 by positivity)
    constructor
    · change 0 < t*p.1+(1-t)*(L^2/4)
      exact add_pos_of_nonneg_of_pos (mul_nonneg ht₀.le hp₁) hMid
    · change 2*(t*p.1+(1-t)*(L^2/4))+(t*p.2)^2 < L^2
      nlinarith
  apply mem_closure_of_tendsto hLim
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds (show (0 : ℝ) < 1 by norm_num))] with t ht₁ ht₀
  exact hCint t ht₀ ht₁

private theorem physical_area_inverse (p : Plane) (hp : 0 ≤ p.1) :
    physical (p.1^2/2,p.2) = p := by
  apply Prod.ext
  · change Real.sqrt (2*(p.1^2/2)) = p.1
    rw [show (2 : ℝ)*(p.1^2/2) = p.1^2 by ring,Real.sqrt_sq hp]
  · rfl

/-- Once swirl vanishes inside an actual physical half-disk, the vorticity
vanishes all the way to its curved boundary and axis. -/
theorem actual_vorticity_zero_of_swirl_zero {L : ℝ} (hL : 0 < L)
    {U omega psi : Scalar} (hU : SmoothAxisRegular U) (hΩ : SmoothAxisRegular omega)
    (hψ : SmoothAxisRegular psi)
    (hEuler : CriticalEquationsOn U omega psi {p | 0 < p.1 ∧ radiusSquared p < L^2})
    (hOut : StrictlyOutward psi L)
    (hZero : ∀ p : Plane, 0 < p.1 → radiusSquared p < L^2 → U p = 0) :
    ∀ p : Plane, 0 ≤ p.1 → radiusSquared p ≤ L^2 → omega p = 0 := by
  have hQ₀ (q : Plane) (hq : q ∈ areaHalfDiskInterior L) : angularMomentumSq U q = 0 := by
    have hD : radiusSquared (physical q) < L^2 := by
      change radius q.1^2+q.2^2 < L^2
      rw [radius_sq hq.1]
      exact hq.2
    have hZ := hZero (physical q) (radius_pos hq.1) hD
    unfold angularMomentumSq area
    rw [hZ]
    simp
  have hVac := actual_vorticity_zero_on_closure_of_open_constant_level
    hL hU hΩ hψ hEuler hOut (interior_open L) Subset.rfl hQ₀
  intro p hp hL'
  let q : Plane := (p.1^2/2,p.2)
  have hq : q ∈ areaHalfDisk L := by
    constructor
    · change 0 ≤ p.1^2/2
      positivity
    · change 2*(p.1^2/2)+p.2^2 ≤ L^2
      unfold radiusSquared at hL'
      linarith
  have hz := hVac q (areaHalfDisk_subset_closure_interior hL hq)
  change omega (physical (p.1^2/2,p.2)) = 0 at hz
  rwa [physical_area_inverse p hp] at hz


/-- It suffices to exclude nonzero swirl in the off-axis interior. Both
profiles then vanish on the closed physical half-disk. -/
theorem actual_half_disk_vanish_of_offaxis_swirl_zero {L : ℝ} (hL : 0 < L)
    {U omega psi : Scalar} (hU : SmoothAxisRegular U) (hΩ : SmoothAxisRegular omega)
    (hψ : SmoothAxisRegular psi)
    (hEuler : CriticalEquationsOn U omega psi {p | 0 < p.1 ∧ radiusSquared p < L^2})
    (hOut : StrictlyOutward psi L)
    (hZero : ∀ p : Plane, 0 < p.1 → radiusSquared p < L^2 → U p = 0) :
    ∀ p : Plane, 0 ≤ p.1 → radiusSquared p ≤ L^2 → U p = 0 ∧ omega p = 0 := by
  have hEq : EqOn (area U) (0 : Scalar) (areaHalfDiskInterior L) := by
    intro q hq
    have hQ : radiusSquared (physical q) < L^2 := by
      change radius q.1^2+q.2^2 < L^2
      rw [radius_sq hq.1]
      exact hq.2
    exact hZero (physical q) (radius_pos hq.1) hQ
  have hEq' := hEq.of_subset_closure (area_continuous hU.1.continuous).continuousOn
    continuousOn_const subset_closure Subset.rfl
  intro p hp hR
  let q : Plane := (p.1^2/2,p.2)
  have hq : q ∈ areaHalfDisk L := by
    constructor
    · change 0 ≤ p.1^2/2
      positivity
    · change 2*(p.1^2/2)+p.2^2 ≤ L^2
      unfold radiusSquared at hR
      linarith
  refine ⟨?_, actual_vorticity_zero_of_swirl_zero hL hU hΩ hψ hEuler hOut hZero p hp hR⟩
  have hz := hEq' (areaHalfDisk_subset_closure_interior hL hq)
  change U (physical (p.1^2/2,p.2)) = 0 at hz
  rwa [physical_area_inverse p hp] at hz

end CriticalEuler.ActualHalfDiskVacuum
