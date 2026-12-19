import HalfDiskFlux
import SmoothAreaExtension

/-! The actual weighted vorticity identity from the smooth physical Euler profiles. -/

open Set Filter Function MeasureTheory
open scoped ContDiff Topology Interval

namespace CriticalEuler.ActualHalfDiskEnergy

open HalfDiskFlux SmoothAreaExtension

/-- The physical vorticity source, written on the area half-plane. -/
noncomputable def vorticitySource (U : Scalar) : Scalar :=
  area (second (fun p : Plane => U p ^ 2))

/-- The physical weight and the corresponding outward circular flux. -/
noncomputable def vorticityWeight (U omega : Scalar) (χ : ℝ → ℝ) : Scalar :=
  fun p => χ (angularMomentumSq U p)*(area omega p)^2

noncomputable def weightedOuterFlux (L : ℝ) (U omega psi : Scalar) (χ : ℝ → ℝ) : ℝ :=
  ∫ z in -L..L, outerFlux L (vorticityWeight U omega χ * drift₁ psi)
    (vorticityWeight U omega χ * drift₂ psi) z

theorem interior_open (L : ℝ) : IsOpen (areaHalfDiskInterior L) := by
  change IsOpen ({p : Plane | 0 < p.1} ∩ {p : Plane | 2*p.1+p.2^2 < L^2})
  exact (isOpen_lt continuous_const continuous_fst).inter (isOpen_lt (by fun_prop) continuous_const)

theorem interior_integrable_of_continuous (L : ℝ) (hL : 0 ≤ L)
    {f : Scalar} (hf : Continuous f) : IntegrableOn f (areaHalfDiskInterior L) := by
  let K : Set Plane := Icc (0,-L) (L^2/2,L)
  apply (hf.continuousOn.integrableOn_compact (K := K) isCompact_Icc).mono_set
  intro p hp
  have hp₀ : 0 < p.1 := hp.1
  have hpD : 2*p.1+p.2^2 < L^2 := hp.2
  have hz : p.2 ∈ Icc (-L) L := abs_le_of_sq_le_sq' (by linarith) hL
  exact ⟨⟨hp₀.le,hz.1⟩,⟨by linarith [sq_nonneg p.2],hz.2⟩⟩

theorem angularMomentumSq_continuous {U : Scalar} (hU : Continuous U) :
    Continuous (angularMomentumSq U) :=
  (continuous_const.mul (continuous_fst.pow 2)).mul ((area_continuous hU).pow 2)

theorem source_continuous {U : Scalar} (hU : SmoothAxisRegular U) :
    Continuous (vorticitySource U) := by
  unfold vorticitySource second
  exact area_continuous ((((smooth_to_three hU).pow 2).continuous_fderiv
    (by norm_num)).clm_apply continuous_const)

/-- The vertical derivative of (q) is exactly the smooth physical source times
the angular-momentum factor, including on the axis. -/
theorem vertical_angularMomentumSq_source {U : Scalar} (hU : Differentiable ℝ U) (p : Plane) :
    HasDerivAt (fun z : ℝ => angularMomentumSq U (p.1,z))
      (4*p.1^2*vorticitySource U p) p.2 := by
  have h := (hasDerivAt_second ((hU (physical p)).pow 2)).const_mul (4*p.1^2)
  exact h

private theorem halfWidth_pos {L z : ℝ} (hL : 0 < L) (hz : z ∈ Ioo (-L) L) :
    0 < halfWidth L z := by
  have h : |z| < L := abs_lt.mpr hz
  have h' : z ^ 2 < L ^ 2 := by nlinarith [abs_nonneg z,sq_abs z]
  unfold halfWidth
  linarith

/-- Strict physical outwardness gives the correct sign of the unnormalized
area-coordinate flux at every point of the open circular arc. -/
theorem physical_outerFlux_positive {psi : Scalar} (hpsi : SmoothAxisRegular psi)
    {L : ℝ} (hL : 0 < L) (hOut : StrictlyOutward psi L)
    {z : ℝ} (hz : z ∈ Ioo (-L) L) :
    0 < outerFlux L (drift₁ psi) (drift₂ psi) z := by
  let p : Plane := (halfWidth L z,z)
  have hp : 0 < p.1 := halfWidth_pos hL hz
  have hpRing : radiusSquared (physical p) = L^2 := by
    change radius p.1 ^ 2 + z^2 = L^2
    rw [radius_sq hp]
    dsimp [p,halfWidth]
    ring
  have h := area_outward_derivative hp hL
    ((smooth_to_three hpsi).differentiable (by norm_num) (physical p))
  have hOutPos := hOut (physical p) (radius_pos hp) hpRing
  have hm := mul_pos (mul_pos (by norm_num : (0 : ℝ) < 2) hL) hOutPos
  change 0 < drift₁ psi p + z * drift₂ psi p
  change 2*drift₁ psi p+2*z*drift₂ psi p = _ at h
  linarith

theorem actual_weighted_flux_nonnegative {L : ℝ} (hL : 0 < L)
    {U omega psi : Scalar} (hpsi : SmoothAxisRegular psi)
    (hOut : StrictlyOutward psi L) {χ : ℝ → ℝ} (hχ : ∀ s, 0 ≤ χ s) :
    0 ≤ weightedOuterFlux L U omega psi χ := by
  apply curvedFlux_nonneg_open L hL.le (fun z hz => (physical_outerFlux_positive hpsi hL hOut hz).le)
  intro z _
  exact mul_nonneg (hχ _) (sq_nonneg _)

private theorem partials_eq_on_positive {F G : Scalar}
    (h : ∀ p, 0 < p.1 → F p = G p) (p : Plane) (hp : 0 < p.1) :
    first F p = first G p ∧ second F p = second G p := by
  have he : F =ᶠ[𝓝 p] G := by
    have hOpen : IsOpen {x : Plane | 0 < x.1} := isOpen_lt continuous_const continuous_fst
    filter_upwards [hOpen.mem_nhds hp] with x hx
    exact h x hx
  exact ⟨congrArg (fun L : Plane →L[ℝ] ℝ => L (1,0)) he.fderiv_eq,
    congrArg (fun L : Plane →L[ℝ] ℝ => L (0,1)) he.fderiv_eq⟩

private theorem exists_drift_extensions {psi : Scalar} (hpsi : SmoothAxisRegular psi) :
    ∃ F G : Scalar, ContDiff ℝ 1 F ∧ ContDiff ℝ 1 G ∧
      (∀ z : ℝ, F (0,z) = 0) ∧
      ∀ p : Plane, 0 < p.1 → F p = drift₁ psi p ∧ G p = drift₂ psi p := by
  let a : Scalar := second psi
  let b : Scalar := fun p => 2*psi p + p.1*first psi p
  have hψ := smooth_to_three hpsi
  have hψD := hψ.differentiable (by norm_num)
  have ha : ContDiff ℝ 3 a := second_contDiff_of_smooth hpsi
  have hb : ContDiff ℝ 3 b := (contDiff_const.mul hψ).add
    (contDiff_fst.mul (first_contDiff_of_smooth hpsi))
  have heA (r z : ℝ) : a (-r,z) = a (r,z) :=
    AxisymmetricRadialLift.second_even hψD hpsi.2 r z
  have heB (r z : ℝ) : b (-r,z) = b (r,z) := by
    dsimp [b]
    rw [hpsi.2 r z,AxisymmetricRadialLift.first_odd hψD hpsi.2 r z]
    ring
  obtain ⟨A,hA,hEqA⟩ := exists_area_extension ha heA
  obtain ⟨B,hB,hEqB⟩ := exists_area_extension hb heB
  let F : Scalar := fun p => p.1*(1-2*A p)
  let G : Scalar := fun p => p.2/2+B p
  have hF : ContDiff ℝ 1 F :=
    contDiff_fst.mul (contDiff_const.sub (contDiff_const.mul hA))
  have hG : ContDiff ℝ 1 G := (contDiff_snd.div_const 2).add hB
  refine ⟨F,G,hF,hG,fun z => by simp [F],fun p hp => ⟨?_,?_⟩⟩
  · change p.1*(1-2*A p) = _
    rw [hEqA p hp.le,drift₁,second_stream hp (hψD (physical p))]
    simp only [a,area]
    ring
  · change p.2/2+B p = _
    rw [hEqB p hp.le,drift₂,first_stream hp (hψD (physical p))]
    rfl

/-- The exact physical weighted half-disk identity, using only smooth
axis-regular Euler profiles and the interior equations. -/
theorem actual_half_disk_weighted_identity {L : ℝ} (hL : 0 < L)
    {U omega psi : Scalar} (hU : SmoothAxisRegular U) (hΩ : SmoothAxisRegular omega)
    (hψ : SmoothAxisRegular psi)
    (hEuler : CriticalEquationsOn U omega psi {p | 0 < p.1 ∧ radiusSquared p < L^2})
    {χ : ℝ → ℝ} (hχ : ContDiff ℝ 1 χ) :
    (3 / 2 : ℝ)*(∫ p in areaHalfDiskInterior L, vorticityWeight U omega χ p)+
      weightedOuterFlux L U omega psi χ =
      ∫ p in areaHalfDiskInterior L, χ (angularMomentumSq U p) *
          (2*area omega p*vorticitySource U p) := by
  obtain ⟨F,G,hF,hG,hAxis,hFG⟩ := exists_drift_extensions hψ
  obtain ⟨A,hA,hAU⟩ := exists_area_extension (smooth_to_three hU) hU.2
  obtain ⟨W,hW,hWΩ⟩ := exists_area_extension (smooth_to_three hΩ) hΩ.2
  let Q : Scalar := fun p => 4*p.1^2*(A p)^2
  have hQ : ContDiff ℝ 1 Q :=
    (contDiff_const.mul (contDiff_fst.pow 2)).mul (hA.pow 2)
  have hQu (p : Plane) (hp : 0 ≤ p.1) : Q p = angularMomentumSq U p := by
    change 4*p.1^2*(A p)^2 = 4*p.1^2*(area U p)^2
    rw [hAU p hp]
  have hEqn (p : Plane) (hp : p ∈ areaHalfDiskInterior L) :
      physical p ∈ {p | 0 < p.1 ∧ radiusSquared p < L^2} := by
    refine ⟨radius_pos hp.1,?_⟩
    change radius p.1^2+p.2^2 < L^2
    rw [radius_sq hp.1]
    exact hp.2
  have hD (p : Plane) (hp : p ∈ areaHalfDiskInterior L) : divergence F G p = 3/2 := by
    have hF' := (partials_eq_on_positive (fun q hq => (hFG q hq).1) p hp.1).1
    have hG' := (partials_eq_on_positive (fun q hq => (hFG q hq).2) p hp.1).2
    unfold divergence
    rw [hF',hG']
    exact area_divergence hp.1 ((smooth_to_three hψ).of_le (by norm_num)).contDiffAt
  have hψD := (smooth_to_three hψ).differentiable (by norm_num)
  have hUD := (smooth_to_three hU).differentiable (by norm_num)
  have hΩD := (smooth_to_three hΩ).differentiable (by norm_num)
  have hCons (p : Plane) (hp : p ∈ areaHalfDiskInterior L) : transport F G Q p = 0 := by
    obtain ⟨h₁,h₂⟩ := partials_eq_on_positive (fun q hq => hQu q hq.le) p hp.1
    unfold transport
    rw [h₁,h₂,(hFG p hp.1).1,(hFG p hp.1).2]
    exact angular_momentum_conserved hp.1 (hUD (physical p)) (hψD (physical p))
      (hEuler (physical p) (hEqn p hp)).1
  have hVort (p : Plane) (hp : p ∈ areaHalfDiskInterior L) :
      transport F G W p + (3/2)*W p = vorticitySource U p := by
    obtain ⟨h₁,h₂⟩ := partials_eq_on_positive (fun q hq => hWΩ q hq.le) p hp.1
    unfold transport
    rw [h₁,h₂,hWΩ p hp.1.le,(hFG p hp.1).1,(hFG p hp.1).2]
    change areaTransport psi (area omega) p+(3/2)*area omega p = _
    rw [transport_agrees hp.1 (hψD (physical p)) (hΩD (physical p))]
    exact (hEuler (physical p) (hEqn p hp)).2.1
  let w := (χ ∘ Q)*W^2
  have hEqw (p : Plane) (hp : 0 ≤ p.1) : w p = vorticityWeight U omega χ p := by
    change χ (Q p)*(W p)^2 = _
    rw [hQu p hp,hWΩ p hp]
    rfl
  have hIdentity := halfDisk_weighted_vorticity_identity L hL.le hF hG hQ hW hχ
    (fun z _ => hAxis z) hD hCons hVort
  have hInt : (∫ p in areaHalfDiskInterior L, w p) =
      ∫ p in areaHalfDiskInterior L, vorticityWeight U omega χ p :=
    setIntegral_congr_fun (interior_open L).measurableSet (fun p hp => hEqw p hp.1.le)
  have hFlux : (∫ z in -L..L, outerFlux L (w*F) (w*G) z) =
      weightedOuterFlux L U omega psi χ := by
    unfold weightedOuterFlux
    rw [intervalIntegral.integral_of_le (by linarith : -L ≤ L),intervalIntegral.integral_of_le
      (by linarith : -L ≤ L),integral_Ioc_eq_integral_Ioo,integral_Ioc_eq_integral_Ioo]
    apply setIntegral_congr_fun measurableSet_Ioo
    intro z hz
    have hp : 0 < halfWidth L z := halfWidth_pos hL hz
    unfold outerFlux
    simp only [Pi.mul_apply]
    rw [hEqw (halfWidth L z,z) hp.le,(hFG (halfWidth L z,z) hp).1,
      (hFG (halfWidth L z,z) hp).2]
  have hSrc : (∫ p in areaHalfDiskInterior L, χ (Q p)*(2*W p*vorticitySource U p)) =
      ∫ p in areaHalfDiskInterior L, χ (angularMomentumSq U p)*(2*area omega p*vorticitySource U p) := by
    apply setIntegral_congr_fun (interior_open L).measurableSet
    intro p hp
    dsimp only
    rw [hQu p hp.1.le,hWΩ p hp.1.le]
  change (3/2 : ℝ)*(∫ p in areaHalfDiskInterior L, w p)+
      (∫ z in -L..L, outerFlux L (w*F) (w*G) z) =
        ∫ p in areaHalfDiskInterior L, χ (Q p)*(2*W p*vorticitySource U p) at hIdentity
  rwa [hInt,hFlux,hSrc] at hIdentity

end CriticalEuler.ActualHalfDiskEnergy
