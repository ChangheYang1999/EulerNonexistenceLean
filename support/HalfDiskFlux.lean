import PhysicalArea
import Transport
import Vacuum
import Mathlib.MeasureTheory.Integral.DivergenceTheorem

open Filter Set MeasureTheory
open scoped Topology ContDiff Interval

namespace CriticalEuler.HalfDiskFlux

noncomputable section

def halfWidth (L z : ℝ) : ℝ := (L ^ 2 - z ^ 2) / 2

def parameterMap (L : ℝ) (p : Plane) : Plane := (p.1 * halfWidth L p.2, p.2)

def pulledFirst (L : ℝ) (F G : Scalar) (p : Plane) : ℝ :=
  F (parameterMap L p) + p.1 * p.2 * G (parameterMap L p)

def pulledSecond (L : ℝ) (G : Scalar) (p : Plane) : ℝ :=
  halfWidth L p.2 * G (parameterMap L p)

private lemma halfWidth_deriv (L z : ℝ) :
    HasDerivAt (halfWidth L) (-z) z := by
  have h1 : HasDerivAt (fun x : ℝ ↦ L ^ 2 - x ^ 2) (-2 * z) z := by
    convert (hasDerivAt_const z (L ^ 2)).sub (hasDerivAt_pow 2 z) using 1
    ring
  have h2 := h1.div_const 2
  rw [show -2 * z / 2 = -z by ring] at h2
  exact h2

private lemma parameterMap_smooth (L : ℝ) : ContDiff ℝ 1 (parameterMap L) := by
  unfold parameterMap halfWidth
  fun_prop

private lemma pulledFirst_smooth (L : ℝ) {F G : Scalar}
    (hF : ContDiff ℝ 1 F) (hG : ContDiff ℝ 1 G) : ContDiff ℝ 1 (pulledFirst L F G) := by
  exact (hF.comp (parameterMap_smooth L)).add
    ((contDiff_fst.mul contDiff_snd).mul (hG.comp (parameterMap_smooth L)))

private lemma pulledSecond_smooth (L : ℝ) {G : Scalar}
    (hG : ContDiff ℝ 1 G) : ContDiff ℝ 1 (pulledSecond L G) := by
  have hw : ContDiff ℝ 1 (fun p : Plane ↦ halfWidth L p.2) := by
    unfold halfWidth
    fun_prop
  exact hw.mul (hG.comp (parameterMap_smooth L))

private lemma derivative_on_first_line (L : ℝ) {H : Scalar} (p : Plane)
    (hH : DifferentiableAt ℝ H (parameterMap L p)) :
    HasDerivAt (fun s : ℝ ↦ H (parameterMap L (s, p.2)))
      (halfWidth L p.2 * first H (parameterMap L p)) p.1 := by
  have hP : HasDerivAt (fun s : ℝ ↦ parameterMap L (s, p.2)) (1 * halfWidth L p.2, 0) p.1 :=
    ((hasDerivAt_id p.1).mul_const (halfWidth L p.2)).prodMk (hasDerivAt_const p.1 p.2)
  have hderiv : HasDerivAt (fun s : ℝ ↦ H (parameterMap L (s, p.2)))
      (fderiv ℝ H (parameterMap L p) (1 * halfWidth L p.2, 0)) p.1 := by
    simpa only [Function.comp_def] using hH.hasFDerivAt.comp_hasDerivAt p.1 hP
  convert hderiv using 1
  change halfWidth L p.2 * fderiv ℝ H (parameterMap L p) (1, 0) =
    fderiv ℝ H (parameterMap L p) (1 * halfWidth L p.2, 0)
  rw [one_mul]
  have hv : (halfWidth L p.2, (0 : ℝ)) = halfWidth L p.2 • ((1, 0) : Plane) := by
    simp
  rw [hv, map_smul, smul_eq_mul]

private lemma derivative_on_second_line (L : ℝ) {H : Scalar} (p : Plane)
    (hH : DifferentiableAt ℝ H (parameterMap L p)) :
    HasDerivAt (fun z : ℝ ↦ H (parameterMap L (p.1, z)))
      (-(p.1 * p.2) * first H (parameterMap L p) + second H (parameterMap L p)) p.2 := by
  have hP : HasDerivAt (fun z ↦ parameterMap L (p.1, z)) (p.1 * (-p.2), 1) p.2 :=
    ((halfWidth_deriv L p.2).const_mul p.1).prodMk (hasDerivAt_id p.2)
  have hderiv : HasDerivAt (fun z : ℝ ↦ H (parameterMap L (p.1, z)))
      (fderiv ℝ H (parameterMap L p) (p.1 * (-p.2), 1)) p.2 := by
    simpa only [Function.comp_def] using
      HasFDerivAt.comp_hasDerivAt (f := fun z ↦ parameterMap L (p.1, z)) p.2 hH.hasFDerivAt hP
  convert hderiv using 1
  change -(p.1 * p.2) * fderiv ℝ H (parameterMap L p) (1, 0) +
    fderiv ℝ H (parameterMap L p) (0, 1) = fderiv ℝ H (parameterMap L p) (p.1 * (-p.2), 1)
  have hv : (p.1 * (-p.2), (1 : ℝ)) = (-(p.1 * p.2)) • ((1, 0) : Plane) + (0, 1) := by
    simp
  rw [hv, map_add, map_smul, smul_eq_mul]

/-- Piola pullback of the area-coordinate flux density to the rectangle. -/
theorem pulled_divergence (L : ℝ) {F G : Scalar} (p : Plane)
    (hF : ContDiff ℝ 1 F) (hG : ContDiff ℝ 1 G) :
    first (pulledFirst L F G) p + second (pulledSecond L G) p =
      halfWidth L p.2 * (first F (parameterMap L p) + second G (parameterMap L p)) := by
  have hF₁ := derivative_on_first_line L p (hF.differentiable one_ne_zero _)
  have hG₁ := derivative_on_first_line L p (hG.differentiable one_ne_zero _)
  have hG₂ := derivative_on_second_line L p (hG.differentiable one_ne_zero _)
  have hs := hF₁.add (((hasDerivAt_id p.1).mul_const p.2).mul hG₁)
  have hz := (halfWidth_deriv L p.2).mul hG₂
  have hfirst := hasDerivAt_first ((pulledFirst_smooth L hF hG).differentiable one_ne_zero p)
  have hsecond := hasDerivAt_second ((pulledSecond_smooth L hG).differentiable one_ne_zero p)
  rw [hfirst.deriv.symm.trans hs.deriv, hsecond.deriv.symm.trans hz.deriv]
  simp only [id_eq]
  ring

def parameterRectangle (L : ℝ) : Set Plane := Icc (0, -L) (1, L)

def outerFlux (L : ℝ) (F G : Scalar) (z : ℝ) : ℝ :=
  F (halfWidth L z, z) + z * G (halfWidth L z, z)

/-- Rectangle divergence applied to the pullback. The top and bottom edges vanish
because their physical image is a point. -/
theorem pulled_halfDisk_flux (L : ℝ) (hL : 0 ≤ L) {F G : Scalar}
    (hF : ContDiff ℝ 1 F) (hG : ContDiff ℝ 1 G) :
    (∫ p in parameterRectangle L,
      halfWidth L p.2 * (first F (parameterMap L p) + second G (parameterMap L p))) =
      (∫ z in -L..L, outerFlux L F G z) - ∫ z in -L..L, F (0, z) := by
  let f := pulledFirst L F G
  let g := pulledSecond L G
  have hf := pulledFirst_smooth L hF hG
  have hg := pulledSecond_smooth L hG
  have hi : IntegrableOn (fun p ↦ first f p + second g p) (parameterRectangle L) := by
    apply ContinuousOn.integrableOn_compact (K := parameterRectangle L) isCompact_Icc
    have hf' : Continuous (first f) := (hf.fderiv_right (by simp : (0 : WithTop ℕ∞) + 1 ≤ 1)).continuous.clm_apply
      continuous_const
    have hg' : Continuous (second g) := (hg.fderiv_right (by simp : (0 : WithTop ℕ∞) + 1 ≤ 1)).continuous.clm_apply
      continuous_const
    exact (hf'.add hg').continuousOn
  have hle : ((0, -L) : Plane) ≤ (1, L) := ⟨zero_le_one, by linarith⟩
  have h := integral_divergence_prod_Icc_of_hasFDerivAt_of_le f g
    (fderiv ℝ f) (fderiv ℝ g) (0, -L) (1, L) hle
    hf.continuous.continuousOn hg.continuous.continuousOn
    (fun p _ ↦ (hf.differentiable one_ne_zero p).hasFDerivAt)
    (fun p _ ↦ (hg.differentiable one_ne_zero p).hasFDerivAt) hi
  change (∫ p in parameterRectangle L, first f p + second g p) = _ at h
  rw [show (fun p ↦ first f p + second g p) =
    (fun p ↦ halfWidth L p.2 * (first F (parameterMap L p) + second G (parameterMap L p)))
    from funext (fun p ↦ pulled_divergence L p hF hG)] at h
  have htop : halfWidth L L = 0 := by simp [halfWidth]
  have hbottom : halfWidth L (-L) = 0 := by simp [halfWidth]
  simpa [f, g, pulledFirst, pulledSecond, outerFlux, parameterMap, htop, hbottom] using h

/-- Closed half-disk in the area coordinates `(S,Z)` of the manuscript. -/
def areaHalfDisk (L : ℝ) : Set Plane :=
  {p | 0 ≤ p.1 ∧ 2 * p.1 + p.2 ^ 2 ≤ L ^ 2}

private lemma areaHalfDisk_eq_graph (L : ℝ) (hL : 0 ≤ L) :
    areaHalfDisk L = {p | p.2 ∈ Icc (-L) L ∧ p.1 ∈ Icc 0 (halfWidth L p.2)} := by
  ext p
  change (0 ≤ p.1 ∧ 2 * p.1 + p.2 ^ 2 ≤ L ^ 2) ↔
    p.2 ∈ Icc (-L) L ∧ p.1 ∈ Icc 0 (halfWidth L p.2)
  constructor
  · intro h
    have hz : p.2 ^ 2 ≤ L ^ 2 := by linarith [h.1, h.2]
    exact ⟨abs_le_of_sq_le_sq' hz hL, h.1, by unfold halfWidth; linarith [h.2]⟩
  · intro h
    exact ⟨h.2.1, by have hp := h.2.2; unfold halfWidth at hp; linarith⟩

private lemma areaHalfDisk_closed (L : ℝ) : IsClosed (areaHalfDisk L) := by
  change IsClosed ({p : Plane | 0 ≤ p.1} ∩ {p : Plane | 2 * p.1 + p.2 ^ 2 ≤ L ^ 2})
  exact (isClosed_le continuous_const continuous_fst).inter (isClosed_le (by fun_prop) continuous_const)

private lemma areaHalfDisk_compact (L : ℝ) (hL : 0 ≤ L) : IsCompact (areaHalfDisk L) := by
  apply isCompact_Icc.of_isClosed_subset (areaHalfDisk_closed L)
    (s := Icc ((0, -L) : Plane) (L ^ 2 / 2, L))
  intro p hp
  have hz : p.2 ∈ Icc (-L) L := by
    rw [areaHalfDisk_eq_graph L hL] at hp
    exact hp.1
  change 0 ≤ p.1 ∧ 2 * p.1 + p.2 ^ 2 ≤ L ^ 2 at hp
  exact ⟨⟨hp.1, hz.1⟩, ⟨by linarith [hp.2, sq_nonneg p.2], hz.2⟩⟩

/-- Area substitution on the half-disk, obtained by slicing in `Z` and using the
one-dimensional dilation in `S`. This also covers the endpoints where the width is zero. -/
theorem integral_areaHalfDisk_eq_pullback (L : ℝ) (hL : 0 ≤ L) {W : Scalar}
    (hW : Continuous W) :
    (∫ p in areaHalfDisk L, W p) =
      ∫ p in parameterRectangle L, halfWidth L p.2 * W (parameterMap L p) := by
  have hm : MeasurableSet (areaHalfDisk L) := (areaHalfDisk_closed L).measurableSet
  have hi : Integrable ((areaHalfDisk L).indicator W) :=
    (hW.continuousOn.integrableOn_compact (areaHalfDisk_compact L hL)).integrable_indicator hm
  have hslices : (fun z : ℝ ↦ ∫ s : ℝ, (areaHalfDisk L).indicator W (s, z)) =
      (Icc (-L) L).indicator (fun z ↦ ∫ s in Icc 0 (halfWidth L z), W (s, z)) := by
    funext z
    by_cases hz : z ∈ Icc (-L) L
    · rw [indicator_of_mem hz, ← integral_indicator measurableSet_Icc]
      apply integral_congr_ae
      exact Eventually.of_forall (fun s ↦ by simp [areaHalfDisk_eq_graph L hL, Set.indicator, hz.1, hz.2])
    · rw [indicator_of_notMem hz]
      have hz' : ¬ (-L ≤ z ∧ z ≤ L) := hz
      have hzfun : (fun s : ℝ ↦ (areaHalfDisk L).indicator W (s, z)) = 0 := by
        funext s
        simp [areaHalfDisk_eq_graph L hL, Set.indicator, hz']
      rw [hzfun]
      exact integral_zero ℝ ℝ
  have hFubini := integral_prod_symm ((areaHalfDisk L).indicator W) hi
  change (∫ p, (areaHalfDisk L).indicator W p) =
    ∫ z : ℝ, ∫ s : ℝ, (areaHalfDisk L).indicator W (s, z) at hFubini
  rw [hslices, integral_indicator measurableSet_Icc, integral_indicator hm] at hFubini
  rw [hFubini, parameterRectangle, Icc_prod_eq]
  let Wp := fun p : Plane ↦ halfWidth L p.2 * W (parameterMap L p)
  have hWp : Continuous Wp := by
    have hc : Continuous (fun p : Plane ↦ halfWidth L p.2) := by unfold halfWidth; fun_prop
    exact hc.mul (hW.comp (parameterMap_smooth L).continuous)
  have hiP : IntegrableOn Wp (Icc (0 : ℝ) 1 ×ˢ Icc (-L) L) :=
    hWp.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  change (∫ z in Icc (-L) L, ∫ s in Icc 0 (halfWidth L z), W (s, z)) =
    ∫ p in (Icc (0 : ℝ) 1 ×ˢ Icc (-L) L), Wp p ∂((volume : Measure ℝ).prod volume)
  rw [← Measure.prod_restrict, integral_prod_symm Wp]
  · apply setIntegral_congr_fun measurableSet_Icc
    intro z hz
    have hw : 0 ≤ halfWidth L z := by
      have hh := sq_le_sq' hz.1 hz.2
      unfold halfWidth
      linarith
    change (∫ s in Icc 0 (halfWidth L z), W (s, z)) =
      ∫ s in Icc (0 : ℝ) 1, halfWidth L z * W (s * halfWidth L z, z)
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hw,
      integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (zero_le_one : (0 : ℝ) ≤ 1),
      intervalIntegral.integral_const_mul]
    simpa [smul_eq_mul] using
      (intervalIntegral.smul_integral_comp_mul_right (fun s ↦ W (s, z))
        (a := 0) (b := 1) (halfWidth L z)).symm
  · rw [Measure.prod_restrict]
    exact hiP

/-- Green's theorem on the physical half-disk in area coordinates, with outward curved flux
and the oppositely oriented axis contribution. -/
theorem halfDisk_flux (L : ℝ) (hL : 0 ≤ L) {F G : Scalar}
    (hF : ContDiff ℝ 1 F) (hG : ContDiff ℝ 1 G) :
    (∫ p in areaHalfDisk L, first F p + second G p) =
      (∫ z in -L..L, outerFlux L F G z) - ∫ z in -L..L, F (0, z) := by
  have hf' : Continuous (first F) :=
    (hF.fderiv_right (by simp : (0 : WithTop ℕ∞) + 1 ≤ 1)).continuous.clm_apply continuous_const
  have hg' : Continuous (second G) :=
    (hG.fderiv_right (by simp : (0 : WithTop ℕ∞) + 1 ≤ 1)).continuous.clm_apply continuous_const
  have hW : Continuous (fun p ↦ first F p + second G p) := hf'.add hg'
  rw [integral_areaHalfDisk_eq_pullback L hL hW]
  exact pulled_halfDisk_flux L hL hF hG

/-- The unnormalized curved-boundary flux is nonnegative if the drift is outward there,
and a nonnegative scalar weight preserves this sign. -/
theorem curvedFlux_nonneg (L : ℝ) (hL : 0 ≤ L) {F G W : Scalar}
    (ho : ∀ z ∈ Icc (-L) L, 0 ≤ outerFlux L F G z)
    (hw : ∀ z ∈ Icc (-L) L, 0 ≤ W (halfWidth L z, z)) :
    0 ≤ (∫ z in -L..L, outerFlux L (fun p ↦ W p * F p) (fun p ↦ W p * G p) z) := by
  apply intervalIntegral.integral_nonneg (by linarith)
  intro z hz
  have heq : outerFlux L (fun p ↦ W p * F p) (fun p ↦ W p * G p) z =
    W (halfWidth L z, z) * outerFlux L F G z := by
    unfold outerFlux
    ring
  rw [heq]
  exact mul_nonneg (hw z hz) (ho z hz)

def areaHalfDiskInterior (L : ℝ) : Set Plane :=
  {p | 0 < p.1 ∧ 2 * p.1 + p.2 ^ 2 < L ^ 2}

private lemma areaHalfDiskInterior_open (L : ℝ) : IsOpen (areaHalfDiskInterior L) := by
  change IsOpen ({p : Plane | 0 < p.1} ∩ {p : Plane | 2 * p.1 + p.2 ^ 2 < L ^ 2})
  exact (isOpen_lt continuous_const continuous_fst).inter (isOpen_lt (by fun_prop) continuous_const)

private lemma areaHalfDiskInterior_subset (L : ℝ) : areaHalfDiskInterior L ⊆ areaHalfDisk L :=
  fun _ hp ↦ ⟨hp.1.le, hp.2.le⟩

/-- The two-dimensional area of the axis and curved boundary is zero, by vertical slicing
of the half-disk graph. -/
theorem areaHalfDisk_boundary_null (L : ℝ) :
    volume (areaHalfDisk L \ areaHalfDiskInterior L) = 0 := by
  change (volume : Measure ℝ).prod volume (areaHalfDisk L \ areaHalfDiskInterior L) = 0
  rw [Measure.prod_apply_symm
    ((areaHalfDisk_closed L).measurableSet.diff (areaHalfDiskInterior_open L).measurableSet)]
  have hs (z : ℝ) : volume ((fun s : ℝ ↦ (s, z)) ⁻¹' (areaHalfDisk L \ areaHalfDiskInterior L)) = 0 := by
    have hsub : (fun s : ℝ ↦ (s, z)) ⁻¹' (areaHalfDisk L \ areaHalfDiskInterior L) ⊆
        ({0, halfWidth L z} : Set ℝ) := by
      intro s hs
      rcases eq_or_lt_of_le hs.1.1 with h0 | hpos
      · have hz : s = 0 := h0.symm
        simp [hz]
      · have heq : 2 * s + z ^ 2 = L ^ 2 := by
          have hle : 2 * s + z ^ 2 ≤ L ^ 2 := hs.1.2
          exact le_antisymm hle (le_of_not_gt (fun hlt ↦ hs.2 ⟨hpos, hlt⟩))
        have hwidth : s = halfWidth L z := by unfold halfWidth; linarith
        simp [hwidth]
    exact measure_mono_null hsub (((Set.countable_singleton (halfWidth L z)).insert 0).measure_zero volume)
  change (∫⁻ y : ℝ, volume ((fun x : ℝ ↦ (x, y)) ⁻¹'
    (areaHalfDisk L \ areaHalfDiskInterior L))) = 0
  simp only [hs, lintegral_zero]

/-- Restricting the area measure to the closed or open half-disk gives the same measure. -/
theorem areaHalfDisk_restrict_eq_interior (L : ℝ) :
    volume.restrict (areaHalfDisk L) = volume.restrict (areaHalfDiskInterior L) := by
  apply Measure.restrict_congr_set
  rw [ae_eq_set, sdiff_eq_empty.mpr (areaHalfDiskInterior_subset L), measure_empty]
  exact ⟨areaHalfDisk_boundary_null L, rfl⟩

/-- Boundary sign from outwardness on the open curved arc alone. Its endpoints have zero
one-dimensional measure. -/
theorem curvedFlux_nonneg_open (L : ℝ) (hL : 0 ≤ L) {F G W : Scalar}
    (ho : ∀ z ∈ Ioo (-L) L, 0 ≤ outerFlux L F G z)
    (hw : ∀ z ∈ Ioo (-L) L, 0 ≤ W (halfWidth L z, z)) :
    0 ≤ (∫ z in -L..L, outerFlux L (fun p ↦ W p * F p) (fun p ↦ W p * G p) z) := by
  rw [intervalIntegral.integral_of_le (by linarith : -L ≤ L), integral_Ioc_eq_integral_Ioo]
  apply setIntegral_nonneg measurableSet_Ioo
  intro z hz
  have heq : outerFlux L (fun p ↦ W p * F p) (fun p ↦ W p * G p) z =
    W (halfWidth L z, z) * outerFlux L F G z := by
    unfold outerFlux
    ring
  rw [heq]
  exact mul_nonneg (hw z hz) (ho z hz)

/-- Weighted vorticity identity on an outward half-disk. The smooth flux, transport equations in
the interior, and tangency of the axis are explicit hypotheses. -/
theorem halfDisk_weighted_vorticity_identity (L : ℝ) (hL : 0 ≤ L)
    {B₁ B₂ q Ω source : Scalar} {χ : ℝ → ℝ}
    (hB₁ : ContDiff ℝ 1 B₁) (hB₂ : ContDiff ℝ 1 B₂) (hq : ContDiff ℝ 1 q)
    (hΩ : ContDiff ℝ 1 Ω) (hχ : ContDiff ℝ 1 χ)
    (haxis : ∀ z ∈ Icc (-L) L, B₁ (0, z) = 0)
    (hdiv : ∀ p ∈ areaHalfDiskInterior L, divergence B₁ B₂ p = 3 / 2)
    (hcons : ∀ p ∈ areaHalfDiskInterior L, transport B₁ B₂ q p = 0)
    (hvort : ∀ p ∈ areaHalfDiskInterior L,
      transport B₁ B₂ Ω p + (3 / 2) * Ω p = source p) :
    let w : Scalar := (χ ∘ q) * Ω ^ 2
    (3 / 2 : ℝ) * (∫ p in areaHalfDiskInterior L, w p) +
      (∫ z in -L..L, outerFlux L (w * B₁) (w * B₂) z) =
        ∫ p in areaHalfDiskInterior L, χ (q p) * (2 * Ω p * source p) := by
  dsimp only
  let w : Scalar := (χ ∘ q) * Ω ^ 2
  change (3 / 2 : ℝ) * (∫ p in areaHalfDiskInterior L, w p) +
    (∫ z in -L..L, outerFlux L (w * B₁) (w * B₂) z) = _
  have hw : ContDiff ℝ 1 w := (hχ.comp hq).mul (hΩ.pow 2)
  have hP : ContDiff ℝ 1 (w * B₁) := hw.mul hB₁
  have hQ : ContDiff ℝ 1 (w * B₂) := hw.mul hB₂
  have hG := halfDisk_flux L hL hP hQ
  have haxis0 : (∫ z in -L..L, (w * B₁) (0, z)) = 0 := by
    rw [intervalIntegral.integral_of_le (by linarith : -L ≤ L), ← integral_Icc_eq_integral_Ioc]
    calc (∫ z in Icc (-L) L, (w * B₁) (0, z)) = ∫ _ in Icc (-L) L, (0 : ℝ) :=
           setIntegral_congr_fun measurableSet_Icc (fun z hz ↦ by simp [haxis z hz])
         _ = 0 := by simp
  rw [haxis0, sub_zero, areaHalfDisk_restrict_eq_interior] at hG
  have hIntw : IntegrableOn (fun p ↦ (3 / 2 : ℝ) * w p) (areaHalfDiskInterior L) :=
    ((continuous_const.mul hw.continuous).continuousOn.integrableOn_compact
      (areaHalfDisk_compact L hL)).mono_set (areaHalfDiskInterior_subset L)
  have hContdiv : Continuous (fun p ↦ divergence (w * B₁) (w * B₂) p) := by
    unfold divergence first second
    exact ((hP.fderiv_right (by simp : (0 : WithTop ℕ∞) + 1 ≤ 1)).continuous.clm_apply
      continuous_const).add
      ((hQ.fderiv_right (by simp : (0 : WithTop ℕ∞) + 1 ≤ 1)).continuous.clm_apply continuous_const)
  have hIntdiv : IntegrableOn (fun p ↦ divergence (w * B₁) (w * B₂) p) (areaHalfDiskInterior L) :=
    (hContdiv.continuousOn.integrableOn_compact (areaHalfDisk_compact L hL)).mono_set
      (areaHalfDiskInterior_subset L)
  change (∫ p in areaHalfDiskInterior L, divergence (w * B₁) (w * B₂) p) = _ at hG
  rw [← hG, ← integral_const_mul, ← integral_add hIntw hIntdiv]
  apply setIntegral_congr_fun (areaHalfDiskInterior_open L).measurableSet
  intro p hp
  have h := weighted_vorticity_local (hB₁.differentiable one_ne_zero p)
    (hB₂.differentiable one_ne_zero p) (hq.differentiable one_ne_zero p)
    (hΩ.differentiable one_ne_zero p) (hχ.differentiable one_ne_zero _) (hdiv p hp) (hcons p hp)
    (hvort p hp)
  change (3 / 2 : ℝ) * w p + divergence (w * B₁) (w * B₂) p =
    χ (q p) * (2 * Ω p * source p)
  calc
    _ = 2 * χ (q p) * Ω p * source p := h
    _ = _ := by ring

end

end CriticalEuler.HalfDiskFlux

#print axioms CriticalEuler.HalfDiskFlux.pulled_divergence
#print axioms CriticalEuler.HalfDiskFlux.pulled_halfDisk_flux
#print axioms CriticalEuler.HalfDiskFlux.curvedFlux_nonneg
#print axioms CriticalEuler.HalfDiskFlux.integral_areaHalfDisk_eq_pullback
#print axioms CriticalEuler.HalfDiskFlux.halfDisk_flux
#print axioms CriticalEuler.HalfDiskFlux.areaHalfDisk_boundary_null
#print axioms CriticalEuler.HalfDiskFlux.areaHalfDisk_restrict_eq_interior
#print axioms CriticalEuler.HalfDiskFlux.curvedFlux_nonneg_open
#print axioms CriticalEuler.HalfDiskFlux.halfDisk_weighted_vorticity_identity
