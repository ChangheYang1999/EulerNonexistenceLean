import SourceGain
import PhaseDivergence

/-! Local area normalization from the actual integrated density in the slow-center chart. -/

open Set Filter MeasureTheory Module
open scoped ContDiff Topology Interval

namespace CriticalEuler.PhaseAreaNormalization

open RectangleNorms AnalyticClosure SourceGain
open EulerNonexistence.NormalAverage (normalMean)

private theorem det_entries (L : Plane →L[ℝ] Plane) :
    L.det = (L (1,0)).1 * (L (0,1)).2 - (L (0,1)).1 * (L (1,0)).2 := by
  rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix (Basis.finTwoProd ℝ), Matrix.det_fin_two]
  simp [LinearMap.toMatrix_apply, Basis.coe_finTwoProd_repr]

/-- The actual new normal coordinate is the integral of the old area density from the center. -/
noncomputable def integratedAreaCoordinate (density : Scalar) (p : Plane) : ℝ :=
  ∫ ρ in (0 : ℝ)..p.1, density (ρ,p.2)

private theorem areaCoordinate_eq_mean (density : Scalar) :
    integratedAreaCoordinate density = fun p => p.1 * normalMean 0 density p := by
  funext p
  simpa [integratedAreaCoordinate, normalMean, smul_eq_mul] using
    (intervalIntegral.smul_integral_comp_mul_right (a := (0 : ℝ)) (b := 1)
      (f := fun ρ => density (ρ,p.2)) p.1).symm

/-- The actual change of coordinates is C², with determinant the prescribed area density. -/
theorem integrated_area_coordinate_det {b₀ left right σ : ℝ} (hσ : 0 < σ)
    {density : Scalar} (hd : ClassicalH2 (-b₀,left) (b₀,right) density)
    {p : Plane} (hp : p ∈ slab (-b₀,left) (b₀,right) σ) :
    let X := fun q : Plane => (integratedAreaCoordinate density q, q.2)
    ContDiffAt ℝ 2 X p ∧ (fderiv ℝ X p).det = density p := by
  intro X
  have hM := normalMean_classicalH2_at_inset hσ hd 0 p hp
  have hΦ : ContDiffAt ℝ 2 (integratedAreaCoordinate density) p := by
    rw [areaCoordinate_eq_mean]
    exact contDiffAt_fst.mul hM
  have hp₀ := slab_subset hσ.le hp
  have hw : 0 ≤ b₀ := by linarith [hp₀.1.1,hp₀.2.1]
  have hSegment : uIcc (0 : ℝ) p.1 ⊆ Icc (-b₀) b₀ :=
    uIcc_subset_Icc ⟨by linarith, hw⟩ ⟨hp₀.1.1,hp₀.2.1⟩
  have hsnd : Continuous (fun ρ : ℝ => (ρ,p.2)) := continuous_id.prodMk continuous_const
  have hline : ContinuousOn (fun ρ : ℝ => density (ρ,p.2)) (uIcc (0 : ℝ) p.1) := by
    intro ρ hρ
    exact ((hd (ρ,p.2) ⟨⟨(hSegment hρ).1,hp₀.1.2⟩,⟨(hSegment hρ).2,hp₀.2.2⟩⟩).continuousAt.comp_of_eq
      (hsnd.continuousAt (x := ρ)) rfl).continuousWithinAt
  have hΓ : ContinuousAt (fun ρ : ℝ => density (ρ,p.2)) p.1 :=
    (hd p hp₀).continuousAt.comp_of_eq (hsnd.continuousAt (x := p.1)) rfl
  have hΓMeas : StronglyMeasurableAtFilter (fun ρ : ℝ => density (ρ,p.2)) (𝓝 p.1) volume := by
    apply ContinuousAt.stronglyMeasurableAtFilter (s := Ioo (-b₀) b₀) isOpen_Ioo
    · intro ρ hρ
      exact (hd (ρ,p.2) ⟨⟨hρ.1.le,hp₀.1.2⟩,⟨hρ.2.le,hp₀.2.2⟩⟩).continuousAt.comp_of_eq
        (hsnd.continuousAt (x := ρ)) rfl
    · have hl : -b₀ + σ ≤ p.1 := hp.1.1
      have hr : p.1 ≤ b₀ - σ := hp.2.1
      exact ⟨by linarith,by linarith⟩
  have hDerivative : HasDerivAt (fun ρ : ℝ => integratedAreaCoordinate density (ρ,p.2)) (density p) p.1 :=
    intervalIntegral.integral_hasDerivAt_right hline.intervalIntegrable hΓMeas hΓ
  have hFirst : first (integratedAreaCoordinate density) p = density p :=
    (hasDerivAt_first (hΦ.differentiableAt (by norm_num))).unique hDerivative
  refine ⟨hΦ.prodMk contDiffAt_snd, ?_⟩
  have hDX : fderiv ℝ X p =
      (fderiv ℝ (integratedAreaCoordinate density) p).prod (ContinuousLinearMap.snd ℝ ℝ ℝ) :=
    ((hΦ.differentiableAt (by norm_num)).hasFDerivAt.prodMk hasFDerivAt_snd).fderiv
  rw [hDX, det_entries]
  change first (integratedAreaCoordinate density) p * 1 -
    fderiv ℝ (integratedAreaCoordinate density) p (0,1) * 0 = _
  simp [hFirst]

/-- Invert the actual integrated-area map and compose with the old chart.
The normalized local chart has unit determinant at the corresponding point. -/
theorem local_area_normalized_chart {b₀ left right σ : ℝ} (hσ : 0 < σ)
    {Y : Plane → Plane} {p : Plane} (hp : p ∈ slab (-b₀,left) (b₀,right) σ)
    (hY : ∀ x ∈ Icc (-b₀,left) (b₀,right), ContDiffAt ℝ 3 Y x)
    (hpos : 0 < (fderiv ℝ Y p).det) :
    let X := fun q : Plane => (integratedAreaCoordinate (fun z => (fderiv ℝ Y z).det) q, q.2)
    ∃ e : OpenPartialHomeomorph Plane Plane,
      (e : Plane → Plane) = X ∧ p ∈ e.source ∧ e.symm (X p) = p ∧
      (fderiv ℝ (Y ∘ e.symm) (X p)).det = 1 := by
  intro X
  let density := fun q => (fderiv ℝ Y q).det
  have hd : ClassicalH2 (-b₀,left) (b₀,right) density := by
    intro x hx
    have hD (v : Plane) : ContDiffAt ℝ 2 (fun q => fderiv ℝ Y q v) x :=
      ((hY x hx).fderiv_right (by norm_num)).clm_apply contDiffAt_const
    simp only [density, det_entries]
    exact (((hD (1,0)).fst.mul (hD (0,1)).snd).sub
      ((hD (0,1)).fst.mul (hD (1,0)).snd))
  obtain ⟨hX₂,hXdet⟩ := integrated_area_coordinate_det hσ hd hp
  have hX : ContDiffAt ℝ 1 X p := hX₂.of_le (by norm_num)
  let L := fderiv ℝ X p
  have hLunit : IsUnit L.toLinearMap.det := by
    apply isUnit_iff_ne_zero.mpr
    change (fderiv ℝ X p).det ≠ 0
    rw [hXdet]
    exact hpos.ne'
  let A := (LinearMap.equivOfIsUnitDet hLunit).toContinuousLinearEquiv
  have hA : (A : Plane →L[ℝ] Plane) = L := by
    apply ContinuousLinearMap.ext
    intro x
    exact LinearMap.equivOfIsUnitDet_apply hLunit x
  have hAderiv : HasFDerivAt X (A : Plane →L[ℝ] Plane) p := by
    rw [hA]
    exact hX.differentiableAt_one.hasFDerivAt
  have hStrict := hX.hasStrictFDerivAt' hAderiv (by norm_num)
  let e := hStrict.toOpenPartialHomeomorph X
  have hinv : e.symm (X p) = p := hStrict.localInverse_apply_image
  refine ⟨e,rfl,hStrict.mem_toOpenPartialHomeomorph_source,hinv,?_⟩
  have hInvDeriv : HasFDerivAt e.symm (A.symm : Plane →L[ℝ] Plane) (X p) :=
    hStrict.to_localInverse.hasFDerivAt
  have hY' : HasFDerivAt Y (fderiv ℝ Y p) (e.symm (X p)) :=
    hinv.symm ▸ ((hY p (slab_subset hσ.le hp)).differentiableAt (by norm_num)).hasFDerivAt
  rw [(hY'.comp (X p) hInvDeriv).fderiv, ContinuousLinearMap.det]
  change LinearMap.det ((fderiv ℝ Y p).toLinearMap.comp
    (A.symm : Plane →L[ℝ] Plane).toLinearMap) = 1
  rw [LinearMap.det_comp]
  rw [← show LinearMap.det (A : Plane →L[ℝ] Plane).toLinearMap =
    LinearMap.det (fderiv ℝ Y p).toLinearMap from congrArg
      (fun F : Plane →L[ℝ] Plane => F.det) hA |>.trans hXdet, ← LinearMap.det_comp]
  have heq : (A : Plane →L[ℝ] Plane).toLinearMap.comp
      (A.symm : Plane →L[ℝ] Plane).toLinearMap = LinearMap.id := by ext <;> simp
  rw [heq, LinearMap.det_id]

end CriticalEuler.PhaseAreaNormalization

#print axioms CriticalEuler.PhaseAreaNormalization.integrated_area_coordinate_det
#print axioms CriticalEuler.PhaseAreaNormalization.local_area_normalized_chart
