import StationarySpectralDirections
import PhaseAreaNormalization
import SmoothActualVectorFlow

/-! Finite-order area normalization from the actual normal integral. -/

open Set Filter Function MeasureTheory Module
open scoped ContDiff Topology Interval

namespace CriticalEuler.FiniteAreaCoordinates

open EulerNonexistence.SmoothActualVectorFlow EulerNonexistence.SmoothPathSuperposition
open StationaryLinearization PhaseAreaNormalization

/-- Extend the germ of a finite C^n function by a genuine compact bump. -/
theorem finite_germ_extension {E V : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup V] [NormedSpace ℝ V]
    {n : ℕ} {f : E → V} {p : E} (h : ContDiffAt ℝ (n : ℕ) f p) :
    ∃ g : E → V, ContDiff ℝ (n : ℕ) g ∧ g =ᶠ[𝓝 p] f := by
  have hN := (contDiffWithinAt_iff_contDiffOn_nhds (by simp : (n : WithTop ENat) ≠ ∞)).mp
    (h.contDiffWithinAt (s := Set.univ))
  simp only [insert_eq_of_mem (mem_univ p),nhdsWithin_univ] at hN
  obtain ⟨V₀,hV₀,hf⟩ := hN
  obtain ⟨O,hOV,hO,hp⟩ := mem_nhds_iff.mp hV₀
  obtain ⟨χ,hχO,_,hχ,_,hχp⟩ := exists_contDiff_tsupport_subset (n := (⊤ : ENat)) (hO.mem_nhds hp)
  let η : E → ℝ := fun q => Real.smoothTransition (4*χ q-2)
  have hη : ContDiff ℝ ∞ η :=
    Real.smoothTransition.contDiff.comp ((contDiff_const.mul hχ).sub contDiff_const)
  let g := fun q => η q • f q
  have hηₙ : ContDiff ℝ (n : ℕ) η := hη.of_le (by exact_mod_cast (le_top : (n : ENat) ≤ ⊤))
  refine ⟨g,contDiff_iff_contDiffAt.mpr ?_,?_⟩
  · intro q
    by_cases hq : q ∈ O
    · exact hηₙ.contDiffAt.smul ((hf.mono hOV).contDiffAt (hO.mem_nhds hq))
    · have hχn : ∀ᶠ x in 𝓝 q, x ∉ tsupport χ :=
        (isClosed_tsupport χ).isOpen_compl.mem_nhds (fun hq' => hq (hχO hq'))
      apply (contDiffAt_const : ContDiffAt ℝ (n : ℕ) (fun _ : E => (0 : V)) q).congr_of_eventuallyEq
      filter_upwards [hχn] with x hx
      have hx₀ : χ x = 0 := image_eq_zero_of_notMem_tsupport hx
      simp [g,η,hx₀,Real.smoothTransition.zero_of_nonpos]
  · have hNear : ∀ᶠ q in 𝓝 p, (3/4 : ℝ) < χ q := by
      exact (isOpen_lt continuous_const hχ.continuous).mem_nhds (by dsimp; rw [hχp]; norm_num)
    filter_upwards [hNear] with q hq
    have hArg : 1 ≤ 4*χ q-2 := by linarith
    simp [g,η,Real.smoothTransition.one_of_one_le hArg]

private abbrev UnitI := Icc (0 : ℝ) 1

private def radialSegmentValue (p : Plane) : C(UnitI,Plane) :=
  ⟨fun s => (s.1*p.1,p.2),
    (continuous_subtypeVal.mul continuous_const).prodMk continuous_const⟩

private noncomputable def radialSegment : Plane →L[ℝ] C(UnitI,Plane) :=
  (show Plane →ₗ[ℝ] C(UnitI,Plane) from {
    toFun := radialSegmentValue
    map_add' := fun p q => by ext s <;> simp [radialSegmentValue,mul_add]
    map_smul' := fun c p => by
      ext s <;> simp [radialSegmentValue,Prod.smul_def,smul_eq_mul,mul_left_comm]
  }).mkContinuous 1 (fun (p : Plane) => by
    rw [one_mul]
    change ‖radialSegmentValue p‖ ≤ ‖p‖
    apply (ContinuousMap.norm_le _ (norm_nonneg p)).mpr
    intro s
    have h : ‖(s : ℝ)‖ ≤ 1 := by rw [Real.norm_eq_abs,abs_of_nonneg s.2.1]; exact s.2.2
    change ‖((s : ℝ)*p.1,p.2)‖ ≤ ‖p‖
    rw [Prod.norm_def,norm_mul]
    exact max_le ((mul_le_of_le_one_left (norm_nonneg _) h).trans (norm_fst_le p)) (norm_snd_le p))

/-- An average along the straight normal segment has the full prescribed
finite order, as a composition in the compact continuous path space. -/
theorem normal_segment_average_contDiff {n : ℕ} {d : Scalar} (hd : ContDiff ℝ (n : ℕ) d) :
    ContDiff ℝ (n : ℕ) (fun p : Plane => ∫ u : ℝ in 0..1, d (u*p.1,p.2)) := by
  let d' : C(Plane,ℝ) := ⟨d,hd.continuous⟩
  let Λ := fun p => d'.comp (radialSegment p)
  let h₁ : (0 : ℝ) ≤ 1 := zero_le_one
  let t₁ : UnitI := ⟨1, h₁, le_rfl⟩
  let EL := (ContinuousMap.evalCLM (R := ℝ) (M := ℝ) t₁) ∘L (integratePath (R := ℝ) h₁)
  have hΛ : ContDiff ℝ (n : ℕ) Λ := (contDiff_postcomp (g := d') hd).comp radialSegment.contDiff
  have hI : ∀ p, EL (Λ p) = ∫ u : ℝ in 0..1, d (u*p.1,p.2) := by
    intro p
    change integratePath h₁ (Λ p) t₁ = _
    rw [integratePath_apply]
    apply intervalIntegral.integral_congr
    intro u hu
    rw [uIcc_of_le h₁] at hu
    unfold extendPath
    rw [projIcc_of_mem h₁ hu]
    rfl
  have hEq : (fun p : Plane => ∫ u : ℝ in 0..1, d (u*p.1,p.2)) = EL ∘ Λ :=
    funext fun p => (hI p).symm
  rw [hEq]
  exact EL.contDiff.comp hΛ

/-- The coordinate obtained by integrating the density is C^n and its
determinant is exactly that density. -/
theorem integrated_area_coordinate_finite {n : ℕ} (hn : 1 ≤ n)
    {d : Scalar} (hd : ContDiff ℝ (n : ℕ) d) :
    let F := fun q : Plane => (integratedAreaCoordinate d q,q.2)
    ContDiff ℝ (n : ℕ) F ∧ ∀ p, (fderiv ℝ F p).det = d p := by
  intro F
  have hX : integratedAreaCoordinate d = fun p => p.1 * ∫ u : ℝ in 0..1, d (u*p.1,p.2) := by
    funext p
    simp only [integratedAreaCoordinate]
    simpa [smul_eq_mul] using
      (intervalIntegral.smul_integral_comp_mul_right (a := (0 : ℝ)) (b := 1)
        (f := fun ρ => d (ρ,p.2)) p.1).symm
  have hSmooth : ContDiff ℝ (n : ℕ) (integratedAreaCoordinate d) := by
    rw [hX]
    exact contDiff_fst.mul (normal_segment_average_contDiff hd)
  refine ⟨hSmooth.prodMk contDiff_snd,fun p => ?_⟩
  have hd₁ : DifferentiableAt ℝ (integratedAreaCoordinate d) p :=
    hSmooth.differentiable (by exact_mod_cast Nat.ne_zero_of_lt hn) p
  have hD := (hd₁.hasFDerivAt.prodMk (hasFDerivAt_snd (𝕜 := ℝ) (p := p))).fderiv
  have hLine : Continuous (fun v : ℝ => d (v,p.2)) :=
    hd.continuous.comp (continuous_id.prodMk continuous_const)
  have hIntegral : HasDerivAt (fun v : ℝ => integratedAreaCoordinate d (v,p.2)) (d p) p.1 :=
    hLine.integral_hasStrictDerivAt 0 p.1 |>.hasDerivAt
  have hRow := (hasDerivAt_first hd₁).unique hIntegral
  change (fderiv ℝ (fun q : Plane => (integratedAreaCoordinate d q,q.2)) p).det = _
  rw [hD,planar_det_entries]
  change first (integratedAreaCoordinate d) p * 1 - fderiv ℝ (integratedAreaCoordinate d) p (0,1) * 0 = _
  simp [hRow]

private noncomputable def equivOfDetNeZero (L : Plane →L[ℝ] Plane) (h : L.det ≠ 0) :
    Plane ≃L[ℝ] Plane :=
  (LinearMap.equivOfIsUnitDet (f := L.toLinearMap) (isUnit_iff_ne_zero.mpr h)).toContinuousLinearEquiv

private theorem equivOfDetNeZero_coe (L : Plane →L[ℝ] Plane) (h : L.det ≠ 0) :
    (equivOfDetNeZero L h : Plane →L[ℝ] Plane) = L := by
  apply ContinuousLinearMap.ext
  intro x
  exact LinearMap.equivOfIsUnitDet_apply _ x

/-- Starting with the actual unnormalized physical chart, obtain its
center-preserving finite-order area normalization on an open neighborhood.
The second coordinate is preserved by the normalization. -/
theorem finite_area_normalized_chart {n : ℕ} (hn : 1 ≤ n)
    {Y : Plane → Plane} {p : Plane} (hp : p.1 = 0)
    (hY : ContDiffAt ℝ ((n+1 : ℕ) : WithTop ENat) Y p)
    (hDet : (fderiv ℝ Y p).det ≠ 0) :
    ∃ d : Scalar, ∃ e : OpenPartialHomeomorph Plane Plane, ∃ U : Set Plane,
      IsOpen U ∧ p ∈ U ∧ U ⊆ e.target ∧ ContDiff ℝ (n : ℕ) d ∧
      (e : Plane → Plane) = (fun q => (integratedAreaCoordinate d q,q.2)) ∧
      (∀ q ∈ U, (e.symm q).2 = q.2 ∧ (q.1 = 0 → e.symm q = q)) ∧
      ∀ q ∈ U, ContDiffAt ℝ (n : ℕ) (Y ∘ e.symm) q ∧
        (fderiv ℝ (Y ∘ e.symm) q).det = 1 ∧ ContDiffAt ℝ (n : ℕ) e.symm q ∧
        (fderiv ℝ e.symm q).comp (fderiv ℝ (e : Plane → Plane) (e.symm q)) =
          ContinuousLinearMap.id ℝ Plane := by
  let d₀ : Scalar := fun q => (fderiv ℝ Y q).det
  have hD := hY.fderiv_right (m := (n : WithTop ENat)) (by exact_mod_cast le_rfl)
  have hRow (v : Plane) : ContDiffAt ℝ (n : ℕ) (fun q => fderiv ℝ Y q v) p :=
    hD.clm_apply contDiffAt_const
  have hd₀ : ContDiffAt ℝ (n : ℕ) d₀ p := by
    simp only [d₀,planar_det_entries]
    exact ((hRow (1,0)).fst.mul (hRow (0,1)).snd).sub ((hRow (0,1)).fst.mul (hRow (1,0)).snd)
  obtain ⟨d,hd,hdEq⟩ := finite_germ_extension hd₀
  let F := fun q : Plane => (integratedAreaCoordinate d q,q.2)
  obtain ⟨hF,hFD⟩ := integrated_area_coordinate_finite hn hd
  have hpF : F p = p := by ext <;> simp [F,integratedAreaCoordinate,hp]
  have hNp : (fderiv ℝ F p).det ≠ 0 := by rw [hFD,hdEq.eq_of_nhds]; exact hDet
  have hn0 : (n : WithTop ENat) ≠ 0 := by exact_mod_cast Nat.ne_zero_of_lt hn
  let A := equivOfDetNeZero (fderiv ℝ F p) hNp
  have hFDA : HasFDerivAt F (A : Plane →L[ℝ] Plane) p := by
    rw [equivOfDetNeZero_coe]
    exact (hF.differentiable hn0 p).hasFDerivAt
  let e := hF.contDiffAt.toOpenPartialHomeomorph F hFDA hn0
  have hpS : p ∈ e.source := hF.contDiffAt.mem_toOpenPartialHomeomorph_source hFDA hn0
  have hpT : p ∈ e.target := hpF ▸ e.map_source hpS
  have hpInv : e.symm p = p := by simpa only [show e p = F p from rfl,hpF] using e.left_inv hpS
  have heC : ContinuousAt e.symm p :=
    (e.continuousOn_invFun p hpT).continuousAt (e.open_target.mem_nhds hpT)
  have hDpos : ∀ᶠ q in 𝓝 p, d q ≠ 0 := by
    have h0 : d p ≠ 0 := by rw [hdEq.eq_of_nhds]; exact hDet
    change d ⁻¹' ({0}ᶜ : Set ℝ) ∈ 𝓝 p
    exact hd.continuous.continuousAt.preimage_mem_nhds (isOpen_compl_singleton.mem_nhds (by simpa using h0))
  have hYN : ∀ᶠ q in 𝓝 p, ContDiffAt ℝ ((n+1 : ℕ) : WithTop ENat) Y q := by
    have h := (hY.contDiffWithinAt (s := univ)).eventually (by simp)
    simpa only [insert_eq_of_mem (mem_univ p),nhdsWithin_univ,contDiffWithinAt_univ] using h
  have hPull : ∀ᶠ q in 𝓝 p, e.symm q ∈ {x | d x ≠ 0 ∧ d x = d₀ x ∧
      ContDiffAt ℝ ((n+1 : ℕ) : WithTop ENat) Y x} := by
    apply heC
    rw [hpInv]
    filter_upwards [hDpos,hdEq,hYN] with q hq he hy
    exact ⟨hq,he,hy⟩
  have hUset : e.target ∩ (e.source ∩ (e.symm ⁻¹'
      {x | d x ≠ 0 ∧ d x = d₀ x ∧ ContDiffAt ℝ ((n+1 : ℕ) : WithTop ENat) Y x})) ∈ 𝓝 p :=
    inter_mem (e.open_target.mem_nhds hpT) (inter_mem (e.open_source.mem_nhds hpS) hPull)
  obtain ⟨U,hUs,hU,hpU⟩ := mem_nhds_iff.mp hUset
  refine ⟨d,e,U,hU,hpU,fun q hq => (hUs hq).1,hd,rfl,?_,?_⟩
  · intro q hq
    have hs := hUs hq
    have he : F (e.symm q) = q := e.right_inv hs.1
    have hsnd : (F (e.symm q)).2 = q.2 := congrArg Prod.snd he
    refine ⟨hsnd,fun hz => ?_⟩
    have hFq : F q = q := by ext <;> simp [F,integratedAreaCoordinate,hz]
    change e.symm q = q
    simpa only [show e q = F q from rfl,hFq] using e.left_inv hs.2.1
  · intro q hq
    have hs := hUs hq
    let x := e.symm q
    have hGood : d x ≠ 0 ∧ d x = d₀ x ∧ ContDiffAt ℝ ((n+1 : ℕ) : WithTop ENat) Y x := hs.2.2
    have hDFne : (fderiv ℝ F x).det ≠ 0 := (hFD x).symm ▸ hGood.1
    let L := equivOfDetNeZero (fderiv ℝ F x) hDFne
    have hCL : (L : Plane →L[ℝ] Plane) = fderiv ℝ F x := equivOfDetNeZero_coe _ _
    have hDf : HasFDerivAt e (L : Plane →L[ℝ] Plane) x := by
      rw [hCL]
      exact (hF.differentiable hn0 x).hasFDerivAt
    have hInvD := e.hasFDerivAt_symm hs.1 hDf
    have hInv := e.contDiffAt_symm hs.1 hDf hF.contDiffAt
    have hYₙ : ContDiffAt ℝ (n : ℕ) Y x := hGood.2.2.of_le (by exact_mod_cast Nat.le_succ n)
    refine ⟨hYₙ.comp q hInv,?_,hInv,?_⟩
    swap
    · rw [hInvD.fderiv,hDf.fderiv]
      apply ContinuousLinearMap.ext
      intro v
      exact L.symm_apply_apply v
    have hChain := ((hYₙ.differentiableAt hn0).hasFDerivAt.comp q hInvD).fderiv
    rw [hChain,ContinuousLinearMap.det]
    change LinearMap.det ((fderiv ℝ Y x).toLinearMap.comp
      (L.symm : Plane →L[ℝ] Plane).toLinearMap) = 1
    rw [LinearMap.det_comp]
    have hDetEq : (fderiv ℝ Y x).toLinearMap.det = (L : Plane →L[ℝ] Plane).toLinearMap.det := by
      rw [hCL]
      exact hGood.2.1.symm.trans (hFD x).symm
    rw [hDetEq,← LinearMap.det_comp]
    have hLId : (L : Plane →L[ℝ] Plane).toLinearMap.comp
        (L.symm : Plane →L[ℝ] Plane).toLinearMap = LinearMap.id := by ext <;> simp
    rw [hLId,LinearMap.det_id]

end CriticalEuler.FiniteAreaCoordinates

