import Mathlib
import CapGeometry

/-! The smooth planar real-valued case of Sard's theorem used in selecting regular levels. -/

open Set Filter MeasureTheory Metric
open scoped Topology ENNReal NNReal

namespace CriticalEuler.PlanarSard

set_option maxSynthPendingDepth 8
set_option synthInstance.maxSize 1024

abbrev Plane := ℝ × ℝ

private theorem measure_image_eq_zero_of_locally
    {f : Plane → ℝ} {s : Set Plane}
    (h : ∀ x ∈ s, ∃ u ∈ 𝓝 x, (volume : Measure ℝ) (f '' (s ∩ u)) = 0) :
    (volume : Measure ℝ) (f '' s) = 0 := by
  classical
  have hl (x : s) : ∃ u : Set Plane, IsOpen u ∧ (x : Plane) ∈ u ∧
      (volume : Measure ℝ) (f '' (s ∩ u)) = 0 := by
    obtain ⟨u, hu, hnull⟩ := h x x.2
    exact ⟨interior u, isOpen_interior, mem_interior_iff_mem_nhds.mpr hu,
      measure_mono_null (image_mono (inter_subset_inter_right _ interior_subset)) hnull⟩
  choose U hUo hUmem hUzero using hl
  have hsU : s ⊆ ⋃ x : s, U x := fun x hx ↦ mem_iUnion.mpr ⟨⟨x, hx⟩, hUmem ⟨x, hx⟩⟩
  obtain ⟨count, hc, hcover⟩ :=
    (HereditarilyLindelofSpace.isLindelof s).elim_countable_subcover U hUo hsU
  have hnull : (volume : Measure ℝ) (⋃ x ∈ count, f '' (s ∩ U x)) = 0 :=
    (measure_biUnion_null_iff hc).mpr fun x _ ↦ hUzero x
  apply measure_mono_null _ hnull
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨i, hi⟩ := mem_iUnion.mp (hcover hx)
  obtain ⟨hi', hix⟩ := mem_iUnion.mp hi
  exact mem_iUnion.mpr ⟨i, mem_iUnion.mpr ⟨hi', ⟨x, ⟨hx, hix⟩, rfl⟩⟩⟩

/-- Vanishing first and second derivatives at the left endpoint and a uniform third derivative
bound on a convex set give a cubic oscillation estimate. -/
private theorem cubic_oscillation
    {f : Plane → ℝ} {s : Set Plane} (hs : Convex ℝ s)
    (h₁ : ∀ x ∈ s, DifferentiableAt ℝ f x)
    (h₂ : ∀ x ∈ s, DifferentiableAt ℝ (fderiv ℝ f) x)
    (h₃ : ∀ x ∈ s, DifferentiableAt ℝ (fderiv ℝ (fderiv ℝ f)) x)
    {C : ℝ} (hC : ∀ x ∈ s, ‖fderiv ℝ (fderiv ℝ (fderiv ℝ f)) x‖ ≤ C)
    {x y : Plane} (hx : x ∈ s) (hy : y ∈ s)
    (hz₁ : fderiv ℝ f x = 0) (hz₂ : fderiv ℝ (fderiv ℝ f) x = 0) :
    ‖f y - f x‖ ≤ C * ‖y - x‖ ^ 3 := by
  let d := ‖y - x‖
  let S := s ∩ closedBall x d
  have hS : Convex ℝ S := hs.inter (convex_closedBall x d)
  have hxd : x ∈ S := ⟨hx, mem_closedBall_self (norm_nonneg _)⟩
  have hyd : y ∈ S := ⟨hy, le_of_eq (dist_eq_norm y x)⟩
  have hC₀ : 0 ≤ C := (norm_nonneg _).trans (hC x hx)
  have hbound₂ (z : Plane) (hz : z ∈ S) : ‖fderiv ℝ (fderiv ℝ f) z‖ ≤ C * d := by
    have hb := hS.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (s := S) (f := fderiv ℝ (fderiv ℝ f))
      (fun p hp ↦ h₃ p hp.1) (fun p hp ↦ hC p hp.1) hxd hz
    rw [hz₂, sub_zero] at hb
    exact hb.trans (mul_le_mul_of_nonneg_left (by simpa [dist_eq_norm] using hz.2) hC₀)
  have hbound₁ (z : Plane) (hz : z ∈ S) : ‖fderiv ℝ f z‖ ≤ (C * d) * d := by
    have hb := hS.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (s := S) (f := fderiv ℝ f)
      (fun p hp ↦ h₂ p hp.1) hbound₂ hxd hz
    rw [hz₁, sub_zero] at hb
    exact hb.trans
      (mul_le_mul_of_nonneg_left (by simpa [dist_eq_norm] using hz.2) (mul_nonneg hC₀ (norm_nonneg _)))
  have hb := hS.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (s := S)
    (fun p hp ↦ h₁ p hp.1) hbound₁ hxd hyd
  convert hb using 1
  dsimp [d]
  ring

/-- The image of the critical points where the Hessian vanishes is Lebesgue-null. The cubic
modulus means the image's 1-dimensional Hausdorff measure is controlled by 3-dimensional
Hausdorff measure of a planar set. -/
theorem measure_flat_critical_values
    {f : Plane → ℝ} {U : Set Plane} (hU : IsOpen U) (hf : ContDiffOn ℝ 3 f U) :
    (volume : Measure ℝ)
      (f '' {x ∈ U | fderiv ℝ f x = 0 ∧ fderiv ℝ (fderiv ℝ f) x = 0}) = 0 := by
  let F := {x ∈ U | fderiv ℝ f x = 0 ∧ fderiv ℝ (fderiv ℝ f) x = 0}
  apply measure_image_eq_zero_of_locally
  intro x hx
  obtain ⟨r, hr, hR⟩ := Metric.mem_nhds_iff.mp (hU.mem_nhds hx.1)
  let B := closedBall x (r / 2)
  have hB : B ⊆ U := by
    intro y hy
    change dist y x ≤ r / 2 at hy
    apply hR
    change dist y x < r
    linarith
  have hB₀ : B ∈ 𝓝 x := closedBall_mem_nhds x (by positivity)
  refine ⟨B, hB₀, ?_⟩
  have hf₁ : ContDiffOn ℝ 2 (fderiv ℝ f) U :=
    hf.fderiv_of_isOpen hU (by norm_num)
  have hf₂ : ContDiffOn ℝ 1 (fderiv ℝ (fderiv ℝ f)) U :=
    hf₁.fderiv_of_isOpen hU (by norm_num)
  have hnorm : ContinuousOn (fun p ↦ ‖fderiv ℝ (fderiv ℝ (fderiv ℝ f)) p‖) B :=
    ((hf₂.continuousOn_fderiv_of_isOpen hU (by simp)).mono hB).norm
  obtain ⟨k, hk⟩ := (isCompact_closedBall x (r / 2)).bddAbove_image hnorm
  let C : ℝ≥0 := ⟨max k 0, le_max_right _ _⟩
  have hC (y : Plane) (hy : y ∈ B) : ‖fderiv ℝ (fderiv ℝ (fderiv ℝ f)) y‖ ≤ C :=
    (hk (mem_image_of_mem _ hy)).trans (le_max_left _ _)
  have hlocal : HolderOnWith C 3 f (F ∩ B) := by
    intro p hp q hq
    have h := cubic_oscillation (convex_closedBall x (r / 2))
      (fun z hz ↦ (hf.contDiffAt (hU.mem_nhds (hB hz))).differentiableAt (by simp))
      (fun z hz ↦ (hf₁.contDiffAt (hU.mem_nhds (hB hz))).differentiableAt (by simp))
      (fun z hz ↦ (hf₂.contDiffAt (hU.mem_nhds (hB hz))).differentiableAt (by simp))
      hC hp.2 hq.2 hp.1.2.1 hp.1.2.2
    rw [edist_dist, edist_dist, dist_comm (f p) (f q), dist_comm p q]
    rw [dist_eq_norm, dist_eq_norm]
    norm_num only [NNReal.coe_ofNat, ENNReal.rpow_ofNat]
    rw [← ENNReal.ofReal_pow (norm_nonneg (q - p)), ← ENNReal.ofReal_coe_nnreal]
    have hCnonneg : (0 : ℝ) ≤ (C : ℝ) := C.2
    simpa only [ENNReal.ofReal_mul hCnonneg] using ENNReal.ofReal_le_ofReal h
  have hzero : (μH[3] : Measure Plane) = 0 := by
    apply Real.hausdorffMeasure_of_finrank_lt
    rw [Module.finrank_prod]
    norm_num
  have himage := hlocal.hausdorffMeasure_image_le (by norm_num : (0 : ℝ≥0) < 3)
    (d := 1) (by norm_num)
  norm_num only [NNReal.coe_ofNat, mul_one, ENNReal.rpow_one] at himage
  rw [hausdorffMeasure_real, hzero, FunLike.coe_zero, Pi.zero_apply, mul_zero] at himage
  exact le_antisymm himage zero_le

private theorem vertical_derivative_invertible (g : Plane → ℝ) (p : Plane)
    (h : fderiv ℝ g p (0, 1) ≠ 0) :
    ((fderiv ℝ g p) ∘L ContinuousLinearMap.inr ℝ ℝ ℝ).IsInvertible := by
  let A := (fderiv ℝ g p) ∘L ContinuousLinearMap.inr ℝ ℝ ℝ
  have hA : A 1 ≠ 0 := h
  let e := ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 (A 1) hA)
  have he : (e : ℝ →L[ℝ] ℝ) = A := by
    apply ContinuousLinearMap.ext_ring
    simp [e, ContinuousLinearEquiv.unitsEquivAut_apply]
  change A.IsInvertible
  rw [← he]
  exact ContinuousLinearMap.isInvertible_equiv

private theorem measure_critical_image_locally_of_vertical
    {f g : Plane → ℝ} {s : Set Plane} {p : Plane} (hp : p ∈ s)
    (hF : ∀ x ∈ s, HasFDerivAt f (0 : Plane →L[ℝ] ℝ) x) (hG : ∀ x ∈ s, g x = 0)
    (hreg : ContDiffAt ℝ 1 g p) (hdir : fderiv ℝ g p (0, 1) ≠ 0) :
    ∃ u ∈ 𝓝 p, (volume : Measure ℝ) (f '' (s ∩ u)) = 0 := by
  have hI := vertical_derivative_invertible g p hdir
  let ψ := hreg.implicitFunction (by simp) hI
  have hψ : ContDiffAt ℝ 1 ψ p.1 :=
    hreg.contDiffAt_implicitFunction (by simp) hI
  have hgraph := hreg.eventually_apply_eq_iff_implicitFunction (by simp) hI
  have hregular : ∀ᶠ x : Plane in 𝓝 p, ContDiffAt ℝ 1 ψ x.1 :=
    continuousAt_fst.eventually (hψ.eventually (by simp))
  let V := {x : Plane | (g x = g p ↔ ψ x.1 = x.2) ∧ ContDiffAt ℝ 1 ψ x.1}
  have hV : V ∈ 𝓝 p := hgraph.and hregular
  let T := Prod.fst '' (s ∩ V)
  let φ := fun t : ℝ ↦ f (t, ψ t)
  have hflat : ∀ t ∈ T, HasDerivAt φ 0 t := by
    rintro _ ⟨x, hx, rfl⟩
    have heq := hx.2.1.mp ((hG x hx.1).trans (hG p hp).symm)
    have hd : DifferentiableAt ℝ (fun t : ℝ ↦ (t, ψ t)) x.1 :=
      differentiableAt_id.prodMk (hx.2.2.differentiableAt (by simp))
    have hfx : HasFDerivAt f (0 : Plane →L[ℝ] ℝ) (x.1, ψ x.1) := by
      rw [heq]
      exact hF x hx.1
    have hh := (hfx.comp x.1 hd.hasFDerivAt).hasDerivAt
    simpa only [φ, Function.comp_def, ContinuousLinearMap.zero_comp,
      show (0 : ℝ →L[ℝ] ℝ) 1 = 0 from rfl] using hh
  refine ⟨V, hV, measure_mono_null ?_ (CapGeometry.measure_image_of_zero_derivative φ T hflat)⟩
  rintro _ ⟨x, hx, rfl⟩
  have heq := hx.2.1.mp ((hG x hx.1).trans (hG p hp).symm)
  exact ⟨x.1, mem_image_of_mem _ hx, by dsimp [φ]; rw [heq]⟩

private theorem measure_critical_image_locally_of_horizontal
    {f g : Plane → ℝ} {s : Set Plane} {p : Plane} (hp : p ∈ s)
    (hF : ∀ x ∈ s, HasFDerivAt f (0 : Plane →L[ℝ] ℝ) x) (hG : ∀ x ∈ s, g x = 0)
    (hreg : ContDiffAt ℝ 1 g p) (hdir : fderiv ℝ g p (1, 0) ≠ 0) :
    ∃ u ∈ 𝓝 p, (volume : Measure ℝ) (f '' (s ∩ u)) = 0 := by
  let e := ContinuousLinearEquiv.prodComm ℝ ℝ ℝ
  let S := e ⁻¹' s
  let F := f ∘ e
  let G := g ∘ e
  have hP : e p.swap = p := by cases p; rfl
  have hPi : p.swap ∈ S := by
    change e p.swap ∈ s
    rwa [hP]
  have hF' (x : Plane) (hx : x ∈ S) : HasFDerivAt F (0 : Plane →L[ℝ] ℝ) x := by
    simpa only [ContinuousLinearMap.zero_comp] using
      (hF (e x) hx).comp x e.hasFDerivAt
  have hG' (x : Plane) (hx : x ∈ S) : G x = 0 := hG (e x) hx
  have hg0 : ContDiffAt ℝ 1 g (e p.swap) := by rwa [hP]
  have hg' : ContDiffAt ℝ 1 G p.swap := hg0.comp _ e.contDiff.contDiffAt
  have hDer : fderiv ℝ G p.swap (0, 1) = fderiv ℝ g p (1, 0) := by
    have hh := ((hg0.differentiableAt (by simp)).hasFDerivAt.comp p.swap e.hasFDerivAt).fderiv
    change fderiv ℝ G p.swap = _ at hh
    rw [hh, ContinuousLinearMap.comp_apply, hP]
    rfl
  obtain ⟨V, hV, hnull⟩ :=
    measure_critical_image_locally_of_vertical hPi hF' hG' hg' (hDer ▸ hdir)
  have hVp : p.swap = e p := rfl
  refine ⟨e ⁻¹' V, e.continuous.continuousAt.preimage_mem_nhds (hVp ▸ hV), ?_⟩
  apply measure_mono_null _ hnull
  rintro _ ⟨x, hx, rfl⟩
  refine ⟨e x, ⟨?_, hx.2⟩, ?_⟩
  · change e (e x) ∈ s
    exact hx.1
  · rfl

private theorem linear_map_vanish_of_axes
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {L : Plane →L[ℝ] E}
    (hx : L (1, 0) = 0) (hy : L (0, 1) = 0) : L = 0 := by
  apply ContinuousLinearMap.ext
  intro p
  change L p = 0
  have h : p = p.1 • ((1, 0) : Plane) + p.2 • ((0, 1) : Plane) := by
    apply Prod.ext <;> simp
  conv_lhs => rw [h]
  rw [map_add, map_smul, map_smul, hx, hy, smul_zero, smul_zero, add_zero]

/-- The nonflat critical points lie locally on a regular zero set of a directional derivative.
The restriction to that implicit curve has derivative zero at the critical points. -/
theorem measure_nonflat_critical_values
    {f : Plane → ℝ} {U : Set Plane} (hU : IsOpen U) (hf : ContDiffOn ℝ 2 f U) :
    (volume : Measure ℝ)
      (f '' {x ∈ U | fderiv ℝ f x = 0 ∧ fderiv ℝ (fderiv ℝ f) x ≠ 0}) = 0 := by
  let S := {x ∈ U | fderiv ℝ f x = 0 ∧ fderiv ℝ (fderiv ℝ f) x ≠ 0}
  have hf₁ : ContDiffOn ℝ 1 (fderiv ℝ f) U := hf.fderiv_of_isOpen hU (by norm_num)
  apply measure_image_eq_zero_of_locally
  intro p hp
  have hF (x : Plane) (hx : x ∈ S) : HasFDerivAt f (0 : Plane →L[ℝ] ℝ) x := by
    rw [← hx.2.1]
    exact ((hf.contDiffAt (hU.mem_nhds hx.1)).differentiableAt (by simp)).hasFDerivAt
  let L := fderiv ℝ (fderiv ℝ f) p
  have haxis : L (0, 1) ≠ 0 ∨ L (1, 0) ≠ 0 := by
    by_contra! h
    exact hp.2.2 (linear_map_vanish_of_axes h.2 h.1)
  have haux (a : Plane) (ha : L a ≠ 0) :
      ∃ g : Plane → ℝ, ContDiffAt ℝ 1 g p ∧ (∀ x ∈ S, g x = 0) ∧ fderiv ℝ g p a ≠ 0 := by
    have ⟨v, hv⟩ : ∃ v : Plane, L a v ≠ 0 := by
      by_contra! h
      apply ha
      apply ContinuousLinearMap.ext
      intro z
      exact h z
    let g := fun x ↦ fderiv ℝ f x v
    have hg : ContDiffAt ℝ 1 g p :=
      ((hf₁.clm_apply contDiffOn_const).contDiffAt (hU.mem_nhds hp.1))
    have hder : fderiv ℝ g p a = L a v := by
      unfold g
      rw [fderiv_clm_apply ((hf₁.contDiffAt (hU.mem_nhds hp.1)).differentiableAt (by simp))
        (differentiableAt_const v)]
      simp [L]
    refine ⟨g, hg, fun x hx ↦ ?_, hder ▸ hv⟩
    change (fderiv ℝ f x) v = 0
    rw [hx.2.1]
    rfl
  rcases haxis with ha | ha
  · obtain ⟨g, h1, hg0, hdir⟩ := haux _ ha
    exact measure_critical_image_locally_of_vertical hp hF hg0 h1 hdir
  · obtain ⟨g, h1, hg0, hdir⟩ := haux _ ha
    exact measure_critical_image_locally_of_horizontal hp hF hg0 h1 hdir

/-- Sard's theorem for a (C³) real-valued function on a planar open set. -/
theorem measure_critical_values
    {f : Plane → ℝ} {U : Set Plane} (hU : IsOpen U) (hf : ContDiffOn ℝ 3 f U) :
    (volume : Measure ℝ) (f '' {x ∈ U | fderiv ℝ f x = 0}) = 0 := by
  let S₀ := {x ∈ U | fderiv ℝ f x = 0 ∧ fderiv ℝ (fderiv ℝ f) x = 0}
  let S₁ := {x ∈ U | fderiv ℝ f x = 0 ∧ fderiv ℝ (fderiv ℝ f) x ≠ 0}
  have hsplit : {x ∈ U | fderiv ℝ f x = 0} = S₀ ∪ S₁ := by
    ext x
    constructor
    · intro hx
      by_cases h : fderiv ℝ (fderiv ℝ f) x = 0
      · exact Or.inl ⟨hx.1, hx.2, h⟩
      · exact Or.inr ⟨hx.1, hx.2, h⟩
    · rintro (hx | hx) <;> exact ⟨hx.1, hx.2.1⟩
  rw [hsplit, image_union]
  exact measure_union_null (measure_flat_critical_values hU hf)
    (measure_nonflat_critical_values hU (hf.of_le (by norm_num)))

/-- A nonconstant nonnegative transverse trace attains a positive value simultaneously regular
for the planar profile and the boundary trace, avoiding a prescribed finite set. -/
theorem exists_positive_regular_transverse_value
    {f : Plane → ℝ} {U : Set Plane} (hU : IsOpen U) (hf : ContDiffOn ℝ 3 f U)
    {g : ℝ → ℝ} {V : Set ℝ} (hg : ∀ t ∈ V, DifferentiableAt ℝ g t)
    (q : ℝ → ℝ) {l r : ℝ} (hlr : l < r) (hcont : ContinuousOn q (Icc l r))
    (hvalue : q l ≠ q r) (hnonneg : ∀ x ∈ Icc l r, 0 ≤ q x)
    (forbidden : Finset ℝ) :
    ∃ x ∈ Icc l r, 0 < q x ∧ q x ∉ forbidden ∧
      (∀ p ∈ U, f p = q x → fderiv ℝ f p ≠ 0) ∧
      (∀ t ∈ V, g t = q x → deriv g t ≠ 0) := by
  let A := f '' {p ∈ U | fderiv ℝ f p = 0}
  let C := g '' {t ∈ V | deriv g t = 0}
  have hA : (volume : Measure ℝ) A = 0 := measure_critical_values hU hf
  have hC : (volume : Measure ℝ) C = 0 := by
    apply CapGeometry.measure_image_of_zero_derivative
    intro t ht
    simpa only [ht.2] using (hg t ht.1).hasDerivAt
  obtain ⟨x, hx, hpos, hregular, hfinite⟩ :=
    CapGeometry.exists_positive_transverse_value_avoiding q hlr hcont hvalue hnonneg
      (A ∪ C) (measure_union_null hA hC) forbidden
  refine ⟨x, hx, hpos, hfinite, ?_, ?_⟩
  · intro p hp hq hzero
    exact hregular (Or.inl ⟨p, ⟨hp, hzero⟩, hq⟩)
  · intro t ht hq hzero
    exact hregular (Or.inr ⟨t, ⟨ht, hzero⟩, hq⟩)

end CriticalEuler.PlanarSard

#print axioms CriticalEuler.PlanarSard.measure_flat_critical_values
#print axioms CriticalEuler.PlanarSard.measure_nonflat_critical_values
#print axioms CriticalEuler.PlanarSard.measure_critical_values
#print axioms CriticalEuler.PlanarSard.exists_positive_regular_transverse_value
