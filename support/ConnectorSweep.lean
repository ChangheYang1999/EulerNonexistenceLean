import FlowJacobian
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-! Characteristic-sweep alternative to Green's theorem for the small connector. -/

open Set Filter Topology MeasureTheory
open scoped ENNReal

namespace CriticalEuler.ConnectorSweep

open CriticalEuler.Flow

noncomputable section

/-- A trajectory starting in an open region has a finite first exit at its frontier if it
leaves at any nonnegative time. -/
theorem exists_first_exit {G : Set Plane} (hG : IsOpen G) {γ : ℝ → Plane}
    (hC : Continuous γ) (hInit : γ 0 ∈ G) {T : ℝ} (hT : 0 ≤ T) (hExit : γ T ∉ G) :
    ∃ τ ∈ Ioc 0 T, γ τ ∈ frontier G ∧ ∀ s ∈ Ico 0 τ, γ s ∈ G := by
  let E := Icc (0 : ℝ) T ∩ γ ⁻¹' Gᶜ
  have hE : IsCompact E := isCompact_Icc.inter_right (hG.isClosed_compl.preimage hC)
  obtain ⟨τ, hτ, hMin⟩ := hE.exists_isMinOn ⟨T, ⟨hT, le_rfl⟩, hExit⟩ continuous_id.continuousOn
  have hτ₀ : 0 < τ := lt_of_le_of_ne hτ.1.1 (fun he ↦ hτ.2 (he ▸ hInit))
  have hBefore : ∀ s ∈ Ico 0 τ, γ s ∈ G := by
    intro s hs
    by_contra h
    exact (not_lt_of_ge (hMin (show s ∈ E from ⟨⟨hs.1, hs.2.le.trans hτ.1.2⟩, h⟩))) hs.2
  have hClosure : Icc 0 τ ⊆ γ ⁻¹' closure G := by
    have h := closure_minimal (show Ico 0 τ ⊆ γ ⁻¹' closure G from fun s hs ↦
      subset_closure (hBefore s hs)) (isClosed_closure.preimage hC)
    rwa [closure_Ico hτ₀.ne] at h
  have hFront : γ τ ∈ frontier G := by
    rw [frontier, hG.interior_eq]
    exact ⟨hClosure ⟨hτ₀.le, le_rfl⟩, hτ.2⟩
  exact ⟨τ, ⟨hτ₀, hτ.1.2⟩, hFront, hBefore⟩

/-- Every escaping point lies in the backward sweep of the connector if every other boundary
point has a short backward segment outside the open region. This covers both stationary
pieces and relatively open segments of physical trajectories. -/
theorem escaping_points_in_backward_connector_sweep
    {G : Set Plane} {Φ : Plane → ℝ → Plane} {σ : ℝ → Plane}
    (hG : IsOpen G) (hZero : ∀ x, Φ x 0 = x)
    (hAdd : ∀ x t u, Φ x (t + u) = Φ (Φ x t) u) (hC : ∀ x, Continuous (Φ x))
    (hOther : ∀ y ∈ frontier G, y ∉ σ '' Icc 0 1 →
      ∃ ε > 0, ∀ s ∈ Icc 0 ε, Φ y (-s) ∉ G) :
    G \ {x | ∀ t ≥ 0, Φ x t ∈ G} ⊆
      (fun p : Plane ↦ Φ (σ p.1) (-p.2)) '' (Icc 0 1 ×ˢ Ici 0) := by
  rintro x ⟨hx, hEscape⟩
  change ¬ ∀ t : ℝ, 0 ≤ t → Φ x t ∈ G at hEscape
  push Not at hEscape
  obtain ⟨T, hT, hTExit⟩ := hEscape
  obtain ⟨τ, hτ, hFront, hBefore⟩ := exists_first_exit hG (hC x) (by rwa [hZero]) hT hTExit
  have hImage : Φ x τ ∈ σ '' Icc 0 1 := by
    by_contra hn
    obtain ⟨ε, hε, hBack⟩ := hOther (Φ x τ) hFront hn
    let s := min (ε / 2) (τ / 2)
    have hs : 0 < s := lt_min (half_pos hε) (half_pos hτ.1)
    have hsε : s ≤ ε / 2 := min_le_left _ _
    have hsτ : s ≤ τ / 2 := min_le_right _ _
    have hBack' := hBack s ⟨hs.le, by linarith only [hsε, hε]⟩
    have hIn := hBefore (τ - s) ⟨by linarith only [hsτ, hτ.1], by linarith only [hs]⟩
    apply hBack'
    rw [← hAdd]
    simpa only [sub_eq_add_neg] using hIn
  obtain ⟨a, ha, hEq⟩ := hImage
  refine ⟨(a, τ), ⟨ha, hτ.1.le⟩, ?_⟩
  change Φ (σ a) (-τ) = x
  rw [hEq, ← hAdd, add_neg_cancel, hZero]

private theorem lintegral_exp_connector_sweep {M : ℝ} (hM : 0 ≤ M) :
    ∫⁻ p in Icc (0 : ℝ) 1 ×ˢ Ici (0 : ℝ), ENNReal.ofReal (M * Real.exp (-(3 / 2 : ℝ) * p.2)) =
      ENNReal.ofReal ((2 / 3 : ℝ) * M) := by
  have hExp := integrableOn_exp_mul_Ioi (show -(3 / 2 : ℝ) < 0 by norm_num) 0
  have hInner : ∫⁻ t in Ici (0 : ℝ), ENNReal.ofReal (M * Real.exp (-(3 / 2 : ℝ) * t)) =
      ENNReal.ofReal ((2 / 3 : ℝ) * M) := by
    rw [← restrict_Ioi_eq_restrict_Ici,
      ← ofReal_integral_eq_lintegral_ofReal (hExp.const_mul M)
        (ae_of_all _ fun t ↦ mul_nonneg hM (Real.exp_pos _).le),
      integral_const_mul, integral_exp_mul_Ioi (by norm_num : -(3 / 2 : ℝ) < 0)]
    norm_num [mul_comm]
  change (∫⁻ p in Icc (0 : ℝ) 1 ×ˢ Ici (0 : ℝ),
    ENNReal.ofReal (M * Real.exp (-(3 / 2 : ℝ) * p.2)) ∂ ((volume : Measure ℝ).prod volume)) = _
  rw [setLIntegral_prod _ (by fun_prop)]
  simp only [hInner, lintegral_const, Measure.restrict_apply_univ, Real.volume_Icc, sub_zero,
    ENNReal.ofReal_one, mul_one]

/-- The area of the backward sweep is bounded by the integral of its absolute Jacobian.
The estimate applies even if the connector is hit at multiple times by one orbit. -/
theorem connector_sweep_area_le
    {F : Plane → Plane} {D : Plane → End} {M : ℝ} (hM : 0 ≤ M)
    (hD : ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Ici (0 : ℝ),
      HasFDerivWithinAt F (D p) (Icc (0 : ℝ) 1 ×ˢ Ici (0 : ℝ)) p)
    (hDet : ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Ici (0 : ℝ),
      |(D p).det| ≤ M * Real.exp (-(3 / 2 : ℝ) * p.2)) :
    volume (F '' (Icc (0 : ℝ) 1 ×ˢ Ici (0 : ℝ))) ≤ ENNReal.ofReal ((2 / 3 : ℝ) * M) := by
  have hRect : MeasurableSet (Icc (0 : ℝ) 1 ×ˢ Ici (0 : ℝ)) := measurableSet_Icc.prod measurableSet_Ici
  refine (addHaar_image_le_lintegral_abs_det_fderiv volume hRect hD).trans ?_
  rw [← lintegral_exp_connector_sweep hM]
  exact setLIntegral_mono' hRect (fun p hp ↦ ENNReal.ofReal_le_ofReal (hDet p hp))

/-- The shrinking connector bounds the region's area once its trapped subset has measure
zero and its backward sweep has the flow-Jacobian bound. -/
theorem area_le_of_escaping_through_connector
    {G : Set Plane} {Φ : Plane → ℝ → Plane} {σ : ℝ → Plane} {D : Plane → End} {M : ℝ}
    (hG : IsOpen G) (hZero : ∀ x, Φ x 0 = x)
    (hAdd : ∀ x t u, Φ x (t + u) = Φ (Φ x t) u) (hC : ∀ x, Continuous (Φ x))
    (hOther : ∀ y ∈ frontier G, y ∉ σ '' Icc 0 1 →
      ∃ ε > 0, ∀ s ∈ Icc 0 ε, Φ y (-s) ∉ G)
    (hTrapped : volume (G ∩ {x | ∀ t ≥ 0, Φ x t ∈ G}) = 0)
    (hM : 0 ≤ M) (hD : ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Ici (0 : ℝ),
      HasFDerivWithinAt (fun p : Plane ↦ Φ (σ p.1) (-p.2)) (D p)
        (Icc (0 : ℝ) 1 ×ˢ Ici (0 : ℝ)) p)
    (hDet : ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Ici (0 : ℝ),
      |(D p).det| ≤ M * Real.exp (-(3 / 2 : ℝ) * p.2)) :
    volume G ≤ ENNReal.ofReal ((2 / 3 : ℝ) * M) := by
  let T := {x | ∀ t ≥ 0, Φ x t ∈ G}
  have hSplit : G = (G \ T) ∪ (G ∩ T) := by
    ext x
    simp only [mem_union, Set.mem_sdiff, mem_inter_iff]
    tauto
  have hEsc := escaping_points_in_backward_connector_sweep hG hZero hAdd hC hOther
  calc
    volume G = volume ((G \ T) ∪ (G ∩ T)) := congrArg volume hSplit
    _ ≤ volume (G \ T) + volume (G ∩ T) := measure_union_le _ _
    _ = volume (G \ T) := by rw [show volume (G ∩ T) = 0 from hTrapped, add_zero]
    _ ≤ _ := (measure_mono hEsc).trans (connector_sweep_area_le hM hD hDet)

/-- The spatial derivative of an autonomous time map carries the initial drift to the
current drift. Differentiate the time-addition law in its initial time. -/
theorem autonomous_time_map_pushes_drift
    {Φ : Plane → ℝ → Plane} {B : Plane → Plane} {x : Plane} {t : ℝ} {A : End}
    (hZero : ∀ y, Φ y 0 = y) (hAdd : ∀ y s u, Φ y (s + u) = Φ (Φ y s) u)
    (hODE : ∀ y u, HasDerivAt (Φ y) (B (Φ y u)) u)
    (hA : HasFDerivAt (fun y ↦ Φ y t) A x) :
    A (B x) = B (Φ x t) := by
  have hA' : HasFDerivAt (fun y ↦ Φ y t) A (Φ x 0) := by rwa [hZero]
  have hFirst := hA'.comp_hasDerivAt 0 (hODE x 0)
  have hT := (hODE x (0 + t)).scomp 0 ((hasDerivAt_id (0 : ℝ)).add_const t)
  have hSecond : HasDerivAt (fun s : ℝ ↦ Φ x (s + t)) (B (Φ x t)) 0 := by
    simpa only [Function.comp_def, id_eq, zero_add, one_smul] using hT
  have hEq : (fun y ↦ Φ y t) ∘ Φ x = fun s : ℝ ↦ Φ x (s + t) := by
    funext s
    exact (hAdd x s t).symm
  rw [hEq, hZero] at hFirst
  exact hFirst.unique hSecond

/-- The backward connector sweep Jacobian is the time-map Jacobian times the initial
connector/drift determinant. This uses only the actual derivatives and time-addition. -/
theorem connector_sweep_determinant
    {Φ : Plane → ℝ → Plane} {B : Plane → Plane} {σ : ℝ → Plane}
    {a t : ℝ} {v : Plane} {A D : End}
    (hZero : ∀ y, Φ y 0 = y) (hAdd : ∀ y s u, Φ y (s + u) = Φ (Φ y s) u)
    (hODE : ∀ y u, HasDerivAt (Φ y) (B (Φ y u)) u)
    (hσ : HasDerivAt σ v a) (hA : HasFDerivAt (fun y ↦ Φ y (-t)) A (σ a))
    (hD : HasFDerivAt (fun p : Plane ↦ Φ (σ p.1) (-p.2)) D (a, t)) :
    D.det = A.det * (v.2 * (B (σ a)).1 - v.1 * (B (σ a)).2) := by
  have hPush := autonomous_time_map_pushes_drift hZero hAdd hODE hA
  have hx : HasDerivAt (fun u : ℝ ↦ (u, t)) xBasis a :=
    (hasDerivAt_id a).prodMk (hasDerivAt_const a t)
  have hz : HasDerivAt (fun u : ℝ ↦ (a, u)) zBasis t :=
    (hasDerivAt_const t a).prodMk (hasDerivAt_id t)
  have hxD := hD.comp_hasDerivAt a hx
  have hx' : HasDerivAt (fun u : ℝ ↦ Φ (σ u) (-t)) (A v) a := hA.comp_hasDerivAt a hσ
  have hxEq : D xBasis = A v := hxD.unique hx'
  have hzD := hD.comp_hasDerivAt t hz
  have hz' : HasDerivAt (fun u : ℝ ↦ Φ (σ a) (-u)) (-B (Φ (σ a) (-t))) t := by
    simpa only [Function.comp_def, id_eq, neg_smul, one_smul] using
      (hODE (σ a) (-t)).scomp t ((hasDerivAt_id t).neg)
  have hzEq : D zBasis = -A (B (σ a)) := (hzD.unique hz').trans (congrArg Neg.neg hPush.symm)
  rw [determinant_entries D, determinant_entries A, hxEq, hzEq,
    column_decomposition A v, column_decomposition A (B (σ a))]
  simp only [Prod.fst_neg, Prod.snd_neg, Prod.fst_add, Prod.snd_add, Prod.smul_fst,
    Prod.smul_snd, smul_eq_mul]
  ring

/-- With the product norm in area coordinates, the connector/drift determinant is at most
`2 ‖σ′‖ ‖B‖`. -/
theorem connector_drift_determinant_abs_le (v w : Plane) :
    |v.2 * w.1 - v.1 * w.2| ≤ 2 * ‖v‖ * ‖w‖ := by
  have hv₁ : |v.1| ≤ ‖v‖ := by simp [Prod.norm_def, Real.norm_eq_abs]
  have hv₂ : |v.2| ≤ ‖v‖ := by simp [Prod.norm_def, Real.norm_eq_abs]
  have hw₁ : |w.1| ≤ ‖w‖ := by simp [Prod.norm_def, Real.norm_eq_abs]
  have hw₂ : |w.2| ≤ ‖w‖ := by simp [Prod.norm_def, Real.norm_eq_abs]
  calc
    |v.2 * w.1 - v.1 * w.2| ≤ |v.2 * w.1| + |v.1 * w.2| := by
      simpa only [sub_eq_add_neg, abs_neg] using abs_add_le (v.2 * w.1) (-(v.1 * w.2))
    _ ≤ ‖v‖ * ‖w‖ + ‖v‖ * ‖w‖ := by
      rw [abs_mul, abs_mul]
      exact add_le_add (mul_le_mul hv₂ hw₁ (abs_nonneg _) (norm_nonneg _))
        (mul_le_mul hv₁ hw₂ (abs_nonneg _) (norm_nonneg _))
    _ = 2 * ‖v‖ * ‖w‖ := by ring

/-- The flow-Jacobian estimate gives an explicit area upper bound proportional to the length
scale of the connector. The region may have reentry or repeated connector crossings. -/
theorem area_le_of_escaping_through_short_connector
    {G : Set Plane} {Φ : Plane → ℝ → Plane} {B : Plane → Plane} {σ σ' : ℝ → Plane}
    {D A : Plane → End} {speed length : ℝ}
    (hG : IsOpen G) (hZero : ∀ x, Φ x 0 = x)
    (hAdd : ∀ x t u, Φ x (t + u) = Φ (Φ x t) u) (hODE : ∀ y u, HasDerivAt (Φ y) (B (Φ y u)) u)
    (hOther : ∀ y ∈ frontier G, y ∉ σ '' Icc 0 1 →
      ∃ ε > 0, ∀ s ∈ Icc 0 ε, Φ y (-s) ∉ G)
    (hTrapped : volume (G ∩ {x | ∀ t ≥ 0, Φ x t ∈ G}) = 0)
    (hSpeed : 0 ≤ speed) (hLength : 0 ≤ length)
    (hσ : ∀ a ∈ Icc 0 1, HasDerivAt σ (σ' a) a)
    (hB : ∀ a ∈ Icc 0 1, ‖B (σ a)‖ ≤ speed)
    (hσ' : ∀ a ∈ Icc 0 1, ‖σ' a‖ ≤ length)
    (hD : ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Ici (0 : ℝ),
      HasFDerivAt (fun p : Plane ↦ Φ (σ p.1) (-p.2)) (D p) p)
    (hA : ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Ici (0 : ℝ), HasFDerivAt (fun y ↦ Φ y (-p.2)) (A p) (σ p.1))
    (hDet : ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Ici (0 : ℝ), (A p).det = Real.exp (-(3 / 2 : ℝ) * p.2)) :
    volume G ≤ ENNReal.ofReal ((4 / 3 : ℝ) * length * speed) := by
  have hc : ∀ x, Continuous (Φ x) := fun x ↦ continuous_iff_continuousAt.mpr
    (fun t ↦ (hODE x t).continuousAt)
  have hM : 0 ≤ (2 : ℝ) * length * speed := by positivity
  have hAbs (p : Plane) (hp : p ∈ Icc (0 : ℝ) 1 ×ˢ Ici (0 : ℝ)) :
      |(D p).det| ≤ (2 * length * speed) * Real.exp (-(3 / 2 : ℝ) * p.2) := by
    have hEq : (D p).det = (A p).det *
        ((σ' p.1).2 * (B (σ p.1)).1 - (σ' p.1).1 * (B (σ p.1)).2) :=
      connector_sweep_determinant hZero hAdd hODE (hσ _ hp.1) (hA p hp) (hD p hp)
    rw [hEq, hDet p hp, abs_mul, abs_of_pos (Real.exp_pos _), mul_comm (2 * length * speed)]
    apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
    exact (connector_drift_determinant_abs_le (σ' p.1) (B (σ p.1))).trans
      (mul_le_mul (mul_le_mul_of_nonneg_left (hσ' _ hp.1) (by norm_num))
        (hB _ hp.1) (norm_nonneg _) (by positivity))
  have h := area_le_of_escaping_through_connector hG hZero hAdd hc hOther hTrapped hM
    (fun p hp ↦ (hD p hp).hasFDerivWithinAt) hAbs
  have hE : (2 / 3 : ℝ) * (2 * length * speed) = (4 / 3 : ℝ) * length * speed := by ring
  rwa [hE] at h

end

end CriticalEuler.ConnectorSweep

#print axioms CriticalEuler.ConnectorSweep.exists_first_exit
#print axioms CriticalEuler.ConnectorSweep.escaping_points_in_backward_connector_sweep
#print axioms CriticalEuler.ConnectorSweep.connector_sweep_area_le
#print axioms CriticalEuler.ConnectorSweep.area_le_of_escaping_through_connector
#print axioms CriticalEuler.ConnectorSweep.autonomous_time_map_pushes_drift
#print axioms CriticalEuler.ConnectorSweep.connector_sweep_determinant
#print axioms CriticalEuler.ConnectorSweep.connector_drift_determinant_abs_le
#print axioms CriticalEuler.ConnectorSweep.area_le_of_escaping_through_short_connector
