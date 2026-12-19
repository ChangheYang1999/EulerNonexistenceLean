import Mathlib

/-! Finite-dimensional parameter smoothness for dominated Bochner integrals. -/

open Filter MeasureTheory Set
open scoped ContDiff Topology

namespace EulerNonexistence.DominatedSmoothIntegral

universe v

private theorem value_measurable
    {T : Type*} [MeasurableSpace T] {μ : Measure T}
    {X Y : Type v} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {F : X → T → Y} {x : X}
    (h : AEStronglyMeasurable (fun t => iteratedFDeriv ℝ 0 (F · t) x) μ) :
    AEStronglyMeasurable (F x) μ := by
  have hh := (continuousMultilinearCurryFin0 ℝ X Y).continuous.comp_aestronglyMeasurable h
  simpa [Function.comp_def, iteratedFDeriv_zero_eq_comp] using hh

private theorem derivative_measurable
    {T : Type*} [MeasurableSpace T] {μ : Measure T}
    {X Y : Type v} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {F : X → T → Y} {x : X} {i : ℕ}
    (h : AEStronglyMeasurable (fun t => iteratedFDeriv ℝ (i + 1) (F · t) x) μ) :
    AEStronglyMeasurable (fun t => iteratedFDeriv ℝ i (fderiv ℝ (F · t)) x) μ := by
  let e := continuousMultilinearCurryRightEquiv' ℝ i X Y
  have hh := e.continuous.comp_aestronglyMeasurable h
  convert hh using 1
  funext t
  change _ = e (iteratedFDeriv ℝ (i + 1) (F · t) x)
  rw [iteratedFDeriv_succ_eq_comp_right, Function.comp_apply]
  exact (e.apply_symm_apply _).symm

/-- A parameter integral preserves actual C^n regularity under common
integrable bounds for the iterated Fréchet derivatives, including order zero.
The derivative is the integral of the actual derivative for positive order. -/
theorem parameter_integral_contDiffOn
    {T : Type*} [MeasurableSpace T] {μ : Measure T}
    {X : Type v} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {U : Set X} (hU : IsOpen U) (n : ℕ) :
    ∀ (Y : Type v) [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
      (F : X → T → Y) (bound : ℕ → T → ℝ),
      (∀ᵐ t ∂μ, ContDiffOn ℝ (n : ℕ) (F · t) U) →
      (∀ i ≤ n, ∀ x ∈ U, AEStronglyMeasurable (fun t => iteratedFDeriv ℝ i (F · t) x) μ) →
      (∀ i ≤ n, Integrable (bound i) μ) →
      (∀ i ≤ n, ∀ᵐ t ∂μ, ∀ x ∈ U, ‖iteratedFDeriv ℝ i (F · t) x‖ ≤ bound i t) →
      ContDiffOn ℝ (n : ℕ) (fun x => ∫ t, F x t ∂μ) U ∧
        (0 < n → ∀ x ∈ U, HasFDerivAt (fun y => ∫ t, F y t ∂μ)
          (∫ t, fderiv ℝ (F · t) x ∂μ) x) := by
  induction n with
  | zero =>
    intro Y _ _ _ F bound hSmooth hM hInt hBound
    refine ⟨contDiffOn_zero.mpr ?_, fun h => (Nat.not_lt_zero _ h).elim⟩
    intro x hx
    have hnear : ∀ᶠ y in 𝓝[U] x, y ∈ U := self_mem_nhdsWithin
    apply tendsto_integral_filter_of_dominated_convergence (bound 0)
    · exact hnear.mono fun y hy => value_measurable (hM 0 le_rfl y hy)
    · exact hnear.mono fun y hy => (hBound 0 le_rfl).mono fun t ht => by simpa using ht y hy
    · exact hInt 0 le_rfl
    · exact hSmooth.mono fun t ht => ht.continuousOn x hx
  | succ n ih =>
    intro Y _ _ _ F bound hSmooth hM hInt hBound
    let G := fun (x : X) (t : T) => fderiv ℝ (F · t) x
    have hGmeas (i : ℕ) (hi : i ≤ n) (x : X) (hx : x ∈ U) :
        AEStronglyMeasurable (fun t => iteratedFDeriv ℝ i (G · t) x) μ :=
      derivative_measurable (hM (i + 1) (Nat.succ_le_succ hi) x hx)
    have hGbound (i : ℕ) (hi : i ≤ n) :
        ∀ᵐ t ∂μ, ∀ x ∈ U, ‖iteratedFDeriv ℝ i (G · t) x‖ ≤ bound (i + 1) t := by
      exact (hBound (i + 1) (Nat.succ_le_succ hi)).mono fun t ht x hx => by
        change ‖iteratedFDeriv ℝ i (fderiv ℝ (F · t)) x‖ ≤ _
        rw [norm_iteratedFDeriv_fderiv]
        exact ht x hx
    have hGsmooth : ∀ᵐ t ∂μ, ContDiffOn ℝ (n : ℕ) (G · t) U :=
      hSmooth.mono fun t ht => ht.fderiv_of_isOpen hU (by exact_mod_cast le_rfl)
    obtain ⟨hIG, _⟩ := ih (X →L[ℝ] Y) G (fun i => bound (i + 1)) hGsmooth hGmeas
      (fun i hi => hInt (i + 1) (Nat.succ_le_succ hi)) hGbound
    have hDeriv (x : X) (hx : x ∈ U) :
        HasFDerivAt (fun y => ∫ t, F y t ∂μ) (∫ t, G x t ∂μ) x := by
      have hFmeas (y : X) (hy : y ∈ U) : AEStronglyMeasurable (F y) μ :=
        value_measurable (hM 0 (Nat.zero_le _) y hy)
      have hFint : Integrable (F x) μ := (hInt 0 (Nat.zero_le _)).mono' (hFmeas x hx)
        ((hBound 0 (Nat.zero_le _)).mono fun t ht => by simpa using ht x hx)
      have hGbound₀ : ∀ᵐ t ∂μ, ∀ y ∈ U, ‖G y t‖ ≤ bound 1 t :=
        (hGbound 0 (Nat.zero_le _)).mono fun t ht y hy => by simpa using ht y hy
      exact hasFDerivAt_integral_of_dominated_of_fderiv_le (hU.mem_nhds hx)
        (Filter.mem_of_superset (hU.mem_nhds hx) hFmeas) hFint
        (value_measurable (hGmeas 0 (Nat.zero_le _) x hx)) hGbound₀
        (hInt 1 (Nat.succ_le_succ (Nat.zero_le n)))
        (hSmooth.mono fun t ht y hy => ((ht.contDiffAt (hU.mem_nhds hy)).differentiableAt
          (by exact_mod_cast Nat.succ_ne_zero n)).hasFDerivAt)
    refine ⟨?_, fun _ => hDeriv⟩
    rw [Nat.cast_succ]
    apply (contDiffOn_succ_iff_fderiv_of_isOpen hU).mpr
    refine ⟨fun x hx => (hDeriv x hx).differentiableAt.differentiableWithinAt, ?_,
      hIG.congr fun x hx => (hDeriv x hx).fderiv⟩
    simp

/-- Every finite-order derivative commutes with the actual dominated Bochner integral. -/
theorem parameter_integral_iteratedFDeriv
    {T : Type*} [MeasurableSpace T] {μ : Measure T}
    {X : Type v} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {U : Set X} (hU : IsOpen U) (n : ℕ) :
    ∀ (Y : Type v) [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
      (F : X → T → Y) (bound : ℕ → T → ℝ),
      (∀ᵐ t ∂μ, ContDiffOn ℝ (n : ℕ) (F · t) U) →
      (∀ i ≤ n, ∀ x ∈ U, AEStronglyMeasurable (fun t => iteratedFDeriv ℝ i (F · t) x) μ) →
      (∀ i ≤ n, Integrable (bound i) μ) →
      (∀ i ≤ n, ∀ᵐ t ∂μ, ∀ x ∈ U, ‖iteratedFDeriv ℝ i (F · t) x‖ ≤ bound i t) →
      ∀ x ∈ U, iteratedFDeriv ℝ n (fun y => ∫ t, F y t ∂μ) x =
        ∫ t, iteratedFDeriv ℝ n (F · t) x ∂μ := by
  induction n with
  | zero =>
    intro Y _ _ _ F bound _ hM hInt hBound x hx
    have hFint : Integrable (F x) μ := (hInt 0 le_rfl).mono'
      (value_measurable (hM 0 le_rfl x hx))
      ((hBound 0 le_rfl).mono fun t ht => by simpa using ht x hx)
    let L := (continuousMultilinearCurryFin0 ℝ X Y).symm.toLinearIsometry.toContinuousLinearMap
    have heq := (L.integral_comp_comm hFint).symm
    change (continuousMultilinearCurryFin0 ℝ X Y).symm (∫ t, F x t ∂μ) =
      ∫ t, (continuousMultilinearCurryFin0 ℝ X Y).symm (F x t) ∂μ at heq
    rw [iteratedFDeriv_zero_eq_comp]
    exact heq.trans (by
      congr 1)
  | succ n ih =>
    intro Y _ _ _ F bound hSmooth hM hInt hBound x hx
    let G := fun (x : X) (t : T) => fderiv ℝ (F · t) x
    have hGmeas (i : ℕ) (hi : i ≤ n) (x : X) (hx : x ∈ U) :
        AEStronglyMeasurable (fun t => iteratedFDeriv ℝ i (G · t) x) μ :=
      derivative_measurable (hM (i + 1) (Nat.succ_le_succ hi) x hx)
    have hGbound (i : ℕ) (hi : i ≤ n) :
        ∀ᵐ t ∂μ, ∀ x ∈ U, ‖iteratedFDeriv ℝ i (G · t) x‖ ≤ bound (i + 1) t := by
      exact (hBound (i + 1) (Nat.succ_le_succ hi)).mono fun t ht x hx => by
        change ‖iteratedFDeriv ℝ i (fderiv ℝ (F · t)) x‖ ≤ _
        rw [norm_iteratedFDeriv_fderiv]
        exact ht x hx
    have hGsmooth : ∀ᵐ t ∂μ, ContDiffOn ℝ (n : ℕ) (G · t) U :=
      hSmooth.mono fun t ht => ht.fderiv_of_isOpen hU (by exact_mod_cast le_rfl)
    obtain ⟨_, hDeriv⟩ := parameter_integral_contDiffOn hU (n + 1) Y F bound hSmooth hM hInt hBound
    have hEq : fderiv ℝ (fun y => ∫ t, F y t ∂μ) =ᶠ[𝓝 x]
        fun y => ∫ t, G y t ∂μ :=
      Filter.mem_of_superset (hU.mem_nhds hx) fun y hy => (hDeriv (Nat.succ_pos _) y hy).fderiv
    have hh := ih (X →L[ℝ] Y) G (fun i => bound (i + 1)) hGsmooth hGmeas
      (fun i hi => hInt (i + 1) (Nat.succ_le_succ hi)) hGbound x hx
    rw [iteratedFDeriv_succ_eq_comp_right, Function.comp_apply,
      (hEq.iteratedFDeriv ℝ n).eq_of_nhds, hh]
    let L := (continuousMultilinearCurryRightEquiv' ℝ n X Y).symm.toLinearIsometry.toContinuousLinearMap
    have hGint : Integrable (fun t => iteratedFDeriv ℝ n (G · t) x) μ :=
      (hInt (n + 1) le_rfl).mono' (hGmeas n le_rfl x hx)
        ((hGbound n le_rfl).mono fun t ht => ht x hx)
    change L (∫ t, iteratedFDeriv ℝ n (G · t) x ∂μ) = _
    rw [← L.integral_comp_comm hGint]
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun _ => iteratedFDeriv_succ_eq_comp_right.symm

end EulerNonexistence.DominatedSmoothIntegral

#print axioms EulerNonexistence.DominatedSmoothIntegral.parameter_integral_contDiffOn

#print axioms EulerNonexistence.DominatedSmoothIntegral.parameter_integral_iteratedFDeriv
