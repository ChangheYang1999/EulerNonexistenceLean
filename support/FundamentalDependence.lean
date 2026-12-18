import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Normed.Operator.NormedSpace
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.ContinuousMap.Interval

open Function Filter Set Topology MeasureTheory
open scoped Interval

namespace EulerNonexistence.FundamentalDependence

variable {R : Type*} [NormedRing R] [NormedAlgebra ℝ R] [CompleteSpace R]

abbrev CoefficientPath (R : Type*) [TopologicalSpace R] (T : ℝ) := C(Icc (0 : ℝ) T, R)

/-- Extend a path to the real line by keeping the nearest endpoint
value outside the compact interval. -/
noncomputable def extendPath {T : ℝ} (hT : 0 ≤ T) (A : CoefficientPath R T) (t : ℝ) : R :=
  A (projIcc 0 T hT t)

omit [NormedAlgebra ℝ R] [CompleteSpace R] in
private theorem continuous_extendPath {T : ℝ} (hT : 0 ≤ T) (A : CoefficientPath R T) :
    Continuous (extendPath hT A) :=
  A.continuous.comp continuous_projIcc

omit [NormedAlgebra ℝ R] [CompleteSpace R] in
private theorem extendPath_apply_of_mem {T : ℝ} (hT : 0 ≤ T)
    (A : CoefficientPath R T) {t : ℝ} (ht : t ∈ Icc 0 T) :
    extendPath hT A t = A ⟨t, ht⟩ := by
  unfold extendPath
  rw [projIcc_of_mem hT ht]

/-- The actual Volterra integral with two continuous paths on the same
compact time interval. The integrand order is `K * A`. -/
private noncomputable def volterraValue {T : ℝ} (hT : 0 ≤ T)
    (A K : CoefficientPath R T) : CoefficientPath R T :=
  ⟨fun t => ∫ s in 0..(t : ℝ), extendPath hT K s * extendPath hT A s,
    (intervalIntegral.continuous_primitive
      ((continuous_extendPath hT K).mul (continuous_extendPath hT A)).intervalIntegrable 0).comp
        continuous_subtype_val⟩

omit [CompleteSpace R] in
private theorem volterraValue_bound {T : ℝ} (hT : 0 ≤ T) (A K : CoefficientPath R T) :
    ‖volterraValue hT A K‖ ≤ T * ‖A‖ * ‖K‖ := by
  apply (ContinuousMap.norm_le _ (by positivity)).mpr
  intro t
  have h := intervalIntegral.norm_integral_le_of_norm_le_const
    (f := fun s => extendPath hT K s * extendPath hT A s) (a := 0) (b := t)
    (C := ‖A‖ * ‖K‖)
    (fun s _ => by
      calc
        _ ≤ ‖extendPath hT K s‖ * ‖extendPath hT A s‖ := norm_mul_le _ _
        _ ≤ ‖K‖ * ‖A‖ := mul_le_mul
          (ContinuousMap.norm_coe_le_norm K _) (ContinuousMap.norm_coe_le_norm A _)
          (norm_nonneg _) (norm_nonneg _)
        _ = _ := mul_comm _ _)
  change ‖∫ s in 0..(t : ℝ), extendPath hT K s * extendPath hT A s‖ ≤ _
  rw [sub_zero, abs_of_nonneg t.2.1] at h
  exact h.trans (by
    calc
      _ ≤ (‖A‖ * ‖K‖) * T := mul_le_mul_of_nonneg_left t.2.2 (by positivity)
      _ = _ := by ring)

/-- The Volterra map is linear in the coefficient as an operator on
the Banach space of continuous paths. -/
noncomputable def volterra {T : ℝ} (hT : 0 ≤ T) :
    CoefficientPath R T →L[ℝ] CoefficientPath R T →L[ℝ] CoefficientPath R T := by
  refine LinearMap.mkContinuous₂ (LinearMap.mk₂ ℝ (volterraValue hT) ?_ ?_ ?_ ?_)
    T (volterraValue_bound hT)
  · intro A₁ A₂ K
    ext t
    change (∫ s in 0..(t : ℝ), extendPath hT K s * (extendPath hT A₁ s + extendPath hT A₂ s)) = _
    simp only [mul_add]
    exact intervalIntegral.integral_add
      (((continuous_extendPath hT K).mul (continuous_extendPath hT A₁)).intervalIntegrable 0 (t : ℝ))
      (((continuous_extendPath hT K).mul (continuous_extendPath hT A₂)).intervalIntegrable 0 (t : ℝ))
  · intro c A K
    ext t
    change (∫ s in 0..(t : ℝ), extendPath hT K s * (c • extendPath hT A s)) = _
    simp only [mul_smul_comm]
    exact intervalIntegral.integral_smul _ _
  · intro A K₁ K₂
    ext t
    change (∫ s in 0..(t : ℝ), (extendPath hT K₁ s + extendPath hT K₂ s) * extendPath hT A s) = _
    simp only [add_mul]
    exact intervalIntegral.integral_add
      (((continuous_extendPath hT K₁).mul (continuous_extendPath hT A)).intervalIntegrable 0 (t : ℝ))
      (((continuous_extendPath hT K₂).mul (continuous_extendPath hT A)).intervalIntegrable 0 (t : ℝ))
  · intro c A K
    ext t
    change (∫ s in 0..(t : ℝ), (c • extendPath hT K s) * extendPath hT A s) = _
    simp only [smul_mul_assoc]
    exact intervalIntegral.integral_smul _ _

omit [CompleteSpace R] in
theorem volterra_apply {T : ℝ} (hT : 0 ≤ T) (A K : CoefficientPath R T) (t : Icc 0 T) :
    volterra (R := R) hT A K t = ∫ s in 0..(t : ℝ), extendPath hT K s * extendPath hT A s :=
  rfl

omit [CompleteSpace R] in
theorem norm_volterra_le {T : ℝ} (hT : 0 ≤ T) (A : CoefficientPath R T) :
    ‖volterra (R := R) hT A‖ ≤ T * ‖A‖ := by
  apply (volterra (R := R) hT A).opNorm_le_bound (by positivity)
  exact volterraValue_bound hT A

/-- The inverse operator produces the actual short-interval solution
path as a function of both coefficient and initial value. -/
noncomputable def shortSolution {T : ℝ} (hT : 0 ≤ T) (A : CoefficientPath R T) (x : R) :
    CoefficientPath R T :=
  Ring.inverse (1 - volterra (R := R) hT A) (ContinuousMap.const _ x)

private theorem isUnit_volterra_sub {T : ℝ} (hT : 0 ≤ T) {A : CoefficientPath R T}
    (hShort : T * ‖A‖ < 1) : IsUnit (1 - volterra (R := R) hT A) :=
  isUnit_one_sub_of_norm_lt_one (R := CoefficientPath R T →L[ℝ] CoefficientPath R T)
    ((norm_volterra_le hT A).trans_lt hShort)

theorem short_solution_integral_equation {T : ℝ} (hT : 0 ≤ T)
    {A : CoefficientPath R T} (hShort : T * ‖A‖ < 1) (x : R) :
    shortSolution hT A x = ContinuousMap.const _ x + volterra (R := R) hT A (shortSolution hT A x) := by
  let B := 1 - volterra (R := R) hT A
  have hInv : B * Ring.inverse B = 1 := Ring.mul_inverse_cancel B (isUnit_volterra_sub hT hShort)
  have hVal := congrArg (fun L : CoefficientPath R T →L[ℝ] CoefficientPath R T =>
    L (ContinuousMap.const _ x)) hInv
  change shortSolution hT A x - volterra (R := R) hT A (shortSolution hT A x) =
    ContinuousMap.const _ x at hVal
  exact sub_eq_iff_eq_add.mp hVal

/-- The Volterra solution satisfies the actual differential equation
and initial condition, including the appropriate endpoint derivative. -/
theorem short_solution_solves_ode {T : ℝ} (hT : 0 ≤ T)
    {A : CoefficientPath R T} (hShort : T * ‖A‖ < 1) (x : R) :
    let K := extendPath hT (shortSolution hT A x)
    K 0 = x ∧ ∀ t ∈ Icc (0 : ℝ) T,
      HasDerivWithinAt K (K t * extendPath hT A t) (Icc 0 T) t := by
  intro K
  have hEq (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) :
      K t = x + ∫ v in 0..t, K v * extendPath hT A v := by
    have h := congrArg (fun q : CoefficientPath R T => q ⟨t, ht⟩)
      (short_solution_integral_equation hT hShort x)
    simpa only [K, extendPath_apply_of_mem hT _ ht, ContinuousMap.add_apply,
      ContinuousMap.const_apply, volterra_apply] using h
  refine ⟨by simpa using hEq 0 ⟨le_rfl, hT⟩, ?_⟩
  intro t ht
  have hc : Continuous (fun v => K v * extendPath hT A v) :=
    (continuous_extendPath hT _).mul (continuous_extendPath hT _)
  exact ((hc.integral_hasStrictDerivAt 0 t).hasDerivAt.const_add x).hasDerivWithinAt
    |> fun h => h.congr_of_mem (fun v hv => hEq v hv) ht

/-- The actual short-interval path depends `C^k) jointly on the
continuous coefficient in the sup norm and the starting value, for
every regularity order `k`. -/
theorem short_solution_contDiffAt {T : ℝ} (hT : 0 ≤ T)
    {A : CoefficientPath R T} {x : R} {k : WithTop ENat} (hShort : T * ‖A‖ < 1) :
    ContDiffAt ℝ k (fun p : CoefficientPath R T × R => shortSolution hT p.1 p.2) (A, x) := by
  obtain ⟨z, hz⟩ := isUnit_volterra_sub hT hShort
  have hInvert : ContDiffAt ℝ k Ring.inverse (1 - volterra (R := R) hT A) := by
    have h := contDiffAt_ringInverse (R := CoefficientPath R T →L[ℝ] CoefficientPath R T) (n := k) ℝ z
    exact hz ▸ h
  have hVB : IsBoundedLinearMap ℝ (fun a : CoefficientPath R T => volterra (R := R) hT a) := by
    refine ⟨⟨fun u v => (volterra (R := R) hT).map_add u v,
      fun c u => (volterra (R := R) hT).map_smul c u⟩, T + 1, by linarith, ?_⟩
    intro a
    exact (norm_volterra_le hT a).trans (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))
  have hV : ContDiffAt ℝ k
      (fun p : CoefficientPath R T × R => volterra (R := R) hT p.1) (A, x) := by
    change ContDiffAt ℝ k ((volterra (R := R) hT) ∘ Prod.fst) (A, x)
    exact hVB.contDiff.contDiffAt.comp (A, x) contDiffAt_fst
  have hL : ContDiffAt ℝ k
      (fun p : CoefficientPath R T × R => 1 - volterra (R := R) hT p.1) (A, x) :=
    contDiffAt_const.sub hV
  have hInitial : ContDiffAt ℝ k
      (fun p : CoefficientPath R T × R => ContinuousMap.const (Icc (0 : ℝ) T) p.2) (A, x) :=
    ((ContinuousLinearMap.const (R := ℝ) (M := R) (Icc (0 : ℝ) T)).contDiff.contDiffAt.comp _
      contDiffAt_snd)
  have hInvComp : ContDiffAt ℝ k
      (fun p : CoefficientPath R T × R => Ring.inverse (1 - volterra (R := R) hT p.1)) (A, x) := by
    change ContDiffAt ℝ k
      ((Ring.inverse : (CoefficientPath R T →L[ℝ] CoefficientPath R T) → _) ∘
        fun p : CoefficientPath R T × R => 1 - volterra (R := R) hT p.1) (A, x)
    exact ContDiffAt.comp (A, x) hInvert hL
  exact hInvComp.clm_apply hInitial

/-- Any actual solution with these data agrees with the Volterra
solution on the interval. This identifies the smooth path construction
with the restriction of a global fundamental solution. -/
theorem short_solution_unique {T : ℝ} (hT : 0 ≤ T)
    {A K : CoefficientPath R T} {x : R} (hShort : T * ‖A‖ < 1)
    (hInit : extendPath hT K 0 = x)
    (hODE : ∀ t ∈ Icc (0 : ℝ) T,
      HasDerivWithinAt (extendPath hT K) (extendPath hT K t * extendPath hT A t) (Icc 0 T) t) :
    K = shortSolution hT A x := by
  have hEq : K = ContinuousMap.const _ x + volterra (R := R) hT A K := by
    ext t
    have hCont : Continuous (fun v => extendPath hT K v * extendPath hT A v) :=
      (continuous_extendPath hT _).mul (continuous_extendPath hT _)
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le t.2.1
      (continuous_extendPath hT K).continuousOn
      (fun v hv => (hODE v ⟨hv.1.le, hv.2.le.trans t.2.2⟩).hasDerivAt
        (Icc_mem_nhds hv.1 (hv.2.trans_le t.2.2)))
      (hCont.intervalIntegrable 0 t)
    rw [hInit, extendPath_apply_of_mem hT _ t.2] at h
    rw [ContinuousMap.add_apply, ContinuousMap.const_apply, volterra_apply, h]
    abel
  let B := 1 - volterra (R := R) hT A
  have hVal : B K = ContinuousMap.const _ x := by
    change K - volterra (R := R) hT A K = ContinuousMap.const _ x
    exact sub_eq_iff_eq_add.mpr hEq
  have hCancel : Ring.inverse B * B = 1 := Ring.inverse_mul_cancel B (isUnit_volterra_sub hT hShort)
  have hApply := congrArg (fun L : CoefficientPath R T →L[ℝ] CoefficientPath R T =>
    L K) hCancel
  change Ring.inverse B (B K) = K at hApply
  rw [hVal] at hApply
  exact hApply.symm

/-- Smoothness for any parameterized coefficient family taking values in
the continuous sup-norm path space. The starting value may depend on
the same parameters. -/
theorem short_solution_parameter_contDiffAt
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {T : ℝ} (hT : 0 ≤ T) {A : E → CoefficientPath R T} {x₀ : E → R}
    {p : E} {k : WithTop ENat}
    (hShort : T * ‖A p‖ < 1) (hA : ContDiffAt ℝ k A p) (hInit : ContDiffAt ℝ k x₀ p) :
    ContDiffAt ℝ k (fun y => shortSolution hT (A y) (x₀ y)) p := by
  have hPair := hA.prodMk hInit
  exact (short_solution_contDiffAt (x := x₀ p) hT hShort).comp p hPair

end EulerNonexistence.FundamentalDependence
