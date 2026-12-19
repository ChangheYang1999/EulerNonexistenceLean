import SmoothPathSuperposition
import ScalarCenterFlow
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

/-! Finite differentiability of the actual real autonomous flow in the
uniform continuous-path norm, with no shortness restriction. -/

open Set Filter Function MeasureTheory
open scoped ContDiff Topology Interval NNReal

namespace EulerNonexistence.SmoothActualVectorFlow

open SmoothPathSuperposition

variable {R : Type*} [NormedAddCommGroup R] [NormedSpace ℝ R] [CompleteSpace R]

abbrev Paths (R : Type*) [TopologicalSpace R] (U : ℝ) := C(Icc (0 : ℝ) U,R)
abbrev PathEnd (R : Type*) [NormedAddCommGroup R] [NormedSpace ℝ R] (U : ℝ) := Paths R U →L[ℝ] Paths R U

/-- Continue a path by constant endpoints as a function of real time. -/
noncomputable def extendPath {U : ℝ} (hU : 0 ≤ U) (p : Paths R U) (v : ℝ) : R :=
  p (projIcc 0 U hU v)

omit [NormedSpace ℝ R] [CompleteSpace R] in
theorem continuous_extendPath {U : ℝ} (hU : 0 ≤ U) (p : Paths R U) :
    Continuous (extendPath hU p) := p.continuous.comp continuous_projIcc

private noncomputable def primitivePath {U : ℝ} (hU : 0 ≤ U) (p : Paths R U) : Paths R U :=
  ⟨fun t => ∫ v in 0..(t : ℝ), extendPath hU p v,
    (intervalIntegral.continuous_primitive
      (fun a b => (continuous_extendPath hU p).intervalIntegrable a b) 0).comp continuous_subtypeVal⟩

/-- Integration from zero is a bounded linear operator on vector-valued paths. -/
noncomputable def integratePath {U : ℝ} (hU : 0 ≤ U) : PathEnd R U :=
  (show Paths R U →ₗ[ℝ] Paths R U from {
    toFun := primitivePath hU
    map_add' p q := by
      apply ContinuousMap.ext
      intro t
      change (∫ v in 0..(t : ℝ), extendPath hU p v + extendPath hU q v) =
        (∫ v in 0..(t : ℝ), extendPath hU p v) + ∫ v in 0..(t : ℝ), extendPath hU q v
      exact intervalIntegral.integral_add ((continuous_extendPath hU p).intervalIntegrable 0 t)
        ((continuous_extendPath hU q).intervalIntegrable 0 t)
    map_smul' c p := by
      apply ContinuousMap.ext
      intro t
      exact intervalIntegral.integral_smul c (extendPath hU p) }).mkContinuous U fun p => by
  apply (ContinuousMap.norm_le _ (mul_nonneg hU (norm_nonneg p))).mpr
  intro t
  have h := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := 0) (b := (t : ℝ)) (f := extendPath hU p) (C := ‖p‖)
    (fun v _ => ContinuousMap.norm_coe_le_norm p (projIcc 0 U hU v))
  rw [sub_zero,abs_of_nonneg t.2.1] at h
  exact h.trans (mul_le_mul_of_nonneg_left t.2.2 (norm_nonneg p)) |>.trans_eq (mul_comm _ _)

omit [CompleteSpace R] in
@[simp] theorem integratePath_apply {U : ℝ} (hU : 0 ≤ U) (p : Paths R U) (t : Icc (0 : ℝ) U) :
    integratePath hU p t = ∫ v in 0..(t : ℝ), extendPath hU p v := rfl

/-- Exponential multiplication is a linear map on every compact path window. -/
noncomputable def exponentialWeight {U : ℝ} (α : ℝ) : PathEnd R U :=
  let rate : C(Icc (0 : ℝ) U,ℝ) := ⟨fun t => Real.exp (α*t),
    Real.continuous_exp.comp (continuous_const.mul continuous_subtypeVal)⟩
  let scale : C(ℝ,R →L[ℝ] R) := ⟨ContinuousLinearMap.lsmul ℝ ℝ,
    (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] R →L[ℝ] R).continuous⟩
  pathOperator (T := Icc (0 : ℝ) U) (E := R) (F := R) (scale.comp rate)

omit [CompleteSpace R] in
@[simp] theorem exponentialWeight_apply {U : ℝ} (α : ℝ) (p : Paths R U) (t : Icc (0 : ℝ) U) :
    exponentialWeight α p t = Real.exp (α*t) • p t := rfl

omit [CompleteSpace R] in
theorem exponentialWeight_cancels {U : ℝ} (α : ℝ) (p : Paths R U) :
    exponentialWeight α (exponentialWeight (-α) p) = p := by
  ext t
  rw [exponentialWeight_apply,exponentialWeight_apply,smul_smul,← Real.exp_add]
  have he : α*(t : ℝ) + -α*(t : ℝ)=0 := by ring
  rw [he,Real.exp_zero,one_smul]

omit [CompleteSpace R] in
/-- Exponential conjugation makes the actual Volterra variation small on
any finite window. Its operator norm is bounded by K/α independently of U. -/
theorem weighted_variation_operator_bound {U : ℝ} (hU : 0 ≤ U) {α K : ℝ} (hα : 0 < α)
    (hK : 0 ≤ K) (D : C(Icc (0 : ℝ) U,R →L[ℝ] R)) (hD : ∀ t, ‖D t‖ ≤ K) :
    ‖(exponentialWeight (-α)).comp ((integratePath hU).comp
      ((pathOperator (T := Icc (0 : ℝ) U) (E := R) (F := R) D).comp (exponentialWeight α)))‖ ≤ K/α := by
  let V : PathEnd R U := integratePath hU
  let L : PathEnd R U := (exponentialWeight (-α)).comp (V.comp ((pathOperator (T := Icc (0 : ℝ) U) (E := R) (F := R) D).comp (exponentialWeight α)))
  apply L.opNorm_le_bound (div_nonneg hK hα.le)
  intro q
  apply (ContinuousMap.norm_le _ (mul_nonneg (div_nonneg hK hα.le) (norm_nonneg q))).mpr
  intro t
  let Q := fun v => projIcc 0 U hU v
  let Kt := fun v : ℝ => Real.exp (α*(v-(t : ℝ)))
  let F := fun v : ℝ => Kt v • D (Q v) (q (Q v))
  have hI : L q t = ∫ v in 0..(t : ℝ), F v := by
    simp only [L,V,ContinuousLinearMap.comp_apply,exponentialWeight_apply,integratePath_apply]
    rw [← intervalIntegral.integral_smul]
    apply intervalIntegral.integral_congr
    intro v hv
    rw [uIcc_of_le t.2.1] at hv
    have hv' : v ∈ Icc 0 U := ⟨hv.1,hv.2.trans t.2.2⟩
    change Real.exp (-α*(t : ℝ)) •
      pathOperator (T := Icc (0 : ℝ) U) (E := R) (F := R) D (exponentialWeight α q) (Q v) = Kt v • D (Q v) (q (Q v))
    rw [pathOperator_apply,exponentialWeight_apply,map_smul,smul_smul,← Real.exp_add]
    have h : (-α*(t : ℝ)+α*(Q v : ℝ)) = α*(v-(t : ℝ)) := by
      rw [show Q v = ⟨v,hv'⟩ from projIcc_of_mem hU hv']
      dsimp
      ring
    rw [h]
  have hCb : Continuous (fun v => (K*‖q‖)*Kt v) := by dsimp [Kt]; fun_prop
  have hB := intervalIntegral.norm_integral_le_of_norm_le (μ := volume) (f := F) t.2.1
    (Eventually.of_forall fun v _ => by
      change ‖Kt v • D (Q v) (q (Q v))‖ ≤ (K*‖q‖)*Kt v
      rw [norm_smul,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _),mul_comm]
      exact mul_le_mul_of_nonneg_right
        (((D (Q v)).le_opNorm _).trans (mul_le_mul (hD (Q v))
          (ContinuousMap.norm_coe_le_norm q (Q v)) (norm_nonneg _) hK)) (Real.exp_pos _).le)
    (hCb.intervalIntegrable 0 t)
  let primitive := fun v => (K*‖q‖/α)*Kt v
  have hPrimitive (v : ℝ) : HasDerivAt primitive ((K*‖q‖)*Kt v) v := by
    have hh := (((((hasDerivAt_id v).sub_const (t : ℝ)).const_mul α).exp).const_mul (K*‖q‖/α))
    refine hh.congr_deriv ?_
    dsimp [Kt]
    field_simp [ne_of_gt hα]
  have hEval := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (a := 0) (b := (t : ℝ)) (fun v _ => hPrimitive v) (hCb.intervalIntegrable 0 t)
  rw [hI]
  refine hB.trans ?_
  rw [hEval]
  have hP : primitive (t : ℝ) = (K/α)*‖q‖ := by
    simp only [primitive,Kt,sub_self,mul_zero,Real.exp_zero,mul_one]
    ring
  have hP₀ : 0 ≤ primitive 0 := mul_nonneg (div_nonneg (mul_nonneg hK (norm_nonneg q)) hα.le)
    (Real.exp_pos _).le
  linarith

private noncomputable def equivalenceOfUnit {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] (U : (X →L[ℝ] X)ˣ) : X ≃L[ℝ] X where
  toLinearEquiv := { ((U : X →L[ℝ] X).toLinearMap) with
    invFun := (↑U⁻¹ : X →L[ℝ] X)
    left_inv := by
      intro x
      change (↑U⁻¹ : X →L[ℝ] X) ((U : X →L[ℝ] X) x) = x
      have h : (↑U⁻¹ : X →L[ℝ] X) * (↑U : X →L[ℝ] X) = 1 := by simp
      exact congrArg (fun A : X →L[ℝ] X => A x) h
    right_inv := by
      intro x
      change (U : X →L[ℝ] X) ((↑U⁻¹ : X →L[ℝ] X) x) = x
      have h : (↑U : X →L[ℝ] X) * (↑U⁻¹ : X →L[ℝ] X) = 1 := by simp
      exact congrArg (fun A : X →L[ℝ] X => A x) h }
  continuous_toFun := (U : X →L[ℝ] X).continuous
  continuous_invFun := (↑U⁻¹ : X →L[ℝ] X).continuous

/-- The actual finite-window flow path is Cᵏ in the initial point.
The window is arbitrary. Exponential weighting and the Banach inverse
theorem are applied to the actual path equation. -/
theorem actual_flow_path_contDiff {g : R → R} {Φ : R → ℝ → R} {K : ℝ≥0} {U : ℝ} {n : ℕ}
    (hU : 0 ≤ U) (hn : 1 ≤ n) (hg : ContDiff ℝ (n : ℕ) g) (hLip : LipschitzWith K g)
    (h₀ : ∀ x, Φ x 0 = x) (hD : ∀ x u, HasDerivAt (Φ x) (g (Φ x u)) u) :
    ∃ P : R → Paths R U, ContDiff ℝ (n : ℕ) P ∧ ∀ x t, P x t = Φ x t := by
  let T : Type := Icc (0 : ℝ) U
  let Cg : C(R,R) := ⟨g,hg.continuous⟩
  let V : PathEnd R U := integratePath hU
  let α₀ := (K : ℝ)+1
  let W : PathEnd R U := exponentialWeight (-α₀)
  let A : PathEnd R U := exponentialWeight α₀
  let constMap : R →L[ℝ] Paths R U := ContinuousLinearMap.const ℝ T
  let S : Paths R U → Paths R U := fun p => Cg.comp p
  let H : Paths R U → Paths R U := fun p => p-W (V (S (A p)))
  let P (x : R) : Paths R U := ⟨fun t => Φ x t,
    (continuous_iff_continuousAt.mpr fun v => (hD x v).continuousAt).comp continuous_subtypeVal⟩
  have hP : Continuous P := by
    let K₁ : ℝ≥0 := ⟨Real.exp ((K : ℝ)*U),(Real.exp_pos _).le⟩
    apply (show LipschitzWith K₁ P from LipschitzWith.of_dist_le_mul (fun x y => ?_)).continuous
    rw [dist_eq_norm]
    apply (ContinuousMap.norm_le _ (mul_nonneg (Real.exp_pos _).le dist_nonneg)).mpr
    intro t
    change ‖Φ x t - Φ y t‖ ≤ Real.exp ((K : ℝ)*U) * dist x y
    rw [← dist_eq_norm,mul_comm]
    exact (ScalarCenterFlow.autonomous_flow_distance_upper hLip h₀ hD x y t.2.1).trans
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left t.2.2 K.coe_nonneg)) dist_nonneg)
  have hIntegral (x : R) : P x - V (S (P x)) = constMap x := by
    ext t
    change Φ x t - V (S (P x)) t = x
    have hEqV : V (S (P x)) t = ∫ v in 0..(t : ℝ), g (Φ x v) := by
      rw [show V (S (P x)) t = _ from integratePath_apply hU _ t]
      apply intervalIntegral.integral_congr
      intro v hv
      rw [uIcc_of_le t.2.1] at hv
      have hv' : v ∈ Icc 0 U := ⟨hv.1,hv.2.trans t.2.2⟩
      change g (P x (projIcc 0 U hU v)) = g (Φ x v)
      rw [projIcc_of_mem hU hv']
      rfl
    have hCont : Continuous (fun v => g (Φ x v)) :=
      hg.continuous.comp (continuous_iff_continuousAt.mpr fun v => (hD x v).continuousAt)
    rw [hEqV, intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun v _ => hD x v) (hCont.intervalIntegrable 0 t),h₀,sub_sub_cancel]
  have hPath (p : Paths R U) : A (W p) = p := exponentialWeight_cancels α₀ p
  have hAct (x : R) : H (W (P x)) = W (constMap x) := by
    change W (P x) - W (V (S (A (W (P x))))) = W (constMap x)
    rw [hPath,← map_sub,hIntegral]
  have hreg : ContDiff ℝ (n : ℕ) H :=
    contDiff_id.sub (W.contDiff.comp (V.contDiff.comp ((contDiff_postcomp (g := Cg) hg).comp A.contDiff)))
  have hOne : (1 : WithTop ENat) ≤ (n : WithTop ENat) := by exact_mod_cast hn
  have hg₁ : ContDiff ℝ 1 g := hg.of_le hOne
  let D : C(R,R →L[ℝ] R) := ⟨fderiv ℝ g,hg₁.continuous_fderiv one_ne_zero⟩
  refine ⟨P,contDiff_iff_contDiffAt.mpr ?_,fun _ _ => rfl⟩
  intro x
  let p := W (P x)
  let T₁ : PathEnd R U := W.comp (V.comp ((pathOperator (T := T) (E := R) (F := R) (D.comp (A p))).comp A))
  have hpT : ‖T₁‖ ≤ (K : ℝ)/α₀ := weighted_variation_operator_bound hU
    (show 0 < α₀ by dsimp [α₀]; positivity) K.coe_nonneg _
    (fun t => norm_fderiv_le_of_lipschitz ℝ hLip)
  have hα : 0 < α₀ := by dsimp [α₀]; positivity
  have hSmall : ‖T₁‖ < 1 := hpT.trans_lt ((div_lt_iff₀ hα).mpr (by dsimp [α₀]; linarith))
  have hUnit : IsUnit (1 - T₁) := isUnit_one_sub_of_norm_lt_one (x := T₁) hSmall
  obtain ⟨J,hJ⟩ := hUnit
  let E := equivalenceOfUnit J
  have hE : (E : PathEnd R U) = 1 - T₁ := hJ
  have hSD : HasFDerivAt S (pathOperator (T := T) (E := R) (F := R) (D.comp (A p))) (A p) := hasFDerivAt_postcomp hg₁ _
  have hFull : HasFDerivAt H (E : PathEnd R U) p := by
    rw [hE]
    exact (hasFDerivAt_id p).sub (W.hasFDerivAt.comp p (V.hasFDerivAt.comp p (hSD.comp p A.hasFDerivAt)))
  have hn₀ : (n : WithTop ENat) ≠ 0 := by exact_mod_cast Nat.ne_zero_of_lt hn
  let Q := hreg.contDiffAt.localInverse hFull hn₀
  have hQ : ContDiffAt ℝ (n : ℕ) Q (W (constMap x)) := by
    rw [← hAct]
    exact hreg.contDiffAt.to_localInverse hFull hn₀
  have hLocal : (fun y => Q (W (constMap y))) =ᶠ[𝓝 x] (fun y => W (P y)) := by
    have heq : ∀ᶠ u in 𝓝 p, Q (H u) = u :=
      (hreg.contDiffAt.hasStrictFDerivAt hFull hn₀).eventually_left_inverse
    have hCont : ContinuousAt (fun y => W (P y)) x := W.continuous.continuousAt.comp hP.continuousAt
    filter_upwards [hCont.tendsto.eventually heq] with y hy
    exact (hAct y) ▸ hy
  have hT : ContDiffAt ℝ (n : ℕ) (fun y => W (P y)) x :=
    (hQ.comp x (W.contDiff.comp constMap.contDiff).contDiffAt).congr_of_eventuallyEq hLocal.symm
  have hF : ContDiffAt ℝ (n : ℕ) (fun y => A (W (P y))) x := A.contDiff.contDiffAt.comp x hT
  exact hF.congr_of_eventuallyEq (Eventually.of_forall fun y => (hPath (P y)).symm)

end EulerNonexistence.SmoothActualVectorFlow
