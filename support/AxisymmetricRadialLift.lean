import WeakDecay
import CenterDriftFactorization
import Mathlib.Analysis.InnerProductSpace.Laplacian
import Mathlib.Analysis.InnerProductSpace.ProdL2

/-! Differentiation of the genuine higher-dimensional radial lift, including its axis. -/

open Set Filter Function InnerProductSpace Asymptotics
open scoped ContDiff Topology RealInnerProductSpace

namespace CriticalEuler.AxisymmetricRadialLift

abbrev AxialSpace (E : Type*) := WithLp 2 (E × ℝ)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The physical cylindrical projection and the lift of a profile along it. -/
def cylindrical (q : AxialSpace E) : Plane := (‖q.fst‖,q.snd)

def lift (u : Scalar) (q : AxialSpace E) : ℝ := u (cylindrical q)

theorem cylindrical_continuous : Continuous (cylindrical : AxialSpace E → Plane) :=
  (WithLp.fstL 2 ℝ E ℝ).continuous.norm.prodMk (WithLp.sndL 2 ℝ E ℝ).continuous

omit [InnerProductSpace ℝ E] in
theorem cylindrical_norm_sub_le (q p : AxialSpace E) :
    ‖cylindrical q-cylindrical p‖ ≤ ‖q-p‖ := by
  rw [Prod.norm_def]
  apply max_le
  · change ‖‖q.fst‖-‖p.fst‖‖ ≤ ‖q-p‖
    exact (abs_norm_sub_norm_le _ _).trans (WithLp.norm_fst_le E (q-p))
  · exact WithLp.norm_snd_le E (q-p)

/-- The Fréchet derivative in cylindrical coordinates is recovered from the two
ordinary physical partial derivatives. -/
theorem profile_fderiv_apply (u : Scalar) (p v : Plane) :
    fderiv ℝ u p v = first u p * v.1 + second u p * v.2 := by
  have hv : v = v.1 • ((1,0) : Plane) + v.2 • ((0,1) : Plane) := by ext <;> simp
  conv_lhs => rw [hv]
  rw [map_add,map_smul,map_smul]
  simp [first,second,mul_comm]

theorem first_odd {u : Scalar} (hu : Differentiable ℝ u)
    (heven : ∀ r z, u (-r,z) = u (r,z)) (r z : ℝ) :
    first u (-r,z) = -first u (r,z) := by
  let f : ℝ → ℝ := fun x => u (x,z)
  have hf : (fun x => f (-x)) = f := funext fun x => heven x z
  have h := deriv_comp_neg (f := f) (x := r)
  rw [hf,(hasDerivAt_first (hu (r,z))).deriv,
    (hasDerivAt_first (hu (-r,z))).deriv] at h
  linarith

theorem second_even {u : Scalar} (hu : Differentiable ℝ u)
    (heven : ∀ r z, u (-r,z) = u (r,z)) (r z : ℝ) :
    second u (-r,z) = second u (r,z) := by
  have he : (fun t : ℝ => u (-r,t)) = (fun t : ℝ => u (r,t)) := funext (heven r)
  rw [← (hasDerivAt_second (hu (-r,z))).deriv, he, (hasDerivAt_second (hu (r,z))).deriv]

private theorem first_zero_on_axis {u : Scalar} (hu : Differentiable ℝ u)
    (heven : ∀ r z, u (-r,z) = u (r,z)) (z : ℝ) : first u (0,z) = 0 := by
  have h := first_odd hu heven 0 z
  simp only [neg_zero] at h
  linarith

theorem even_profile_first_factor {u : Scalar} {n : ℕ}
    (hu : ContDiff ℝ ((n+2 : ℕ) : WithTop ENat) u)
    (heven : ∀ r z, u (-r,z) = u (r,z)) :
    ∃ a : Scalar, ContDiff ℝ (n : ℕ) a ∧
      (∀ p, first u p = p.1*a p) ∧
      (∀ z, a (0,z) = first (first u) (0,z)) ∧
      (∀ r z, a (-r,z) = a (r,z)) := by
  have hn : ((n+2 : ℕ) : WithTop ENat) ≠ 0 := by exact_mod_cast (show n+2 ≠ 0 by omega)
  have h₁ : ContDiff ℝ ((n+1 : ℕ) : WithTop ENat) (first u) :=
    (hu.fderiv_right (by exact_mod_cast le_rfl :
      ((n+1 : ℕ) : WithTop ENat)+1 ≤ ((n+2 : ℕ) : WithTop ENat))).clm_apply contDiff_const
  obtain ⟨a,ha,hA,hA₀⟩ := CenterDriftFactorization.normal_difference_factor h₁
  have hEq (p : Plane) : first u p = p.1*a p := by
    rw [hA p, first_zero_on_axis (hu.differentiable hn) heven,zero_add]
  refine ⟨a,ha,hEq,hA₀,fun r z => ?_⟩
  by_cases hr : r = 0
  · simp [hr]
  · apply mul_left_cancel₀ hr
    have h := first_odd (hu.differentiable hn) heven r z
    rw [hEq (-r,z),hEq (r,z)] at h
    change (-r)*a (-r,z) = -(r*a (r,z)) at h
    linarith

/-- The derivative of the norm in a nonzero radial direction. -/
theorem hasFDerivAt_radial_norm {y : E} (hy : y ≠ 0) :
    HasFDerivAt (fun v : E => ‖v‖) (‖y‖⁻¹ • innerSL ℝ y) y := by
  have h : ‖y‖ ≠ 0 := norm_ne_zero_iff.mpr hy
  have hD := (hasStrictFDerivAt_norm_sq y).hasFDerivAt.sqrt (pow_ne_zero 2 h)
  simp only [Real.sqrt_sq_eq_abs, abs_of_nonneg (norm_nonneg _)] at hD
  have hC : (1 / (2 * ‖y‖)) * 2 = ‖y‖⁻¹ := by field_simp
  convert hD using 1
  ext v
  simp only [ContinuousLinearMap.smul_apply, smul_eq_mul,two_nsmul,ContinuousLinearMap.add_apply]
  linear_combination -((innerSL ℝ y) v)*hC

@[simp] theorem real_inner_multiplication (a b : ℝ) : inner ℝ a b = a*b := by
  change b*a = a*b
  exact mul_comm _ _

/-- Genuine gradient vector of the lifted profile. At the axis its radial
component vanishes automatically, while the quotient factor remains smooth. -/
noncomputable def gradientVector (u a : Scalar) (q : AxialSpace E) : AxialSpace E :=
  WithLp.toLp 2 (a (cylindrical q) • q.fst, second u (cylindrical q))

theorem lift_hasFDerivAt {u a : Scalar} (hu : Differentiable ℝ u)
    (ha : ∀ p, first u p = p.1*a p) (q : AxialSpace E) :
    HasFDerivAt (lift u) (innerSL ℝ (gradientVector u a q)) q := by
  by_cases hq : q.fst = 0
  · have h := (hu (cylindrical q)).hasFDerivAt.isLittleO.comp_tendsto
      (cylindrical_continuous.continuousAt (x := q)).tendsto
    have hO : (fun q' => cylindrical q'-cylindrical q) =O[𝓝 q] (fun q' => q'-q) :=
      (isBigO_iff.mpr ⟨1, Eventually.of_forall fun q' => by
        simpa using cylindrical_norm_sub_le q' q⟩)
    have hEval (q' : AxialSpace E) :
        fderiv ℝ u (cylindrical q) (cylindrical q'-cylindrical q) =
          innerSL ℝ (gradientVector u a q) (q'-q) := by
      rw [profile_fderiv_apply,ha]
      simp [gradientVector,hq,cylindrical]
    apply HasFDerivAt.of_isLittleO
    simpa only [Function.comp_def,lift,hEval] using h.trans_isBigO hO
  · have hn := (hasFDerivAt_radial_norm hq).comp q (WithLp.fstL 2 ℝ E ℝ).hasFDerivAt
    have hR := hn.prodMk (WithLp.sndL 2 ℝ E ℝ).hasFDerivAt
    have h := (hu (cylindrical q)).hasFDerivAt.comp q hR
    convert h using 1
    ext v
    rw [ContinuousLinearMap.comp_apply,profile_fderiv_apply,ha]
    have hNorm : ‖q.fst‖ ≠ 0 := norm_ne_zero_iff.mpr hq
    simp only [gradientVector,innerSL_apply_apply,WithLp.prod_inner_apply,
      real_inner_smul_left,real_inner_multiplication,ContinuousLinearMap.prod_apply,
      ContinuousLinearMap.comp_apply,ContinuousLinearMap.smul_apply,WithLp.fstL_apply,
      WithLp.sndL_apply,cylindrical,smul_eq_mul]
    change a (‖q.fst‖,q.snd)*inner ℝ q.fst v.fst +
        second u (‖q.fst‖,q.snd)*v.snd =
      ‖q.fst‖*a (‖q.fst‖,q.snd)*(‖q.fst‖⁻¹*inner ℝ q.fst v.fst) +
        second u (‖q.fst‖,q.snd)*v.snd
    field_simp

/-- An even physical C² profile lifts to a genuine C¹ function across the axis. -/
theorem lift_contDiff_one {u : Scalar} (hu : ContDiff ℝ 2 u)
    (heven : ∀ r z, u (-r,z) = u (r,z)) :
    ContDiff ℝ 1 (lift u : AxialSpace E → ℝ) := by
  obtain ⟨a,ha,hA,_,_⟩ := even_profile_first_factor (n := 0) (by norm_num; exact hu) heven
  have hD (q : AxialSpace E) := lift_hasFDerivAt (hu.differentiable (by norm_num)) hA q
  rw [contDiff_one_iff_fderiv]
  refine ⟨fun q => (hD q).differentiableAt,?_⟩
  rw [show fderiv ℝ (lift u : AxialSpace E → ℝ) =
    fun q => innerSL ℝ (gradientVector u a q) from funext fun q => (hD q).fderiv]
  apply (innerSL ℝ (E := AxialSpace E)).continuous.comp
  have h₂ : ContDiff ℝ 1 (second u) :=
    (hu.fderiv_right (by norm_num : (1 : WithTop ENat)+1 ≤ 2)).clm_apply contDiff_const
  apply (WithLp.prodContinuousLinearEquiv 2 ℝ E ℝ).symm.continuous.comp
  exact ((ha.continuous.comp cylindrical_continuous).smul
    (WithLp.fstL 2 ℝ E ℝ).continuous).prodMk (h₂.continuous.comp cylindrical_continuous)

/-- A physical even C⁴ profile has a genuine C² lift, including on the axis. -/
theorem lift_contDiff_two {u : Scalar} (hu : ContDiff ℝ 4 u)
    (heven : ∀ r z, u (-r,z) = u (r,z)) :
    ContDiff ℝ 2 (lift u : AxialSpace E → ℝ) := by
  obtain ⟨a,ha,hA,_,haEven⟩ := even_profile_first_factor (n := 2) (by norm_num; exact hu) heven
  have hdiff := hu.differentiable (by norm_num)
  have hD (q : AxialSpace E) := lift_hasFDerivAt hdiff hA q
  rw [show (2 : WithTop ENat) = 1+1 by norm_num,contDiff_succ_iff_fderiv]
  refine ⟨fun q => (hD q).differentiableAt,by simp,?_⟩
  rw [show fderiv ℝ (lift u : AxialSpace E → ℝ) =
    fun q => innerSL ℝ (gradientVector u a q) from funext fun q => (hD q).fderiv]
  apply (innerSL ℝ (E := AxialSpace E)).contDiff.comp
  have h₂ : ContDiff ℝ 2 (second u) :=
    (hu.fderiv_right (by norm_num : (2 : WithTop ENat)+1 ≤ 4)).clm_apply contDiff_const
  apply (WithLp.prodContinuousLinearEquiv 2 ℝ E ℝ).symm.contDiff.comp
  exact ((lift_contDiff_one (by exact_mod_cast ha) haEven).smul
    (WithLp.fstL 2 ℝ E ℝ).contDiff).prodMk (lift_contDiff_one h₂ (second_even hdiff heven))

/-- Exact length of the physical gradient after lifting, including at the axis. -/
theorem norm_lift_fderiv_eq {u : Scalar} (hu : ContDiff ℝ 2 u)
    (heven : ∀ r z, u (-r,z) = u (r,z)) (q : AxialSpace E) :
    ‖fderiv ℝ (lift u) q‖ = physicalGradientLength u (cylindrical q) := by
  obtain ⟨a,_,hA,_,_⟩ := even_profile_first_factor (n := 0) (by norm_num; exact hu) heven
  rw [(lift_hasFDerivAt (hu.differentiable (by norm_num)) hA q).fderiv,innerSL_apply_norm]
  rw [WithLp.prod_norm_eq_of_L2]
  simp only [gradientVector,WithLp.toLp_fst,WithLp.toLp_snd,norm_smul,Real.norm_eq_abs,
    mul_pow,sq_abs,physicalGradientLength,hA,cylindrical]
  rw [mul_comm (a _ ^ 2)]

end CriticalEuler.AxisymmetricRadialLift
