import Mathlib
import CoefficientPathRegularity

/-! A finite smooth vector field acts smoothly on compact continuous paths. -/

open Set Filter Metric Function
open scoped ContDiff Topology

namespace EulerNonexistence.SmoothPathSuperposition

universe u v
variable {T : Type u} [TopologicalSpace T] [CompactSpace T]
variable {E F : Type v} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]

private noncomputable def applyAtEveryTime (D : C(T,E →L[ℝ] F)) (q : C(T,E)) : C(T,F) :=
  ⟨fun t => D t (q t), D.continuous.clm_apply q.continuous⟩

private theorem applyAtEveryTime_bound (D : C(T,E →L[ℝ] F)) (q : C(T,E)) :
    ‖applyAtEveryTime D q‖ ≤ ‖D‖ * ‖q‖ := by
  have h₀ : 0 ≤ ‖D‖ * ‖q‖ := mul_nonneg (norm_nonneg D) (norm_nonneg q)
  apply (ContinuousMap.norm_le (applyAtEveryTime D q) h₀).mpr
  intro t
  exact ((D t).le_opNorm (q t)).trans (mul_le_mul
    (ContinuousMap.norm_coe_le_norm D t) (ContinuousMap.norm_coe_le_norm q t)
    (norm_nonneg (q t)) (norm_nonneg D))

private noncomputable def operatorOnPaths (D : C(T,E →L[ℝ] F)) : C(T,E) →L[ℝ] C(T,F) :=
  (show C(T,E) →ₗ[ℝ] C(T,F) from {
    toFun := applyAtEveryTime D
    map_add' a b := ContinuousMap.ext fun t => (D t).map_add (a t) (b t)
    map_smul' c a := ContinuousMap.ext fun t => (D t).map_smul c (a t) }).mkContinuous
  ‖D‖ (applyAtEveryTime_bound D)

/-- A continuous path of bounded linear operators acts pointwise as
one bounded linear operator in the uniform path norm. -/
noncomputable def pathOperator : C(T,E →L[ℝ] F) →L[ℝ] (C(T,E) →L[ℝ] C(T,F)) := by
  let L : C(T,E →L[ℝ] F) →ₗ[ℝ] (C(T,E) →L[ℝ] C(T,F)) := {
    toFun := operatorOnPaths
    map_add' x y := by
      apply ContinuousLinearMap.ext
      intro q
      apply ContinuousMap.ext
      intro t
      rfl
    map_smul' c x := by
      apply ContinuousLinearMap.ext
      intro q
      apply ContinuousMap.ext
      intro t
      rfl }
  refine L.mkContinuous 1 (fun (D : C(T,E →L[ℝ] F)) => ?_)
  change ‖operatorOnPaths D‖ ≤ 1 * ‖D‖
  rw [one_mul]
  exact (operatorOnPaths D).opNorm_le_bound (norm_nonneg D) (fun q => applyAtEveryTime_bound D q)

@[simp] theorem pathOperator_apply (D : C(T,E →L[ℝ] F)) (q : C(T,E)) (t : T) :
    pathOperator (T := T) (E := E) (F := F) D q t = D t (q t) := rfl

theorem pathOperator_norm_le (D : C(T,E →L[ℝ] F)) :
    ‖pathOperator (T := T) (E := E) (F := F) D‖ ≤ ‖D‖ :=
  (operatorOnPaths D).opNorm_le_bound (norm_nonneg D) (fun q => applyAtEveryTime_bound D q)

/-- The differential of the actual vector field superposition is its
physical Jacobian, applied pointwise to the perturbation path. -/
theorem hasFDerivAt_postcomp {g : C(E,F)} (hg : ContDiff ℝ 1 (g : E → F))
    (p : C(T,E)) :
    HasFDerivAt (fun q : C(T,E) => g.comp q)
      (pathOperator (T := T) (E := E) (F := F) ((⟨fderiv ℝ g,hg.continuous_fderiv one_ne_zero⟩ : C(E,E →L[ℝ] F)).comp p)) p := by
  let D : C(E,E →L[ℝ] F) := ⟨fderiv ℝ g,hg.continuous_fderiv one_ne_zero⟩
  have hGc (x : E) : HasFDerivAt g (D x) x := ((hg.differentiable one_ne_zero) x).hasFDerivAt
  rw [hasFDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro ε hε
  have hPost : Continuous (fun q : C(T,E) => D.comp q) := ContinuousMap.continuous_postcomp D
  have hC : Continuous (fun q : C(T,E) => ‖D.comp q - D.comp p‖) := by
    have hdist : Continuous (fun q : C(T,E) => dist (D.comp q) (D.comp p)) :=
      hPost.dist continuous_const
    refine hdist.congr fun q => ?_
    change dist (BoundedContinuousFunction.mkOfCompact (D.comp q))
      (BoundedContinuousFunction.mkOfCompact (D.comp p)) =
      ‖BoundedContinuousFunction.mkOfCompact (D.comp q) -
        BoundedContinuousFunction.mkOfCompact (D.comp p)‖
    exact dist_eq_norm
      (BoundedContinuousFunction.mkOfCompact (D.comp q))
      (BoundedContinuousFunction.mkOfCompact (D.comp p))
  have hZ : ‖D.comp p - D.comp p‖ = 0 := by
    rw [sub_self]
    change dist (0 : C(T,E →L[ℝ] F)) 0 = 0
    exact dist_self _
  have hNear : {q : C(T,E) | ‖D.comp q - D.comp p‖ < ε} ∈ 𝓝 p :=
    hC.continuousAt (hZ.symm ▸ Iio_mem_nhds hε : Iio ε ∈ 𝓝 ‖D.comp p-D.comp p‖)
  obtain ⟨r, hr, hBall⟩ := Metric.mem_nhds_iff.mp hNear
  filter_upwards [ball_mem_nhds p hr] with q hq
  apply (ContinuousMap.norm_le _ (mul_nonneg hε.le (norm_nonneg _))).mpr
  intro t
  let L := ContinuousMap.evalCLM (R := ℝ) (M := E) t
  have hL : ‖L‖ ≤ 1 := L.opNorm_le_bound zero_le_one fun z => by
    simpa only [L,ContinuousMap.evalCLM_apply,one_mul] using ContinuousMap.norm_coe_le_norm z t
  let A (z : C(T,E)) := g (z t) - D (p t) (z t)
  let J (z : C(T,E)) := (D (z t) - D (p t)).comp L
  have hJ (z : C(T,E)) (hz : z ∈ ball p r) :
      HasFDerivWithinAt A (J z) (ball p r) z := by
    exact (((hGc (z t)).sub (D (p t)).hasFDerivAt).comp z L.hasFDerivAt).hasFDerivWithinAt
  have hBound (z : C(T,E)) (hz : z ∈ ball p r) : ‖J z‖ ≤ ε := by
    have h := ContinuousMap.norm_coe_le_norm (D.comp z - D.comp p) t
    have he : ‖D (z t) - D (p t)‖ ≤ ε := h.trans (hBall hz).le
    calc
      _ ≤ ‖D (z t) - D (p t)‖ * ‖L‖ := ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ ‖D (z t) - D (p t)‖ * 1 := mul_le_mul_of_nonneg_left hL (norm_nonneg _)
      _ ≤ ε := by simpa only [mul_one] using he
  have hErr := Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le
    hJ hBound (convex_ball p r) (mem_ball_self hr) hq
  have he : A q - A p = g (q t) - g (p t) - D (p t) (q t - p t) := by
    dsimp [A]
    rw [map_sub]
    abel
  simpa only [he,sub_apply,ContinuousMap.comp_apply,pathOperator_apply] using hErr

/-- The actual vector field superposition retains every prescribed finite
order of spatial differentiability in the uniform path norm. -/
theorem contDiff_postcomp {n : ℕ} {g : C(E,F)} (hg : ContDiff ℝ (n : ℕ) (g : E → F)) :
    ContDiff ℝ (n : ℕ) (fun q : C(T,E) => g.comp q) := by
  induction n generalizing F with
  | zero => exact contDiff_zero.mpr (ContinuousMap.continuous_postcomp g)
  | succ n ih =>
    have hn₁ : (1 : WithTop ENat) ≤ ((n+1 : ℕ) : WithTop ENat) := by exact_mod_cast Nat.succ_pos n
    have hg₁ := hg.of_le hn₁
    let D : C(E,E →L[ℝ] F) := ⟨fderiv ℝ g,hg₁.continuous_fderiv one_ne_zero⟩
    have hD : ContDiff ℝ (n : ℕ) (D : E → E →L[ℝ] F) := hg.fderiv_right (by exact_mod_cast le_rfl)
    rw [Nat.cast_succ,contDiff_succ_iff_fderiv]
    refine ⟨fun p => (hasFDerivAt_postcomp hg₁ p).differentiableAt,by simp,?_⟩
    have h := (pathOperator (T := T) (E := E) (F := F)).contDiff.comp (ih hD)
    have he : fderiv ℝ (fun p : C(T,E) => g.comp p) = fun p => pathOperator (T := T) (E := E) (F := F) (D.comp p) :=
      funext fun p => (hasFDerivAt_postcomp hg₁ p).fderiv
    rw [he]
    exact h

end EulerNonexistence.SmoothPathSuperposition
