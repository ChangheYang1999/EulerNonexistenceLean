import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.ContinuousMap.Compact

open Filter Function Set Topology Metric
open scoped ContDiff

namespace EulerNonexistence.CoefficientPathRegularity

universe u v

variable {X Y : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  {T : Type v} [TopologicalSpace T] [CompactSpace T]

private noncomputable def evalPath
    (D : C(T, X →L[ℝ] Y)) (x : X) : C(T, Y) :=
  ⟨fun t => D t x, (ContinuousLinearMap.apply ℝ Y x).continuous.comp D.continuous⟩

private theorem evalPath_norm_bound (D : C(T, X →L[ℝ] Y)) (x : X) :
    ‖evalPath D x‖ ≤ ‖D‖ * ‖x‖ := by
  apply (ContinuousMap.norm_le _ (by positivity)).mpr
  intro t
  change ‖D t x‖ ≤ _
  exact ((D t).le_opNorm x).trans
    (mul_le_mul_of_nonneg_right (ContinuousMap.norm_coe_le_norm D t) (norm_nonneg _))

private noncomputable def pathwiseMap (D : C(T, X →L[ℝ] Y)) :
    X →L[ℝ] C(T, Y) :=
  LinearMap.mkContinuous
    { toFun := evalPath D
      map_add' := fun x y => ContinuousMap.ext (fun t => (D t).map_add x y)
      map_smul' := fun c x => ContinuousMap.ext (fun t => (D t).map_smul c x) }
    ‖D‖ (evalPath_norm_bound D)

private theorem pathwiseMap_apply (D : C(T, X →L[ℝ] Y)) (x : X) (t : T) :
    pathwiseMap D x t = D t x := rfl

/-- Turn a continuous path of bounded linear maps into an operator
valued in the continuous sup-norm path space. -/
noncomputable def pathwiseOperator :
    C(T, X →L[ℝ] Y) →L[ℝ] (X →L[ℝ] C(T, Y)) := by
  let L : C(T, X →L[ℝ] Y) →ₗ[ℝ] (X →L[ℝ] C(T, Y)) :=
    { toFun := fun D => pathwiseMap D
      map_add' := by
        intro d e
        change pathwiseMap (d + e) = pathwiseMap d + pathwiseMap e
        ext x t
        simp only [add_apply, add_apply, pathwiseMap_apply]
      map_smul' := by
        intro c d
        change pathwiseMap (c • d) = c • pathwiseMap d
        ext x t
        rfl }
  exact L.mkContinuous 1 (fun (D : C(T, X →L[ℝ] Y)) => by
    change ‖pathwiseMap D‖ ≤ 1 * ‖D‖
    have hb := (pathwiseMap D).opNorm_le_bound (norm_nonneg D) (evalPath_norm_bound D)
    simpa only [one_mul] using hb)

theorem pathwiseOperator_apply (D : C(T, X →L[ℝ] Y)) (x : X) (t : T) :
    pathwiseOperator (T := T) (X := X) (Y := Y) D x t = D t x :=
  rfl

/-- Pointwise spatial derivatives which are continuous in the sup norm
give an actual derivative with values in the sup-norm path space. The
remainder is estimated uniformly by the convex-ball mean-value estimate. -/
theorem hasFDerivAt_path_of_pointwise
    {f : X → C(T, Y)} {D : X → C(T, X →L[ℝ] Y)} {s : Set X} {x : X}
    (hs : IsOpen s) (hx : x ∈ s)
    (hD : ContinuousOn D s)
    (hPoint : ∀ y ∈ s, ∀ t, HasFDerivAt (fun z => f z t) (D y t) y) :
    HasFDerivAt f (pathwiseOperator (T := T) (X := X) (Y := Y) (D x)) x := by
  rw [hasFDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro ε hε
  have hClose : ∀ᶠ y in 𝓝 x, ‖D y - D x‖ < ε := by
    have hAt := (hD x hx).continuousAt (hs.mem_nhds hx)
    have hSub : ContinuousAt (fun y => D y - D x) x := hAt.sub continuousAt_const
    have hN : ContinuousAt (fun y => ‖D y - D x‖) x := by
      change ContinuousAt (fun y => dist (D y - D x) 0) x
      exact hSub.tendsto.dist tendsto_const_nhds
    have ht := hN.tendsto
    have hzero : ‖(0 : C(T, X →L[ℝ] Y))‖ = 0 := by
      change dist (0 : C(T, X →L[ℝ] Y)) 0 = 0
      exact dist_self _
    simp only [sub_self, hzero] at ht
    exact ht.eventually (gt_mem_nhds hε)
  have hBoth : {y | y ∈ s ∧ ‖D y - D x‖ < ε} ∈ 𝓝 x := by
    filter_upwards [hs.mem_nhds hx, hClose] with y hy hd
    exact ⟨hy, hd⟩
  obtain ⟨r, hr, hBall⟩ := Metric.mem_nhds_iff.mp hBoth
  filter_upwards [ball_mem_nhds x hr] with y hy
  have hNorm : 0 ≤ ε * ‖y - x‖ := by positivity
  apply (ContinuousMap.norm_le _ hNorm).mpr
  intro t
  let g := fun z => f z t - (D x t) z
  have hG (z : X) (hz : z ∈ ball x r) :
      HasFDerivWithinAt g (D z t - D x t) (ball x r) z :=
    ((hPoint z (hBall hz).1 t).sub (D x t).hasFDerivAt).hasFDerivWithinAt
  have hBound (z : X) (hz : z ∈ ball x r) : ‖D z t - D x t‖ ≤ ε := by
    have h := ContinuousMap.norm_coe_le_norm (D z - D x) t
    exact h.trans (hBall hz).2.le
  have h := Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le hG hBound
    (convex_ball x r) (mem_ball_self hr) hy
  rw [sub_apply, sub_apply, pathwiseOperator_apply]
  have he : g y - g x = f y t - f x t - (D x t) (y - x) := by
    dsimp [g]
    rw [map_sub]
    abel
  rw [← he]
  exact h

private theorem fderiv_as_curried_one {f : X → Y} (x : X) :
    continuousMultilinearCurryFin1 ℝ X Y (iteratedFDeriv ℝ 1 f x) = fderiv ℝ f x := by
  ext v
  simp

private theorem iterated_fderiv_as_curried_succ {f : X → Y} (n : ℕ) (x : X) :
    continuousMultilinearCurryRightEquiv' ℝ n X Y (iteratedFDeriv ℝ (n + 1) f x) =
      iteratedFDeriv ℝ n (fderiv ℝ f) x := by
  rw [iteratedFDeriv_succ_eq_comp_right]
  exact (continuousMultilinearCurryRightEquiv' ℝ n X Y).apply_symm_apply _

/-- A finite spatial derivative jet which is jointly continuous in
space and the compact time variable makes a `C^k` map into the
sup-norm continuous-path space. This theorem applies on an open
parameter set and does not require a time derivative. -/
theorem contDiffOn_path_of_joint_derivatives
    {s : Set X} (hs : IsOpen s) (k : ℕ)
    {f : X → C(T, Y)}
    (hSections : ∀ t, ContDiffOn ℝ (k : ℕ) (fun x => f x t) s)
    (hJoint : ∀ j ≤ k,
      ContinuousOn (fun p : X × T => iteratedFDeriv ℝ j (fun x => f x p.2) p.1)
        (s ×ˢ univ)) :
    ContDiffOn ℝ (k : ℕ) f s := by
  classical
  induction k generalizing Y with
  | zero =>
    apply contDiffOn_zero.mpr
    apply ContinuousMap.continuousOn_of_continuousOn_uncurry
    have hcomp := (ContinuousMultilinearMap.apply ℝ (fun _ : Fin 0 => X) Y
      (fun _ => (0 : X))).continuous.comp_continuousOn (hJoint 0 le_rfl)
    exact hcomp.congr (fun p _ => by
      change f p.1 p.2 = (iteratedFDeriv ℝ 0 (fun x => f x p.2) p.1) (fun _ => 0)
      rw [iteratedFDeriv_zero_apply])
  | succ k ih =>
    let F := fun (x : X) (t : T) => fderiv ℝ (fun y => f y t) x
    have hF : ContinuousOn (Function.uncurry F) (s ×ˢ univ) := by
      have hcomp := (continuousMultilinearCurryFin1 ℝ X Y).continuous.comp_continuousOn
        (hJoint 1 (Nat.succ_le_succ (Nat.zero_le k)))
      exact hcomp.congr (fun p _ => by
        change fderiv ℝ (fun y => f y p.2) p.1 =
          continuousMultilinearCurryFin1 ℝ X Y (iteratedFDeriv ℝ 1 (fun x => f x p.2) p.1)
        exact (fderiv_as_curried_one p.1).symm)
    let D : X → C(T, X →L[ℝ] Y) := fun x =>
      if hx : x ∈ s then
        ⟨F x, by
          have hc : Continuous (fun t : T => (x, t)) := continuous_const.prodMk continuous_id
          exact hF.comp_continuous hc (fun t => ⟨hx, trivial⟩)⟩
      else 0
    have hVal (x : X) (hx : x ∈ s) (t : T) : D x t = F x t := by
      simp only [D, dite_eq_left hx]
      rfl
    have hD : ContinuousOn D s := by
      apply ContinuousMap.continuousOn_of_continuousOn_uncurry
      exact hF.congr (by
        intro p hp
        exact hVal p.1 hp.1 p.2)
    have hSectionD : ∀ t, ContDiffOn ℝ (k : ℕ) (fun x => D x t) s := by
      intro t
      have ht : ContDiffOn ℝ ((k : WithTop ENat) + 1) (fun x => f x t) s := by
        simpa only [Nat.cast_succ] using hSections t
      have hc := ((contDiffOn_succ_iff_fderiv_of_isOpen hs).mp ht).2.2
      exact hc.congr (fun x hx => hVal x hx t)
    have hJointD : ∀ j ≤ k, ContinuousOn
        (fun p : X × T => iteratedFDeriv ℝ j (fun x => D x p.2) p.1) (s ×ˢ univ) := by
      intro j hj
      have h := (continuousMultilinearCurryRightEquiv' ℝ j X Y).continuous.comp_continuousOn
        (hJoint (j + 1) (Nat.succ_le_succ hj))
      have hFj : ContinuousOn
          (fun p : X × T => iteratedFDeriv ℝ j (fun x => F x p.2) p.1) (s ×ˢ univ) := by
        simpa only [Function.comp_def, F, iterated_fderiv_as_curried_succ] using h
      apply hFj.congr
      intro p hp
      have he : (fun x => D x p.2) =ᶠ[𝓝 p.1] (fun x => F x p.2) := by
        filter_upwards [hs.mem_nhds hp.1] with x hx
        exact hVal x hx p.2
      exact (he.iteratedFDeriv ℝ j).eq_of_nhds
    have hSmoothD : ContDiffOn ℝ (k : ℕ) D s := ih hSectionD hJointD
    have hDer (x : X) (hx : x ∈ s) : HasFDerivAt f (pathwiseOperator (T := T) (X := X) (Y := Y) (D x)) x := by
      apply hasFDerivAt_path_of_pointwise hs hx hD
      intro z hz t
      have hOne : ContDiffOn ℝ 1 (fun x => f x t) s :=
        (hSections t).of_le (by exact_mod_cast (Nat.succ_le_succ (Nat.zero_le k)))
      have hAt := hOne.contDiffAt (hs.mem_nhds hz)
      rw [hVal z hz t]
      exact (hAt.differentiableAt (by norm_num)).hasFDerivAt
    rw [show (((k + 1 : ℕ) : WithTop ENat)) = (k : WithTop ENat) + 1 by simp,
      contDiffOn_succ_iff_fderiv_of_isOpen hs]
    refine ⟨fun x hx => (hDer x hx).differentiableAt.differentiableWithinAt, by simp, ?_⟩
    have hLin : IsBoundedLinearMap ℝ
        (fun D : C(T, X →L[ℝ] Y) => pathwiseOperator (T := T) (X := X) (Y := Y) D) := by
      refine ⟨⟨fun u v => (pathwiseOperator (T := T) (X := X) (Y := Y)).map_add u v,
        fun c u => (pathwiseOperator (T := T) (X := X) (Y := Y)).map_smul c u⟩,
        1, zero_lt_one, ?_⟩
      intro D
      rw [one_mul]
      change ‖pathwiseMap D‖ ≤ ‖D‖
      exact (pathwiseMap D).opNorm_le_bound (norm_nonneg D) (evalPath_norm_bound D)
    exact (hLin.contDiff.contDiffOn.comp hSmoothD (mapsTo_univ _ _)).congr
      (fun x hx => (hDer x hx).fderiv)

end EulerNonexistence.CoefficientPathRegularity
