import VacuumWallConformal
import InletAnalyticWall
import StationaryWallRecenter
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

/-! The two signed sides of a regular wall agree locally under flattening. -/

open Filter Set Function
open scoped Topology ContDiff

namespace CriticalEuler.DirichletWallSide

open Flow VacuumWallConformal StationaryWallRecenter

noncomputable section

/-- Positive transverse derivative and the exact zero trace give the full
local equivalence between the two signs, uniformly along the wall. -/
theorem vertical_sign_of_wall {f : Plane → ℝ}
    (hf : ContDiffAt ℝ 1 f (0,0))
    (hTrace : ∀ᶠ x : ℝ in 𝓝 0, f (x,0) = 0)
    (hd : 0 < fderiv ℝ f (0,0) zBasis) :
    ∀ᶠ p : Plane in 𝓝 (0,0), (0 < f p ↔ 0 < p.2) ∧ (f p < 0 ↔ p.2 < 0) := by
  let K := ContinuousLinearMap.apply ℝ ℝ zBasis
  have hDf : ContinuousAt (fun p => fderiv ℝ f p zBasis) (0,0) :=
    K.continuous.continuousAt.comp (hf.continuousAt_fderiv (by norm_num))
  have hNear := (hf.eventually (by norm_num)).and (continuousAt_const.eventually_lt hDf hd)
  obtain ⟨r,hr,hBall⟩ := Metric.mem_nhds_iff.mp hNear
  obtain ⟨s,hs,hAxis⟩ := Metric.mem_nhds_iff.mp hTrace
  let d := min r s
  have hd' : 0 < d := lt_min hr hs
  filter_upwards [Metric.ball_mem_nhds ((0,0) : Plane) hd'] with p hp
  have hpNorm : |p.1| < d ∧ |p.2| < d := by
    change max (dist p.1 0) (dist p.2 0) < d at hp
    simpa only [Real.dist_eq,sub_zero,max_lt_iff] using hp
  have hAxis' : f (p.1,0) = 0 := hAxis (by
    rw [Metric.mem_ball,dist_zero_right,Real.norm_eq_abs]
    exact hpNorm.1.trans_le (min_le_right _ _))
  have hOpen : ∀ y ∈ Ioo (-d) d, (p.1,y) ∈ Metric.ball ((0,0) : Plane) r := by
    intro y hy
    change max (dist p.1 0) (dist y 0) < r
    rw [max_lt_iff,Real.dist_eq,Real.dist_eq,sub_zero,sub_zero]
    exact ⟨hpNorm.1.trans_le (min_le_left _ _),(abs_lt.mpr hy).trans_le (min_le_left _ _)⟩
  let g : ℝ → ℝ := fun y => f (p.1,y)
  have hDer (y : ℝ) (hy : y ∈ Ioo (-d) d) :
      HasDerivAt g (fderiv ℝ f (p.1,y) zBasis) y := by
    have hC : ContDiffAt ℝ 1 f (p.1,y) := (hBall (hOpen y hy)).1
    have hLine : HasDerivAt (fun z : ℝ => (p.1,z)) zBasis y :=
      (hasFDerivAt_prodMk_right (𝕜 := ℝ) p.1 y).hasDerivAt
    exact (hC.differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt y hLine
  have hInc : StrictMonoOn g (Ioo (-d) d) := by
    apply strictMonoOn_of_deriv_pos (convex_Ioo _ _)
      (fun y hy => (hDer y hy).continuousAt.continuousWithinAt)
    intro y hy
    have hy' : y ∈ Ioo (-d) d := interior_subset hy
    rw [(hDer y hy').deriv]
    exact (hBall (hOpen y hy')).2
  have h0 : (0 : ℝ) ∈ Ioo (-d) d := ⟨neg_lt_zero.mpr hd',hd'⟩
  have hp₂ : p.2 ∈ Ioo (-d) d := abs_lt.mp hpNorm.2
  have hG₀ : g 0 = 0 := hAxis'
  have hGp : g p.2 = f p := rfl
  exact ⟨by simpa only [hG₀,hGp] using hInc.lt_iff_lt h0 hp₂,
    by simpa only [hG₀,hGp] using hInc.lt_iff_lt hp₂ h0⟩

/-- A local regular function vanishing on the straight edge has one of the
two exact side orientations. -/
theorem signed_vertical_sign_of_wall {f : Plane → ℝ}
    (hf : ContDiffAt ℝ 1 f (0,0))
    (hTrace : ∀ᶠ x : ℝ in 𝓝 0, f (x,0) = 0)
    (hd : fderiv ℝ f (0,0) zBasis ≠ 0) :
    ∃ ε : ℝ, ε*ε = 1 ∧ ∀ᶠ p : Plane in 𝓝 (0,0), 0 < f p ↔ 0 < ε*p.2 := by
  obtain hh | hh := lt_or_gt_of_ne hd
  · have hDf : fderiv ℝ (-f) (0,0) zBasis = -fderiv ℝ f (0,0) zBasis := by
      rw [(hf.differentiableAt one_ne_zero).hasFDerivAt.neg.fderiv]
      rfl
    have hTrace' : ∀ᶠ x : ℝ in 𝓝 0, (-f) (x,0) = 0 := by
      filter_upwards [hTrace] with x hx
      simp [hx]
    have hD' : 0 < fderiv ℝ (-f) (0,0) zBasis := by rw [hDf]; exact neg_pos.mpr hh
    have hs := vertical_sign_of_wall (f := -f) hf.neg hTrace' hD'
    refine ⟨-1,by norm_num,?_⟩
    filter_upwards [hs] with p hp
    simpa only [Pi.neg_apply,neg_lt_zero,neg_mul,one_mul,neg_pos] using hp.2
  · refine ⟨1,by norm_num,?_⟩
    filter_upwards [vertical_sign_of_wall hf hTrace hh] with p hp
    simpa only [one_mul] using hp.1

/-- A nonsingular derivative for a plane map is its actual real local
coordinate equivalence. -/
theorem chart_linear_equiv {Y : Plane → Plane} {p : Plane}
    (hY : ContDiffAt ℝ 2 Y p) (hDet : (fderiv ℝ Y p).det = 1) :
    ∃ A : Plane ≃L[ℝ] Plane, HasStrictFDerivAt Y (A : Flow.End) p := by
  let D : Flow.End := fderiv ℝ Y p
  have hUnit : IsUnit D.toLinearMap.det := by
    change IsUnit D.det
    rw [hDet]
    exact isUnit_one
  let A : Plane ≃L[ℝ] Plane := (LinearMap.equivOfIsUnitDet hUnit).toContinuousLinearEquiv
  have hA : (A : Flow.End) = D := by
    apply ContinuousLinearMap.ext
    intro x
    exact DFunLike.congr_fun (LinearMap.coe_equivOfIsUnitDet hUnit) x
  refine ⟨A,hY.hasStrictFDerivAt ?_ (by norm_num)⟩
  rw [hA]
  exact (hY.differentiableAt (by norm_num)).hasFDerivAt

/-- A local plane coordinate transformation that fixes the tangential
parameter has a nonzero derivative in the other coordinate. -/
theorem transverse_deriv_ne_zero {T : Plane → Plane} {A : Plane ≃L[ℝ] Plane}
    (hT : HasFDerivAt T (A : Flow.End) (0,0))
    (hTrace : ∀ᶠ t : ℝ in 𝓝 0, T (t,0) = (t,0)) :
    (A zBasis).2 ≠ 0 := by
  have hL : HasDerivAt (fun t : ℝ => (t,(0 : ℝ))) xBasis 0 :=
    (hasFDerivAt_prodMk_left (𝕜 := ℝ) (0 : ℝ) (0 : ℝ)).hasDerivAt
  have hA : A xBasis = xBasis :=
    (hT.comp_hasDerivAt (f := fun t : ℝ => (t,(0 : ℝ))) (0 : ℝ) hL).unique
      (hL.congr_of_eventuallyEq hTrace)
  intro hZ
  obtain ⟨p,hp⟩ := A.surjective zBasis
  have he := column_decomposition (A : Flow.End) p
  have hs := congrArg Prod.snd he
  rw [show (A : Flow.End) p = A p from rfl, hp,
    show (A : Flow.End) xBasis = A xBasis from rfl, hA,
    show (A : Flow.End) zBasis = A zBasis from rfl] at hs
  change (A (0,1)).2 = 0 at hZ
  simp [xBasis,zBasis,Prod.smul_def,hZ] at hs


/-- A locally invertible smooth plane map preserving the actual wall
parameter determines both sides and transports full neighborhoods. -/
theorem straight_wall_coordinate_sides {T R : Plane → Plane}
    (hT : ContDiffAt ℝ 2 T (0,0)) (hR : ContDiffAt ℝ 2 R (T (0,0)))
    (hRT : R ∘ T =ᶠ[𝓝 ((0,0) : Plane)] id)
    (hTrace : ∀ᶠ t : ℝ in 𝓝 0, T (t,0) = (t,0)) {e : ℝ} (he : e*e = 1) :
    T (0,0) = (0,0) ∧ Filter.map T (𝓝 (0,0)) = 𝓝 (0,0) ∧
      ∃ ε : ℝ, ε*ε = 1 ∧ ∀ᶠ p : Plane in 𝓝 (0,0), 0 < ε*(T p).2 ↔ 0 < e*p.2 := by
  let D : Flow.End := fderiv ℝ T (0,0)
  let G : Flow.End := fderiv ℝ R (T (0,0))
  have hTd : HasFDerivAt T D (0,0) := (hT.differentiableAt (by norm_num)).hasFDerivAt
  have hRd : HasFDerivAt R G (T (0,0)) := (hR.differentiableAt (by norm_num)).hasFDerivAt
  have hGD : G.comp D = ContinuousLinearMap.id ℝ Plane :=
    ((hRd.comp ((0,0) : Plane) hTd).congr_of_eventuallyEq hRT.symm).unique (hasFDerivAt_id _)
  have hInv : Function.LeftInverse G D := fun x => DFunLike.congr_fun hGD x
  let A := (LinearEquiv.ofInjectiveEndo D.toLinearMap hInv.injective).toContinuousLinearEquiv
  have hA : (A : Flow.End) = D := by ext x <;> rfl
  have hEq : (fun t : ℝ => T (t,0)) =ᶠ[𝓝 0] (fun t => (t,0)) := hTrace
  have h₀ : T (0,0) = (0,0) := hEq.eq_of_nhds
  have hT' : HasFDerivAt T (A : Flow.End) (0,0) := hA.symm ▸ hTd
  refine ⟨h₀,?_,?_⟩
  · calc
      _ = 𝓝 (T (0,0)) := (hT.hasStrictFDerivAt hT' (by norm_num)).map_nhds_eq_of_equiv
      _ = _ := congrArg nhds h₀
  have hS : HasFDerivAt (fun p => (T p).2)
      ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (A : Flow.End)) (0,0) :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp (0,0) hT'
  have hNZ : fderiv ℝ (fun p => (T p).2) (0,0) zBasis ≠ 0 := by
    rw [hS.fderiv]
    exact transverse_deriv_ne_zero hT' hTrace
  have hSmooth := (contDiff_snd.contDiffAt (x := T (0,0))).comp (0,0)
    (hT.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2))
  have hWall : ∀ᶠ t : ℝ in 𝓝 0, (T (t,0)).2 = 0 :=
    hTrace.mono (fun _ ht => congrArg Prod.snd ht)
  have hDneg : fderiv ℝ (-(fun p => (T p).2)) (0,0) zBasis =
      -fderiv ℝ (fun p => (T p).2) (0,0) zBasis := by
    rw [hS.neg.fderiv, hS.fderiv]
    rfl
  have eCases : e = 1 ∨ e = -1 := by
    have h := mul_eq_zero.mp (show (e-1)*(e+1) = 0 by nlinarith only [he])
    exact h.imp (fun h => by linarith) (fun h => by linarith)
  rcases lt_or_gt_of_ne hNZ with hn | hp
  · have hu : ContDiffAt ℝ 1 (-(fun p => (T p).2)) (0,0) := hSmooth.neg
    have hTr : ∀ᶠ t : ℝ in 𝓝 0, (-(fun p => (T p).2)) (t,0) = 0 := by
      filter_upwards [hWall] with t ht
      simp [ht]
    have H := vertical_sign_of_wall hu hTr (by rw [hDneg]; exact neg_pos.mpr hn)
    refine ⟨-e,by nlinarith only [he],?_⟩
    rcases eCases with rfl | rfl
    · filter_upwards [H] with p hp
      simpa only [Pi.neg_apply, neg_mul, one_mul] using hp.1
    · filter_upwards [H] with p hp
      simpa only [Pi.neg_apply,neg_neg,one_mul,neg_mul,neg_pos,neg_lt_zero] using hp.2
  · have H := vertical_sign_of_wall hSmooth hWall hp
    refine ⟨e,he,?_⟩
    rcases eCases with rfl | rfl
    · filter_upwards [H] with p hp
      simpa only [one_mul, Function.comp_apply] using hp.1
    · filter_upwards [H] with p hp
      simpa only [neg_mul, one_mul, neg_pos, Function.comp_apply] using hp.2

end

end CriticalEuler.DirichletWallSide

#print axioms CriticalEuler.DirichletWallSide.signed_vertical_sign_of_wall
#print axioms CriticalEuler.DirichletWallSide.transverse_deriv_ne_zero

#print axioms CriticalEuler.DirichletWallSide.straight_wall_coordinate_sides
