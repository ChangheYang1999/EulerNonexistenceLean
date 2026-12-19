import ActualVectorFlowJets
import FlowJacobian

/-! Actual spatial differential, variational equation and determinant of a planar autonomous
flow. The first directional path variations are converted to an operator-valued derivative. -/

open Set Filter Function
open scoped ContDiff Topology NNReal

namespace CriticalEuler.PlanarActualFlow

open Flow
open EulerNonexistence.ActualVectorFlowJets

noncomputable section

/-- The spatial Fréchet derivative of the actual time map. -/
def spatialDerivative (Φ : Plane → ℝ → Plane) (t : ℝ) (p : Plane) : End :=
  fderiv ℝ (fun x ↦ Φ x t) p

private def readColumns : Plane × Plane →L[ℝ] End :=
  ((ContinuousLinearMap.smulRightL ℝ ℝ ℝ Plane Plane (ContinuousLinearMap.fst ℝ ℝ ℝ)).comp
    (ContinuousLinearMap.fst ℝ Plane Plane)) +
  ((ContinuousLinearMap.smulRightL ℝ ℝ ℝ Plane Plane (ContinuousLinearMap.snd ℝ ℝ ℝ)).comp
    (ContinuousLinearMap.snd ℝ Plane Plane))

private theorem readColumns_correct (A : End) : readColumns (A xBasis, A zBasis) = A := by
  apply ContinuousLinearMap.ext
  intro v
  change v.1 • A xBasis + v.2 • A zBasis = A v
  exact (column_decomposition A v).symm

/-- On every forward finite time window the spatial derivative solves the operator-valued
variational equation, including one-sided endpoint derivatives. -/
theorem actual_spatial_variation_on_window
    {g : Plane → Plane} {Φ : Plane → ℝ → Plane} {K : ℝ≥0} {T : ℝ}
    (hT : 0 ≤ T) (hg : ContDiff ℝ 1 g) (hLip : LipschitzWith K g)
    (h0 : ∀ x, Φ x 0 = x) (hODE : ∀ x t, HasDerivAt (Φ x) (g (Φ x t)) t) :
    (∀ t ∈ Icc 0 T, ContDiff ℝ 1 (fun x ↦ Φ x t)) ∧
    (∀ x, spatialDerivative Φ 0 x = ContinuousLinearMap.id ℝ Plane) ∧
    ∀ x t, t ∈ Icc 0 T → HasDerivWithinAt (fun u ↦ spatialDerivative Φ u x)
      ((fderiv ℝ g (Φ x t)).comp (spatialDerivative Φ t x)) (Icc 0 T) t := by
  obtain ⟨hC, hJet⟩ := vector_flow_jets_on_window (n := 1) hT le_rfl (by simpa using hg) hLip h0 hODE
  refine ⟨?_, ?_, ?_⟩
  · simpa using hC
  · intro x
    have hId : (fun z ↦ Φ z 0) = (id : Plane → Plane) := funext h0
    simp [spatialDerivative, hId]
  · intro x t ht
    let A := (fderiv ℝ g (Φ x t)).comp (spatialDerivative Φ t x)
    have hColumn (v : Plane) : HasDerivWithinAt (fun u ↦ spatialDerivative Φ u x v) (A v) (Icc 0 T) t := by
      have h := (hJet 1 le_rfl x (fun _ ↦ v)).2 t ht
      simp only [flowJet, iteratedFDeriv_one_apply] at h
      have hC' : ContDiff ℝ 1 (fun y ↦ Φ y t) := by simpa using hC t ht
      have hChain := fderiv_comp x (hg.differentiable one_ne_zero (Φ x t))
        (hC'.differentiable one_ne_zero x)
      change HasDerivWithinAt (fun u ↦ spatialDerivative Φ u x v)
        (fderiv ℝ (g ∘ fun y ↦ Φ y t) x v) (Icc 0 T) t at h
      rw [hChain] at h
      exact h
    have hPairs := (hColumn xBasis).prodMk (hColumn zBasis)
    have hRec := readColumns.hasFDerivAt.comp_hasDerivWithinAt t hPairs
    have hFn : (readColumns : Plane × Plane → End) ∘
        (fun v ↦ (spatialDerivative Φ v x xBasis, spatialDerivative Φ v x zBasis)) =
          (fun v ↦ spatialDerivative Φ v x) := funext fun v ↦ readColumns_correct _
    rw [hFn, readColumns_correct] at hRec
    exact hRec

private theorem reversed_ode {g : Plane → Plane} {Φ : Plane → ℝ → Plane}
    (hODE : ∀ x t, HasDerivAt (Φ x) (g (Φ x t)) t) :
    ∀ x t, HasDerivAt (fun u ↦ Φ x (-u)) (-g (Φ x (-t))) t := by
  intro x t
  have h := (hODE x (-t)).scomp t ((hasDerivAt_id' t).neg)
  simpa only [Function.comp_def, neg_smul, one_smul] using h

/-- Fixed-time maps of a smooth Lipschitz autonomous field are differentiable in their
initial labels at all signed times. -/
theorem actual_spatial_time_map_contDiff
    {g : Plane → Plane} {Φ : Plane → ℝ → Plane} {K : ℝ≥0}
    (hg : ContDiff ℝ 1 g) (hLip : LipschitzWith K g)
    (h0 : ∀ x, Φ x 0 = x) (hODE : ∀ x t, HasDerivAt (Φ x) (g (Φ x t)) t) (t : ℝ) :
    ContDiff ℝ 1 (fun x ↦ Φ x t) := by
  rcases le_or_gt 0 t with h | h
  · exact (actual_spatial_variation_on_window h hg hLip h0 hODE).1 t ⟨h, le_rfl⟩
  · let Ψ := fun x u ↦ Φ x (-u)
    have hΨ0 (x : Plane) : Ψ x 0 = x := by simp [Ψ, h0]
    have hRev := (actual_spatial_variation_on_window (Φ := Ψ) (neg_nonneg.mpr h.le)
      hg.neg hLip.neg hΨ0 (reversed_ode hODE)).1 (-t) ⟨neg_nonneg.mpr h.le, le_rfl⟩
    simpa only [Ψ, neg_neg] using hRev

/-- The exact chain rule for the time-addition law. -/
theorem actual_spatial_derivative_add_time
    {g : Plane → Plane} {Φ : Plane → ℝ → Plane} {K : ℝ≥0}
    (hg : ContDiff ℝ 1 g) (hLip : LipschitzWith K g) (h0 : ∀ x, Φ x 0 = x)
    (hODE : ∀ x t, HasDerivAt (Φ x) (g (Φ x t)) t)
    (hAdd : ∀ x t s, Φ x (t + s) = Φ (Φ x t) s) (x : Plane) (s t : ℝ) :
    spatialDerivative Φ (s + t) x =
      (spatialDerivative Φ t (Φ x s)).comp (spatialDerivative Φ s x) := by
  have hC := actual_spatial_time_map_contDiff hg hLip h0 hODE
  have hϕ : (fun y ↦ Φ y (s + t)) = (fun y ↦ Φ y t) ∘ (fun y ↦ Φ y s) := funext fun y ↦ hAdd y s t
  unfold spatialDerivative
  rw [hϕ]
  exact fderiv_comp x ((hC t).differentiable one_ne_zero (Φ x s)) ((hC s).differentiable one_ne_zero x)

/-- The actual spatial differential has a two-sided time derivative at every real time.
Translate the initial time one unit backward and apply the finite-window variation there. -/
theorem actual_spatial_variation
    {g : Plane → Plane} {Φ : Plane → ℝ → Plane} {K : ℝ≥0}
    (hg : ContDiff ℝ 1 g) (hLip : LipschitzWith K g) (h0 : ∀ x, Φ x 0 = x)
    (hODE : ∀ x t, HasDerivAt (Φ x) (g (Φ x t)) t)
    (hAdd : ∀ x t s, Φ x (t + s) = Φ (Φ x t) s) (x : Plane) (t : ℝ) :
    HasDerivAt (fun s ↦ spatialDerivative Φ s x)
      ((fderiv ℝ g (Φ x t)).comp (spatialDerivative Φ t x)) t := by
  let u := t - 1
  let p := Φ x u
  let R : End →L[ℝ] End := (ContinuousLinearMap.compL ℝ Plane Plane Plane).flip (spatialDerivative Φ u x)
  have hA (s : ℝ) : spatialDerivative Φ s x = R (spatialDerivative Φ (s - u) p) := by
    have hEq : u + (s - u) = s := by ring
    simpa only [R, p, ContinuousLinearMap.flip_apply, ContinuousLinearMap.compL_apply, hEq] using
      actual_spatial_derivative_add_time hg hLip h0 hODE hAdd x u (s - u)
  have hWindow := (actual_spatial_variation_on_window (T := 2) (by norm_num) hg hLip h0 hODE).2.2
    p 1 (by norm_num)
  have hOne := hWindow.hasDerivAt (Icc_mem_nhds (by norm_num : (0 : ℝ) < 1) (by norm_num : (1 : ℝ) < 2))
  have hShift : t - u = 1 := by dsimp [u]; ring
  rw [← hShift] at hOne
  have hMove := hOne.scomp t ((hasDerivAt_id t).sub_const u)
  have hR := R.hasFDerivAt.comp_hasDerivAt t hMove
  have hFun : (fun s ↦ R (spatialDerivative Φ (s - u) p)) = (fun s ↦ spatialDerivative Φ s x) :=
    funext fun s ↦ (hA s).symm
  change HasDerivAt (fun s ↦ R (spatialDerivative Φ (s - u) p))
    (R (1 • ((fderiv ℝ g (Φ p (t - u))).comp (spatialDerivative Φ (t - u) p)))) t at hR
  rw [hFun, one_smul] at hR
  have hTime : Φ p (t - u) = Φ x t := by
    rw [show p = Φ x u from rfl, ← hAdd, show u + (t - u) = t by ring]
  rw [hTime] at hR
  have hOp : R ((fderiv ℝ g (Φ x t)).comp (spatialDerivative Φ (t - u) p)) =
      (fderiv ℝ g (Φ x t)).comp (spatialDerivative Φ t x) := by
    rw [hA t]
    rfl
  rwa [hOp] at hR

/-- Along an orbit segment of constant divergence, the determinant of the actual spatial
flow differential is the exact Liouville factor. -/
theorem actual_spatial_determinant_of_constant_divergence
    {g : Plane → Plane} {Φ : Plane → ℝ → Plane} {K : ℝ≥0} {rate T : ℝ} {x : Plane}
    (hg : ContDiff ℝ 1 g) (hLip : LipschitzWith K g) (h0 : ∀ x, Φ x 0 = x)
    (hODE : ∀ x t, HasDerivAt (Φ x) (g (Φ x t)) t)
    (hAdd : ∀ x t s, Φ x (t + s) = Φ (Φ x t) s)
    (hT : 0 ≤ T) (hDiv : ∀ t ∈ Icc 0 T, divergence (fderiv ℝ g (Φ x t)) = rate) :
    (spatialDerivative Φ T x).det = Real.exp (rate * T) := by
  let J := fun t ↦ spatialDerivative Φ t x
  let S := fun t ↦ Real.exp (-rate * t) * (J t).det
  have hD (t : ℝ) (ht : t ∈ Icc 0 T) : HasDerivAt S 0 t := by
    have hExp : HasDerivAt (fun u ↦ Real.exp (-rate * u)) (Real.exp (-rate * t) * (-rate)) t := by
      simpa only [mul_one] using ((hasDerivAt_id' t).const_mul (-rate)).exp
    have hDet := determinant_derivative (actual_spatial_variation hg hLip h0 hODE hAdd x t)
    rw [hDiv t ht] at hDet
    have hProd : HasDerivAt S (Real.exp (-rate * t) * (-rate) * (J t).det +
        Real.exp (-rate * t) * (rate * (J t).det)) t := hExp.mul hDet
    apply hProd.congr_deriv
    ring
  have hEq := (convex_Icc (0 : ℝ) T).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := S) (f' := fun _ ↦ 0) (C := 0)
    (fun t ht ↦ (hD t ht).hasDerivWithinAt) (fun _ _ ↦ by simp) ⟨le_rfl, hT⟩ ⟨hT, le_rfl⟩
  have hConstant : S T = S 0 := sub_eq_zero.mp (norm_le_zero_iff.mp (by simpa only [zero_mul] using hEq))
  have hJ0 := (actual_spatial_variation_on_window hT hg hLip h0 hODE).2.1 x
  have h0' : S 0 = 1 := by simp [S, J, hJ0, ContinuousLinearMap.det]
  rw [h0'] at hConstant
  change Real.exp (-rate * T) * (spatialDerivative Φ T x).det = 1 at hConstant
  rw [neg_mul, Real.exp_neg, inv_mul_eq_div, div_eq_iff (Real.exp_pos _).ne', one_mul] at hConstant
  exact hConstant

private theorem displacement_bound {g : Plane → Plane} {Φ : Plane → ℝ → Plane} {M : ℝ}
    (hM : ∀ x, ‖g x‖ ≤ M) (h0 : ∀ x, Φ x 0 = x)
    (hODE : ∀ x t, HasDerivAt (Φ x) (g (Φ x t)) t) (x : Plane) (t : ℝ) :
    ‖Φ x t - x‖ ≤ M * |t| := by
  have h := (convex_uIcc (0 : ℝ) t).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := Φ x) (f' := fun s ↦ g (Φ x s)) (C := M)
    (fun s _ ↦ (hODE x s).hasDerivWithinAt) (fun s _ ↦ hM _) left_mem_uIcc right_mem_uIcc
  simpa only [h0, sub_zero, Real.norm_eq_abs] using h

private theorem time_zero_residual_bound
    {g : Plane → Plane} {Φ : Plane → ℝ → Plane} {K M : ℝ≥0}
    (hLip : LipschitzWith K g) (hM : ∀ x, ‖g x‖ ≤ M) (h0 : ∀ x, Φ x 0 = x)
    (hODE : ∀ x t, HasDerivAt (Φ x) (g (Φ x t)) t) (x y : Plane) (s : ℝ) :
    ‖Φ y s - y - s • g x‖ ≤ ((K : ℝ) * (‖y - x‖ + (M : ℝ) * |s|)) * |s| := by
  let F := fun t : ℝ ↦ Φ y t - t • g x
  have hF (t : ℝ) : HasDerivAt F (g (Φ y t) - g x) t := by
    have h := (hODE y t).sub ((hasDerivAt_id' t).smul_const (g x))
    rw [one_smul] at h
    exact h
  have hBound (t : ℝ) (ht : t ∈ uIcc 0 s) :
      ‖g (Φ y t) - g x‖ ≤ (K : ℝ) * (‖y - x‖ + (M : ℝ) * |s|) := by
    have hT : |t| ≤ |s| := by
      rcases le_or_gt 0 s with h | h
      · rw [uIcc_of_le h] at ht
        rw [abs_of_nonneg ht.1, abs_of_nonneg h]
        exact ht.2
      · rw [uIcc_of_ge h.le] at ht
        rw [abs_of_nonpos ht.2, abs_of_nonpos h.le]
        exact neg_le_neg ht.1
    apply (hLip.norm_sub_le _ _).trans
    apply mul_le_mul_of_nonneg_left _ K.coe_nonneg
    have hDis := (displacement_bound hM h0 hODE y t).trans (mul_le_mul_of_nonneg_left hT M.coe_nonneg)
    calc
      ‖Φ y t - x‖ = ‖(Φ y t - y) + (y - x)‖ := by rw [sub_add_sub_cancel]
      _ ≤ ‖Φ y t - y‖ + ‖y - x‖ := norm_add_le _ _
      _ ≤ _ := by linarith only [hDis]
  have h := (convex_uIcc (0 : ℝ) s).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := F) (f' := fun t ↦ g (Φ y t) - g x) (fun t _ ↦ (hF t).hasDerivWithinAt)
    hBound left_mem_uIcc right_mem_uIcc
  have hE : F s - F 0 = Φ y s - y - s • g x := by
    simp only [F, h0, zero_smul, sub_zero]
    abel
  simpa only [hE, sub_zero, Real.norm_eq_abs] using h

/-- The actual joint derivative at time zero follows from a uniform quadratic remainder
estimate. Its spatial column is the identity and its time column is the initial drift. -/
theorem actual_joint_flow_derivative_at_zero
    {g : Plane → Plane} {Φ : Plane → ℝ → Plane} {K M : ℝ≥0}
    (hLip : LipschitzWith K g) (hM : ∀ x, ‖g x‖ ≤ M) (h0 : ∀ x, Φ x 0 = x)
    (hODE : ∀ x t, HasDerivAt (Φ x) (g (Φ x t)) t) (x : Plane) :
    HasFDerivAt (fun p : Plane × ℝ ↦ Φ p.1 p.2)
      (ContinuousLinearMap.fst ℝ Plane ℝ + (ContinuousLinearMap.snd ℝ Plane ℝ).smulRight (g x))
      (x, 0) := by
  let C : ℝ := (K : ℝ) * (1 + (M : ℝ))
  have hC : 0 ≤ C := by dsimp [C]; positivity
  apply HasFDerivAt.of_isLittleO
  rw [Asymptotics.isLittleO_iff]
  intro ε hε
  have hRad : 0 < ε / (1 + C) := div_pos hε (by linarith only [hC])
  filter_upwards [Metric.ball_mem_nhds ((x, (0 : ℝ)) : Plane × ℝ) hRad] with p hp
  let r := ‖p - (x, (0 : ℝ))‖
  have hrp : r = max ‖p.1 - x‖ |p.2| := by
    change ‖(p.1 - x, p.2 - 0)‖ = _
    rw [Prod.norm_def, sub_zero, Real.norm_eq_abs]
  have hr : 0 ≤ r := norm_nonneg _
  have hR : r < ε / (1 + C) := by
    have h := Metric.mem_ball.mp hp
    rwa [dist_eq_norm] at h
  have hY : ‖p.1 - x‖ ≤ r := hrp.symm ▸ le_max_left _ _
  have hS : |p.2| ≤ r := hrp.symm ▸ le_max_right _ _
  have hRec : Φ p.1 p.2 - Φ x 0 -
      (ContinuousLinearMap.fst ℝ Plane ℝ + (ContinuousLinearMap.snd ℝ Plane ℝ).smulRight (g x))
        (p - (x, (0 : ℝ))) = Φ p.1 p.2 - p.1 - p.2 • g x := by
    change Φ p.1 p.2 - Φ x 0 - ((p.1 - x) + (p.2 - 0) • g x) = _
    simp only [h0, sub_zero]
    abel
  rw [hRec]
  have hK : (K : ℝ) * (‖p.1 - x‖ + (M : ℝ) * |p.2|) ≤ C * r := by
    rw [show C * r = (K : ℝ) * (r + (M : ℝ) * r) by dsimp [C]; ring]
    exact mul_le_mul_of_nonneg_left (add_le_add hY (mul_le_mul_of_nonneg_left hS M.coe_nonneg)) K.coe_nonneg
  have hε' : C * r ≤ ε := by
    have ht := (lt_div_iff₀ (by linarith only [hC] : 0 < 1 + C)).mp hR
    nlinarith only [ht, hr]
  exact (time_zero_residual_bound hLip hM h0 hODE x p.1 p.2).trans
    (mul_le_mul (hK.trans hε') hS (abs_nonneg _) hε.le)

/-- Joint initial-point/time differentiability at any signed time follows from the time-zero
remainder and the time-addition law. -/
theorem actual_joint_flow_derivative
    {g : Plane → Plane} {Φ : Plane → ℝ → Plane} {K M : ℝ≥0}
    (hg : ContDiff ℝ 1 g) (hLip : LipschitzWith K g) (hM : ∀ x, ‖g x‖ ≤ M)
    (h0 : ∀ x, Φ x 0 = x) (hODE : ∀ x t, HasDerivAt (Φ x) (g (Φ x t)) t)
    (hAdd : ∀ x t s, Φ x (t + s) = Φ (Φ x t) s) (x : Plane) (t : ℝ) :
    HasFDerivAt (fun p : Plane × ℝ ↦ Φ p.1 p.2)
      (((spatialDerivative Φ t x).comp (ContinuousLinearMap.fst ℝ Plane ℝ)) +
        (ContinuousLinearMap.snd ℝ Plane ℝ).smulRight (g (Φ x t))) (x, t) := by
  let L := ContinuousLinearMap.fst ℝ Plane ℝ
  let R := ContinuousLinearMap.snd ℝ Plane ℝ
  let A := spatialDerivative Φ t x
  let F := fun p : Plane × ℝ ↦ Φ p.1 p.2
  let H := fun p : Plane × ℝ ↦ (Φ p.1 t, p.2 - t)
  have hC := actual_spatial_time_map_contDiff hg hLip h0 hODE t
  have hX : HasFDerivAt (fun z ↦ Φ z t) A x := (hC.differentiable one_ne_zero x).hasFDerivAt
  have hX' : HasFDerivAt (fun z ↦ Φ z t) A (L (x, t)) := hX
  have hL : HasFDerivAt (fun p : Plane × ℝ ↦ Φ p.1 t) (A.comp L) (x, t) :=
    hX'.comp (x, t) L.hasFDerivAt
  have hR : HasFDerivAt (fun p : Plane × ℝ ↦ p.2 - t) R (x, t) := R.hasFDerivAt.sub_const t
  have hH : HasFDerivAt H ((A.comp L).prod R) (x, t) := hL.prodMk hR
  have hZ : H (x, t) = (Φ x t, 0) := by simp [H]
  have hF : HasFDerivAt F (L + R.smulRight (g (Φ x t))) (H (x, t)) :=
    hZ.symm ▸ actual_joint_flow_derivative_at_zero hLip hM h0 hODE (Φ x t)
  have hComp : F ∘ H = F := by
    funext p
    change Φ (Φ p.1 t) (p.2 - t) = Φ p.1 p.2
    rw [← hAdd, show t + (p.2 - t) = p.2 by ring]
  have hProj : (L + R.smulRight (g (Φ x t))).comp ((A.comp L).prod R) =
      A.comp L + R.smulRight (g (Φ x t)) := by
    apply ContinuousLinearMap.ext
    intro v
    rfl
  have h := hF.comp (x, t) hH
  rw [hComp, hProj] at h
  exact h

end
end CriticalEuler.PlanarActualFlow

#print axioms CriticalEuler.PlanarActualFlow.actual_spatial_variation_on_window
#print axioms CriticalEuler.PlanarActualFlow.actual_spatial_time_map_contDiff
#print axioms CriticalEuler.PlanarActualFlow.actual_spatial_derivative_add_time
#print axioms CriticalEuler.PlanarActualFlow.actual_spatial_variation
#print axioms CriticalEuler.PlanarActualFlow.actual_spatial_determinant_of_constant_divergence
#print axioms CriticalEuler.PlanarActualFlow.actual_joint_flow_derivative_at_zero
#print axioms CriticalEuler.PlanarActualFlow.actual_joint_flow_derivative
