import InletAnalyticWall
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

/-! Analytic physical flattening agrees with the incoming side of the finite slow chart. -/

open Filter Function Set
open scoped Topology ContDiff

namespace CriticalEuler.InletWallFlattening

open Flow InletAnalyticWall

noncomputable section

def positiveFirst : Set Plane := {p | 0 < p.1}
def positiveSecond : Set Plane := {p | 0 < p.2}

abbrev wallSwap : Plane ≃L[ℝ] Plane := ContinuousLinearEquiv.prodComm ℝ ℝ ℝ

/-- Flatten the physical analytic wall by an analytic transverse translation.
The old finite chart's inverse identifies the right side of this flattening
with the positive center labels of the actual slow chart. -/
theorem analytic_wall_flattening_for_actual_chart
    {Y : Plane → Plane}
    (hY : ContDiffAt ℝ 2 Y (0,0))
    (hDet : (fderiv ℝ Y (0,0)).det = 1)
    (hγ : AnalyticAt ℝ (fun b => Y (b,0)) 0) :
    ∃ X H : Plane → Plane,
      AnalyticAt ℝ X (0,0) ∧ X (0,0) = Y (0,0) ∧
      (∀ y : ℝ, X (0,y) = Y (y,0)) ∧
      ContDiffAt ℝ 2 H (0,0) ∧ H (0,0) = (0,0) ∧
      HasFDerivAt H (wallSwap : Flow.End) (0,0) ∧
      (Y ∘ H =ᶠ[𝓝 ((0,0) : Plane)] X) ∧
      Tendsto H (𝓝[positiveFirst] ((0,0) : Plane)) (𝓝[positiveSecond] ((0,0) : Plane)) := by
  let p : Plane := (0,0)
  let A : Flow.End := fderiv ℝ Y p
  have hUnit : IsUnit A.toLinearMap.det := by
    change IsUnit A.det
    rw [hDet]
    exact isUnit_one
  let E : Plane ≃L[ℝ] Plane := (LinearMap.equivOfIsUnitDet hUnit).toContinuousLinearEquiv
  have hE : (E : Flow.End) = A := by
    apply ContinuousLinearMap.ext
    intro v
    exact DFunLike.congr_fun (LinearMap.coe_equivOfIsUnitDet hUnit) v
  have hYF : HasFDerivAt Y A p := (hY.differentiableAt (by norm_num)).hasFDerivAt
  have hYE : HasFDerivAt Y (E : Flow.End) p := hE.symm ▸ hYF
  let γ : ℝ → Plane := fun b => Y (b,0)
  let X : Plane → Plane := fun q => γ q.2 + q.1 • A zBasis
  have hXwall (y : ℝ) : X (0,y) = Y (y,0) := by simp [X,γ]
  have hX0 : X p = Y p := hXwall 0
  let L₁ := ContinuousLinearMap.fst ℝ ℝ ℝ
  let L₂ := ContinuousLinearMap.snd ℝ ℝ ℝ
  have hXA : AnalyticAt ℝ X p := by
    have hγ' : AnalyticAt ℝ γ (L₂ p) := hγ
    exact (hγ'.comp (f := L₂) (L₂.analyticAt p)).add ((L₁.analyticAt p).smul analyticAt_const)
  have hΓD : HasDerivAt γ (A xBasis) 0 := by
    have hLine : HasDerivAt (fun b : ℝ => (b,(0 : ℝ))) xBasis 0 :=
      (hasFDerivAt_prodMk_left (𝕜 := ℝ) (0 : ℝ) (0 : ℝ)).hasDerivAt
    have hd := HasFDerivAt.comp_hasDerivAt (f := fun b : ℝ => (b,(0 : ℝ)))
      (l := Y) (0 : ℝ) hYF hLine
    exact hd
  have hXD : HasFDerivAt X (A.comp (wallSwap : Flow.End)) p := by
    have hPart : HasFDerivAt (γ ∘ L₂) (L₂.smulRight (A xBasis)) p :=
      hΓD.hasFDerivAt.comp p L₂.hasFDerivAt
    have hD := hPart.add (L₁.smulRight (A zBasis)).hasFDerivAt
    have hID : L₂.smulRight (A xBasis) + L₁.smulRight (A zBasis) =
        A.comp (wallSwap : Flow.End) := by
      apply ContinuousLinearMap.ext
      intro q
      change q.2 • A xBasis + q.1 • A zBasis = A (q.2,q.1)
      exact (column_decomposition A (q.2,q.1)).symm
    rw [← hID]
    exact hD
  let R := hY.localInverse hYE (by norm_num : (2 : WithTop ℕ∞) ≠ 0)
  have hR : ContDiffAt ℝ 2 R (Y p) := hY.to_localInverse hYE (by norm_num)
  have hR₀ : R (Y p) = p := hY.localInverse_apply_image hYE (by norm_num)
  have hStrict := hY.hasStrictFDerivAt' hYE (by norm_num : (2 : WithTop ℕ∞) ≠ 0)
  have hRD : HasFDerivAt R (E.symm : Flow.End) (Y p) := hStrict.to_localInverse.hasFDerivAt
  let H := R ∘ X
  have hH : ContDiffAt ℝ 2 H p := (hX0.symm ▸ hR).comp p hXA.contDiffAt
  have hH0 : H p = p := by unfold H; rw [Function.comp_apply,hX0,hR₀]
  have hHD : HasFDerivAt H (wallSwap : Flow.End) p := by
    have hRD' : HasFDerivAt R (E.symm : Flow.End) (X p) := hX0.symm ▸ hRD
    have hID : (E.symm : Flow.End).comp (A.comp (wallSwap : Flow.End)) = (wallSwap : Flow.End) := by
      rw [← hE]
      apply ContinuousLinearMap.ext
      intro q
      exact E.symm_apply_apply (wallSwap q)
    rw [← hID]
    exact hRD'.comp p hXD
  have hRight : (Y ∘ R) =ᶠ[𝓝 (Y p)] id := hStrict.eventually_right_inverse
  have hRightX : Y ∘ H =ᶠ[𝓝 p] X := by
    have hXT : Tendsto X (𝓝 p) (𝓝 (Y p)) := by
      rw [← hX0]
      exact hXA.continuousAt
    exact hRight.comp_tendsto hXT
  have hLeft : (R ∘ Y) =ᶠ[𝓝 p] id := hStrict.eventually_left_inverse
  have hLeftY : Tendsto (fun y : ℝ => (y,(0 : ℝ))) (𝓝 0) (𝓝 p) :=
    (continuous_id.prodMk continuous_const).continuousAt
  have hWall : ∀ᶠ y : ℝ in 𝓝 0, (H (0,y)).2 = 0 := by
    filter_upwards [hLeft.comp_tendsto hLeftY] with y hy
    change R (Y (y,0)) = (y,0) at hy
    change (R (X (0,y))).2 = 0
    rw [hXwall,hy]
  have hNormal : 0 < (fderiv ℝ H p xBasis).2 := by
    rw [hHD.fderiv]
    exact zero_lt_one
  have hPositive := second_positive_on_right_of_wall (hH.of_le (by norm_num)) hWall hNormal
  have hHT : Tendsto H (𝓝[positiveFirst] p) (𝓝[positiveSecond] p) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,hPositive⟩
    have ha : Tendsto H (𝓝 p) (𝓝 (H p)) := hH.continuousAt
    rw [hH0] at ha
    exact ha.mono_left nhdsWithin_le_nhds
  exact ⟨X,H,hXA,hX0,hXwall,hH,hH0,hHD,hRightX,hHT⟩

end

end CriticalEuler.InletWallFlattening

#print axioms CriticalEuler.InletWallFlattening.analytic_wall_flattening_for_actual_chart
