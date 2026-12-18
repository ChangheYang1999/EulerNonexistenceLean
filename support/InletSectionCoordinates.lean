import AnalyticInletFlux
import FlowJacobian
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

/-! The old inlet section supplies the actual conserved label and time shift. -/

open Filter Function
open scoped Topology ContDiff

namespace CriticalEuler.InletSectionCoordinates

open AnalyticInletFlux Flow

noncomputable section

theorem planeDet_map (A : Flow.End) (v w : CriticalEuler.Plane) :
    planeDet (A v) (A w) = A.det * planeDet v w := by
  rw [determinant_entries, column_decomposition A v, column_decomposition A w]
  simp [planeDet, Prod.smul_def, smul_eq_mul]
  ring

/-- The fixed old inlet section and physical flow near time zero form a
smooth coordinate map. Inverse coordinates of the new entrance have the correct
initial label derivative and zero initial flight-time derivative. -/
theorem actual_inlet_section_coordinates
    {H : CriticalEuler.Plane → CriticalEuler.Plane} {γ : ℝ → CriticalEuler.Plane}
    {D : Flow.End} {p w Bp : CriticalEuler.Plane} {N : WithTop ℕ∞} (hN : N ≠ 0)
    (hH : ContDiffAt ℝ N H (0,0)) (hH₀ : H (0,0) = p)
    (hD : HasFDerivAt H D (0,0)) (hD₁ : D xBasis = w) (hD₂ : D zBasis = Bp)
    (hFlux : planeDet w Bp ≠ 0)
    (hγ : ContDiffAt ℝ N γ 0) (hγ₀ : γ 0 = p) (hγD : HasDerivAt γ w 0) :
    ∃ bIn δ : ℝ → ℝ,
      ContDiffAt ℝ N bIn 0 ∧ ContDiffAt ℝ N δ 0 ∧
      bIn 0 = 0 ∧ δ 0 = 0 ∧ HasDerivAt bIn 1 0 ∧ HasDerivAt δ 0 0 ∧
      ∀ᶠ v in 𝓝 (0 : ℝ), H (bIn v,δ v) = γ v := by
  have hDet : D.det = planeDet (D xBasis) (D zBasis) := by
    simpa only [planeDet,mul_comm (D zBasis).1 (D xBasis).2] using determinant_entries D
  have hUnit : IsUnit D.toLinearMap.det := by
    change IsUnit D.det
    rw [hDet,hD₁,hD₂]
    exact isUnit_iff_ne_zero.mpr hFlux
  let E : CriticalEuler.Plane ≃L[ℝ] CriticalEuler.Plane :=
    (LinearMap.equivOfIsUnitDet hUnit).toContinuousLinearEquiv
  have hE : (E : Flow.End) = D := by
    apply ContinuousLinearMap.ext
    intro v
    exact DFunLike.congr_fun (LinearMap.coe_equivOfIsUnitDet hUnit) v
  have hDE : HasFDerivAt H (E : Flow.End) (0,0) := hE.symm ▸ hD
  let I := hH.localInverse hDE hN
  let q := I ∘ γ
  have hp : γ 0 = H (0,0) := hγ₀.trans hH₀.symm
  have hI : ContDiffAt ℝ N I (H (0,0)) := hH.to_localInverse hDE hN
  have hIγ : ContDiffAt ℝ N I (γ 0) := hp.symm ▸ hI
  have hq : ContDiffAt ℝ N q 0 := hIγ.comp 0 hγ
  have hq₀ : q 0 = (0,0) := by
    change I (γ 0) = (0,0)
    rw [hp]
    exact hH.localInverse_apply_image hDE hN
  have hStrict := hH.hasStrictFDerivAt' hDE hN
  have hID : HasFDerivAt I (E.symm : Flow.End) (H (0,0)) :=
    hStrict.to_localInverse.hasFDerivAt
  have hIDγ : HasFDerivAt I (E.symm : Flow.End) (γ 0) := hp.symm ▸ hID
  have hEw : E.symm w = xBasis := by
    apply E.injective
    rw [E.apply_symm_apply]
    exact (congrArg (fun L : Flow.End => L xBasis) hE).trans hD₁ |>.symm
  have hqD : HasDerivAt q ((1,0) : CriticalEuler.Plane) 0 := by
    have hd := hIDγ.comp_hasDerivAt 0 hγD
    change HasDerivAt q (E.symm w) 0 at hd
    simpa only [hEw,xBasis] using hd
  let L₁ := ContinuousLinearMap.fst ℝ ℝ ℝ
  let L₂ := ContinuousLinearMap.snd ℝ ℝ ℝ
  refine ⟨L₁ ∘ q,L₂ ∘ q,L₁.contDiff.contDiffAt.comp 0 hq,L₂.contDiff.contDiffAt.comp 0 hq,
    congrArg L₁ hq₀,congrArg L₂ hq₀,
    L₁.hasFDerivAt.comp_hasDerivAt 0 hqD,L₂.hasFDerivAt.comp_hasDerivAt 0 hqD,?_⟩
  have hRight : ∀ᶠ y in 𝓝 (H (0,0)), H (I y) = y := hStrict.eventually_right_inverse
  rw [← hp] at hRight
  exact hγ.continuousAt.eventually hRight

/-- The old inlet label derivative is fixed by the flow determinant and
the entrance flux. The time derivative of the old section coordinates drops out. -/
theorem inlet_section_label_derivative
    {B H : CriticalEuler.Plane → CriticalEuler.Plane} {γ : ℝ → CriticalEuler.Plane}
    {bIn δ : ℝ → ℝ} {v fi : ℝ} (hfi : fi ≠ 0)
    (hb : DifferentiableAt ℝ bIn v) (hδ : DifferentiableAt ℝ δ v)
    (hH : DifferentiableAt ℝ H (bIn v,δ v))
    (hComp : (fun u => H (bIn u,δ u)) =ᶠ[𝓝 v] γ)
    (hTime : fderiv ℝ H (bIn v,δ v) zBasis = B (H (bIn v,δ v)))
    (hArea : (fderiv ℝ H (bIn v,δ v)).det = Real.exp ((3/2 : ℝ) * δ v) * fi)
    (hFlux : planeDet (deriv γ v) (B (γ v)) = fi) :
    deriv bIn v = Real.exp (-(3/2 : ℝ) * δ v) := by
  let A := fderiv ℝ H (bIn v,δ v)
  have hD : HasDerivAt (fun u => H (bIn u,δ u)) (A (deriv bIn v,deriv δ v)) v :=
    hH.hasFDerivAt.comp_hasDerivAt v (hb.hasDerivAt.prodMk hδ.hasDerivAt)
  have hγD : deriv γ v = A (deriv bIn v,deriv δ v) :=
    (hD.congr_of_eventuallyEq hComp.symm).deriv
  have hEq : H (bIn v,δ v) = γ v := hComp.eq_of_nhds
  change A zBasis = B (H (bIn v,δ v)) at hTime
  change A.det = Real.exp ((3/2 : ℝ) * δ v) * fi at hArea
  rw [hγD,← hEq,← hTime,planeDet_map,hArea] at hFlux
  have hSmall : planeDet ((deriv bIn v,deriv δ v) : CriticalEuler.Plane) zBasis = deriv bIn v := by
    simp [planeDet,zBasis]
  rw [hSmall,mul_comm _ fi,mul_assoc] at hFlux
  have hProd : Real.exp ((3/2 : ℝ) * δ v) * deriv bIn v = 1 := by
    apply mul_left_cancel₀ hfi
    simpa only [mul_one] using hFlux
  apply mul_left_cancel₀ (Real.exp_pos ((3/2 : ℝ) * δ v)).ne'
  rw [hProd,← Real.exp_add]
  rw [show (3/2 : ℝ) * δ v + -(3/2 : ℝ) * δ v = 0 by ring, Real.exp_zero]

end

end CriticalEuler.InletSectionCoordinates

#print axioms CriticalEuler.InletSectionCoordinates.actual_inlet_section_coordinates
#print axioms CriticalEuler.InletSectionCoordinates.inlet_section_label_derivative
