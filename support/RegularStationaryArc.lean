import LevelStationaryFoot
import StationarySpectralDirections
import PhaseDivergence

/-! Local stationary arc and its transversality at a regular momentum level. -/

open Set Filter Function Module
open scoped ContDiff Topology

namespace CriticalEuler.RegularStationaryArc

open ArcEndpoints StationaryLinearization Phase

theorem regular_gradient_square_ne_zero {q : Scalar} {p : Plane} (h : fderiv ℝ q p ≠ 0) :
    first q p^2+second q p^2 ≠ 0 := by
  intro hz
  have h₁ : first q p = 0 := by nlinarith [sq_nonneg (second q p)]
  have h₂ : second q p = 0 := by nlinarith [sq_nonneg (first q p)]
  apply h
  apply ContinuousLinearMap.ext
  intro v
  rw [ContinuousLinearMap.zero_apply,apply_planar_functional]
  change v.1*first q p+v.2*second q p = 0
  simp [h₁,h₂]

/-- At a regular momentum level the two actual functions q and the
level factor have nonzero Jacobian. The full local stationary set is
therefore exactly one smooth arc, transverse to the regular level. -/
theorem stationary_arc_at_regular_foot
    {q B₁ B₂ : Scalar} {p : Plane} {U : Set Plane} (hU : IsOpen U) (hp : p ∈ U)
    (hQ : ContDiffAt ℝ ∞ q p) (hB₁ : ContDiffAt ℝ ∞ B₁ p) (hB₂ : ContDiffAt ℝ ∞ B₂ p)
    (hTan : ∀ x ∈ U, B₁ x*first q x+B₂ x*second q x = 0)
    (hDiv : first B₁ p+second B₂ p = 3/2)
    (hReg : fderiv ℝ q p ≠ 0) (hStat : B₁ p = 0 ∧ B₂ p = 0) :
    ∃ e : OpenPartialHomeomorph Plane Plane, ∃ O : Set Plane,
      IsOpen O ∧ p ∈ O ∧ O ⊆ U ∩ e.source ∧
      (e : Plane → Plane) = (fun x => (q x,levelFactor B₁ B₂ q x)) ∧
      e p = (q p,0) ∧ ContDiffAt ℝ ∞ e.symm (q p,0) ∧
      ∀ x ∈ O, ((B₁ x,B₂ x) = (0 : Plane) ↔ (e x).2 = 0) := by
  let a := levelFactor B₁ B₂ q
  let F := fun x : Plane => (q x,a x)
  have hr := regular_gradient_square_ne_zero hReg
  have hA : ContDiffAt ℝ ∞ a p := smooth_factor hQ hB₁ hB₂ hr
  have hF : ContDiffAt ℝ ∞ F p := hQ.prodMk hA
  have hF0 : F p = (q p,0) := Prod.ext rfl ((factor_zero_iff_stationary hr (hTan p hp)).mpr hStat)
  have hQd : DifferentiableAt ℝ q p := hQ.differentiableAt (by simp)
  have hAd : DifferentiableAt ℝ a p := hA.differentiableAt (by simp)
  have hd := (hQd.hasFDerivAt.prodMk hAd.hasFDerivAt).fderiv
  change fderiv ℝ F p = _ at hd
  have hQ2 : ContDiffAt ℝ 2 q p := hQ.of_le (WithTop.coe_le_coe.mpr le_top)
  have hID := regular_level_identity hQ2 (hB₁.differentiableAt (by simp))
    (hB₂.differentiableAt (by simp)) hr
    (Filter.mem_of_superset (hU.mem_nhds hp) (fun x hx => hTan x hx)) hDiv
  have hDet : (fderiv ℝ F p).det = 3/2 := by
    rw [hd,planar_det_entries]
    change first q p*second a p-second q p*first a p = 3/2
    change (-second q p)*first a p+first q p*second a p = 3/2 at hID
    linarith
  let L := fderiv ℝ F p
  let hUnit : IsUnit L.toLinearMap.det := isUnit_iff_ne_zero.mpr (hDet.trans_ne (by norm_num))
  let E := (LinearMap.equivOfIsUnitDet hUnit).toContinuousLinearEquiv
  have hE : (E : Plane →L[ℝ] Plane) = L := by
    apply ContinuousLinearMap.ext
    intro x
    exact LinearMap.equivOfIsUnitDet_apply hUnit x
  have hFDer : HasFDerivAt F (E : Plane →L[ℝ] Plane) p := hE ▸ (hF.differentiableAt (by simp)).hasFDerivAt
  let e := hF.toOpenPartialHomeomorph F hFDer (by simp)
  have hPe : p ∈ e.source := hF.mem_toOpenPartialHomeomorph_source hFDer (by simp)
  have hh : ContDiffAt ℝ ∞ e.symm (F p) := hF.to_localInverse hFDer (by simp)
  have hrC : ContinuousAt (fun x => first q x^2+second q x^2) p :=
    ((first_smooth hQ2).continuousAt.pow 2).add ((second_smooth hQ2).continuousAt.pow 2)
  have hrN : ∀ᶠ x in 𝓝 p, first q x^2+second q x^2 ≠ 0 := hrC.preimage_mem_nhds (isOpen_ne.mem_nhds hr)
  have hN : U ∩ e.source ∩ {x | first q x^2+second q x^2 ≠ 0} ∈ 𝓝 p :=
    inter_mem (inter_mem (hU.mem_nhds hp) (e.open_source.mem_nhds hPe)) hrN
  obtain ⟨O,hOsub,hO,hOp⟩ := mem_nhds_iff.mp hN
  refine ⟨e,O,hO,hOp,fun x hx => (hOsub hx).1,rfl,hF0,hF0 ▸ hh,?_⟩
  intro x hx
  change (B₁ x,B₂ x) = (0 : Plane) ↔ a x = 0
  rw [factor_zero_iff_stationary (hOsub hx).2 (hTan x (hOsub hx).1.1)]
  exact ⟨fun h => ⟨congrArg Prod.fst h,congrArg Prod.snd h⟩,fun h => Prod.ext h.1 h.2⟩

end CriticalEuler.RegularStationaryArc

