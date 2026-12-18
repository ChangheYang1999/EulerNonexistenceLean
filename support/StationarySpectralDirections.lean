import PhysicalArea
import StationaryLinearization

/-! Spectral data at a nonisolated stationary point of the actual smooth drift. -/

open Set Filter Module
open scoped ContDiff Topology

namespace CriticalEuler.StationaryLinearization

theorem planar_det_entries (L : Plane →L[ℝ] Plane) :
    L.det = (L (1,0)).1 * (L (0,1)).2 - (L (0,1)).1 * (L (1,0)).2 := by
  rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix (Basis.finTwoProd ℝ), Matrix.det_fin_two]
  simp [LinearMap.toMatrix_apply, Basis.coe_finTwoProd_repr]

/-- The two actual eigendirections have eigenvalues zero and the divergence.
They are linearly independent when the divergence is positive. -/
theorem stationary_center_and_expanding_directions {B : Plane → Plane} {p : Plane} {a : ℝ}
    (hB : ContDiffAt ℝ 1 B p)
    (hAccum : AccPt p (𝓟 (B ⁻¹' {0}))) (ha : 0 < a)
    (hDiv : (fderiv ℝ B p (1,0)).1 + (fderiv ℝ B p (0,1)).2 = a) :
    ∃ c e : Plane, c ≠ 0 ∧ e ≠ 0 ∧ fderiv ℝ B p c = 0 ∧
      fderiv ℝ B p e = a • e ∧
      ∀ s t : ℝ, s • c + t • e = 0 → s = 0 ∧ t = 0 := by
  let L := fderiv ℝ B p
  have hAcc : ∃ᶠ x in 𝓝[≠] p, B x = 0 := by
    simpa using accPt_iff_frequently_nhdsNE.mp hAccum
  have hDet : L.det = 0 := det_zero_of_accumulating_zeros hB.differentiableAt_one.hasFDerivAt hAcc
  have hTr : (L (1,0)).1 + (L (0,1)).2 = a := hDiv
  let J := L - a • ContinuousLinearMap.id ℝ Plane
  have hJ : J.det = 0 := by
    have hE : J.det = L.det + a*(a-((L (1,0)).1+(L (0,1)).2)) := by
      rw [planar_det_entries,planar_det_entries]
      simp [J, ContinuousLinearMap.sub_apply,ContinuousLinearMap.smul_apply,Prod.smul_def]
      ring
    rw [hE,hDet,hTr,sub_self,mul_zero,add_zero]
  obtain ⟨c,hc,hc0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (LinearMap.det_eq_zero_iff_ker_ne_bot.mp (show L.toLinearMap.det = 0 from hDet))
  obtain ⟨e,he,he0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (LinearMap.det_eq_zero_iff_ker_ne_bot.mp (show J.toLinearMap.det = 0 from hJ))
  have hc' : L c = 0 := hc
  have he' : L e = a • e := sub_eq_zero.mp he
  refine ⟨c,e,hc0,he0,hc',he',fun s t h => ?_⟩
  have hApply := congrArg L h
  have ht : t = 0 := by
    rw [map_add,map_smul,map_smul,map_zero,hc',he',smul_zero,zero_add,smul_smul] at hApply
    exact (mul_eq_zero.mp ((smul_eq_zero.mp hApply).resolve_right he0)).resolve_right ha.ne'
  have hs : s = 0 := by
    rw [ht,zero_smul,add_zero] at h
    exact (smul_eq_zero.mp h).resolve_right hc0
  exact ⟨hs,ht⟩

end CriticalEuler.StationaryLinearization

