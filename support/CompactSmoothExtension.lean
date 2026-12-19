import Mathlib
import PhysicalArea

open Set Filter
open scoped ContDiff Topology

namespace CriticalEuler.CompactSmoothExtension

/-- A smooth vector field on any open neighborhood of a nonempty compact
block has a globally smooth extension preserving the germ at every point
of that block. The extension can be used for local ODE estimates. -/
theorem exists_smooth_extension_on_compact
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {V K : Set Plane} {B : Plane → E}
    (hV : IsOpen V) (hK : IsCompact K) (hNe : K.Nonempty)
    (hKV : K ⊆ V) (hB : ContDiffOn ℝ ∞ B V) :
    ∃ B₁ : Plane → E, ContDiff ℝ ∞ B₁ ∧ ∀ p ∈ K, B₁ =ᶠ[𝓝 p] B := by
  obtain ⟨χ,hSupport,hχ,hRange⟩ := hV.exists_contDiff_support_eq (n := (⊤ : ENat))
  have hNonneg (p : Plane) : 0 ≤ χ p := (hRange (mem_range_self p)).1
  have hPos (p : Plane) (hp : p ∈ K) : 0 < χ p := by
    have hp' : p ∈ Function.support χ := hSupport.symm ▸ hKV hp
    exact lt_of_le_of_ne (hNonneg p) (Function.mem_support.mp hp').symm
  obtain ⟨p₀,hp₀,hMin⟩ := hK.exists_isMinOn hNe hχ.continuous.continuousOn
  let m := χ p₀
  have hm : 0 < m := hPos p₀ hp₀
  let η (p : Plane) := Real.smoothTransition (4*χ p/m-2)
  let B₁ (p : Plane) := η p • B p
  have hArg : ContDiff ℝ ∞ (fun p => 4*χ p/m-2) :=
    ((contDiff_const.mul hχ).div_const m).sub contDiff_const
  have hη : ContDiff ℝ ∞ η := Real.smoothTransition.contDiff.comp hArg
  refine ⟨B₁,contDiff_iff_contDiffAt.mpr ?_,?_⟩
  · intro p
    by_cases hp : p ∈ V
    · exact hη.contDiffAt.smul (hB.contDiffAt (hV.mem_nhds hp))
    · have hχzero : χ p = 0 := Function.notMem_support.mp (hSupport.symm ▸ hp)
      have hNear : ∀ᶠ q in 𝓝 p, χ q < m/2 :=
        hχ.continuous.continuousAt (Iio_mem_nhds (by rw [hχzero]; exact half_pos hm))
      apply (contDiffAt_const : ContDiffAt ℝ ∞ (fun _ : Plane => (0 : E)) p).congr_of_eventuallyEq
      filter_upwards [hNear] with q hq
      have hq' : 4*χ q/m-2 ≤ 0 := by
        rw [sub_nonpos,div_le_iff₀ hm]
        linarith
      simp only [B₁,η,Real.smoothTransition.zero_of_nonpos hq',zero_smul]
  · intro p hp
    have hp' : 3*m/4 < χ p := by
      have h := hMin hp
      change m ≤ χ p at h
      linarith
    have hNear : ∀ᶠ q in 𝓝 p, 3*m/4 < χ q :=
      hχ.continuous.continuousAt (Ioi_mem_nhds hp')
    filter_upwards [hNear] with q hq
    have hq' : 1 ≤ 4*χ q/m-2 := by
      have h : 3 ≤ 4*χ q/m := (le_div_iff₀ hm).mpr (by linarith)
      linarith
    simp only [B₁,η,Real.smoothTransition.one_of_one_le hq',one_smul]

end CriticalEuler.CompactSmoothExtension
