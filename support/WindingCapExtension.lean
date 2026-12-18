import WindingConfinement
import WindingSweep

/-! One smooth extension supports both backwards cap transport and forward expansion
on winding domains confined only by the physical half-disk. -/

open Set Filter Topology MeasureTheory
open scoped ContDiff ENNReal

namespace CriticalEuler.WindingCapExtension

open CapWinding CapGeometry WindingDomain WindingConfinement WindingSweep
open Flow ActualCapTransport

/-- Given actual physical backwards trajectories in a cap, the common globally Lipschitz
field can retain the physical germ both on the closed cap and on another compact subset. -/
theorem exists_cap_flow_with_additional_compact_germ
    {B : Plane → Plane} {V A K : Set Plane} (hV : IsOpen V)
    (hA : IsCompact (closure A)) (hAn : A.Nonempty) (hAV : closure A ⊆ V)
    (hK : IsCompact K) (hKV : K ⊆ V) (hB : ContDiffOn ℝ ∞ B V)
    (hPaths : ∀ x ∈ A, ∃ η : ℝ → Plane, η 0 = x ∧
      ∀ t ≥ 0, η t ∈ A ∧ HasDerivAt η (-B (η t)) t) :
    ∃ F : SmoothCapFlow B A, ∀ x ∈ K, F.field =ᶠ[𝓝 x] B := by
  obtain ⟨F, hF⟩ := exists_smooth_cap_flow_with_compact_germ hV (hA.union hK) hAn
    subset_union_left (union_subset hAV hKV) hB hPaths
  exact ⟨F,fun x hx => hF x (Or.inr hx)⟩

/-- If the contour is confined to a physical strip with known divergence and the common
flow germ, it has finite-area winding region. Its actual connector then controls its volume. -/
theorem windingRegion_area_le_of_confined_physical_connector
    {B : Plane → Plane} {A : Set Plane} (F : SmoothCapFlow B A) (J : ClosedPair)
    {c d : ℝ} (hTrace : toComplex ⁻¹' J.trace ⊆ parabolicStrip c d)
    (hGerm : ∀ x ∈ parabolicStrip c d, F.field =ᶠ[𝓝 x] B)
    (hDivA : ∀ x ∈ A, Flow.divergence (fderiv ℝ B x) = 3 / 2)
    (hDivStrip : ∀ x ∈ parabolicStrip c d, Flow.divergence (fderiv ℝ B x) = 3 / 2)
    {σ σ' : ℝ → Plane} {speed length : ℝ}
    (hσA : MapsTo σ (Icc 0 1) A)
    (hOther : ∀ y, toComplex y ∈ J.trace → y ∉ σ '' Icc 0 1 →
      F.field y = 0 ∨ ∃ (x : Plane) (lo t : ℝ), lo < t ∧ y = F.flow x t ∧
        MapsTo (toComplex ∘ F.flow x) (Icc lo t) J.trace)
    (hSpeed : 0 ≤ speed) (hLength : 0 ≤ length)
    (hσ : ∀ a ∈ Icc 0 1, HasDerivAt σ (σ' a) a)
    (hB : ∀ a ∈ Icc 0 1, ‖B (σ a)‖ ≤ speed)
    (hσ' : ∀ a ∈ Icc 0 1, ‖σ' a‖ ≤ length) :
    volume (windingRegion J) ≤ ENNReal.ofReal ((4 / 3 : ℝ) * length * speed) := by
  have hSub := windingRegion_subset_parabolicStrip J hTrace
  apply windingRegion_area_le_of_short_connector F J hDivA _ _ hσA _ hSpeed hLength hσ hB hσ'
  · intro x hx
    rw [(hGerm x (hSub hx)).fderiv_eq]
    exact hDivStrip x (hSub hx)
  · exact ne_top_of_le_ne_top (parabolicStrip_isCompact c d).measure_ne_top (measure_mono hSub)
  · intro y hy hOff
    exact backward_trace_of_stationary_or_segment F.lipschitz F.at_zero F.ode F.add_time hy (hOther y hy hOff)

end CriticalEuler.WindingCapExtension

#print axioms CriticalEuler.WindingCapExtension.exists_cap_flow_with_additional_compact_germ
#print axioms CriticalEuler.WindingCapExtension.windingRegion_area_le_of_confined_physical_connector
