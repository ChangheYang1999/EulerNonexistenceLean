import CapWinding
import CapBackwardFlow

/-! An actual off-axis backward-invariant cap of positive finite area from the regular level. -/

open Set Topology MeasureTheory

namespace CriticalEuler.CapConstruction

open ArcEndpoints CapLevels HalfDiskFlux CapBoundaryCircle CapBackwardFlow CapWinding

/-- A smooth, compact, regular level crossing the curved half-disk boundary gives a
nonempty open bounded complementary component with positive finite area and actual global
reverse trajectories. Winding supplies existence of the bounded complement. -/
theorem exists_backward_invariant_level_cap
    {U a : Scalar} {B : Plane → Plane} {L c : ℝ} {p₀ : Plane} {n : WithTop ℕ∞}
    (hn : 1 ≤ n) (A : SmoothLevelArc U a L c p₀ n)
    (hB : ContDiffOn ℝ 1 B {p : Plane | 0 < p.1})
    (hOut : ∀ p : Plane, 0 < p.1 → diskRadiusSq p = L ^ 2 →
      0 < fderiv ℝ diskRadiusSq p (B p))
    (hq : ∀ p ∈ areaHalfDiskInterior L, DifferentiableAt ℝ (angularMomentumSq U) p)
    (hTransport : ∀ p ∈ areaHalfDiskInterior L,
      fderiv ℝ (angularMomentumSq U) p (B p) = 0) :
    ∃ zₗ ∈ Ioo (-L) L, ∃ zᵣ ∈ Ioo (-L) L, A.curve A.left = curvedBoundary L zₗ ∧
      A.curve A.right = curvedBoundary L zᵣ ∧ zₗ ≠ zᵣ ∧
      ∃ (C : Set Plane) (J : Circle → Plane) (δ : ℝ), 0 < δ ∧
        IsClosedEmbedding J ∧
        range J = connectedComponentIn (diskLevel U L c) p₀ ∪ curvedBoundary L '' uIcc zₗ zᵣ ∧
        (∃ x₀ ∉ range J, C = connectedComponentIn (range J)ᶜ x₀) ∧
        IsOpen C ∧ C.Nonempty ∧ IsCompact (closure C) ∧ frontier C ⊆ range J ∧
        closure C ⊆ areaHalfDisk L ∩ {p | δ ≤ p.1} ∧
        C ⊆ areaHalfDiskInterior L ∧ 0 < volume C ∧ volume C < ⊤ ∧
        ∃ Φ : Plane → ℝ → Plane, (∀ x, Φ x 0 = x) ∧
          (∀ x t s, Φ x (t + s) = Φ (Φ x t) s) ∧
          ∀ x ∈ C, ∀ t ≥ 0, Φ x t ∈ C ∧ HasDerivAt (Φ x) (-B (Φ x t)) t := by
  obtain ⟨zₗ, hzₗ, zᵣ, hzᵣ, hLeft, hRight, hNe, J, hEmbed, hTrace, δ, hδ, hAway⟩ :=
    level_arc_with_curved_edge_embeds_circle A
  obtain ⟨x₀, hx₀, hBound⟩ := level_cap_has_bounded_complementary_component hn A hzₗ hzᵣ hLeft hRight
  let K := connectedComponentIn (diskLevel U L c) p₀ ∪ curvedBoundary L '' uIcc zₗ zᵣ
  let C := connectedComponentIn Kᶜ x₀
  have hEq : range J = K := hTrace
  have hKClosed : IsClosed K := hEq ▸ hEmbed.isClosed_range
  have hK : K ⊆ areaHalfDisk L ∩ {p | δ ≤ p.1} := hEq ▸ hAway
  obtain ⟨hOpen, hNonempty, hInside, hClosure, hFrontier⟩ :=
    bounded_component_confined_by_trace hKClosed hδ hK hx₀ hBound
  have hCompact : IsCompact (closure C) :=
    (halfDisk_isCompact L).of_isClosed_subset isClosed_closure (fun _ hx ↦ (hClosure hx).1)
  have hC : C ⊆ areaHalfDiskInterior L := fun _ hx ↦ ⟨hδ.trans (hInside hx).1, (hInside hx).2⟩
  have hFlow := exists_global_backward_flow_in_bounded_component hB hOut hq hTransport hδ hKClosed hK hx₀ hBound
  refine ⟨zₗ, hzₗ, zᵣ, hzᵣ, hLeft, hRight, hNe, C, J, δ, hδ, hEmbed, hTrace, ?_,
    hOpen, hNonempty, hCompact, ?_, hClosure, hC, hOpen.measure_pos volume hNonempty,
    (measure_mono subset_closure).trans_lt hCompact.measure_lt_top, hFlow⟩
  · exact ⟨x₀, hEq.symm ▸ hx₀, by rw [hEq]⟩
  · exact hEq.symm ▸ hFrontier

end CriticalEuler.CapConstruction

#print axioms CriticalEuler.CapConstruction.exists_backward_invariant_level_cap
