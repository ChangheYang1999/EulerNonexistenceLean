import OffAxisChartEquations

/-! A local open piece of the physical stationary curve. -/

open Set
open scoped ContDiff

namespace CriticalEuler

/-- Near this point the actual stationary set is an entire regular curve
in a smooth local chart. An accumulation of isolated zeros alone does not
meet this predicate. -/
def StationaryArcAt (B : Plane → Plane) (p : Plane) : Prop :=
  ∃ (e : OpenPartialHomeomorph Plane Plane) (O : Set Plane),
    IsOpen O ∧ p ∈ O ∧ O ⊆ e.source ∧ (e p).2 = 0 ∧
    ContDiffAt ℝ 1 e.symm (e p) ∧
    ∀ x ∈ O, B x = 0 ↔ (e x).2 = 0

end CriticalEuler
