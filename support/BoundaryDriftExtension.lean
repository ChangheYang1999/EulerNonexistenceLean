import SmoothAreaExtension
import OffAxisChartEquations
import AxisymmetricRadialLift
import CapLevels
import Global

/-! Continuous boundary extension of the physical area drift up to the symmetry axis. -/

open Set Function Filter Topology
open scoped ContDiff NNReal

namespace CriticalEuler.BoundaryDriftExtension

open Flow SmoothAreaExtension CapLevels OffAxisChartEquations

/-- The physical drift evaluated by formulas continuous at the axis. -/
noncomputable def boundaryDrift (ψ : Scalar) (p : Plane) : Plane :=
  (p.1*(1-2*area (second ψ) p),p.2/2+area (fun q => 2*ψ q+q.1*first ψ q) p)

theorem boundaryDrift_axis (ψ : Scalar) (z : ℝ) : (boundaryDrift ψ (0,z)).1 = 0 := by
  simp [boundaryDrift]

theorem boundaryDrift_eq_physical {ψ : Scalar} (hψ : SmoothAxisRegular ψ)
    {p : Plane} (hp : 0 < p.1) :
    boundaryDrift ψ p = physicalAreaDrift ψ p := by
  have hD := (smooth_to_three hψ).differentiable (by norm_num) (physical p)
  apply Prod.ext
  · change p.1*(1-2*area (second ψ) p) = drift₁ ψ p
    rw [drift₁,second_stream hp hD]
    unfold area
    ring
  · change p.2/2+area (fun q => 2*ψ q+q.1*first ψ q) p = drift₂ ψ p
    rw [drift₂,first_stream hp hD]
    rfl

/-- Preserve the actual physical boundary value even for domains whose closure
touches the axis. The even radial quotient supplies a genuine C¹ extension. -/
theorem exists_c1_extension_of_boundary_drift {ψ : Scalar} (hψ : SmoothAxisRegular ψ) :
    ∃ B : Plane → Plane, ContDiff ℝ 1 B ∧ EqOn B (boundaryDrift ψ) {p | 0 ≤ p.1} := by
  let u : Scalar := second ψ
  let v : Scalar := fun p => 2*ψ p+p.1*first ψ p
  have hS := smooth_to_three hψ
  have hD := hS.differentiable (by norm_num)
  have hu : ContDiff ℝ 3 u := second_contDiff_of_smooth hψ
  have hv : ContDiff ℝ 3 v := (contDiff_const.mul hS).add
    (contDiff_fst.mul (first_contDiff_of_smooth hψ))
  obtain ⟨A,hA,hAE⟩ := exists_area_extension hu (AxisymmetricRadialLift.second_even hD hψ.2)
  obtain ⟨G,hG,hGE⟩ := exists_area_extension hv (by
    intro r z
    dsimp [v]
    rw [hψ.2 r z,AxisymmetricRadialLift.first_odd hD hψ.2 r z]
    ring)
  let B : Plane → Plane := fun p => (p.1*(1-2*A p),p.2/2+G p)
  have hB : ContDiff ℝ 1 B :=
    (contDiff_fst.mul (contDiff_const.sub (contDiff_const.mul hA))).prodMk
      ((contDiff_snd.div_const 2).add hG)
  refine ⟨B,hB,fun p hp => ?_⟩
  change 0 ≤ p.1 at hp
  simp [B,boundaryDrift,hAE p hp,hGE p hp,u,v]

end CriticalEuler.BoundaryDriftExtension
