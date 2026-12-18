import Mathlib.Analysis.Calculus.FDeriv.Equiv
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Basis.Fin
import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import Mathlib.LinearAlgebra.Eigenspace.Charpoly
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.Tactic.Ring

open Filter Set
open scoped Topology

namespace CriticalEuler.StationaryLinearization

/-- An accumulating zero of a differentiable map on a finite-dimensional real vector space
has a singular derivative. An invertible derivative would bound the map away from zero
on a punctured neighborhood. -/
theorem det_zero_of_accumulating_zeros
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {B : E → E} {dB : E →L[ℝ] E} {p : E}
    (hB : HasFDerivAt B dB p) (hacc : ∃ᶠ x in 𝓝[≠] p, B x = 0) :
    LinearMap.det dB.toLinearMap = 0 := by
  by_contra hne
  have hker : LinearMap.ker dB.toLinearMap = ⊥ := by
    by_contra hk
    exact hne (LinearMap.det_eq_zero_iff_ker_ne_bot.mpr hk)
  obtain ⟨C, _, hC⟩ := dB.toLinearMap.exists_antilipschitzWith hker
  exact hacc (hB.eventually_ne ⟨C, hC⟩)

/-- Matrix of the planar drift derivative in the standard area-coordinate basis. -/
noncomputable def planarDerivativeMatrix (dB : ℝ × ℝ →L[ℝ] ℝ × ℝ) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  LinearMap.toMatrix (Module.Basis.finTwoProd ℝ) (Module.Basis.finTwoProd ℝ) dB.toLinearMap

/-- The trace of the derivative matrix is the planar divergence. -/
theorem trace_planarDerivativeMatrix (dB : ℝ × ℝ →L[ℝ] ℝ × ℝ) :
    (planarDerivativeMatrix dB).trace = (dB (1, 0)).1 + (dB (0, 1)).2 := by
  simp [planarDerivativeMatrix, Matrix.trace_fin_two, LinearMap.toMatrix_apply]

/-- At an accumulating stationary point of the area drift, the characteristic polynomial is
`X(X - 3/2)`, given the constant divergence identity. -/
theorem charpoly_of_accumulating_stationary_point
    {B : ℝ × ℝ → ℝ × ℝ} {dB : ℝ × ℝ →L[ℝ] ℝ × ℝ} {p : ℝ × ℝ}
    (hB : HasFDerivAt B dB p) (hacc : ∃ᶠ x in 𝓝[≠] p, B x = 0)
    (hdiv : (dB (1, 0)).1 + (dB (0, 1)).2 = (3 / 2 : ℝ)) :
    dB.toLinearMap.charpoly = Polynomial.X * (Polynomial.X - Polynomial.C (3 / 2 : ℝ)) := by
  have hdet : (planarDerivativeMatrix dB).det = 0 := by
    rw [planarDerivativeMatrix, LinearMap.det_toMatrix]
    exact det_zero_of_accumulating_zeros hB hacc
  rw [← LinearMap.charpoly_toMatrix dB.toLinearMap (Module.Basis.finTwoProd ℝ)]
  change (planarDerivativeMatrix dB).charpoly = _
  rw [Matrix.charpoly_fin_two, trace_planarDerivativeMatrix, hdiv, hdet, map_zero, add_zero]
  ring

/-- The area drift derivative at an accumulating stationary point has precisely the eigenvalues
zero and three halves. -/
theorem hasEigenvalue_iff_of_accumulating_stationary_point
    {B : ℝ × ℝ → ℝ × ℝ} {dB : ℝ × ℝ →L[ℝ] ℝ × ℝ} {p : ℝ × ℝ}
    (hB : HasFDerivAt B dB p) (hacc : ∃ᶠ x in 𝓝[≠] p, B x = 0)
    (hdiv : (dB (1, 0)).1 + (dB (0, 1)).2 = (3 / 2 : ℝ)) (μ : ℝ) :
    Module.End.HasEigenvalue dB.toLinearMap μ ↔ μ = 0 ∨ μ = 3 / 2 := by
  rw [Module.End.hasEigenvalue_iff_isRoot_charpoly,
    charpoly_of_accumulating_stationary_point hB hacc hdiv]
  simp [Polynomial.IsRoot, mul_eq_zero, sub_eq_zero]

end CriticalEuler.StationaryLinearization

#print axioms CriticalEuler.StationaryLinearization.det_zero_of_accumulating_zeros
#print axioms CriticalEuler.StationaryLinearization.trace_planarDerivativeMatrix
#print axioms CriticalEuler.StationaryLinearization.charpoly_of_accumulating_stationary_point
#print axioms CriticalEuler.StationaryLinearization.hasEigenvalue_iff_of_accumulating_stationary_point
