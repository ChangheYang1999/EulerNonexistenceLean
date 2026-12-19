import LocalHalfDiskProfiles
import WeakDecay

/-!
# Section 1 Specification Definitions

Lightweight definitions used in the statements of the main results in Section 1 of the
manuscript (`main.tex`), shared between the proof (`proof/Section1Results.lean`,
`proof/NewProofMain.lean`) and the comparator challenge specification (`challenge/Challenge.lean`).
-/

open scoped Interval

namespace CurrentEuler.Section1

open CriticalEuler

noncomputable section

/-- Radial component of the rescaled meridional drift `V_λ` in `\eqref{eq:drift-lambda}`. -/
def driftLambda₁ (lam : ℝ) (psi : Scalar) (p : Plane) : ℝ :=
  p.1 * (lam - second psi p)

/-- Axial component of the rescaled meridional drift `V_λ` in `\eqref{eq:drift-lambda}`. -/
def driftLambda₂ (lam : ℝ) (psi : Scalar) (p : Plane) : ℝ :=
  lam * p.2 + 2 * psi p + p.1 * first psi p

/-- Advection operator `V_λ · ∇_{r,z}` in `\eqref{eq:self-similar-lambda}`. -/
def transportLambda (lam : ℝ) (psi u : Scalar) (p : Plane) : ℝ :=
  driftLambda₁ lam psi p * first u p + driftLambda₂ lam psi p * second u p

/-- Exact self-similar axisymmetric Euler system `\eqref{eq:self-similar-lambda}` for arbitrary `λ`. -/
def SelfSimilarEquationsOn (lam : ℝ) (U omega psi : Scalar) (D : Set Plane) : Prop :=
  ∀ p ∈ D,
    transportLambda lam psi U p + (1 - 2 * second psi p) * U p = 0 ∧
    transportLambda lam psi omega p + (1 + lam) * omega p = second (U ^ 2) p ∧
    -axisymmetricLaplacian psi p = omega p

/-- Radial component `-r Ψ_z` of the rescaled meridional fluid velocity `v`. -/
def meridionalVel₁ (psi : Scalar) (p : Plane) : ℝ :=
  -p.1 * second psi p

/-- Axial component `2 Ψ + r Ψ_r` of the rescaled meridional fluid velocity `v`. -/
def meridionalVel₂ (psi : Scalar) (p : Plane) : ℝ :=
  2 * psi p + p.1 * first psi p

/-- Euclidean norm `|v(r,z)|` of the meridional fluid velocity. -/
def meridionalSpeed (psi : Scalar) (p : Plane) : ℝ :=
  Real.sqrt (meridionalVel₁ psi p ^ 2 + meridionalVel₂ psi p ^ 2)

/-- Sublinear meridional velocity growth condition `|v| = o(R)` at infinity. -/
def SublinearMeridional (psi : Scalar) : Prop :=
  ∀ ε > 0, ∃ L > 0, ∀ p : Plane, 0 ≤ p.1 → L ^ 2 ≤ radiusSquared p →
    meridionalSpeed psi p ≤ ε * physicalRadius p

/-- Smooth entire quotient `q(y) = (1 - e^{-y})/y = ∫₀¹ e^{-uy} du`. -/
def expQuotient (y : ℝ) : ℝ :=
  ∫ u in (0 : ℝ)..1, Real.exp (-(u * y))

def remarkU : Scalar := fun _ => 0

def remarkPsi : Scalar := fun p => (p.2 / 2) * (1 - 3 * expQuotient (p.1 ^ 2 / 2))

def remarkOmega : Scalar := fun p => -3 * Real.exp (-(p.1 ^ 2 / 2)) * p.2

end

end CurrentEuler.Section1
