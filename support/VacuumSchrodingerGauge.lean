import PhysicalArea
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-! The physical vacuum equation reduces to a planar Schrödinger equation off the axis. -/

open Filter Set
open scoped Topology ContDiff

namespace CriticalEuler.VacuumSchrodingerGauge

noncomputable section

def radialWeight (a : ℝ) : Scalar := fun p => p.1 ^ a

def vacuumGauge (psi : Scalar) : Scalar := radialWeight (3/2) * psi

def cartesianLaplacian (u : Scalar) : Scalar := fun p => first (first u) p + second (second u) p

private theorem radialWeight_smooth {a : ℝ} {p : Plane} (hp : 0 < p.1) {n : WithTop ℕ∞} :
    ContDiffAt ℝ n (radialWeight a) p :=
  (Real.contDiffAt_rpow_const_of_ne (p := a) hp.ne').comp p contDiffAt_fst

private theorem first_radialWeight {a : ℝ} {p : Plane} (hp : 0 < p.1) :
    first (radialWeight a) p = a * radialWeight (a-1) p := by
  exact (hasDerivAt_first ((radialWeight_smooth (a := a) hp (n := 1)).differentiableAt one_ne_zero)).unique
    (Real.hasDerivAt_rpow_const (Or.inl hp.ne'))

private theorem second_radialWeight {a : ℝ} {p : Plane} (hp : 0 < p.1) :
    second (radialWeight a) p = 0 := by
  exact (hasDerivAt_second ((radialWeight_smooth (a := a) hp (n := 1)).differentiableAt one_ne_zero)).unique
    (hasDerivAt_const p.2 (p.1 ^ a))

private theorem first_mul {u v : Scalar} {p : Plane}
    (hu : DifferentiableAt ℝ u p) (hv : DifferentiableAt ℝ v p) :
    first (u*v) p = first u p * v p + u p * first v p :=
  (hasDerivAt_first (hu.mul hv)).unique ((hasDerivAt_first hu).mul (hasDerivAt_first hv))

private theorem second_mul {u v : Scalar} {p : Plane}
    (hu : DifferentiableAt ℝ u p) (hv : DifferentiableAt ℝ v p) :
    second (u*v) p = second u p * v p + u p * second v p :=
  (hasDerivAt_second (hu.mul hv)).unique ((hasDerivAt_second hu).mul (hasDerivAt_second hv))

/-- The exact local gauge of the axisymmetric stream equation. -/
theorem vacuumGauge_laplacian_identity {psi : Scalar} {p : Plane} (hp : 0 < p.1)
    (hψ : ContDiffAt ℝ 2 psi p) :
    cartesianLaplacian (vacuumGauge psi) p - (3 / (4*p.1^2)) * vacuumGauge psi p =
      radialWeight (3/2) p * axisymmetricLaplacian psi p := by
  let a : ℝ := 3/2
  let w := radialWeight a
  let w₁ := radialWeight (a-1)
  let w₂ := radialWeight (a-1-1)
  let v := vacuumGauge psi
  let A : Scalar := fun q => a*w₁ q*psi q
  let B : Scalar := w * first psi
  have hPos : ∀ᶠ q : Plane in 𝓝 p, 0 < q.1 :=
    continuousAt_const.eventually_lt continuous_fst.continuousAt hp
  have hFirst : first v =ᶠ[𝓝 p] A + B := by
    filter_upwards [hPos,hψ.eventually (by norm_num)] with q hq hψq
    have hw := (radialWeight_smooth (a := a) hq (n := 1)).differentiableAt one_ne_zero
    rw [show v = w*psi from rfl,first_mul hw (hψq.differentiableAt (by norm_num))]
    change first (radialWeight a) q * psi q + w q * first psi q = _
    rw [first_radialWeight hq]
    rfl
  have hSecond : second v =ᶠ[𝓝 p] w * second psi := by
    filter_upwards [hPos,hψ.eventually (by norm_num)] with q hq hψq
    have hw := (radialWeight_smooth (a := a) hq (n := 1)).differentiableAt one_ne_zero
    rw [show v=w*psi from rfl,second_mul hw (hψq.differentiableAt (by norm_num))]
    change second (radialWeight a) q * psi q + w q * second psi q = _
    rw [second_radialWeight hq,zero_mul,zero_add]
    rfl
  have hψD := hψ.differentiableAt (by norm_num)
  have hwD := (radialWeight_smooth (a := a) hp (n := 1)).differentiableAt one_ne_zero
  have hw₁D := (radialWeight_smooth (a := a-1) hp (n := 1)).differentiableAt one_ne_zero
  have hD₁ := (first_smooth hψ).differentiableAt one_ne_zero
  have hD₂ := (second_smooth hψ).differentiableAt one_ne_zero
  have hAf : first A p = a*(a-1)*w₂ p*psi p + a*w₁ p*first psi p := by
    have hLine := (((hasDerivAt_first hw₁D).const_mul a).mul (hasDerivAt_first hψD))
    have hAD := (hw₁D.const_mul a).mul hψD
    have h := (hasDerivAt_first hAD).unique hLine
    change first A p = a * first w₁ p * psi p + a*w₁ p*first psi p at h
    simpa only [w₁,first_radialWeight hp,w₂,mul_assoc] using h
  have hBf : first B p = a*w₁ p*first psi p + w p*first (first psi) p := by
    change first (w * first psi) p = _
    rw [first_mul hwD hD₁]
    change first (radialWeight a) p * first psi p + w p * first (first psi) p = _
    rw [first_radialWeight hp]
  have hVxx : first (first v) p = first A p + first B p := by
    change fderiv ℝ (first v) p (1,0) = _
    rw [hFirst.fderiv_eq]
    change first (A+B) p = _
    have hAD : DifferentiableAt ℝ A p := (hw₁D.const_mul a).mul hψD
    have hBD : DifferentiableAt ℝ B p := hwD.mul hD₁
    exact (hasDerivAt_first (hAD.add hBD)).unique ((hasDerivAt_first hAD).add (hasDerivAt_first hBD))
  have hVyy : second (second v) p = w p*second (second psi) p := by
    change fderiv ℝ (second v) p (0,1) = _
    rw [hSecond.fderiv_eq]
    change second (w*second psi) p = _
    rw [second_mul hwD hD₂]
    change second (radialWeight a) p * second psi p + w p * second (second psi) p = _
    rw [second_radialWeight hp,zero_mul,zero_add]
  have hPow₁ : w₁ p = w p / p.1 := by
    simp only [w₁,w,radialWeight,Real.rpow_sub hp,Real.rpow_one]
  have hPow₂ : w₂ p = w p / p.1^2 := by
    change p.1 ^ (a-1-1) = p.1^a / p.1^2
    rw [show a-1-1 = a-(2 : ℝ) by ring,Real.rpow_sub hp,
      show p.1 ^ (2 : ℝ) = p.1 ^ (2 : ℕ) by norm_cast]
  change first (first v) p + second (second v) p - (3/(4*p.1^2))*v p = _
  rw [hVxx,hVyy,hAf,hBf,hPow₁,hPow₂]
  change a*(a-1)*(w p/p.1^2)*psi p + a*(w p/p.1)*first psi p +
    (a*(w p/p.1)*first psi p + w p*first (first psi) p) +
    w p*second (second psi) p - (3/(4*p.1^2))*(w p*psi p) =
      w p * axisymmetricLaplacian psi p
  unfold axisymmetricLaplacian
  dsimp only [a]
  ring

/-- The gauge is exactly the physical stream divided by the square root of the radius. -/
theorem stream_eq_sqrt_mul_vacuumGauge {psi : Scalar} {p : Plane} (hp : 0 < p.1) :
    stream psi (p.1^2/2,p.2) = Real.sqrt p.1 * vacuumGauge psi p := by
  have hPhysical : physical (p.1^2/2,p.2) = p := by
    apply Prod.ext
    · change Real.sqrt (2*(p.1^2/2)) = p.1
      rw [show 2*(p.1^2/2) = p.1^2 by ring,Real.sqrt_sq hp.le]
    · rfl
  unfold stream area
  rw [hPhysical]
  change 2*(p.1^2/2)*psi p = Real.sqrt p.1 * (p.1 ^ (3/2 : ℝ) * psi p)
  rw [← mul_assoc,Real.sqrt_eq_rpow,← Real.rpow_add hp]
  rw [show (1/2 : ℝ)+3/2=2 by norm_num,
    show p.1 ^ (2 : ℝ) = p.1 ^ (2 : ℕ) by norm_cast]
  ring

theorem vacuumGauge_solves_schrodinger {psi : Scalar} {p : Plane} (hp : 0 < p.1)
    (hψ : ContDiffAt ℝ 2 psi p) (hVac : axisymmetricLaplacian psi p = 0) :
    cartesianLaplacian (vacuumGauge psi) p = (3/(4*p.1^2)) * vacuumGauge psi p := by
  apply sub_eq_zero.mp
  rw [vacuumGauge_laplacian_identity hp hψ,hVac,mul_zero]

end

end CriticalEuler.VacuumSchrodingerGauge

#print axioms CriticalEuler.VacuumSchrodingerGauge.vacuumGauge_laplacian_identity
#print axioms CriticalEuler.VacuumSchrodingerGauge.stream_eq_sqrt_mul_vacuumGauge
#print axioms CriticalEuler.VacuumSchrodingerGauge.vacuumGauge_solves_schrodinger
