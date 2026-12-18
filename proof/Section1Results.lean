import LocalHalfDiskProfiles
import HarmonicLiftLiouville
import FiniteAreaCoordinates

/-!
# Section 1 Results of the Current Manuscript

Formal verification of every theorem, corollary, proposition, and remark in Section 1 of the
current manuscript (`main.tex`):
- Proposition 5 (`lem:disk`): `prop5_half_disk_of`
- Theorem 1 (`thm:main`): `thm1_critical_nonexistence_of`
- General-exponent identity `\eqref{eq:angular-momentum-general-exponent}`:
  `angular_momentum_identity_lambda`, `stagnation_forces_half`
- Corollary 2 (`cor:no-swirl-stagnation`): `cor2_no_swirl_stagnation_of`
- Corollary 3 (`cor:decay`) under `Ψ = o(1)` and `Ω = o(1)` via the unit-ball Poisson estimate:
  `cor3_no_derivative_decay_of`
- Corollary 4 (`cor:sublinear`) under sublinear meridional velocity `|v| = o(R)`:
  `cor4_sublinear_meridional_velocity_of`
- Sublinear variant of Corollary 2: `cor2_sublinear_variant_of`
- Remark 6 (`remark:nonzero-vorticity`): `remark6_linear_growth_example`
-/

open Filter Set InnerProductSpace Laplacian MeasureTheory
open scoped ContDiff Topology RealInnerProductSpace Interval

namespace CurrentEuler.Section1

open CriticalEuler
open CriticalEuler.LocalHalfDiskProfiles (SmoothAxisRegularOnDisk
  local_half_disk_nonexistence_from_half_disk)
open CriticalEuler.AxisymmetricRadialLift
open CriticalEuler.ActualWeakDecay (FiveSpace)
open CriticalEuler.FiniteAreaCoordinates (normal_segment_average_contDiff)

noncomputable section

/-! ## Common helpers -/

private lemma radiusSquared_nonneg (p : Plane) : 0 ≤ radiusSquared p := by
  unfold radiusSquared
  positivity

private lemma physicalRadius_sq (p : Plane) : physicalRadius p ^ 2 = radiusSquared p :=
  Real.sq_sqrt (radiusSquared_nonneg p)

private lemma physicalRadius_nonneg (p : Plane) : 0 ≤ physicalRadius p :=
  Real.sqrt_nonneg _

private lemma cylindrical_preimage (p : Plane) (hp : 0 ≤ p.1) :
    ∃ q : FiveSpace, cylindrical q = p := by
  refine ⟨WithLp.toLp 2 (PiLp.single 2 (β := fun _ : Fin 4 => ℝ) (0 : Fin 4) p.1, p.2), ?_⟩
  apply Prod.ext
  · change ‖PiLp.single 2 (β := fun _ : Fin 4 => ℝ) (0 : Fin 4) p.1‖ = p.1
    rw [PiLp.norm_single, Real.norm_of_nonneg hp]
  · rfl

private lemma cylindrical_radius (q : FiveSpace) :
    physicalRadius (cylindrical q) = ‖q‖ := by
  unfold physicalRadius radiusSquared cylindrical
  rw [WithLp.prod_norm_eq_of_L2]
  simp [Real.norm_eq_abs, sq_abs]

private lemma radiusSquared_eq_cylindrical_norm_sq (q : FiveSpace) :
    radiusSquared (cylindrical q) = ‖q‖ ^ 2 := by
  rw [← cylindrical_radius q, physicalRadius_sq]

private lemma farFieldSmall_add {f g : Scalar} (hf : FarFieldSmall f) (hg : FarFieldSmall g) :
    FarFieldSmall (fun p => |f p| + |g p|) := by
  intro ε hε
  obtain ⟨L₁, hL₁, h₁⟩ := hf (ε / 2) (half_pos hε)
  obtain ⟨L₂, hL₂, h₂⟩ := hg (ε / 2) (half_pos hε)
  refine ⟨max L₁ L₂, lt_of_lt_of_le hL₁ (le_max_left _ _), ?_⟩
  intro p hp hR
  have hR₁ : L₁ ^ 2 ≤ radiusSquared p :=
    (pow_le_pow_left₀ hL₁.le (le_max_left L₁ L₂) 2).trans hR
  have hR₂ : L₂ ^ 2 ≤ radiusSquared p :=
    (pow_le_pow_left₀ hL₂.le (le_max_right L₁ L₂) 2).trans hR
  have hh₁ := h₁ p hp hR₁
  have hh₂ := h₂ p hp hR₂
  rw [abs_of_nonneg (add_nonneg (abs_nonneg _) (abs_nonneg _))]
  linarith

private lemma first_neg {u : Scalar} : first (-u) = -first u := by
  funext p
  change fderiv ℝ (-u) p (1, 0) = -(fderiv ℝ u p (1, 0))
  rw [fderiv_neg]
  rfl

private lemma second_neg {u : Scalar} : second (-u) = -second u := by
  funext p
  change fderiv ℝ (-u) p (0, 1) = -(fderiv ℝ u p (0, 1))
  rw [fderiv_neg]
  rfl

private theorem combined_far_field_conditions {ψ : Scalar}
    (h : FarFieldSmall (fun p => |ψ p| + physicalGradientLength ψ p)) :
    FarFieldSmall ψ ∧ FarFieldSmall (physicalGradientLength ψ) := by
  have hn (p : Plane) : 0 ≤ physicalGradientLength ψ p := Real.sqrt_nonneg _
  constructor
  · intro ε hε
    obtain ⟨L, hL, hFar⟩ := h ε hε
    refine ⟨L, hL, fun p hp hR => ?_⟩
    have hh := hFar p hp hR
    rw [abs_of_nonneg (add_nonneg (abs_nonneg _) (hn p))] at hh
    exact (le_add_of_nonneg_right (hn p)).trans_lt hh
  · intro ε hε
    obtain ⟨L, hL, hFar⟩ := h ε hε
    refine ⟨L, hL, fun p hp hR => ?_⟩
    have hh := hFar p hp hR
    rw [abs_of_nonneg (add_nonneg (abs_nonneg _) (hn p))] at hh
    rw [abs_of_nonneg (hn p)]
    exact (le_add_of_nonneg_left (abs_nonneg _)).trans_lt hh

/-! ## Proposition 5 (`lem:disk`) -/

/-- Proposition 5 (`lem:disk`) parameterized by an arbitrary half-disk nonexistence theorem. -/
theorem prop5_half_disk_of (hdisk : HalfDiskNonexistence)
    {U Ω Ψ : Scalar} {L R : ℝ} (hL : 0 < L) (hLR : L < R)
    (hU : SmoothAxisRegularOnDisk U R) (hΩ : SmoothAxisRegularOnDisk Ω R)
    (hΨ : SmoothAxisRegularOnDisk Ψ R)
    (hEquations : CriticalEquationsOn U Ω Ψ {x | 0 < x.1 ∧ radiusSquared x < L ^ 2})
    (hOut : ∀ x : Plane, 0 < x.1 → radiusSquared x = L ^ 2 →
      0 < x.1 * physicalDrift₁ Ψ x + x.2 * physicalDrift₂ Ψ x) :
    ∀ x : Plane, 0 ≤ x.1 → radiusSquared x ≤ L ^ 2 → U x = 0 ∧ Ω x = 0 := by
  have hOut' : StrictlyOutward Ψ L := fun x hx hxL => div_pos (hOut x hx hxL) hL
  exact local_half_disk_nonexistence_from_half_disk hdisk U Ω Ψ L R hL hLR hU hΩ hΨ hEquations hOut'

/-! ## Theorem 1 (`thm:main`) -/

/-- Theorem 1 (`thm:main`) parameterized by a half-disk nonexistence theorem,
using the five-dimensional harmonic lift for the final Liouville step. -/
theorem thm1_critical_nonexistence_of (hdisk : HalfDiskNonexistence)
    {U Ω Ψ : Scalar} (hU : SmoothAxisRegular U) (hΩ : SmoothAxisRegular Ω)
    (hΨ : SmoothAxisRegular Ψ) (hEquations : CriticalEquationsOn U Ω Ψ {x | 0 < x.1})
    (hFar : FarFieldSmall (fun x => |Ψ x| + physicalGradientLength Ψ x)) :
    ∀ x : Plane, 0 ≤ x.1 → U x = 0 ∧ Ω x = 0 ∧ Ψ x = 0 := by
  obtain ⟨hDecay, hGradient⟩ := combined_far_field_conditions hFar
  have hVanishing := exhaustion_conclusion (U := U) (omega := Ω) hDecay hGradient
    (fun L hL hOut => hdisk U Ω Ψ hU hΩ hΨ L hL (fun q hq => hEquations q hq.1) hOut)
  have hPoisson (q : Plane) (hq : 0 < q.1) : -axisymmetricLaplacian Ψ q = 0 :=
    (hEquations q hq).2.2.trans (hVanishing q hq.le).2
  intro x hx
  exact ⟨(hVanishing x hx).1, (hVanishing x hx).2,
    HarmonicLiftLiouville.decaying_axisymmetric_harmonic_zero_via_lift hΨ hDecay hPoisson x hx⟩

/-! ## General exponent equations & Corollary 2 (`cor:no-swirl-stagnation`) -/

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

lemma driftLambda₁_half (psi : Scalar) : driftLambda₁ (1 / 2) psi = physicalDrift₁ psi := rfl

lemma driftLambda₂_half (psi : Scalar) (p : Plane) :
    driftLambda₂ (1 / 2) psi p = physicalDrift₂ psi p := by
  unfold driftLambda₂ physicalDrift₂
  ring

lemma transportLambda_half (psi u : Scalar) (p : Plane) :
    transportLambda (1 / 2) psi u p = physicalTransport psi u p := by
  unfold transportLambda physicalTransport
  rw [driftLambda₁_half, driftLambda₂_half]

lemma selfSimilarEquationsOn_half {U omega psi : Scalar} {D : Set Plane}
    (h : SelfSimilarEquationsOn (1 / 2) U omega psi D) :
    CriticalEquationsOn U omega psi D := by
  intro p hp
  obtain ⟨h₁, h₂, h₃⟩ := h p hp
  refine ⟨?_, ?_, h₃⟩
  · rwa [← transportLambda_half]
  · rw [← transportLambda_half]
    have hCoeff : (3 / 2 : ℝ) = 1 + 1 / 2 := by norm_num
    rwa [hCoeff]

/-- Equation `\eqref{eq:angular-momentum-general-exponent}`:
`V_λ · ∇_{r,z} (r^2 U) = (2λ - 1) r^2 U`. -/
theorem angular_momentum_identity_lambda {lam : ℝ} {U psi : Scalar} {p : Plane}
    (hU : DifferentiableAt ℝ U p)
    (hSwirl : transportLambda lam psi U p + (1 - 2 * second psi p) * U p = 0) :
    transportLambda lam psi (fun q : Plane => q.1 ^ 2 * U q) p =
      (2 * lam - 1) * (p.1 ^ 2 * U p) := by
  have hPow : DifferentiableAt ℝ (fun q : Plane => q.1 ^ 2 * U q) p :=
    (differentiableAt_fst.pow 2).mul hU
  have hSq : HasDerivAt (fun x : ℝ => x ^ 2) (2 * p.1) p.1 := by
    simpa using (hasDerivAt_id p.1).pow 2
  have hDer₁ : HasDerivAt (fun x : ℝ => x ^ 2 * U (x, p.2))
      ((2 * p.1) * U p + p.1 ^ 2 * first U p) p.1 :=
    hSq.mul (hasDerivAt_first hU)
  have hDer₂ : HasDerivAt (fun z : ℝ => p.1 ^ 2 * U (p.1, z))
      (p.1 ^ 2 * second U p) p.2 :=
    (hasDerivAt_second hU).const_mul (p.1 ^ 2)
  have hFirst : first (fun q : Plane => q.1 ^ 2 * U q) p = 2 * p.1 * U p + p.1 ^ 2 * first U p :=
    (hasDerivAt_first hPow).unique hDer₁
  have hSecond : second (fun q : Plane => q.1 ^ 2 * U q) p = p.1 ^ 2 * second U p :=
    (hasDerivAt_second hPow).unique hDer₂
  unfold transportLambda at hSwirl ⊢
  rw [hFirst, hSecond]
  have hDrift : driftLambda₁ lam psi p = p.1 * (lam - second psi p) := rfl
  linear_combination p.1 ^ 2 * hSwirl + 2 * p.1 * U p * hDrift

/-- Stagnation-point constraint of Constantin–Ignatova–Vicol: an off-axis stationary point
of `V_λ` with nonzero swirl `r U ≠ 0` forces `λ = 1 / 2`. -/
theorem stagnation_forces_half {lam : ℝ} {U psi : Scalar} {p : Plane}
    (hp : 0 < p.1) (hU : DifferentiableAt ℝ U p)
    (hStat₁ : driftLambda₁ lam psi p = 0) (hStat₂ : driftLambda₂ lam psi p = 0)
    (hSwirlNZ : p.1 * U p ≠ 0)
    (hSwirl : transportLambda lam psi U p + (1 - 2 * second psi p) * U p = 0) :
    lam = 1 / 2 := by
  have hId := angular_momentum_identity_lambda hU hSwirl
  have hZero : transportLambda lam psi (fun q : Plane => q.1 ^ 2 * U q) p = 0 := by
    unfold transportLambda
    rw [hStat₁, hStat₂]
    ring
  rw [hZero] at hId
  have hProd : p.1 ^ 2 * U p ≠ 0 := by
    intro hz
    apply hSwirlNZ
    have h₁ : p.1 ≠ 0 := hp.ne'
    have hU0 : U p = 0 := by
      rcases mul_eq_zero.mp hz with hsq | hU0
      · exact (h₁ (eq_zero_of_pow_eq_zero hsq)).elim
      · exact hU0
    simp [hU0]
  have hFactor : 2 * lam - 1 = 0 := by
    rcases mul_eq_zero.mp hId.symm with h | h
    · exact h
    · exact (hProd h).elim
  linarith

/-- Corollary 2 (`cor:no-swirl-stagnation`) parameterized by a half-disk nonexistence theorem. -/
theorem cor2_no_swirl_stagnation_of (hdisk : HalfDiskNonexistence)
    {lam : ℝ} {U Ω Ψ : Scalar}
    (hU : SmoothAxisRegular U) (hΩ : SmoothAxisRegular Ω) (hΨ : SmoothAxisRegular Ψ)
    (hEquations : SelfSimilarEquationsOn lam U Ω Ψ {x | 0 < x.1})
    (hFar : FarFieldSmall (fun x => |Ψ x| + physicalGradientLength Ψ x)) :
    ¬ ∃ p : Plane, 0 < p.1 ∧ driftLambda₁ lam Ψ p = 0 ∧ driftLambda₂ lam Ψ p = 0 ∧
      p.1 * U p ≠ 0 := by
  rintro ⟨p, hp, hS₁, hS₂, hSwirlNZ⟩
  have hLam : lam = 1 / 2 :=
    stagnation_forces_half hp (hU.1.differentiable (by simp) p) hS₁ hS₂ hSwirlNZ
      (hEquations p hp).1
  subst hLam
  have hCrit := selfSimilarEquationsOn_half hEquations
  have hVan := thm1_critical_nonexistence_of hdisk hU hΩ hΨ hCrit hFar p hp.le
  simp [hVan.1] at hSwirlNZ

/-! ## Corollary 3 (`cor:decay`): `Ψ = o(1)` and `Ω = o(1)` -/

/-- The fixed-radius (`R = 1`) five-dimensional Poisson gradient estimate `\eqref{eq:far-field-gradient}`:
uniform decay `Ψ = o(1)` and `Ω = o(1)` forces `|∇_{r,z} Ψ| = o(1)`. -/
theorem unit_ball_gradient_bound {Ψ Ω : Scalar}
    (hΨ : SmoothAxisRegular Ψ) (hΩCont : Continuous Ω)
    (hPoisson : ∀ p : Plane, 0 < p.1 → -axisymmetricLaplacian Ψ p = Ω p)
    (hPsiFar : FarFieldSmall Ψ) (hOmegaFar : FarFieldSmall Ω) :
    FarFieldSmall (physicalGradientLength Ψ) := by
  have hPsi4 : ContDiff ℝ 4 Ψ := hΨ.1.of_le (by decide)
  have hLift : ContDiff ℝ 2 (lift Ψ : FiveSpace → ℝ) := lift_contDiff_two hPsi4 hΨ.2
  have hPDE := lift_poisson_four hPsi4 hΨ.2 hΩCont hPoisson
  have hFiveDim : Module.finrank ℝ FiveSpace = 5 := by
    calc
      _ = Module.finrank ℝ (EuclideanSpace ℝ (Fin 4) × ℝ) :=
        (WithLp.linearEquiv 2 ℝ (EuclideanSpace ℝ (Fin 4) × ℝ)).finrank_eq
      _ = _ := by simp
  intro ε hε
  let η : ℝ := ε / 22
  have hη : 0 < η := by dsimp [η]; positivity
  obtain ⟨L₁, hL₁, h₁⟩ := hPsiFar η hη
  obtain ⟨L₂, hL₂, h₂⟩ := hOmegaFar η hη
  let L : ℝ := max L₁ L₂ + 1
  have hL : 0 < L := by
    have : 0 < max L₁ L₂ := lt_of_lt_of_le hL₁ (le_max_left _ _)
    dsimp [L]
    linarith
  refine ⟨L, hL, ?_⟩
  intro p hp hFar
  obtain ⟨c, hc⟩ := cylindrical_preimage p hp
  have hcNorm : L ≤ ‖c‖ := by
    rw [← cylindrical_radius c, hc]
    nlinarith [physicalRadius_sq p, physicalRadius_nonneg p]
  have hBall : ∀ x ∈ Metric.closedBall c 1,
      |(lift Ψ : FiveSpace → ℝ) x| ≤ η ∧ |(Δ (lift Ψ : FiveSpace → ℝ)) x| ≤ η := by
    intro x hx
    have hDist : ‖c - x‖ ≤ 1 := by
      simpa only [dist_eq_norm, norm_sub_rev] using Metric.mem_closedBall.mp hx
    have hxNorm : max L₁ L₂ ≤ ‖x‖ := by
      have hTri : ‖c‖ - ‖x‖ ≤ ‖c - x‖ := norm_sub_norm_le c x
      dsimp [L] at hcNorm
      linarith
    have hxCyl : 0 ≤ (cylindrical x).1 := norm_nonneg _
    have hRadEq : radiusSquared (cylindrical x) = ‖x‖ ^ 2 :=
      radiusSquared_eq_cylindrical_norm_sq x
    have h₁L : L₁ ^ 2 ≤ radiusSquared (cylindrical x) := by
      rw [hRadEq]
      exact pow_le_pow_left₀ hL₁.le ((le_max_left L₁ L₂).trans hxNorm) 2
    have h₂L : L₂ ^ 2 ≤ radiusSquared (cylindrical x) := by
      rw [hRadEq]
      exact pow_le_pow_left₀ hL₂.le ((le_max_right L₁ L₂).trans hxNorm) 2
    refine ⟨(h₁ (cylindrical x) hxCyl h₁L).le, ?_⟩
    calc
      |(Δ (lift Ψ : FiveSpace → ℝ)) x| = |-(Δ (lift Ψ : FiveSpace → ℝ)) x| := (abs_neg _).symm
      _ = |lift Ω x| := congrArg abs (hPDE x)
      _ = |Ω (cylindrical x)| := rfl
      _ ≤ η := (h₂ (cylindrical x) hxCyl h₂L).le
  have hBound := PoissonTwoPoint.gradient_bound_on_ball hLift c zero_lt_one hBall
  rw [norm_lift_fderiv_eq (hΨ.1.of_le (by decide)) hΨ.2 c, hc, hFiveDim] at hBound
  have hVal : physicalGradientLength Ψ p ≤ 21 * η := by
    have hEq : (1 : ℝ) * η + 4 * (5 : ℝ) * η / 1 = 21 * η := by ring
    exact hBound.trans_eq hEq
  rw [abs_of_nonneg (show 0 ≤ physicalGradientLength Ψ p from Real.sqrt_nonneg _)]
  have hEps : 21 * η < ε := by
    dsimp [η]
    linarith
  exact hVal.trans_lt hEps

/-- Corollary 3 (`cor:decay`) parameterized by a half-disk nonexistence theorem. -/
theorem cor3_no_derivative_decay_of (hdisk : HalfDiskNonexistence)
    {U Ω Ψ : Scalar} (hU : SmoothAxisRegular U) (hΩ : SmoothAxisRegular Ω)
    (hΨ : SmoothAxisRegular Ψ) (hEquations : CriticalEquationsOn U Ω Ψ {x | 0 < x.1})
    (hPsiFar : FarFieldSmall Ψ) (hOmegaFar : FarFieldSmall Ω) :
    ∀ x : Plane, 0 ≤ x.1 → U x = 0 ∧ Ω x = 0 ∧ Ψ x = 0 := by
  have hGrad : FarFieldSmall (physicalGradientLength Ψ) :=
    unit_ball_gradient_bound hΨ hΩ.1.continuous (fun q hq => (hEquations q hq).2.2)
      hPsiFar hOmegaFar
  have hComb : FarFieldSmall (fun x => |Ψ x| + physicalGradientLength Ψ x) := by
    have hSum := farFieldSmall_add hPsiFar hGrad
    refine fun ε hε => ?_
    obtain ⟨L, hL, h⟩ := hSum ε hε
    refine ⟨L, hL, fun p hp hR => ?_⟩
    have hh := h p hp hR
    have hnn : 0 ≤ physicalGradientLength Ψ p := Real.sqrt_nonneg _
    simpa only [abs_of_nonneg hnn] using hh
  exact thm1_critical_nonexistence_of hdisk hU hΩ hΨ hEquations hComb

/-! ## Corollary 4 (`cor:sublinear`): sublinear meridional velocity `|v| = o(R)` -/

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

lemma meridionalSpeed_nonneg (psi : Scalar) (p : Plane) : 0 ≤ meridionalSpeed psi p :=
  Real.sqrt_nonneg _

lemma meridionalVel₁_le_speed (psi : Scalar) (p : Plane) :
    |meridionalVel₁ psi p| ≤ meridionalSpeed psi p := by
  rw [← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg _))

lemma meridionalVel₂_le_speed (psi : Scalar) (p : Plane) :
    |meridionalVel₂ psi p| ≤ meridionalSpeed psi p := by
  rw [← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (le_add_of_nonneg_left (sq_nonneg _))

private lemma outwardComponent_ge_sub_speed {psi : Scalar} {p : Plane} {L : ℝ}
    (hL : 0 < L) (hr : radiusSquared p = L ^ 2) :
    L / 2 - meridionalSpeed psi p ≤ outwardComponent psi L p := by
  let v₁ := meridionalVel₁ psi p
  let v₂ := meridionalVel₂ psi p
  let s := meridionalSpeed psi p
  have hs0 : 0 ≤ s := meridionalSpeed_nonneg psi p
  have hsq : s ^ 2 = v₁ ^ 2 + v₂ ^ 2 := Real.sq_sqrt (by positivity)
  have hCS : (p.1 * v₁ + p.2 * v₂) ^ 2 ≤ (L * s) ^ 2 := by
    rw [mul_pow, hsq, ← hr]
    unfold radiusSquared
    nlinarith [sq_nonneg (p.1 * v₂ - p.2 * v₁)]
  have hAbs : |p.1 * v₁ + p.2 * v₂| ≤ L * s := by
    by_contra! hgt
    have h1 : (L * s) ^ 2 < |p.1 * v₁ + p.2 * v₂| ^ 2 := by
      nlinarith [mul_nonneg hL.le hs0]
    rw [sq_abs] at h1
    linarith
  have hDiv : -(L * s) / L ≤ (p.1 * v₁ + p.2 * v₂) / L :=
    div_le_div_of_nonneg_right (neg_le_of_abs_le hAbs) hL.le
  have hLower : -s ≤ (p.1 * v₁ + p.2 * v₂) / L := by
    have : -(L * s) / L = -s := by field_simp
    linarith
  have hSplit : outwardComponent psi L p = L / 2 + (p.1 * v₁ + p.2 * v₂) / L := by
    unfold outwardComponent physicalDrift₁ physicalDrift₂ v₁ v₂ meridionalVel₁ meridionalVel₂
    have hR : p.1 ^ 2 + p.2 ^ 2 = L ^ 2 := hr
    field_simp
    nlinarith only [hR]
  rw [hSplit]
  linarith

private theorem vanishing_under_sublinear (hdisk : HalfDiskNonexistence)
    {U Ω Ψ : Scalar} (hU : SmoothAxisRegular U) (hΩ : SmoothAxisRegular Ω)
    (hΨ : SmoothAxisRegular Ψ) (hEquations : CriticalEquationsOn U Ω Ψ {x | 0 < x.1})
    (hSub : SublinearMeridional Ψ) :
    ∀ p : Plane, 0 ≤ p.1 → U p = 0 ∧ Ω p = 0 := by
  obtain ⟨L₀, hL₀, hSmall⟩ := hSub (1 / 4) (by norm_num)
  have hOut : ∀ L ≥ L₀, StrictlyOutward Ψ L := by
    intro L hL p hp hRad
    have hLpos : 0 < L := hL₀.trans_le hL
    have hLsq : L₀ ^ 2 ≤ radiusSquared p := by
      rw [hRad]
      exact pow_le_pow_left₀ hL₀.le hL 2
    have hSp : meridionalSpeed Ψ p ≤ (1 / 4) * physicalRadius p := hSmall p hp.le hLsq
    have hRadEq : physicalRadius p = L := by
      unfold physicalRadius
      rw [hRad, Real.sqrt_sq hLpos.le]
    rw [hRadEq] at hSp
    linarith [outwardComponent_ge_sub_speed (psi := Ψ) hLpos hRad]
  intro p hp
  let L := max L₀ (physicalRadius p + 1)
  have hL : L₀ ≤ L := le_max_left _ _
  have hLpos : 0 < L := hL₀.trans_le hL
  apply hdisk U Ω Ψ hU hΩ hΨ L hLpos (fun q hq => hEquations q hq.1) (hOut L hL) p hp
  have h₁ : physicalRadius p + 1 ≤ L := le_max_right _ _
  nlinarith [physicalRadius_nonneg p, physicalRadius_sq p]

private lemma radial_meridionalVel₂_hasDerivAt {psi : Scalar} (hpsi : ContDiff ℝ 1 psi)
    (ρ z : ℝ) :
    HasDerivAt (fun x : ℝ => x ^ 2 * psi (x, z)) (ρ * meridionalVel₂ psi (ρ, z)) ρ := by
  have hd : DifferentiableAt ℝ psi (ρ, z) := hpsi.differentiable one_ne_zero (ρ, z)
  have hSq : HasDerivAt (fun x : ℝ => x ^ 2) (2 * ρ) ρ := by
    simpa using (hasDerivAt_id ρ).pow 2
  have hProd := hSq.mul (hasDerivAt_first hd)
  convert hProd using 1
  unfold meridionalVel₂
  ring

private lemma global_v₂_linear_bound {psi : Scalar} (hpsi : ContDiff ℝ 1 psi)
    (hSub : SublinearMeridional psi) {ε : ℝ} (hε : 0 < ε) :
    ∃ C ≥ (0 : ℝ), ∀ q : Plane, 0 ≤ q.1 → |meridionalVel₂ psi q| ≤ C + ε * physicalRadius q := by
  obtain ⟨L, hL, hFar⟩ := hSub ε hε
  let K : Set Plane := Metric.closedBall (0 : Plane) L
  have hK : IsCompact K := isCompact_closedBall (0 : Plane) L
  have hv₂C : Continuous (meridionalVel₂ psi) := by
    have h₁ : Continuous (first psi) := (hpsi.continuous_fderiv one_ne_zero).clm_apply continuous_const
    unfold meridionalVel₂
    exact (continuous_const.mul hpsi.continuous).add (continuous_fst.mul h₁)
  obtain ⟨C, _, hC⟩ := (hK.image hv₂C).isBounded.exists_pos_norm_le
  have hCnn : 0 ≤ C := (norm_nonneg _).trans (hC (meridionalVel₂ psi 0)
    ⟨0, Metric.mem_closedBall_self hL.le, rfl⟩)
  refine ⟨C, hCnn, fun q hq => ?_⟩
  by_cases hRad : L ^ 2 ≤ radiusSquared q
  · have hv := (meridionalVel₂_le_speed psi q).trans (hFar q hq hRad)
    linarith
  · have hlt : q.1 ^ 2 + q.2 ^ 2 < L ^ 2 := lt_of_not_ge hRad
    have hq₁ : |q.1| ≤ L := by
      by_contra! hn
      nlinarith [sq_abs q.1, sq_nonneg q.2]
    have hq₂ : |q.2| ≤ L := by
      by_contra! hn
      nlinarith [sq_abs q.2, sq_nonneg q.1]
    have hqK : q ∈ K := by
      change dist q 0 ≤ L
      rw [dist_zero_right, Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
      exact max_le hq₁ hq₂
    have hBd : |meridionalVel₂ psi q| ≤ C := by
      simpa only [Real.norm_eq_abs] using hC (meridionalVel₂ psi q) ⟨q, hqK, rfl⟩
    have hRnn : 0 ≤ ε * physicalRadius q := mul_nonneg hε.le (physicalRadius_nonneg q)
    linarith

private lemma psi_sublinear_bound {psi : Scalar} (hpsi : ContDiff ℝ 1 psi)
    (hSub : SublinearMeridional psi) {ε : ℝ} (hε : 0 < ε) :
    ∃ C ≥ (0 : ℝ), ∀ p : Plane, 0 ≤ p.1 → |psi p| ≤ (1 / 2 : ℝ) * (C + ε * physicalRadius p) := by
  obtain ⟨C, hC, hV₂⟩ := global_v₂_linear_bound hpsi hSub hε
  refine ⟨C, hC, ?_⟩
  have hv₂C : Continuous (meridionalVel₂ psi) := by
    have h₁ : Continuous (first psi) := (hpsi.continuous_fderiv one_ne_zero).clm_apply continuous_const
    unfold meridionalVel₂
    exact (continuous_const.mul hpsi.continuous).add (continuous_fst.mul h₁)
  have hPos : ∀ (r z : ℝ), 0 < r → |psi (r, z)| ≤ (1 / 2 : ℝ) * (C + ε * physicalRadius (r, z)) := by
    intro r z hr
    have hDeriv : ∀ ρ ∈ uIcc (0 : ℝ) r,
        HasDerivAt (fun x : ℝ => x ^ 2 * psi (x, z)) (ρ * meridionalVel₂ psi (ρ, z)) ρ :=
      fun ρ _ => radial_meridionalVel₂_hasDerivAt hpsi ρ z
    have hIntCont : Continuous (fun ρ : ℝ => ρ * meridionalVel₂ psi (ρ, z)) :=
      continuous_id.mul (hv₂C.comp (continuous_id.prodMk continuous_const))
    have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt hDeriv (hIntCont.intervalIntegrable 0 r)
    have h0 : (0 : ℝ) ^ 2 * psi (0, z) = 0 := by ring
    rw [h0, sub_zero] at hFTC
    let M : ℝ := C + ε * physicalRadius (r, z)
    have hMono :
        (∫ ρ in (0 : ℝ)..r, |ρ * meridionalVel₂ psi (ρ, z)|) ≤ ∫ ρ in (0 : ℝ)..r, M * ρ := by
      apply intervalIntegral.integral_mono_on hr.le (hIntCont.abs.intervalIntegrable 0 r)
        ((show Continuous (fun ρ : ℝ => M * ρ) by fun_prop).intervalIntegrable 0 r)
      intro ρ hρ
      have hRadLe : physicalRadius (ρ, z) ≤ physicalRadius (r, z) := by
        apply Real.sqrt_le_sqrt
        unfold radiusSquared
        nlinarith [hρ.1, hρ.2]
      have hBd : |meridionalVel₂ psi (ρ, z)| ≤ M := by
        have h1 := hV₂ (ρ, z) hρ.1
        dsimp [M]
        linarith [mul_le_mul_of_nonneg_left hRadLe hε.le]
      rw [abs_mul, abs_of_nonneg hρ.1, mul_comm M ρ]
      exact mul_le_mul_of_nonneg_left hBd hρ.1
    have hAbsInt :
        |∫ ρ in (0 : ℝ)..r, ρ * meridionalVel₂ psi (ρ, z)| ≤
          ∫ ρ in (0 : ℝ)..r, |ρ * meridionalVel₂ psi (ρ, z)| :=
      intervalIntegral.abs_integral_le_integral_abs hr.le
    have hLinearInt : (∫ ρ in (0 : ℝ)..r, M * ρ) = M * (r ^ 2 / 2) := by
      rw [intervalIntegral.integral_const_mul, integral_id]
      ring
    have hSq : r ^ 2 * |psi (r, z)| ≤ M * (r ^ 2 / 2) := by
      have hAbs : |r ^ 2 * psi (r, z)| = r ^ 2 * |psi (r, z)| := by
        rw [abs_mul, abs_of_nonneg (sq_nonneg r)]
      rw [← hAbs, ← hFTC]
      exact hAbsInt.trans (hMono.trans_eq hLinearInt)
    have hr2 : 0 < r ^ 2 := sq_pos_of_pos hr
    have hMul : r ^ 2 * |psi (r, z)| ≤ r ^ 2 * ((1 / 2 : ℝ) * M) := by
      linarith
    exact le_of_mul_le_mul_left hMul hr2
  intro p hp
  rcases hp.eq_or_lt with h0 | hr
  · have hP : p = (0, p.2) := Prod.ext h0.symm rfl
    rw [hP]
    have hLhs : Continuous (fun r : ℝ => |psi (r, p.2)|) :=
      (hpsi.continuous.comp (continuous_id.prodMk continuous_const)).abs
    have hRhs : Continuous (fun r : ℝ => (1 / 2 : ℝ) * (C + ε * physicalRadius (r, p.2))) := by
      have hRCont : Continuous (fun r : ℝ => physicalRadius (r, p.2)) := by
        unfold physicalRadius radiusSquared
        fun_prop
      exact continuous_const.mul (continuous_const.add (continuous_const.mul hRCont))
    have hEv : (fun r : ℝ => |psi (r, p.2)|) ≤ᶠ[𝓝[>] (0 : ℝ)]
        (fun r : ℝ => (1 / 2 : ℝ) * (C + ε * physicalRadius (r, p.2))) := by
      filter_upwards [self_mem_nhdsWithin] with r hr
      exact hPos r p.2 hr
    exact le_of_tendsto_of_tendsto (hLhs.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
      (hRhs.continuousAt.tendsto.mono_left nhdsWithin_le_nhds) hEv
  · exact hPos p.1 p.2 hr

/-- A `C^2` entire harmonic function on a finite-dimensional Euclidean space with sublinear growth
at infinity is constant. -/
theorem sublinear_harmonic_constant
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {f : E → ℝ} (hf : ContDiff ℝ 2 f) (hHarmonic : ∀ x, (Δ f) x = 0)
    (hSub : ∀ ε > 0, ∃ C ≥ (0 : ℝ), ∀ x : E, |f x| ≤ C + ε * ‖x‖) :
    ∀ p q : E, f p = f q := by
  apply is_const_of_fderiv_eq_zero (hf.differentiable (by norm_num))
  intro c
  apply norm_eq_zero.mp
  apply le_antisymm _ (norm_nonneg _)
  apply le_of_forall_pos_le_add
  intro ε hε
  rw [zero_add]
  let d : ℝ := (Module.finrank ℝ E : ℝ)
  let δ : ℝ := ε / (8 * (d + 1))
  have hδ : 0 < δ := by dsimp [δ, d]; positivity
  obtain ⟨C, hC, hBoundAll⟩ := hSub δ hδ
  let K := C + δ * ‖c‖
  have hK : 0 ≤ K := add_nonneg hC (mul_nonneg hδ.le (norm_nonneg c))
  let R : ℝ := max 1 ((8 * d * K + 1) / ε)
  have hR : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  let A : ℝ := K + δ * R
  have hBall : ∀ x ∈ Metric.closedBall c R, |f x| ≤ A ∧ |(Δ f) x| ≤ (0 : ℝ) := by
    intro x hx
    have hxDist : ‖x - c‖ ≤ R := by simpa only [dist_eq_norm] using Metric.mem_closedBall.mp hx
    have hxNorm : ‖x‖ ≤ ‖c‖ + R := by
      calc
        ‖x‖ = ‖(x - c) + c‖ := by abel_nf
        _ ≤ ‖x - c‖ + ‖c‖ := norm_add_le _ _
        _ ≤ R + ‖c‖ := by linarith
        _ = ‖c‖ + R := add_comm _ _
    have hfx : |f x| ≤ A := by
      have h1 := hBoundAll x
      have h2 : δ * ‖x‖ ≤ δ * (‖c‖ + R) := mul_le_mul_of_nonneg_left hxNorm hδ.le
      dsimp [A, K]
      linarith
    exact ⟨hfx, by simp [hHarmonic x]⟩
  have hGrad := PoissonTwoPoint.gradient_bound_on_ball hf c hR hBall
  rw [mul_zero, zero_add] at hGrad
  have hSplit : 4 * d * A / R = 4 * d * K / R + 4 * d * δ := by
    dsimp [A]
    field_simp
  change ‖fderiv ℝ f c‖ ≤ 4 * d * A / R at hGrad
  rw [hSplit] at hGrad
  have hTerm1 : 4 * d * K / R ≤ ε / 2 := by
    have hRbig : (8 * d * K + 1) / ε ≤ R := le_max_right _ _
    have hMul : 8 * d * K + 1 ≤ ε * R := by linarith [(div_le_iff₀ hε).mp hRbig]
    apply (div_le_iff₀ hR).mpr
    linarith
  have hTerm2 : 4 * d * δ ≤ ε / 2 := by
    dsimp [δ]
    have hd0 : 0 ≤ d := Nat.cast_nonneg _
    have hMul : 4 * d ≤ 4 * (d + 1) := by linarith
    have h1 : 4 * d * (ε / (8 * (d + 1))) ≤ 4 * (d + 1) * (ε / (8 * (d + 1))) :=
      mul_le_mul_of_nonneg_right hMul (div_nonneg hε.le (by positivity))
    have h2 : 4 * (d + 1) * (ε / (8 * (d + 1))) = ε / 2 := by
      have hd1 : d + 1 ≠ 0 := by linarith
      field_simp
      ring
    exact h1.trans_eq h2
  linarith

/-- Corollary 4 (`cor:sublinear`) parameterized by a half-disk nonexistence theorem:
if `|v| = o(R)`, then `U = Ω = 0` and `Ψ` is constant (so `v` is a uniform axial flow). -/
theorem cor4_sublinear_meridional_velocity_of (hdisk : HalfDiskNonexistence)
    {U Ω Ψ : Scalar} (hU : SmoothAxisRegular U) (hΩ : SmoothAxisRegular Ω)
    (hΨ : SmoothAxisRegular Ψ) (hEquations : CriticalEquationsOn U Ω Ψ {x | 0 < x.1})
    (hSub : SublinearMeridional Ψ) :
    ∃ C₀ : ℝ, ∀ p : Plane, 0 ≤ p.1 →
      U p = 0 ∧ Ω p = 0 ∧ Ψ p = C₀ ∧ meridionalVel₁ Ψ p = 0 ∧ meridionalVel₂ Ψ p = 2 * C₀ := by
  have hVan := vanishing_under_sublinear hdisk hU hΩ hΨ hEquations hSub
  have hPsi4 : ContDiff ℝ 4 Ψ := hΨ.1.of_le (by decide)
  have hLift : ContDiff ℝ 2 (lift Ψ : FiveSpace → ℝ) := lift_contDiff_two hPsi4 hΨ.2
  have hPoisson (q : Plane) (hq : 0 < q.1) : -axisymmetricLaplacian Ψ q = 0 :=
    (hEquations q hq).2.2.trans (hVan q hq.le).2
  have hHarmonic (x : FiveSpace) : (Δ (lift Ψ : FiveSpace → ℝ)) x = 0 :=
    neg_eq_zero.mp (lift_poisson_four (omega := fun _ => 0) hPsi4 hΨ.2 continuous_const hPoisson x)
  have hLiftSub : ∀ ε > 0, ∃ C ≥ (0 : ℝ), ∀ x : FiveSpace, |(lift Ψ : FiveSpace → ℝ) x| ≤ C + ε * ‖x‖ := by
    intro ε hε
    obtain ⟨C, hC, hPsiBd⟩ := psi_sublinear_bound (hΨ.1.of_le (by decide)) hSub (by positivity : 0 < 2 * ε)
    refine ⟨C / 2, by positivity, fun x => ?_⟩
    have h1 := hPsiBd (cylindrical x) (norm_nonneg _)
    rw [cylindrical_radius x] at h1
    change |Ψ (cylindrical x)| ≤ _
    linarith
  have hConst := sublinear_harmonic_constant hLift hHarmonic hLiftSub
  obtain ⟨c₀, hc₀⟩ := cylindrical_preimage (0 : Plane) (le_refl 0)
  let C₀ : ℝ := Ψ (0, 0)
  have hPsiConstHalf : ∀ p : Plane, 0 ≤ p.1 → Ψ p = C₀ := by
    intro p hp
    obtain ⟨cp, hcp⟩ := cylindrical_preimage p hp
    have heq := hConst cp c₀
    change Ψ (cylindrical cp) = Ψ (cylindrical c₀) at heq
    rwa [hcp, hc₀] at heq
  have hPsiConstAll : Ψ = fun _ : Plane => C₀ := by
    funext p
    rcases le_total 0 p.1 with h | h
    · exact hPsiConstHalf p h
    · have hp : 0 ≤ -p.1 := neg_nonneg.mpr h
      have hneg : p = (-(-p.1), p.2) := by ext <;> simp
      rw [hneg, hΨ.2 (-p.1) p.2]
      exact hPsiConstHalf (-p.1, p.2) hp
  refine ⟨C₀, fun p hp => ?_⟩
  have hFirst0 : first Ψ p = 0 := by
    unfold first
    rw [hPsiConstAll]
    simp
  have hSecond0 : second Ψ p = 0 := by
    unfold second
    rw [hPsiConstAll]
    simp
  refine ⟨(hVan p hp).1, (hVan p hp).2, hPsiConstHalf p hp, ?_, ?_⟩
  · unfold meridionalVel₁
    rw [hSecond0, mul_zero]
  · unfold meridionalVel₂
    rw [hPsiConstHalf p hp, hFirst0]
    ring

/-! ## Sublinear variant of Corollary 2 (`main.tex` L237–241) -/

/-- Corollary 2 with the far-field decay hypothesis replaced by `|v| = o(R)`. -/
theorem cor2_sublinear_variant_of (hdisk : HalfDiskNonexistence)
    {lam : ℝ} {U Ω Ψ : Scalar}
    (hU : SmoothAxisRegular U) (hΩ : SmoothAxisRegular Ω) (hΨ : SmoothAxisRegular Ψ)
    (hEquations : SelfSimilarEquationsOn lam U Ω Ψ {x | 0 < x.1})
    (hSub : SublinearMeridional Ψ) :
    ¬ ∃ p : Plane, 0 < p.1 ∧ driftLambda₁ lam Ψ p = 0 ∧ driftLambda₂ lam Ψ p = 0 ∧
      p.1 * U p ≠ 0 := by
  rintro ⟨p, hp, hS₁, hS₂, hSwirlNZ⟩
  have hLam : lam = 1 / 2 :=
    stagnation_forces_half hp (hU.1.differentiable (by simp) p) hS₁ hS₂ hSwirlNZ
      (hEquations p hp).1
  subst hLam
  have hCrit := selfSimilarEquationsOn_half hEquations
  obtain ⟨_, hRes⟩ := cor4_sublinear_meridional_velocity_of hdisk hU hΩ hΨ hCrit hSub
  simp [(hRes p hp.le).1] at hSwirlNZ

/-! ## Remark 6: Nonzero vorticity at linear growth -/

/-- Smooth entire quotient `q(y) = (1 - e^{-y})/y = ∫₀¹ e^{-uy} du`. -/
def expQuotient (y : ℝ) : ℝ :=
  ∫ u in (0 : ℝ)..1, Real.exp (-(u * y))

lemma expQuotient_smooth : ContDiff ℝ ∞ expQuotient := by
  rw [contDiff_infty]
  intro n
  have hd : ContDiff ℝ (n : ℕ) (fun p : Plane => Real.exp (-p.1)) :=
    Real.contDiff_exp.comp (contDiff_fst.neg)
  have hSeg := normal_segment_average_contDiff hd
  have hEq : expQuotient = fun y => (fun p : Plane => ∫ u in (0 : ℝ)..1, Real.exp (-(u * p.1))) (y, 0) :=
    rfl
  rw [hEq]
  exact hSeg.comp (contDiff_id.prodMk contDiff_const)

lemma expQuotient_formula {y : ℝ} (hy : y ≠ 0) :
    expQuotient y = (1 - Real.exp (-y)) / y := by
  unfold expQuotient
  have hDeriv : ∀ u ∈ uIcc (0 : ℝ) 1,
      HasDerivAt (fun t : ℝ => -(Real.exp (-(t * y)) / y)) (Real.exp (-(u * y))) u := by
    intro u _
    have hLin : HasDerivAt (fun t : ℝ => -(t * y)) (-y) u := by
      have h : HasDerivAt (fun t : ℝ => t * y) y u := by simpa using (hasDerivAt_id u).mul_const y
      convert h.neg using 1
    have hDiv := (hLin.exp.div_const y).neg
    convert hDiv using 1
    field_simp
  have hCont : Continuous (fun u : ℝ => Real.exp (-(u * y))) :=
    Real.continuous_exp.comp (continuous_id.mul continuous_const).neg
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hDeriv (hCont.intervalIntegrable 0 1)]
  simp only [one_mul, zero_mul, neg_zero, Real.exp_zero]
  field_simp
  ring

lemma expQuotient_bounds {y : ℝ} (hy : 0 ≤ y) : 0 ≤ expQuotient y ∧ expQuotient y ≤ 1 := by
  unfold expQuotient
  have hCont : Continuous (fun u : ℝ => Real.exp (-(u * y))) :=
    Real.continuous_exp.comp (continuous_id.mul continuous_const).neg
  constructor
  · apply intervalIntegral.integral_nonneg zero_le_one
    intro u _
    exact (Real.exp_pos _).le
  · have hMono : (∫ u in (0 : ℝ)..1, Real.exp (-(u * y))) ≤ ∫ _ in (0 : ℝ)..1, (1 : ℝ) := by
      apply intervalIntegral.integral_mono_on zero_le_one (hCont.intervalIntegrable 0 1)
        (continuous_const.intervalIntegrable 0 1)
      intro u hu
      exact Real.exp_le_one_iff.mpr (by nlinarith [hu.1])
    simpa using hMono

def remarkU : Scalar := fun _ => 0

def remarkPsi : Scalar := fun p => (p.2 / 2) * (1 - 3 * expQuotient (p.1 ^ 2 / 2))

def remarkOmega : Scalar := fun p => -3 * Real.exp (-(p.1 ^ 2 / 2)) * p.2

/-- Exact closed-form formulas for `remarkPsi`, its derivatives, and its meridional velocity
on `{p | 0 < p.1}` and `ℝ × ℝ`. -/
theorem remark6_linear_growth_example :
    SmoothAxisRegular remarkU ∧ SmoothAxisRegular remarkOmega ∧ SmoothAxisRegular remarkPsi ∧
    CriticalEquationsOn remarkU remarkOmega remarkPsi {p : Plane | 0 < p.1} ∧
    (∃ C ≥ (0 : ℝ), ∀ p : Plane, 0 ≤ p.1 → meridionalSpeed remarkPsi p ≤ C * physicalRadius p) ∧
    (∃ p : Plane, 0 < p.1 ∧ remarkOmega p ≠ 0) := by
  have hUSmooth : SmoothAxisRegular remarkU := ⟨contDiff_const, fun _ _ => rfl⟩
  have hExpY : ContDiff ℝ ∞ (fun p : Plane => Real.exp (-(p.1 ^ 2 / 2))) :=
    Real.contDiff_exp.comp ((contDiff_fst.pow 2).div_const 2).neg
  have hOmegaSmooth : SmoothAxisRegular remarkOmega := by
    refine ⟨(contDiff_const.mul hExpY).mul contDiff_snd, fun r z => ?_⟩
    simp [remarkOmega]
  have hQSmooth : ContDiff ℝ ∞ (fun p : Plane => expQuotient (p.1 ^ 2 / 2)) :=
    expQuotient_smooth.comp ((contDiff_fst.pow 2).div_const 2)
  have hPsiSmooth : SmoothAxisRegular remarkPsi := by
    refine ⟨(contDiff_snd.div_const 2).mul (contDiff_const.sub (contDiff_const.mul hQSmooth)),
      fun r z => ?_⟩
    simp [remarkPsi]
  refine ⟨hUSmooth, hOmegaSmooth, hPsiSmooth, ?_, ?_, ⟨(1, 1), zero_lt_one, ?_⟩⟩
  · intro p hp
    let F : Scalar := fun q => (q.2 / 2) * (1 - 3 * ((1 - Real.exp (-(q.1 ^ 2 / 2))) / (q.1 ^ 2 / 2)))
    have hNear : remarkPsi =ᶠ[𝓝 p] F := by
      filter_upwards [(isOpen_lt continuous_const continuous_fst).mem_nhds hp] with q hq
      have hq2 : q.1 ^ 2 / 2 ≠ 0 := by positivity
      change (q.2 / 2) * (1 - 3 * expQuotient (q.1 ^ 2 / 2)) = _
      rw [expQuotient_formula hq2]
    have hF1 : first F =ᶠ[𝓝 p] fun q =>
        q.2 * (6 / q.1 ^ 3) * (1 - (1 + q.1 ^ 2 / 2) * Real.exp (-(q.1 ^ 2 / 2))) := by
      filter_upwards [(isOpen_lt continuous_const continuous_fst).mem_nhds hp] with q hq
      have hdq : HasDerivAt (fun r : ℝ =>
          (q.2 / 2) * (1 - 3 * ((1 - Real.exp (-(r ^ 2 / 2))) / (r ^ 2 / 2))))
          (q.2 * (6 / q.1 ^ 3) * (1 - (1 + q.1 ^ 2 / 2) * Real.exp (-(q.1 ^ 2 / 2)))) q.1 := by
        have hY : HasDerivAt (fun r : ℝ => r ^ 2 / 2) q.1 q.1 := by
          simpa using (((hasDerivAt_id q.1).pow 2).div_const 2)
        have hYneg : HasDerivAt (fun r : ℝ => -(r ^ 2 / 2)) (-q.1) q.1 := hY.neg
        have hNum : HasDerivAt (fun r : ℝ => 1 - Real.exp (-(r ^ 2 / 2)))
            (q.1 * Real.exp (-(q.1 ^ 2 / 2))) q.1 := by
          have h := (hasDerivAt_const q.1 (1 : ℝ)).sub hYneg.exp
          convert h using 1
          ring
        have hDen0 : q.1 ^ 2 / 2 ≠ 0 := by positivity
        have hFrac := hNum.div hY hDen0
        have hAll := ((hasDerivAt_const q.1 (1 : ℝ)).sub (hFrac.const_mul 3)).const_mul (q.2 / 2)
        convert hAll using 1
        have hq0 : q.1 ≠ 0 := hq.ne'
        field_simp
        ring
      have hdF : DifferentiableAt ℝ F q := by
        have hCont : ContDiffAt ℝ 1 F q := by
          refine (contDiffAt_snd.div_const 2).mul (contDiffAt_const.sub (contDiffAt_const.mul ?_))
          refine (contDiffAt_const.sub (Real.contDiff_exp.contDiffAt.comp q
            ((contDiffAt_fst.pow 2).div_const 2).neg)).div
            ((contDiffAt_fst.pow 2).div_const 2) (by positivity)
        exact hCont.differentiableAt one_ne_zero
      exact (hasDerivAt_first hdF).unique hdq
    have hF2 : second F =ᶠ[𝓝 p] fun q =>
        (1 / 2 : ℝ) * (1 - 3 * ((1 - Real.exp (-(q.1 ^ 2 / 2))) / (q.1 ^ 2 / 2))) := by
      filter_upwards [(isOpen_lt continuous_const continuous_fst).mem_nhds hp] with q hq
      have hdz : HasDerivAt (fun z : ℝ =>
          (z / 2) * (1 - 3 * ((1 - Real.exp (-(q.1 ^ 2 / 2))) / (q.1 ^ 2 / 2))))
          ((1 / 2 : ℝ) * (1 - 3 * ((1 - Real.exp (-(q.1 ^ 2 / 2))) / (q.1 ^ 2 / 2)))) q.2 := by
        have h := ((hasDerivAt_id q.2).div_const 2).mul_const
          (1 - 3 * ((1 - Real.exp (-(q.1 ^ 2 / 2))) / (q.1 ^ 2 / 2)))
        convert h using 1
      have hdF : DifferentiableAt ℝ F q := by
        have hCont : ContDiffAt ℝ 1 F q := by
          refine (contDiffAt_snd.div_const 2).mul (contDiffAt_const.sub (contDiffAt_const.mul ?_))
          refine (contDiffAt_const.sub (Real.contDiff_exp.contDiffAt.comp q
            ((contDiffAt_fst.pow 2).div_const 2).neg)).div
            ((contDiffAt_fst.pow 2).div_const 2) (by positivity)
        exact hCont.differentiableAt one_ne_zero
      exact (hasDerivAt_second hdF).unique hdz
    have hPsi1 : first remarkPsi =ᶠ[𝓝 p] fun q =>
        q.2 * (6 / q.1 ^ 3) * (1 - (1 + q.1 ^ 2 / 2) * Real.exp (-(q.1 ^ 2 / 2))) := by
      have h1 : first remarkPsi =ᶠ[𝓝 p] first F :=
        (hNear.fderiv (𝕜 := ℝ)).mono fun q h => congrArg (fun A : Plane →L[ℝ] ℝ => A (1, 0)) h
      exact h1.trans hF1
    have hPsi2 : second remarkPsi =ᶠ[𝓝 p] fun q =>
        (1 / 2 : ℝ) * (1 - 3 * ((1 - Real.exp (-(q.1 ^ 2 / 2))) / (q.1 ^ 2 / 2))) := by
      have h2 : second remarkPsi =ᶠ[𝓝 p] second F :=
        (hNear.fderiv (𝕜 := ℝ)).mono fun q h => congrArg (fun A : Plane →L[ℝ] ℝ => A (0, 1)) h
      exact h2.trans hF2
    have hPsi11p : first (first remarkPsi) p =
        p.2 * (-18 / p.1 ^ 4 + (18 / p.1 ^ 4 + 9 / p.1 ^ 2 + 3) * Real.exp (-(p.1 ^ 2 / 2))) := by
      have hev : first remarkPsi =ᶠ[𝓝 p] fun q =>
          q.2 * (6 / q.1 ^ 3) * (1 - (1 + q.1 ^ 2 / 2) * Real.exp (-(q.1 ^ 2 / 2))) := hPsi1
      change fderiv ℝ (first remarkPsi) p (1, 0) = _
      rw [hev.fderiv_eq]
      let G1 : Scalar := fun q => q.2 * (6 / q.1 ^ 3) * (1 - (1 + q.1 ^ 2 / 2) * Real.exp (-(q.1 ^ 2 / 2)))
      have hp0 : p.1 ≠ 0 := hp.ne'
      have hDG1 : HasDerivAt (fun r : ℝ =>
          p.2 * (6 / r ^ 3) * (1 - (1 + r ^ 2 / 2) * Real.exp (-(r ^ 2 / 2))))
          (p.2 * (-18 / p.1 ^ 4 + (18 / p.1 ^ 4 + 9 / p.1 ^ 2 + 3) * Real.exp (-(p.1 ^ 2 / 2))))
          p.1 := by
        have h3 : HasDerivAt (fun r : ℝ => p.2 * (6 / r ^ 3)) (p.2 * (-18 / p.1 ^ 4)) p.1 := by
          have hpow : HasDerivAt (fun r : ℝ => r ^ 3) (3 * p.1 ^ 2) p.1 := by
            simpa using (hasDerivAt_id p.1).pow 3
          have hinv := (hpow.inv (pow_ne_zero 3 hp0)).const_mul (6 * p.2)
          convert hinv using 1
          · funext r; simp; ring
          · field_simp; ring
        have hY : HasDerivAt (fun r : ℝ => r ^ 2 / 2) p.1 p.1 := by
          simpa using (((hasDerivAt_id p.1).pow 2).div_const 2)
        have hExp : HasDerivAt (fun r : ℝ => Real.exp (-(r ^ 2 / 2)))
            (-p.1 * Real.exp (-(p.1 ^ 2 / 2))) p.1 := by
          convert (hY.neg).exp using 1
          simp only [Pi.neg_apply]
          ring
        have hLin : HasDerivAt (fun r : ℝ => 1 + r ^ 2 / 2) p.1 p.1 := by
          convert (hasDerivAt_const p.1 (1 : ℝ)).add hY using 1
          ring
        have hProd : HasDerivAt (fun r : ℝ => 1 - (1 + r ^ 2 / 2) * Real.exp (-(r ^ 2 / 2)))
            (p.1 ^ 3 / 2 * Real.exp (-(p.1 ^ 2 / 2))) p.1 := by
          convert (hasDerivAt_const p.1 (1 : ℝ)).sub (hLin.mul hExp) using 1
          ring
        have hTot := h3.mul hProd
        convert hTot using 1
        field_simp
        ring
      have hG1Diff : DifferentiableAt ℝ G1 p := by
        have hC : ContDiffAt ℝ 1 G1 p := by
          have h6 : ContDiffAt ℝ 1 (fun _ : Plane => (6 : ℝ)) p := contDiffAt_const
          refine (contDiffAt_snd.mul (h6.div (contDiffAt_fst.pow 3) (pow_ne_zero 3 hp0))).mul ?_
          exact contDiffAt_const.sub ((contDiffAt_const.add ((contDiffAt_fst.pow 2).div_const 2)).mul
            (Real.contDiff_exp.contDiffAt.comp p ((contDiffAt_fst.pow 2).div_const 2).neg))
        exact hC.differentiableAt one_ne_zero
      exact (hasDerivAt_first hG1Diff).unique hDG1
    have hPsi22p : second (second remarkPsi) p = 0 := by
      change fderiv ℝ (second remarkPsi) p (0, 1) = 0
      rw [hPsi2.fderiv_eq]
      let G2 : Scalar := fun q => (1 / 2 : ℝ) * (1 - 3 * ((1 - Real.exp (-(q.1 ^ 2 / 2))) / (q.1 ^ 2 / 2)))
      have hpPos : 0 < p.1 := hp
      have hDG2 : HasDerivAt (fun z : ℝ => G2 (p.1, z)) 0 p.2 :=
        hasDerivAt_const p.2 (G2 (p.1, p.2))
      have hG2Diff : DifferentiableAt ℝ G2 p := by
        have hC : ContDiffAt ℝ 1 G2 p := by
          refine contDiffAt_const.mul (contDiffAt_const.sub (contDiffAt_const.mul ?_))
          exact (contDiffAt_const.sub (Real.contDiff_exp.contDiffAt.comp p
            ((contDiffAt_fst.pow 2).div_const 2).neg)).div
            ((contDiffAt_fst.pow 2).div_const 2) (by positivity)
        exact hC.differentiableAt one_ne_zero
      exact (hasDerivAt_second hG2Diff).unique hDG2
    have hPsiVal : remarkPsi p = F p := hNear.eq_of_nhds
    have hPsi1p : first remarkPsi p =
        p.2 * (6 / p.1 ^ 3) * (1 - (1 + p.1 ^ 2 / 2) * Real.exp (-(p.1 ^ 2 / 2))) := hPsi1.eq_of_nhds
    have hPsi2p : second remarkPsi p =
        (1 / 2 : ℝ) * (1 - 3 * ((1 - Real.exp (-(p.1 ^ 2 / 2))) / (p.1 ^ 2 / 2))) := hPsi2.eq_of_nhds
    have hOm1p : first remarkOmega p = 3 * p.1 * p.2 * Real.exp (-(p.1 ^ 2 / 2)) := by
      have hDO : HasDerivAt (fun r : ℝ => -3 * Real.exp (-(r ^ 2 / 2)) * p.2)
          (3 * p.1 * p.2 * Real.exp (-(p.1 ^ 2 / 2))) p.1 := by
        have hY : HasDerivAt (fun r : ℝ => r ^ 2 / 2) p.1 p.1 := by
          simpa using (((hasDerivAt_id p.1).pow 2).div_const 2)
        have hE := ((hY.neg).exp.const_mul (-3 : ℝ)).mul_const p.2
        convert hE using 1
        simp only [Pi.neg_apply]
        ring
      exact (hasDerivAt_first (hOmegaSmooth.1.differentiable (by simp) p)).unique hDO
    have hOm2p : second remarkOmega p = -3 * Real.exp (-(p.1 ^ 2 / 2)) := by
      have hDO : HasDerivAt (fun z : ℝ => -3 * Real.exp (-(p.1 ^ 2 / 2)) * z)
          (-3 * Real.exp (-(p.1 ^ 2 / 2))) p.2 := by
        simpa using (hasDerivAt_id p.2).const_mul (-3 * Real.exp (-(p.1 ^ 2 / 2)))
      exact (hasDerivAt_second (hOmegaSmooth.1.differentiable (by simp) p)).unique hDO
    refine ⟨?_, ?_, ?_⟩
    · change physicalTransport remarkPsi remarkU p + (1 - 2 * second remarkPsi p) * remarkU p = 0
      have hU0 : remarkU = fun _ : Plane => (0 : ℝ) := rfl
      rw [hU0]
      simp [physicalTransport, first, second]
    · have hU2 : second (remarkU ^ 2) p = 0 := by
        have hU0 : remarkU ^ 2 = fun _ : Plane => (0 : ℝ) := by funext q; simp [remarkU]
        unfold second
        rw [hU0]
        simp
      rw [hU2]
      unfold physicalTransport physicalDrift₁ physicalDrift₂
      rw [hPsiVal, hPsi1p, hPsi2p, hOm1p, hOm2p]
      dsimp [F, remarkOmega]
      have hp0 : p.1 ≠ 0 := hp.ne'
      field_simp
      ring
    · unfold axisymmetricLaplacian
      rw [hPsi11p, hPsi1p, hPsi22p]
      dsimp [remarkOmega]
      have hp0 : p.1 ≠ 0 := hp.ne'
      field_simp
      ring
  · refine ⟨5, by norm_num, fun p hp => ?_⟩
    have hy0 : 0 ≤ p.1 ^ 2 / 2 := by positivity
    obtain ⟨hq0, hq1⟩ := expQuotient_bounds hy0
    have hv₁ : |meridionalVel₁ remarkPsi p| ≤ 2 * p.1 := by
      have hP2 : second remarkPsi p = (1 / 2 : ℝ) * (1 - 3 * expQuotient (p.1 ^ 2 / 2)) := by
        have hDz : HasDerivAt (fun z : ℝ => (z / 2) * (1 - 3 * expQuotient (p.1 ^ 2 / 2)))
            ((1 / 2 : ℝ) * (1 - 3 * expQuotient (p.1 ^ 2 / 2))) p.2 := by
          have h := ((hasDerivAt_id p.2).div_const 2).mul_const (1 - 3 * expQuotient (p.1 ^ 2 / 2))
          convert h using 1
        exact (hasDerivAt_second (hPsiSmooth.1.differentiable (by simp) p)).unique hDz
      unfold meridionalVel₁
      rw [hP2, neg_mul, abs_neg, abs_mul, abs_of_nonneg hp]
      have hFactor : |(1 / 2 : ℝ) * (1 - 3 * expQuotient (p.1 ^ 2 / 2))| ≤ 2 := by
        rw [abs_le]
        constructor <;> linarith
      nlinarith
    have hv₂ : |meridionalVel₂ remarkPsi p| ≤ 4 * |p.2| := by
      have hv₂Pos : ∀ (r z : ℝ), 0 < r →
          meridionalVel₂ remarkPsi (r, z) = (1 - 3 * Real.exp (-(r ^ 2 / 2))) * z := by
        intro r z hr
        have hr2 : r ^ 2 / 2 ≠ 0 := by positivity
        have hNear : remarkPsi =ᶠ[𝓝 (r, z)] fun q : Plane =>
            (q.2 / 2) * (1 - 3 * ((1 - Real.exp (-(q.1 ^ 2 / 2))) / (q.1 ^ 2 / 2))) := by
          filter_upwards [(isOpen_lt continuous_const continuous_fst).mem_nhds hr] with q hq
          have hq2 : q.1 ^ 2 / 2 ≠ 0 := by have : 0 < q.1 := hq; positivity
          change (q.2 / 2) * (1 - 3 * expQuotient (q.1 ^ 2 / 2)) = _
          rw [expQuotient_formula hq2]
        have hDr : HasDerivAt (fun x : ℝ => remarkPsi (x, z))
            (z * (6 / r ^ 3) * (1 - (1 + r ^ 2 / 2) * Real.exp (-(r ^ 2 / 2)))) r := by
          have hLine : (fun x : ℝ => remarkPsi (x, z)) =ᶠ[𝓝 r] fun x : ℝ =>
              (z / 2) * (1 - 3 * ((1 - Real.exp (-(x ^ 2 / 2))) / (x ^ 2 / 2))) := by
            filter_upwards [Ioi_mem_nhds hr] with x hx
            have hx2 : x ^ 2 / 2 ≠ 0 := by have : 0 < x := hx; positivity
            change (z / 2) * (1 - 3 * expQuotient (x ^ 2 / 2)) = _
            rw [expQuotient_formula hx2]
          apply HasDerivAt.congr_of_eventuallyEq _ hLine
          have hY : HasDerivAt (fun x : ℝ => x ^ 2 / 2) r r := by
            simpa using (((hasDerivAt_id r).pow 2).div_const 2)
          have hNum : HasDerivAt (fun x : ℝ => 1 - Real.exp (-(x ^ 2 / 2)))
              (r * Real.exp (-(r ^ 2 / 2))) r := by
            convert (hasDerivAt_const r (1 : ℝ)).sub (hY.neg).exp using 1
            simp only [Pi.neg_apply]
            ring
          have hFrac := hNum.div hY hr2
          have hAll := ((hasDerivAt_const r (1 : ℝ)).sub (hFrac.const_mul 3)).const_mul (z / 2)
          convert hAll using 1
          have hr0 : r ≠ 0 := hr.ne'
          field_simp
          ring
        have hFst := (hasDerivAt_first (hPsiSmooth.1.differentiable (by simp) (r, z))).unique hDr
        unfold meridionalVel₂
        rw [hFst, hNear.eq_of_nhds]
        have hr0 : r ≠ 0 := hr.ne'
        field_simp
        ring
      have hEq : meridionalVel₂ remarkPsi p = (1 - 3 * Real.exp (-(p.1 ^ 2 / 2))) * p.2 := by
        rcases hp.eq_or_lt with h0 | hr
        · have hpEq : p = (0, p.2) := Prod.ext h0.symm rfl
          rw [hpEq]
          unfold meridionalVel₂
          have hQ0 : expQuotient 0 = 1 := by simp [expQuotient]
          change 2 * ((p.2 / 2) * (1 - 3 * expQuotient ((0 : ℝ) ^ 2 / 2))) + 0 * _ = _
          simp [hQ0]
          ring
        · exact hv₂Pos p.1 p.2 hr
      rw [hEq, abs_mul]
      have hExpLe : Real.exp (-(p.1 ^ 2 / 2)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
      have hExpPos : 0 < Real.exp (-(p.1 ^ 2 / 2)) := Real.exp_pos _
      have hFactor : |1 - 3 * Real.exp (-(p.1 ^ 2 / 2))| ≤ 4 := by
        rw [abs_le]
        constructor <;> linarith
      exact mul_le_mul_of_nonneg_right hFactor (abs_nonneg _)
    have hR₁ : p.1 ≤ physicalRadius p := by
      rw [← Real.sqrt_sq hp]
      exact Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg _))
    have hR₂ : |p.2| ≤ physicalRadius p := by
      rw [← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_le_sqrt (le_add_of_nonneg_left (sq_nonneg _))
    have hv₁sq : meridionalVel₁ remarkPsi p ^ 2 ≤ (2 * physicalRadius p) ^ 2 := by
      rw [← sq_abs (meridionalVel₁ remarkPsi p)]
      exact pow_le_pow_left₀ (abs_nonneg _) (hv₁.trans (by linarith)) 2
    have hv₂sq : meridionalVel₂ remarkPsi p ^ 2 ≤ (4 * physicalRadius p) ^ 2 := by
      rw [← sq_abs (meridionalVel₂ remarkPsi p)]
      exact pow_le_pow_left₀ (abs_nonneg _) (hv₂.trans (by linarith)) 2
    unfold meridionalSpeed
    calc
      Real.sqrt (meridionalVel₁ remarkPsi p ^ 2 + meridionalVel₂ remarkPsi p ^ 2)
        ≤ Real.sqrt (25 * physicalRadius p ^ 2) := by
          apply Real.sqrt_le_sqrt
          nlinarith
      _ = 5 * physicalRadius p := by
          rw [show (25 : ℝ) * physicalRadius p ^ 2 = (5 * physicalRadius p) ^ 2 by ring,
            Real.sqrt_sq (mul_nonneg (by norm_num) (physicalRadius_nonneg p))]
  · change -3 * Real.exp (-((1 : ℝ) ^ 2 / 2)) * 1 ≠ 0
    have hPos : 0 < Real.exp (-((1 : ℝ) ^ 2 / 2)) := Real.exp_pos _
    linarith

end

end CurrentEuler.Section1

#print axioms CurrentEuler.Section1.prop5_half_disk_of
#print axioms CurrentEuler.Section1.thm1_critical_nonexistence_of
#print axioms CurrentEuler.Section1.angular_momentum_identity_lambda
#print axioms CurrentEuler.Section1.stagnation_forces_half
#print axioms CurrentEuler.Section1.cor2_no_swirl_stagnation_of
#print axioms CurrentEuler.Section1.unit_ball_gradient_bound
#print axioms CurrentEuler.Section1.cor3_no_derivative_decay_of
#print axioms CurrentEuler.Section1.sublinear_harmonic_constant
#print axioms CurrentEuler.Section1.cor4_sublinear_meridional_velocity_of
#print axioms CurrentEuler.Section1.cor2_sublinear_variant_of
#print axioms CurrentEuler.Section1.remark6_linear_growth_example
