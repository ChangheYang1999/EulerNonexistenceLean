import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Tactic

/-! Factorial bounds for the actual algebraic inlet correction on a holomorphic collar. -/

open Complex Filter Metric Set MeasureTheory
open scoped Topology ContDiff

namespace CriticalEuler.InletCorrection

/-- The usual Cauchy estimate, with the exact factorial and radius dependence. -/
theorem cauchy_factorial {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [CompleteSpace E] {g : ℂ → E} {c : ℂ} {r M : ℝ} (hr : 0 < r)
    (hg : DiffContOnCl ℂ g (ball c r))
    (hM : ∀ z ∈ sphere c r, ‖g z‖ ≤ M) (n : ℕ) :
    ‖iteratedDeriv n g c‖ ≤ M * (n.factorial : ℝ) / r ^ n := by
  let kernel (z : ℂ) : E := (1 / (z - c) ^ (n + 1)) • g z
  have hbound (z : ℂ) (hz : z ∈ sphere c r) : ‖kernel z‖ ≤ M / r ^ (n + 1) := by
    have hzr : ‖z - c‖ = r := by simpa [dist_eq_norm] using hz
    dsimp [kernel]
    rw [norm_smul, norm_div, norm_one, norm_pow, hzr]
    simpa [div_eq_mul_inv, mul_comm] using
      mul_le_mul_of_nonneg_left (hM z hz) (inv_nonneg.mpr (pow_nonneg hr.le (n + 1)))
  have hint := circleIntegral.norm_two_pi_i_inv_smul_integral_le_of_norm_le_const hr.le hbound
  change ‖(2 * Real.pi * I : ℂ)⁻¹ • (∮ z in C(c, r), (1 / (z - c) ^ (n + 1)) • g z)‖ ≤ _ at hint
  rw [hg.circleIntegral_one_div_sub_center_pow_smul hr n, smul_smul] at hint
  have hscale : (2 * Real.pi * I : ℂ)⁻¹ * (2 * Real.pi * I / n.factorial) =
      1 / (n.factorial : ℂ) := by
    rw [div_eq_mul_inv, ← mul_assoc, inv_mul_cancel₀ two_pi_I_ne_zero, one_mul, one_div]
  rw [hscale, norm_smul, norm_div, norm_one, Complex.norm_natCast] at hint
  have hfac : 0 < (n.factorial : ℝ) := by positivity
  have hscaled : ‖iteratedDeriv n g c‖ ≤ r * (M / r ^ (n + 1)) * n.factorial := by
    apply (div_le_iff₀ hfac).1
    simpa [one_div, div_eq_mul_inv, mul_comm] using hint
  convert hscaled using 1
  rw [pow_succ]
  field_simp

/-- All derivatives of a holomorphic function restricted to the real line
are the corresponding complex derivatives restricted to that line. -/
theorem iteratedDeriv_real_restriction {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [CompleteSpace E] [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E]
    {g : ℂ → E} {U : Set ℂ} (hU : IsOpen U) (hg : AnalyticOnNhd ℂ g U)
    (n : ℕ) {b : ℝ} (hb : (b : ℂ) ∈ U) :
    iteratedDeriv n (fun x : ℝ => g (x : ℂ)) b = iteratedDeriv n g (b : ℂ) := by
  induction n generalizing b with
  | zero => simp
  | succ n ih =>
    rw [iteratedDeriv_succ, iteratedDeriv_succ]
    have he : (iteratedDeriv n fun x : ℝ => g (x : ℂ)) =ᶠ[𝓝 b]
        fun x : ℝ => iteratedDeriv n g (x : ℂ) := by
      have hop : IsOpen {x : ℝ | (x : ℂ) ∈ U} := hU.preimage Complex.continuous_ofReal
      filter_upwards [hop.mem_nhds hb] with x hx
      exact ih hx
    rw [he.deriv_eq]
    have ha (m : ℕ) : AnalyticOnNhd ℂ (iteratedDeriv m g) U := by
      induction m with
      | zero => simpa using hg
      | succ m hm => simpa only [iteratedDeriv_succ] using hm.deriv
    have hd := ((ha n) (b : ℂ) hb).differentiableAt.hasDerivAt
    have hreal : HasDerivAt ((↑) : ℝ → ℂ) (1 : ℂ) b :=
      Complex.ofRealCLM.hasFDerivAt.hasDerivAt
    exact (hd.scomp b hreal).deriv.trans (by simp [Function.comp_apply])

/-- With a common holomorphic disk, a real parameter derivative commutes with
every order of the normal derivative. This uses the Cauchy integral formula
and differentiation of an integral with a uniform dominating function. -/
theorem time_derivative_commutes {g h : ℝ → ℂ → ℂ} {t₀ r M : ℝ} {c : ℂ}
    {I₀ : Set ℝ} (hI : I₀ ∈ 𝓝 t₀) (hr : 0 < r)
    (hg : ∀ t ∈ I₀, AnalyticOnNhd ℂ (g t) (closedBall c r))
    (hh : ∀ t ∈ I₀, AnalyticOnNhd ℂ (h t) (closedBall c r))
    (hd : ∀ t ∈ I₀, ∀ z ∈ sphere c r,
      HasDerivAt (fun s : ℝ => g s z) (h t z) t)
    (hM : ∀ t ∈ I₀, ∀ z ∈ sphere c r, ‖h t z‖ ≤ M) (n : ℕ) :
    HasDerivAt (fun t : ℝ => iteratedDeriv n (g t) c)
      (iteratedDeriv n (h t₀) c) t₀ := by
  let z (θ : ℝ) := circleMap c r θ
  let w (θ : ℝ) := deriv (circleMap c r) θ * (1 / (z θ - c) ^ (n + 1))
  let μ := volume.restrict (Icc (0 : ℝ) (2 * Real.pi))
  let G (t θ : ℝ) := w θ * g t (z θ)
  let H (t θ : ℝ) := w θ * h t (z θ)
  have hzs (θ : ℝ) : z θ ∈ sphere c r := circleMap_mem_sphere c hr.le θ
  have hzBall (θ : ℝ) : z θ ∈ closedBall c r := sphere_subset_closedBall (hzs θ)
  have hzero (θ : ℝ) : z θ - c ≠ 0 := by
    have hn : ‖z θ - c‖ = r := by simpa [dist_eq_norm] using hzs θ
    exact norm_ne_zero_iff.mp (by rw [hn]; exact hr.ne')
  have hw : Continuous w := by
    have hnum : Continuous (fun θ : ℝ => deriv (circleMap c r) θ) := by
      rw [show (fun θ : ℝ => deriv (circleMap c r) θ) = fun θ => circleMap 0 r θ * Complex.I
        from funext (deriv_circleMap c r)]
      exact (continuous_circleMap 0 r).mul continuous_const
    have hden : Continuous (fun θ : ℝ => (z θ - c) ^ (n + 1)) :=
      ((continuous_circleMap c r).sub continuous_const).pow (n + 1)
    have hdiv : Continuous (fun θ : ℝ => 1 / (z θ - c) ^ (n + 1)) := by
      refine (hden.inv₀ (fun θ => pow_ne_zero _ (hzero θ))).congr (fun θ => ?_)
      simp only [one_div, Pi.inv_apply]
    exact hnum.mul hdiv
  have hContG (t : ℝ) (ht : t ∈ I₀) : Continuous (G t) :=
    hw.mul ((hg t ht).continuousOn.comp_continuous (continuous_circleMap c r) hzBall)
  have hContH (t : ℝ) (ht : t ∈ I₀) : Continuous (H t) :=
    hw.mul ((hh t ht).continuousOn.comp_continuous (continuous_circleMap c r) hzBall)
  have hI' : ∀ᶠ t in 𝓝 t₀, t ∈ I₀ := hI
  have ht₀ := mem_of_mem_nhds hI
  have hL : ∀ θ : ℝ, ∀ t ∈ I₀, ‖H t θ‖ ≤ (r * (1 / r ^ (n + 1))) * M := by
    intro θ t ht
    have hzr : ‖z θ - c‖ = r := by simpa [dist_eq_norm] using hzs θ
    have hnorm : ‖w θ‖ = r * (1 / r ^ (n + 1)) := by
      unfold w
      rw [norm_mul, deriv_circleMap, norm_mul, norm_I, mul_one, norm_circleMap_zero,
        abs_of_pos hr, norm_div, norm_one, norm_pow, hzr]
    change ‖w θ * h t (z θ)‖ ≤ _
    rw [norm_mul, hnorm]
    exact mul_le_mul_of_nonneg_left (hM t ht _ (hzs θ)) (by positivity)
  have hderiv (θ t : ℝ) (ht : t ∈ I₀) :
      HasDerivAt (fun s : ℝ => G s θ) (H t θ) t := by
    exact (hd t ht _ (hzs θ)).const_mul (w θ)
  have hhint : Integrable (G t₀) μ :=
    (hContG t₀ ht₀).continuousOn.integrableOn_compact isCompact_Icc
  have hD := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μ)
    (F := G) (F' := H) (bound := fun _ => (r * (1 / r ^ (n + 1))) * M) hI
    (hI'.mono fun t ht => (hContG t ht).aestronglyMeasurable) hhint
    (hContH t₀ ht₀).aestronglyMeasurable
    (Eventually.of_forall hL) (integrable_const _)
    (Eventually.of_forall hderiv)
  let scalar : ℂ := 2 * Real.pi * I / n.factorial
  have hs : scalar ≠ 0 := div_ne_zero two_pi_I_ne_zero (by exact_mod_cast n.factorial_ne_zero)
  have hEqG (t : ℝ) (ht : t ∈ I₀) :
      (∫ θ, G t θ ∂μ) = scalar * iteratedDeriv n (g t) c := by
    have hdiff : DifferentiableOn ℂ (g t) (closedBall c r) :=
      fun z hz => (hg t ht z hz).differentiableAt.differentiableWithinAt
    have he := hdiff.circleIntegral_one_div_sub_center_pow_smul hr n
    rw [circleIntegral_def_Icc] at he
    simpa only [μ, G, w, z, smul_eq_mul, mul_assoc, scalar] using he
  have hEqH : (∫ θ, H t₀ θ ∂μ) = scalar * iteratedDeriv n (h t₀) c := by
    have hdiff : DifferentiableOn ℂ (h t₀) (closedBall c r) :=
      fun z hz => (hh t₀ ht₀ z hz).differentiableAt.differentiableWithinAt
    have he := hdiff.circleIntegral_one_div_sub_center_pow_smul hr n
    rw [circleIntegral_def_Icc] at he
    simpa only [μ, H, w, z, smul_eq_mul, mul_assoc, scalar] using he
  have hE := (hD.2.congr_of_eventuallyEq (hI'.mono fun t ht => (hEqG t ht).symm))
  rw [hEqH] at hE
  have heq : (fun y : ℝ => scalar⁻¹ * (scalar * iteratedDeriv n (g y) c)) =
      fun y : ℝ => iteratedDeriv n (g y) c := by
    funext y
    rw [← mul_assoc, inv_mul_cancel₀ hs, one_mul]
  have hdv : scalar⁻¹ * (scalar * iteratedDeriv n (h t₀) c) = iteratedDeriv n (h t₀) c := by
    rw [← mul_assoc, inv_mul_cancel₀ hs, one_mul]
  have hf := hE.const_mul scalar⁻¹
  rw [heq, hdv] at hf
  exact hf

noncomputable def correction (a d : ℂ) (Y Yt : ℂ → ℂ) (z : ℂ) : ℂ :=
  a * Yt z - d * z * deriv Y z

/-- The normal-factorial bound for the actual two inlet terms.
A disk of radius twice the evaluation radius is used for the input collar.
The same estimate is used on each tangential Leibniz term. -/
theorem correction_cauchy {a d c : ℂ} {r M : ℝ} {Y Yt : ℂ → ℂ}
    (hr : 0 < r)
    (hY : AnalyticOnNhd ℂ Y (closedBall c (2 * r)))
    (hYt : AnalyticOnNhd ℂ Yt (closedBall c (2 * r)))
    (hM : ∀ z ∈ closedBall c (2 * r), ‖Y z‖ ≤ M ∧ ‖Yt z‖ ≤ M) (n : ℕ) :
    ‖iteratedDeriv n (correction a d Y Yt) c‖ ≤
      (‖a‖ * M + ‖d‖ * (‖c‖ + r) * (M / r)) * (n.factorial : ℝ) / r ^ n := by
  have hsub : closedBall c r ⊆ closedBall c (2 * r) :=
    closedBall_subset_closedBall (by linarith)
  have hab : AnalyticOnNhd ℂ (correction a d Y Yt) (closedBall c (2 * r)) := by
    intro z hz
    exact (analyticAt_const.mul (hYt z hz)).sub
      ((analyticAt_const.mul analyticAt_id).mul (hY.deriv z hz))
  have hdiff : DifferentiableOn ℂ (correction a d Y Yt) (closedBall c r) := by
    intro z hz
    exact (hab z (hsub hz)).differentiableAt.differentiableWithinAt
  have hclosed := (hdiff.mono closure_ball_subset_closedBall).diffContOnCl
  apply cauchy_factorial hr hclosed _ n
  intro z hz
  have hzdist : dist z c = r := hz
  have hz₂ : z ∈ closedBall c (2 * r) := hsub (sphere_subset_closedBall hz)
  have hloc : closedBall z r ⊆ closedBall c (2 * r) := by
    intro w hw
    change dist w c ≤ 2 * r
    calc
      dist w c ≤ dist w z + dist z c := dist_triangle _ _ _
      _ ≤ 2 * r := by rw [hzdist]; linarith [mem_closedBall.mp hw]
  have hYdiff : DifferentiableOn ℂ Y (closedBall z r) := by
    intro w hw
    exact (hY w (hloc hw)).differentiableAt.differentiableWithinAt
  have hYdc := (hYdiff.mono closure_ball_subset_closedBall).diffContOnCl
  have hdy := cauchy_factorial hr hYdc (fun w hw => (hM w (hloc (sphere_subset_closedBall hw))).1) 1
  have hdz : ‖deriv Y z‖ ≤ M / r := by simpa using hdy
  have hzabs : ‖z‖ ≤ ‖c‖ + r := by
    have hnorm : ‖z - c‖ = r := by simpa [dist_eq_norm] using hzdist
    calc
      ‖z‖ = ‖c + (z - c)‖ := by rw [add_sub_cancel]
      _ ≤ ‖c‖ + r := hnorm ▸ norm_add_le c (z - c)
  have hM0 := (norm_nonneg (Y z)).trans (hM z hz₂).1
  calc
    ‖correction a d Y Yt z‖ ≤ ‖a * Yt z‖ + ‖d * z * deriv Y z‖ := norm_sub_le _ _
    _ = ‖a‖ * ‖Yt z‖ + ‖d‖ * ‖z‖ * ‖deriv Y z‖ := by simp
    _ ≤ _ := by gcongr; exact (hM z hz₂).2

/-- Absorb a fixed number of extra normal derivatives in the factorial bound. -/
theorem factorial_fixed_shift (n d : ℕ) {A : ℝ} (hA : 0 ≤ A) :
    A ^ (n + d + 1) * ((n + d).factorial : ℝ) ≤
      (A ^ (d + 1) * 2 ^ d * d.factorial) * (2 * A) ^ n * n.factorial := by
  have hn : (n + d).factorial ≤ 2 ^ (n + d) * n.factorial * d.factorial := by
    rw [← Nat.add_choose_mul_factorial_mul_factorial]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.choose_le_two_pow _ _))
  calc
    _ ≤ A ^ (n + d + 1) * ((2 ^ (n + d) * n.factorial * d.factorial : ℕ) : ℝ) :=
      mul_le_mul_of_nonneg_left (by exact_mod_cast hn) (pow_nonneg hA _)
    _ = _ := by push_cast; simp only [pow_add, mul_pow]; ring

private def productJet : ℕ → (ℕ → ℂ) → (ℕ → ℂ) → ℂ
  | 0, a, b => a 0 * b 0
  | k + 1, a, b => productJet k (fun j => a (j + 1)) b +
    productJet k a (fun j => b (j + 1))

private theorem hasDerivAt_productJet (k : ℕ) (a b : ℕ → ℝ → ℂ) (t : ℝ)
    (ha : ∀ j ≤ k, HasDerivAt (a j) (a (j + 1) t) t)
    (hb : ∀ j ≤ k, HasDerivAt (b j) (b (j + 1) t) t) :
    HasDerivAt (fun s : ℝ => productJet k (fun j => a j s) (fun j => b j s))
      (productJet (k + 1) (fun j => a j t) (fun j => b j t)) t := by
  induction k generalizing a b with
  | zero =>
    have hEq' : productJet 1 (fun j => a j t) (fun j => b j t) =
        a 1 t * b 0 t + a 0 t * b 1 t := by
      simp [productJet]
    exact ((ha 0 le_rfl).mul (hb 0 le_rfl)).congr_deriv (by rw [hEq'])
  | succ k ih =>
    have h₁ := ih (fun j => a (j + 1)) b
      (fun j hj => ha (j + 1) (by omega)) (fun j hj => hb j (by omega))
    have h₂ := ih a (fun j => b (j + 1))
      (fun j hj => ha j (by omega)) (fun j hj => hb (j + 1) (by omega))
    exact h₁.add h₂

private theorem analyticAt_productJet (k : ℕ) (a : ℕ → ℂ) (b : ℕ → ℂ → ℂ) (z : ℂ)
    (hb : ∀ j ≤ k, AnalyticAt ℂ (b j) z) :
    AnalyticAt ℂ (fun w => productJet k a (fun j => b j w)) z := by
  induction k generalizing a b with
  | zero => exact analyticAt_const.mul (hb 0 le_rfl)
  | succ k ih =>
    exact (ih (fun j => a (j + 1)) b (fun j hj => hb j (by omega))).add
      (ih a (fun j => b (j + 1)) (fun j hj => hb (j + 1) (by omega)))

private theorem norm_productJet (k : ℕ) (a b : ℕ → ℂ) {A B : ℝ}
    (ha : ∀ j ≤ k, ‖a j‖ ≤ A) (hb : ∀ j ≤ k, ‖b j‖ ≤ B) :
    ‖productJet k a b‖ ≤ 2 ^ k * (A * B) := by
  induction k generalizing a b with
  | zero =>
    have hA := (norm_nonneg (a 0)).trans (ha 0 le_rfl)
    have hB := (norm_nonneg (b 0)).trans (hb 0 le_rfl)
    simpa [productJet] using mul_le_mul (ha 0 le_rfl) (hb 0 le_rfl)
      (norm_nonneg (b 0)) hA
  | succ k ih =>
    have h₁ := ih (fun j => a (j + 1)) b
      (fun j hj => ha (j + 1) (by omega)) (fun j hj => hb j (by omega))
    have h₂ := ih a (fun j => b (j + 1))
      (fun j hj => ha j (by omega)) (fun j hj => hb (j + 1) (by omega))
    calc
      _ ≤ ‖productJet k (fun j => a (j + 1)) b‖ +
          ‖productJet k a (fun j => b (j + 1))‖ := norm_add_le _ _
      _ ≤ _ := by rw [pow_succ]; linarith

private noncomputable def correctionJet (a d : ℕ → ℝ → ℂ)
    (Y : ℕ → ℝ → ℂ → ℂ) (k : ℕ) (t : ℝ) (z : ℂ) : ℂ :=
  productJet k (fun j => a j t) (fun j => Y (j + 1) t z) -
    productJet k (fun j => d j t) (fun j => z * deriv (Y j t) z)

private theorem analyticAt_correctionJet
    {a d : ℕ → ℝ → ℂ} {Y : ℕ → ℝ → ℂ → ℂ} {k : ℕ} {t : ℝ} {z : ℂ}
    (hY : ∀ j ≤ k + 1, AnalyticAt ℂ (Y j t) z) :
    AnalyticAt ℂ (correctionJet a d Y k t) z :=
  (analyticAt_productJet k _ _ _ (fun j hj => hY (j + 1) (by omega))).sub
    (analyticAt_productJet k _ _ _ (fun j hj => analyticAt_id.mul ((hY j (by omega)).deriv)))

private theorem bounded_correctionJet
    {a d : ℕ → ℝ → ℂ} {Y : ℕ → ℝ → ℂ → ℂ} {k : ℕ} {t : ℝ} {c z : ℂ}
    {r A M : ℝ} (hr : 0 < r) (hz : z ∈ closedBall c r)
    (ha : ∀ j ≤ k, ‖a j t‖ ≤ A) (hd : ∀ j ≤ k, ‖d j t‖ ≤ A)
    (hY : ∀ j ≤ k + 1, AnalyticOnNhd ℂ (Y j t) (closedBall c (2 * r)))
    (hM : ∀ j ≤ k + 1, ∀ w ∈ closedBall c (2 * r), ‖Y j t w‖ ≤ M) :
    ‖correctionJet a d Y k t z‖ ≤ 2 ^ k * (A * (M + (‖c‖ + r) * (M / r))) := by
  have hzdist : dist z c ≤ r := hz
  have hsub : closedBall z r ⊆ closedBall c (2 * r) := by
    intro w hw
    change dist w c ≤ 2 * r
    exact (dist_triangle _ z _).trans (by linarith [mem_closedBall.mp hw])
  have hYi (j : ℕ) (hj : j ≤ k) : ‖deriv (Y j t) z‖ ≤ M / r := by
    have hdY : DifferentiableOn ℂ (Y j t) (closedBall z r) := by
      intro w hw
      exact (hY j (by omega) w (hsub hw)).differentiableAt.differentiableWithinAt
    have hdcc := (hdY.mono closure_ball_subset_closedBall).diffContOnCl
    simpa using cauchy_factorial hr hdcc
      (fun w hw => hM j (by omega) w (hsub (sphere_subset_closedBall hw))) 1
  have hzabs : ‖z‖ ≤ ‖c‖ + r := by
    rw [← dist_zero_right, dist_comm z 0]
    exact (dist_triangle 0 c z).trans
      (by simpa [dist_comm 0 c, dist_comm c z] using add_le_add_left hzdist (dist c 0))
  have hPos := (norm_nonneg (Y 0 t z)).trans (hM 0 (by omega) z (hsub (mem_closedBall_self hr.le)))
  have h₁ := norm_productJet k (fun j => a j t) (fun j => Y (j + 1) t z) ha
    (fun j hj => hM (j + 1) (by omega) z (hsub (mem_closedBall_self hr.le)))
  have h₂ := norm_productJet k (fun j => d j t) (fun j => z * deriv (Y j t) z) hd
    (fun j hj => by
      rw [norm_mul]
      exact mul_le_mul hzabs (hYi j hj) (norm_nonneg _) (by positivity))
  unfold correctionJet
  exact (norm_sub_le _ _).trans ((add_le_add h₁ h₂).trans_eq (by ring))

private theorem hasDerivAt_correctionJet
    {a d : ℕ → ℝ → ℂ} {Y : ℕ → ℝ → ℂ → ℂ} {I₀ : Set ℝ} (hI : IsOpen I₀)
    {k : ℕ} {t : ℝ} (ht : t ∈ I₀) {c z : ℂ} {r M : ℝ} (hr : 0 < r)
    (hz : z ∈ closedBall c r)
    (ha : ∀ j ≤ k, HasDerivAt (a j) (a (j + 1) t) t)
    (hd : ∀ j ≤ k, HasDerivAt (d j) (d (j + 1) t) t)
    (hY : ∀ j ≤ k + 2, ∀ s ∈ I₀, AnalyticOnNhd ℂ (Y j s) (closedBall c (2 * r)))
    (hM : ∀ j ≤ k + 2, ∀ s ∈ I₀, ∀ w ∈ closedBall c (2 * r), ‖Y j s w‖ ≤ M)
    (hYd : ∀ j ≤ k + 1, ∀ s ∈ I₀, ∀ w ∈ closedBall c (2 * r),
      HasDerivAt (fun q : ℝ => Y j q w) (Y (j + 1) s w) s) :
    HasDerivAt (fun s : ℝ => correctionJet a d Y k s z)
      (correctionJet a d Y (k + 1) t z) t := by
  have hzdist : dist z c ≤ r := hz
  have hsub : closedBall z r ⊆ closedBall c (2 * r) := by
    intro w hw
    change dist w c ≤ 2 * r
    exact (dist_triangle _ z _).trans (by linarith [mem_closedBall.mp hw])
  have hD (j : ℕ) (hj : j ≤ k) :
      HasDerivAt (fun s : ℝ => deriv (Y j s) z) (deriv (Y (j + 1) t) z) t := by
    simpa using time_derivative_commutes (hI.mem_nhds ht) hr
      (fun s hs w hw => hY j (by omega) s hs w (hsub hw))
      (fun s hs w hw => hY (j + 1) (by omega) s hs w (hsub hw))
      (fun s hs w hw => hYd j (by omega) s hs w (hsub (sphere_subset_closedBall hw)))
      (fun s hs w hw => hM (j + 1) (by omega) s hs w (hsub (sphere_subset_closedBall hw))) 1
  have h₁ := hasDerivAt_productJet k a (fun j s => Y (j + 1) s z) t ha
    (fun j hj => hYd (j + 1) (by omega) t ht z (hsub (mem_closedBall_self hr.le)))
  have h₂ := hasDerivAt_productJet k d (fun j s => z * deriv (Y j s) z) t hd
    (fun j hj => (hD j hj).const_mul z)
  exact h₁.sub h₂

/-- Mixed factorial estimate for the actual inlet correction. All derivatives
are actual iterated derivatives. The holomorphic input is the chart and its
first four tangential jets on a common larger disk. -/
theorem mixed_correction_factorial
    {a d : ℕ → ℝ → ℂ} {Y : ℕ → ℝ → ℂ → ℂ} {I₀ : Set ℝ} (hI : IsOpen I₀)
    {t : ℝ} (ht : t ∈ I₀) {c : ℂ} {r A M : ℝ} (hr : 0 < r)
    (ha : ∀ j < 3, ∀ s ∈ I₀, HasDerivAt (a j) (a (j + 1) s) s)
    (hd : ∀ j < 3, ∀ s ∈ I₀, HasDerivAt (d j) (d (j + 1) s) s)
    (hab : ∀ j ≤ 3, ∀ s ∈ I₀, ‖a j s‖ ≤ A ∧ ‖d j s‖ ≤ A)
    (hY : ∀ j ≤ 4, ∀ s ∈ I₀, AnalyticOnNhd ℂ (Y j s) (closedBall c (2 * r)))
    (hM : ∀ j ≤ 4, ∀ s ∈ I₀, ∀ w ∈ closedBall c (2 * r), ‖Y j s w‖ ≤ M)
    (hYd : ∀ j < 4, ∀ s ∈ I₀, ∀ w ∈ closedBall c (2 * r),
      HasDerivAt (fun q : ℝ => Y j q w) (Y (j + 1) s w) s)
    (n k : ℕ) (hk : k ≤ 3) :
    ‖iteratedDeriv k (fun s : ℝ => iteratedDeriv n
      (correction (a 0 s) (d 0 s) (Y 0 s) (Y 1 s)) c) t‖ ≤
      (2 ^ k * (A * (M + (‖c‖ + r) * (M / r)))) * (n.factorial : ℝ) / r ^ n := by
  have hsub : closedBall c r ⊆ closedBall c (2 * r) := closedBall_subset_closedBall (by linarith)
  have hhol (j : ℕ) (hj : j ≤ 3) (s : ℝ) (hs : s ∈ I₀) :
      AnalyticOnNhd ℂ (correctionJet a d Y j s) (closedBall c r) := by
    intro z hz
    exact analyticAt_correctionJet (fun i hi => hY i (by omega) s hs z (hsub hz))
  have hnorm (j : ℕ) (hj : j ≤ 3) (s : ℝ) (hs : s ∈ I₀) (z : ℂ) (hz : z ∈ closedBall c r) :
      ‖correctionJet a d Y j s z‖ ≤ 2 ^ j * (A * (M + (‖c‖ + r) * (M / r))) :=
    bounded_correctionJet hr hz
      (fun i hi => (hab i (by omega) s hs).1) (fun i hi => (hab i (by omega) s hs).2)
      (fun i hi => hY i (by omega) s hs) (fun i hi => hM i (by omega) s hs)
  have hEq (s : ℝ) (hs : s ∈ I₀) :
      iteratedDeriv k (fun s : ℝ => iteratedDeriv n
        (correction (a 0 s) (d 0 s) (Y 0 s) (Y 1 s)) c) s =
        iteratedDeriv n (correctionJet a d Y k s) c := by
    induction k generalizing s with
    | zero =>
      simp only [iteratedDeriv_zero]
      congr 1
      funext w
      simp only [correction, correctionJet, productJet, mul_assoc]
    | succ j ih =>
      rw [iteratedDeriv_succ]
      have he : iteratedDeriv j (fun q : ℝ => iteratedDeriv n
          (correction (a 0 q) (d 0 q) (Y 0 q) (Y 1 q)) c) =ᶠ[𝓝 s]
          fun q : ℝ => iteratedDeriv n (correctionJet a d Y j q) c := by
        filter_upwards [hI.mem_nhds hs] with q hq
        exact ih (by omega) q hq
      rw [he.deriv_eq]
      have htime := time_derivative_commutes (hI.mem_nhds hs) hr
        (hhol j (by omega)) (hhol (j + 1) (by omega))
        (fun q hq z hz => hasDerivAt_correctionJet hI hq hr (sphere_subset_closedBall hz)
          (fun i hi => ha i (by omega) q hq) (fun i hi => hd i (by omega) q hq)
          (fun i hi => hY i (by omega)) (fun i hi => hM i (by omega))
          (fun i hi => hYd i (by omega)))
        (fun q hq z hz => hnorm (j + 1) (by omega) q hq z (sphere_subset_closedBall hz)) n
      exact htime.deriv
  rw [hEq t ht]
  have hDiff : DifferentiableOn ℂ (correctionJet a d Y k t) (closedBall c r) :=
    fun z hz => (hhol k hk t ht z hz).differentiableAt.differentiableWithinAt
  exact cauchy_factorial hr (hDiff.mono closure_ball_subset_closedBall).diffContOnCl
    (fun z hz => hnorm k hk t ht z (sphere_subset_closedBall hz)) n

end CriticalEuler.InletCorrection

#print axioms CriticalEuler.InletCorrection.cauchy_factorial
#print axioms CriticalEuler.InletCorrection.iteratedDeriv_real_restriction
#print axioms CriticalEuler.InletCorrection.correction_cauchy
#print axioms CriticalEuler.InletCorrection.factorial_fixed_shift

#print axioms CriticalEuler.InletCorrection.time_derivative_commutes

#print axioms CriticalEuler.InletCorrection.mixed_correction_factorial
