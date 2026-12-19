import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.ODE.Gronwall

open Filter Function Set Topology MeasureTheory
open scoped Interval

namespace EulerNonexistence.CharacteristicBootstrap

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

omit [CompleteSpace E] in
/-- A finite characteristic integral differentiates on the interior of
a compact parameter interval. Joint continuity on the compact product
supplies the domination and integrability used in the proof. -/
theorem finite_time_parameter_derivative
    {F F' : ℝ → ℝ → E} {left right b U : ℝ}
    (hb : b ∈ Ioo left right) (hU : 0 ≤ U)
    (hF : ContinuousOn (uncurry F) (Icc left right ×ˢ Icc 0 U))
    (hF' : ContinuousOn (uncurry F') (Icc left right ×ˢ Icc 0 U))
    (hDiff : ∀ u ∈ Icc 0 U, ∀ x ∈ Ioo left right,
      HasDerivAt (fun y => F y u) (F' x u) x) :
    HasDerivAt (fun x => ∫ u in 0..U, F x u) (∫ u in 0..U, F' b u) b := by
  obtain ⟨C, hC⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hF'
  have hSection {H : ℝ → ℝ → E}
      (h : ContinuousOn (uncurry H) (Icc left right ×ˢ Icc 0 U))
      {x : ℝ} (hx : x ∈ Ioo left right) : ContinuousOn (H x) (Icc 0 U) := by
    have hmap : Continuous (fun u : ℝ => (x, u)) := continuous_const.prodMk continuous_id
    exact h.comp' hmap.continuousOn (fun _ hu => ⟨Ioo_subset_Icc_self hx, hu⟩)
  have hMeas {H : ℝ → ℝ → E}
      (h : ContinuousOn (uncurry H) (Icc left right ×ˢ Icc 0 U))
      {x : ℝ} (hx : x ∈ Ioo left right) :
      AEStronglyMeasurable (H x) (volume.restrict (Ι 0 U)) := by
    rw [uIoc_of_le hU]
    exact (hSection h hx).aestronglyMeasurable_of_subset_isCompact
      isCompact_Icc measurableSet_Ioc Ioc_subset_Icc_self
  have hInt : IntervalIntegrable (F b) volume 0 U := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hU]
    exact hSection hF hb
  have hNear : ∀ᶠ x in 𝓝 b, AEStronglyMeasurable (F x) (volume.restrict (Ι 0 U)) :=
    by
      filter_upwards [isOpen_Ioo.mem_nhds hb] with x hx
      exact hMeas hF hx
  have hBound : ∀ᵐ u ∂volume, u ∈ Ι 0 U → ∀ x ∈ Ioo left right, ‖F' x u‖ ≤ C := by
    apply Eventually.of_forall
    intro u hu x hx
    rw [uIoc_of_le hU] at hu
    exact hC (x, u) ⟨Ioo_subset_Icc_self hx, Ioc_subset_Icc_self hu⟩
  have hDAE : ∀ᵐ u ∂volume, u ∈ Ι 0 U → ∀ x ∈ Ioo left right,
      HasDerivAt (fun y => F y u) (F' x u) x := by
    apply Eventually.of_forall
    intro u hu
    rw [uIoc_of_le hU] at hu
    exact hDiff u (Ioc_subset_Icc_self hu)
  exact (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (isOpen_Ioo.mem_nhds hb) hNear hInt (hMeas hF' hb) hBound
    (intervalIntegrable_const (c := C)) hDAE).2

omit [CompleteSpace E] in
/-- The previous result iterates through any finite number of known
parameter derivatives, each jointly continuous on the compact block. -/
theorem finite_time_iterated_deriv
    {F : ℕ → ℝ → ℝ → E} {left right U : ℝ} {N : ℕ}
    (hU : 0 ≤ U)
    (hCont : ∀ j ≤ N, ContinuousOn (uncurry (F j)) (Icc left right ×ˢ Icc 0 U))
    (hDiff : ∀ j < N, ∀ u ∈ Icc 0 U, ∀ b ∈ Ioo left right,
      HasDerivAt (fun x => F j x u) (F (j + 1) b u) b) :
    ∀ j ≤ N, EqOn (iteratedDeriv j (fun b => ∫ u in 0..U, F 0 b u))
      (fun b => ∫ u in 0..U, F j b u) (Ioo left right) := by
  intro j
  induction j with
  | zero => intro _ b _; rfl
  | succ j ih =>
    intro hj b hb
    have hj' : j ≤ N := (Nat.le_succ j).trans hj
    have hEq : iteratedDeriv j (fun b => ∫ u in 0..U, F 0 b u) =ᶠ[𝓝 b]
        (fun b => ∫ u in 0..U, F j b u) := by
      filter_upwards [isOpen_Ioo.mem_nhds hb] with x hx
      exact ih hj' hx
    have hder := finite_time_parameter_derivative hb hU (hCont j hj')
      (hCont (j + 1) hj) (hDiff j (by omega))
    rw [iteratedDeriv_succ]
    exact (hder.congr_of_eventuallyEq hEq).deriv

omit [CompleteSpace E] in
/-- Differentiation under the infinite-time integral using exponential
envelopes uniform in an open interval of parameter values. -/
theorem infinite_time_parameter_derivative
    {F F' : ℝ → ℝ → E} {J : Set ℝ} {b d C C' : ℝ}
    (hJ : IsOpen J) (hb : b ∈ J) (hd : 0 < d)
    (hTime : ∀ x ∈ J, ContinuousOn (F x) (Ioi (0 : ℝ)))
    (hTime' : ∀ x ∈ J, ContinuousOn (F' x) (Ioi (0 : ℝ)))
    (hNorm : ∀ u > 0, ∀ x ∈ J, ‖F x u‖ ≤ C * Real.exp (-d * u))
    (hNorm' : ∀ u > 0, ∀ x ∈ J, ‖F' x u‖ ≤ C' * Real.exp (-d * u))
    (hDiff : ∀ u > 0, ∀ x ∈ J, HasDerivAt (fun y => F y u) (F' x u) x) :
    HasDerivAt (fun x => ∫ u in Ioi (0 : ℝ), F x u)
      (∫ u in Ioi (0 : ℝ), F' b u) b := by
  have hNear : ∀ᶠ x in 𝓝 b, AEStronglyMeasurable (F x) (volume.restrict (Ioi (0 : ℝ))) :=
    by
      filter_upwards [hJ.mem_nhds hb] with x hx
      exact (hTime x hx).aestronglyMeasurable measurableSet_Ioi
  have hInt : IntegrableOn (F b) (Ioi (0 : ℝ)) := by
    apply ((integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hd) 0).const_mul C).mono'
      ((hTime b hb).aestronglyMeasurable measurableSet_Ioi)
    apply (ae_restrict_iff' measurableSet_Ioi).mpr
    exact Eventually.of_forall (fun u hu => hNorm u hu b hb)
  have hBound : ∀ᵐ u ∂volume.restrict (Ioi (0 : ℝ)), ∀ x ∈ J,
      ‖F' x u‖ ≤ C' * Real.exp (-d * u) :=
    (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall hNorm')
  have hDAE : ∀ᵐ u ∂volume.restrict (Ioi (0 : ℝ)), ∀ x ∈ J,
      HasDerivAt (fun y => F y u) (F' x u) x :=
    (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall hDiff)
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (hJ.mem_nhds hb) hNear hInt ((hTime' b hb).aestronglyMeasurable measurableSet_Ioi)
    hBound ((integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hd) 0).const_mul C') hDAE).2

omit [CompleteSpace E] in
/-- The normal derivative of the exact inverse-variation integrand,
with one extra contraction factor on the derivative of the source. -/
theorem weighted_kernel_normal_derivative
    {K : ℝ → E →L[ℝ] E} {Kb : E →L[ℝ] E} {G : ℝ → E} {Gb : E}
    {beta b : ℝ} (j : ℕ)
    (hK : HasDerivAt K Kb b) (hG : HasDerivAt G Gb (beta * b)) :
    HasDerivAt (fun x => K x (beta ^ j • G (beta * x)))
      (Kb (beta ^ j • G (beta * b)) + K b (beta ^ (j + 1) • Gb)) b := by
  have hb : HasDerivAt (fun x : ℝ => beta * x) beta b := by
    simpa using (hasDerivAt_id b).const_mul beta
  have hcomp := (hG.scomp b hb).const_smul (beta ^ j)
  exact (hK.clm_apply hcomp).congr_deriv (by
    simp only [Function.comp_def, Pi.smul_apply, smul_smul, pow_succ])

omit [CompleteSpace E] in
/-- Given the convergent variation-of-constants representation at order
`j`, differentiating its exact kernel gives the next normal derivative.
The supplied envelopes must control the integrands uniformly in the
parameter. -/
theorem variational_normal_step
    {Y : ℝ → E} {K Kb : ℝ → ℝ → E →L[ℝ] E}
    {G Gb : ℝ → ℝ → E} {beta : ℝ → ℝ} {J : Set ℝ} {b d C C' : ℝ}
    (j : ℕ) (hJ : IsOpen J) (hb : b ∈ J) (hd : 0 < d)
    (hK : ∀ u > 0, ∀ x ∈ J, HasDerivAt (K u) (Kb u x) x)
    (hG : ∀ u > 0, ∀ x ∈ J, HasDerivAt (G u) (Gb u (beta u * x)) (beta u * x))
    (hRep : ∀ x ∈ J, iteratedDeriv j Y x =
      ∫ u in Ioi (0 : ℝ), K u x (beta u ^ j • G u (beta u * x))) :
    let F := fun x u => K u x (beta u ^ j • G u (beta u * x))
    let F' := fun x u => Kb u x (beta u ^ j • G u (beta u * x)) +
      K u x (beta u ^ (j + 1) • Gb u (beta u * x))
    (∀ x ∈ J, ContinuousOn (F x) (Ioi (0 : ℝ))) →
    (∀ x ∈ J, ContinuousOn (F' x) (Ioi (0 : ℝ))) →
    (∀ u > 0, ∀ x ∈ J, ‖F x u‖ ≤ C * Real.exp (-d * u)) →
    (∀ u > 0, ∀ x ∈ J, ‖F' x u‖ ≤ C' * Real.exp (-d * u)) →
    HasDerivAt (iteratedDeriv j Y) (∫ u in Ioi (0 : ℝ), F' b u) b := by
  intro F F' hF hF' hNorm hNorm'
  have h := infinite_time_parameter_derivative hJ hb hd hF hF' hNorm hNorm'
    (fun u hu x hx => weighted_kernel_normal_derivative j (hK u hu x hx) (hG u hu x hx))
  apply h.congr_of_eventuallyEq
  filter_upwards [hJ.mem_nhds hb] with x hx
  exact hRep x hx

omit [CompleteSpace E] in
/-- The inverse fundamental matrix cancels the linearized coefficient in
the variation equation. -/
theorem inverse_variation_hasDerivAt
    {K C : ℝ → E →L[ℝ] E} {W Q : ℝ → E} {u : ℝ}
    (hK : HasDerivAt K ((K u).comp (C u)) u)
    (hW : HasDerivAt W (-C u (W u) - Q u) u) :
    HasDerivAt (fun v => K v (W v)) (-K u (Q u)) u := by
  apply (hK.clm_apply hW).congr_deriv
  simp only [ContinuousLinearMap.comp_apply, map_sub, map_neg]
  abel

/-- Variation of constants, including the inverse-fundamental boundary
term. The matrix and trajectory equations are the input. -/
theorem finite_inverse_variation
    {K C : ℝ → E →L[ℝ] E} {W Q : ℝ → E} {U : ℝ}
    (hK : ∀ u ∈ uIcc 0 U, HasDerivAt K ((K u).comp (C u)) u)
    (hW : ∀ u ∈ uIcc 0 U, HasDerivAt W (-C u (W u) - Q u) u)
    (hQ : ContinuousOn (fun u => K u (Q u)) (uIcc 0 U))
    (hK0 : K 0 = ContinuousLinearMap.id ℝ E) :
    W 0 = K U (W U) + ∫ u in 0..U, K u (Q u) := by
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun u hu => inverse_variation_hasDerivAt (hK u hu) (hW u hu))
    hQ.neg.intervalIntegrable
  rw [intervalIntegral.integral_neg, hK0, ContinuousLinearMap.id_apply] at h
  calc
    W 0 = K U (W U) - (K U (W U) - W 0) := by abel
    _ = _ := by rw [← h, sub_neg_eq_add]

/-- The infinite-time representation follows from the variational ODE,
integrability of its inverse-weighted source, and decay of the boundary term. -/
theorem infinite_inverse_variation
    {K C : ℝ → E →L[ℝ] E} {W Q : ℝ → E}
    (hK : ∀ u ∈ Ici 0, HasDerivAt K ((K u).comp (C u)) u)
    (hW : ∀ u ∈ Ici 0, HasDerivAt W (-C u (W u) - Q u) u)
    (hQ : IntegrableOn (fun u => K u (Q u)) (Ioi 0))
    (hK0 : K 0 = ContinuousLinearMap.id ℝ E)
    (hLim : Tendsto (fun u => K u (W u)) atTop (𝓝 0)) :
    W 0 = ∫ u in Ioi (0 : ℝ), K u (Q u) := by
  have h := integral_Ioi_of_hasDerivAt_of_tendsto'
    (fun u hu => inverse_variation_hasDerivAt (hK u hu) (hW u hu)) hQ.neg hLim
  rw [integral_neg, zero_sub, hK0, ContinuousLinearMap.id_apply] at h
  exact (neg_injective h).symm

omit [CompleteSpace E] in
private theorem affine_normal_succ
    {g : ℝ → E} {beta b : ℝ} {j : ℕ}
    (hg : DifferentiableAt ℝ (iteratedDeriv j g) (beta * b)) :
    HasDerivAt (fun x => beta ^ j • iteratedDeriv j g (beta * x))
      (beta ^ (j + 1) • iteratedDeriv (j + 1) g (beta * b)) b := by
  have hScale : HasDerivAt (fun x : ℝ => beta * x) beta b := by
    simpa using (hasDerivAt_id b).const_mul beta
  exact ((hg.hasDerivAt.scomp b hScale).const_smul (beta ^ j)).congr_deriv (by
    simp only [smul_smul, pow_succ, iteratedDeriv_succ])

omit [CompleteSpace E] in
/-- Once the finite normal orders exist, differentiating the finite-time
characteristic identity produces exactly one contraction factor per
normal derivative. The time parameter is the first argument of `Y`
and `P`. The parameter `b` is the initial transverse coordinate. -/
theorem finite_time_commuted_characteristic
    {Y P : ℝ → ℝ → E} {beta : ℝ → ℝ} {left right U : ℝ} {N : ℕ}
    (hU : 0 ≤ U)
    (hY : ∀ u ∈ Icc 0 U, ContDiff ℝ (N : ℕ) (Y u))
    (hP : ∀ u ∈ Icc 0 U, ContDiff ℝ (N : ℕ) (P u))
    (hCont : ∀ j ≤ N,
      ContinuousOn (fun z : ℝ × ℝ =>
          beta z.2 ^ j • iteratedDeriv j (P z.2) (beta z.2 * z.1))
        (Icc left right ×ˢ Icc 0 U))
    (hChar : ∀ b ∈ Ioo left right,
      Y U (beta U * b) = Y 0 b - ∫ u in 0..U, P u (beta u * b)) :
    ∀ j ≤ N, ∀ b ∈ Ioo left right,
      beta U ^ j • iteratedDeriv j (Y U) (beta U * b) =
        iteratedDeriv j (Y 0) b - ∫ u in 0..U, beta u ^ j • iteratedDeriv j (P u) (beta u * b) := by
  intro j
  induction j with
  | zero =>
    intro _ b hb
    simpa only [pow_zero, one_smul, iteratedDeriv_zero] using hChar b hb
  | succ j ih =>
    intro hj b hb
    have hj' : j ≤ N := (Nat.le_succ j).trans hj
    have hlt : ((j : ℕ) : WithTop ENat) < (N : WithTop ENat) := by exact_mod_cast (show j < N by omega)
    have hL := affine_normal_succ (beta := beta U) (b := b) (j := j)
      ((hY U ⟨hU, le_rfl⟩).differentiable_iteratedDeriv j hlt (beta U * b))
    have hY0 : HasDerivAt (iteratedDeriv j (Y 0)) (iteratedDeriv (j + 1) (Y 0) b) b := by
      rw [iteratedDeriv_succ]
      exact ((hY 0 ⟨le_rfl, hU⟩).differentiable_iteratedDeriv j hlt b).hasDerivAt
    have hI := finite_time_parameter_derivative
      (F := fun x u => beta u ^ j • iteratedDeriv j (P u) (beta u * x))
      (F' := fun x u => beta u ^ (j+1) • iteratedDeriv (j+1) (P u) (beta u * x))
      hb hU (hCont j hj') (hCont (j + 1) hj)
      (fun u hu x _ => affine_normal_succ (beta := beta u) (b := x) (j := j)
        ((hP u hu).differentiable_iteratedDeriv j hlt (beta u * x)))
    have heq : (fun x => beta U ^ j • iteratedDeriv j (Y U) (beta U * x)) =ᶠ[𝓝 b]
        (fun x => iteratedDeriv j (Y 0) x -
          ∫ u in 0..U, beta u ^ j • iteratedDeriv j (P u) (beta u * x)) := by
      filter_upwards [isOpen_Ioo.mem_nhds hb] with x hx
      exact ih hj' x hx
    exact hL.unique ((hY0.sub hI).congr_of_eventuallyEq heq)

omit [CompleteSpace E] in
private theorem weighted_integrand_bound
    {K : E →L[ℝ] E} {G : E} {beta kappa M A C u : ℝ} (j : ℕ)
    (hA : 0 ≤ A) (hbeta : 0 ≤ beta ∧ beta ≤ Real.exp (-kappa * u))
    (hK : ‖K‖ ≤ A * Real.exp (M * u)) (hG : ‖G‖ ≤ C) :
    ‖K (beta ^ j • G)‖ ≤ A * C * Real.exp (-((j : ℝ) * kappa - M) * u) := by
  have hPow : beta ^ j ≤ Real.exp (-kappa * u) ^ j :=
    pow_le_pow_left₀ hbeta.1 hbeta.2 j
  calc
    _ ≤ ‖K‖ * ‖beta ^ j • G‖ := K.le_opNorm _
    _ = (‖K‖ * beta ^ j) * ‖G‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hbeta.1 _), mul_assoc]
    _ ≤ (A * Real.exp (M * u) * Real.exp (-kappa * u) ^ j) * C := by
      exact mul_le_mul
        (mul_le_mul hK hPow (pow_nonneg hbeta.1 _) (by positivity))
        hG (norm_nonneg _) (by positivity)
    _ = _ := by
      rw [← Real.exp_natCast_mul]
      calc
        _ = A * C * (Real.exp (M * u) * Real.exp ((j : ℝ) * (-kappa * u))) := by ring
        _ = _ := by
          rw [← Real.exp_add]
          congr 2
          ring

omit [CompleteSpace E] in
/-- Growth of the inverse variational matrix and contraction of the
normal characteristic provide the pointwise envelopes for one normal
bootstrap step. -/
theorem weighted_kernel_exponential_bound
    {K Kb : E →L[ℝ] E} {G Gb : E} {beta kappa M A C u : ℝ} (j : ℕ)
    (hu : 0 ≤ u) (hkappa : 0 ≤ kappa) (hA : 0 ≤ A) (hC : 0 ≤ C)
    (hbeta : 0 ≤ beta ∧ beta ≤ Real.exp (-kappa * u))
    (hK : ‖K‖ ≤ A * Real.exp (M * u)) (hKb : ‖Kb‖ ≤ A * Real.exp (M * u))
    (hG : ‖G‖ ≤ C) (hGb : ‖Gb‖ ≤ C) :
    ‖K (beta ^ j • G)‖ ≤ A * C * Real.exp (-((j : ℝ) * kappa - M) * u) ∧
      ‖Kb (beta ^ j • G) + K (beta ^ (j + 1) • Gb)‖ ≤
        (2 * A * C) * Real.exp (-((j : ℝ) * kappa - M) * u) := by
  refine ⟨weighted_integrand_bound j hA hbeta hK hG, ?_⟩
  have ecmp : Real.exp (-(((j + 1 : ℕ) : ℝ) * kappa - M) * u) ≤
      Real.exp (-((j : ℝ) * kappa - M) * u) := by
    apply Real.exp_le_exp.mpr
    push_cast
    nlinarith [mul_nonneg hkappa hu]
  have h1 := weighted_integrand_bound j hA hbeta hKb hG
  have h2 := (weighted_integrand_bound (j + 1) hA hbeta hK hGb).trans
    (mul_le_mul_of_nonneg_left ecmp (mul_nonneg hA hC))
  calc
    _ ≤ ‖Kb (beta ^ j • G)‖ + ‖K (beta ^ (j + 1) • Gb)‖ := norm_add_le _ _
    _ ≤ _ := by linarith

omit [CompleteSpace E] in
/-- Uniform exponential domination also transfers joint continuity in
the spatial parameters, by dominated convergence. -/
theorem continuousOn_infinite_time_integral
    {X : Type*} [TopologicalSpace X] [FirstCountableTopology X]
    {F : X → ℝ → E} {J : Set X} {d C : ℝ} (hd : 0 < d)
    (hTime : ∀ x ∈ J, ContinuousOn (F x) (Ioi (0 : ℝ)))
    (hSpace : ∀ u > 0, ContinuousOn (fun x => F x u) J)
    (hNorm : ∀ u > 0, ∀ x ∈ J, ‖F x u‖ ≤ C * Real.exp (-d * u)) :
    ContinuousOn (fun x => ∫ u in Ioi (0 : ℝ), F x u) J := by
  intro x hx
  let mu := volume.restrict (Ioi (0 : ℝ))
  have hMeas : ∀ᶠ y in 𝓝[J] x, AEStronglyMeasurable (F y) mu := by
    filter_upwards [self_mem_nhdsWithin] with y hy
    exact (hTime y hy).aestronglyMeasurable measurableSet_Ioi
  have hBound : ∀ᶠ y in 𝓝[J] x, ∀ᵐ u ∂mu, ‖F y u‖ ≤ C * Real.exp (-d * u) := by
    filter_upwards [self_mem_nhdsWithin] with y hy
    exact (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun u hu => hNorm u hu y hy)
  have hLim : ∀ᵐ u ∂mu, Tendsto (fun y => F y u) (𝓝[J] x) (𝓝 (F x u)) :=
    (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun u hu => hSpace u hu x hx)
  exact tendsto_integral_filter_of_dominated_convergence (fun u => C * Real.exp (-d * u))
    hMeas hBound ((integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hd) 0).const_mul C) hLim

omit [CompleteSpace E] in
/-- An inverse-kernel integral preserves the specified continuous
mixed derivatives on an open rectangle. The indices may be specialized
to one normal derivative and three tangential derivatives for a bootstrap
step. `F i l` is the given integrand at the mixed order `(i,l)`. -/
theorem integrated_rectangular_jet
    {F : ℕ → ℕ → ℝ × ℝ → ℝ → E} {normal tangent : Set ℝ}
    {I L : ℕ} {d : ℝ} {C : ℕ → ℕ → ℝ}
    (hNormal : IsOpen normal) (hTangent : IsOpen tangent) (hd : 0 < d)
    (hTime : ∀ i ≤ I, ∀ l ≤ L, ∀ p ∈ normal ×ˢ tangent,
      ContinuousOn (F i l p) (Ioi (0 : ℝ)))
    (hSpace : ∀ i ≤ I, ∀ l ≤ L, ∀ u > 0,
      ContinuousOn (fun p => F i l p u) (normal ×ˢ tangent))
    (hNorm : ∀ i ≤ I, ∀ l ≤ L, ∀ u > 0, ∀ p ∈ normal ×ˢ tangent,
      ‖F i l p u‖ ≤ C i l * Real.exp (-d * u))
    (hDb : ∀ i < I, ∀ l ≤ L, ∀ u > 0, ∀ p ∈ normal ×ˢ tangent,
      HasDerivAt (fun b => F i l (b, p.2) u) (F (i + 1) l p u) p.1)
    (hDt : ∀ i ≤ I, ∀ l < L, ∀ u > 0, ∀ p ∈ normal ×ˢ tangent,
      HasDerivAt (fun t => F i l (p.1, t) u) (F i (l + 1) p u) p.2) :
    let V := fun i l p => ∫ u in Ioi (0 : ℝ), F i l p u
    (∀ i ≤ I, ∀ l ≤ L, ContinuousOn (V i l) (normal ×ˢ tangent)) ∧
      (∀ i < I, ∀ l ≤ L, ∀ p ∈ normal ×ˢ tangent,
        HasDerivAt (fun b => V i l (b, p.2)) (V (i + 1) l p) p.1) ∧
      (∀ i ≤ I, ∀ l < L, ∀ p ∈ normal ×ˢ tangent,
        HasDerivAt (fun t => V i l (p.1, t)) (V i (l + 1) p) p.2) := by
  intro V
  refine ⟨?_, ?_, ?_⟩
  · intro i hi l hl
    exact continuousOn_infinite_time_integral hd (hTime i hi l hl) (hSpace i hi l hl)
      (hNorm i hi l hl)
  · intro i hi l hl p hp
    exact infinite_time_parameter_derivative hNormal hp.1 hd
      (fun x hx => hTime i hi.le l hl (x, p.2) ⟨hx, hp.2⟩)
      (fun x hx => hTime (i + 1) hi l hl (x, p.2) ⟨hx, hp.2⟩)
      (fun u hu x hx => hNorm i hi.le l hl u hu (x, p.2) ⟨hx, hp.2⟩)
      (fun u hu x hx => hNorm (i + 1) hi l hl u hu (x, p.2) ⟨hx, hp.2⟩)
      (fun u hu x hx => hDb i hi l hl u hu (x, p.2) ⟨hx, hp.2⟩)
  · intro i hi l hl p hp
    exact infinite_time_parameter_derivative hTangent hp.2 hd
      (fun x hx => hTime i hi l hl.le (p.1, x) ⟨hp.1, hx⟩)
      (fun x hx => hTime i hi (l + 1) hl (p.1, x) ⟨hp.1, hx⟩)
      (fun u hu x hx => hNorm i hi l hl.le u hu (p.1, x) ⟨hp.1, hx⟩)
      (fun u hu x hx => hNorm i hi (l + 1) hl u hu (p.1, x) ⟨hp.1, hx⟩)
      (fun u hu x hx => hDt i hi l hl u hu (p.1, x) ⟨hp.1, hx⟩)

omit [CompleteSpace E] in
/-- Grönwall's estimate for an ODE with a bounded homogeneous coefficient
and an exponentially bounded forcing. The exponent is independent of
the initial norm bound and the prefactor of the forcing. -/
theorem norm_le_exp_of_derivative_bound
    {f f' : ℝ → E} {M D C A : ℝ}
    (hM : 0 ≤ M) (hD : 0 ≤ D) (hC : 0 ≤ C) (hA : 0 ≤ A)
    (hInit : ‖f 0‖ ≤ A)
    (hDiff : ∀ u ≥ 0, HasDerivAt f (f' u) u)
    (hBound : ∀ u ≥ 0, ‖f' u‖ ≤ M * ‖f u‖ + C * Real.exp (D * u)) :
    ∀ u ≥ 0, ‖f u‖ ≤ (A + C) * Real.exp ((M + D + 1) * u) := by
  intro u hu
  let k := M + 1
  have hk1 : 1 ≤ k := by dsimp [k]; linarith
  have hk : 0 < k := zero_lt_one.trans_le hk1
  have hc : ContinuousOn f (Icc (0 : ℝ) u) :=
    fun t ht => (hDiff t ht.1).continuousAt.continuousWithinAt
  have hdc : ∀ t ∈ Ico (0 : ℝ) u, HasDerivWithinAt f (f' t) (Ici t) t :=
    fun t ht => (hDiff t ht.1).hasDerivWithinAt
  have hBound' : ∀ t ∈ Ico (0 : ℝ) u, ‖f' t‖ ≤ k * ‖f t‖ + C * Real.exp (D * u) := by
    intro t ht
    have hExp : Real.exp (D * t) ≤ Real.exp (D * u) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.2.le hD)
    apply (hBound t ht.1).trans
    exact add_le_add
      (mul_le_mul_of_nonneg_right (by dsimp [k]; linarith) (norm_nonneg _))
      (mul_le_mul_of_nonneg_left hExp hC)
  have hG := norm_le_gronwallBound_of_norm_deriv_right_le hc hdc hInit hBound'
    u ⟨hu, le_rfl⟩
  rw [sub_zero, gronwallBound_of_K_ne_0 hk.ne'] at hG
  have hcoef : C * Real.exp (D * u) / k ≤ C * Real.exp (D * u) :=
    div_le_self (by positivity) hk1
  have hProd : (C * Real.exp (D * u) / k) * (Real.exp (k * u) - 1) ≤
      (C * Real.exp (D * u)) * Real.exp (k * u) := by
    have hExp : 1 ≤ Real.exp (k * u) := (Real.one_le_exp_iff).mpr (mul_nonneg hk.le hu)
    exact mul_le_mul hcoef (sub_le_self _ zero_le_one) (sub_nonneg.mpr hExp) (by positivity)
  have hFirst : A * Real.exp (k * u) ≤ A * Real.exp ((M + D + 1) * u) := by
    apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hA
    dsimp [k]
    nlinarith [mul_nonneg hD hu]
  calc
    _ ≤ A * Real.exp (k * u) + C * Real.exp (D * u) / k * (Real.exp (k * u) - 1) := hG
    _ ≤ A * Real.exp ((M + D + 1) * u) + (C * Real.exp (D * u)) * Real.exp (k * u) :=
      add_le_add hFirst hProd
    _ = _ := by
      rw [mul_assoc C, ← Real.exp_add]
      have h : D * u + k * u = (M + D + 1) * u := by dsimp [k]; ring
      rw [h]
      ring

omit [CompleteSpace E] in
/-- The normal Leibniz rule for the inverse variational equation,
separating the highest-order homogeneous term from the lower-order sum. -/
theorem inverse_variation_parameter_leibniz
    {K C : ℝ → E →L[ℝ] E} {b : ℝ} (j : ℕ)
    (hK : ContDiffAt ℝ (j : ℕ) K b) (hC : ContDiffAt ℝ (j : ℕ) C b) :
    iteratedDeriv j (fun x => (K x).comp (C x)) b =
      (iteratedDeriv j K b).comp (C b) +
        ∑ i ∈ Finset.range j, (j.choose i) •
          ((iteratedDeriv i K b).comp (iteratedDeriv (j - i) C b)) := by
  change iteratedDeriv j (fun x => K x * C x) b =
    iteratedDeriv j K b * C b +
      ∑ i ∈ Finset.range j, (j.choose i) • (iteratedDeriv i K b * iteratedDeriv (j - i) C b)
  rw [iteratedDeriv_fun_mul hK hC, Finset.sum_range_succ]
  simp only [Nat.choose_self, Nat.cast_one, one_mul, tsub_self, iteratedDeriv_zero]
  rw [add_comm]
  congr 1

omit [CompleteSpace E] in
/-- Propagation of exponent bounds for the differentiated inverse
variational equation. Its lower-order forcing is the Leibniz sum. One
may take `N=4`; the exponent is independent of the initial derivative
bounds and of the prefactor bounds for the differentiated coefficient. -/
theorem inverse_variation_fixed_order_growth
    {K C : ℕ → ℝ → E →L[ℝ] E} {N : ℕ} {M D A Q : ℝ}
    (hM : 0 ≤ M) (hD : 0 ≤ D) (hA : 0 ≤ A) (hQ : 0 ≤ Q)
    (hInit : ∀ n ≤ N, ‖K n 0‖ ≤ A)
    (hC0 : ∀ u ≥ 0, ‖C 0 u‖ ≤ M)
    (hC : ∀ n ≤ N, ∀ u ≥ 0, ‖C n u‖ ≤ Q * Real.exp (D * u))
    (hODE : ∀ n ≤ N, ∀ u ≥ 0, HasDerivAt (K n)
      ((K n u).comp (C 0 u) + ∑ i ∈ Finset.range n,
        (n.choose i) • ((K i u).comp (C (n - i) u))) u) :
    ∀ n ≤ N, ∃ B ≥ 0, ∀ i ≤ n, ∀ u ≥ 0,
      ‖K i u‖ ≤ B * Real.exp ((M + 1 + (n : ℝ) * (M + D + 1)) * u) := by
  intro n
  induction n with
  | zero =>
    intro _
    refine ⟨A, hA, fun i hi u hu => ?_⟩
    have hi0 : i = 0 := Nat.le_zero.mp hi
    subst i
    have hd : ∀ t ≥ 0, HasDerivAt (K 0) ((K 0 t).comp (C 0 t)) t := by
      intro t ht
      simpa using hODE 0 (Nat.zero_le _) t ht
    have hB : ∀ t ≥ 0, ‖(K 0 t).comp (C 0 t)‖ ≤ M * ‖K 0 t‖ + 0 * Real.exp (0 * t) := by
      intro t ht
      calc
        _ ≤ ‖K 0 t‖ * ‖C 0 t‖ := ContinuousLinearMap.opNorm_comp_le _ _
        _ ≤ _ := by
          have h := mul_le_mul_of_nonneg_left (hC0 t ht) (norm_nonneg (K 0 t))
          simpa [mul_comm] using h
    simpa using norm_le_exp_of_derivative_bound hM (le_rfl (a := (0 : ℝ))) le_rfl hA
      (hInit 0 (Nat.zero_le _)) hd hB u hu
  | succ n ih =>
    intro hn
    have hn' : n ≤ N := (Nat.le_succ n).trans hn
    obtain ⟨B, hB, hPrev⟩ := ih hn'
    let rate : ℝ := M + 1 + (n : ℝ) * (M + D + 1)
    let W : ℝ := ∑ i ∈ Finset.range (n + 1), ((n + 1).choose i : ℝ) * (B * Q)
    have hr : 0 ≤ rate := by dsimp [rate]; positivity
    have hW : 0 ≤ W := Finset.sum_nonneg (fun i _ => by positivity)
    have hsource (t : ℝ) (ht : 0 ≤ t) :
        ‖∑ i ∈ Finset.range (n + 1), ((n + 1).choose i) •
          ((K i t).comp (C (n + 1 - i) t))‖ ≤ W * Real.exp ((rate + D) * t) := by
      rw [Finset.sum_mul]
      apply (norm_sum_le _ _).trans
      apply Finset.sum_le_sum
      intro i hi
      have hi' : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      have hni : n + 1 - i ≤ N := (Nat.sub_le _ _).trans hn
      calc
        _ ≤ (((n + 1).choose i : ℕ) : ℝ) * ‖(K i t).comp (C (n + 1 - i) t)‖ := norm_nsmul_le
        _ ≤ _ := by
          rw [mul_assoc]
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          calc
            _ ≤ ‖K i t‖ * ‖C (n + 1 - i) t‖ := ContinuousLinearMap.opNorm_comp_le _ _
            _ ≤ (B * Real.exp (rate * t)) * (Q * Real.exp (D * t)) :=
              mul_le_mul (hPrev i hi' t ht) (hC _ hni t ht) (norm_nonneg _) (by positivity)
            _ = B * Q * Real.exp ((rate + D) * t) := by
              rw [add_mul rate D t, Real.exp_add (rate * t) (D * t)]
              ring
    have hderBound : ∀ t ≥ 0,
        ‖(K (n + 1) t).comp (C 0 t) + ∑ i ∈ Finset.range (n + 1), ((n + 1).choose i) •
          ((K i t).comp (C (n + 1 - i) t))‖ ≤ M * ‖K (n + 1) t‖ + W * Real.exp ((rate + D) * t) := by
      intro t ht
      apply (norm_add_le _ _).trans
      apply add_le_add _ (hsource t ht)
      calc
        _ ≤ ‖K (n + 1) t‖ * ‖C 0 t‖ := ContinuousLinearMap.opNorm_comp_le _ _
        _ ≤ M * ‖K (n + 1) t‖ := by rw [mul_comm M]; exact mul_le_mul_of_nonneg_left (hC0 t ht) (norm_nonneg _)
    have hTop := norm_le_exp_of_derivative_bound hM (add_nonneg hr hD) hW hA
      (hInit _ hn) (hODE _ hn) hderBound
    let next := M + 1 + ((n + 1 : ℕ) : ℝ) * (M + D + 1)
    have hnext : M + (rate + D) + 1 = next := by
      dsimp [rate, next]
      push_cast
      ring
    refine ⟨max B (A + W), hB.trans (le_max_left _ _), ?_⟩
    intro i hi u hu
    rcases lt_or_eq_of_le hi with hlt | heq
    · have hExp : Real.exp (rate * u) ≤ Real.exp (next * u) := by
        apply Real.exp_le_exp.mpr
        apply mul_le_mul_of_nonneg_right _ hu
        rw [← hnext]
        linarith
      exact (hPrev i (Nat.lt_succ_iff.mp hlt) u hu).trans
        (mul_le_mul (le_max_left _ _) hExp (Real.exp_pos _).le (by positivity))
    · subst i
      change ‖K (n + 1) u‖ ≤ max B (A + W) * Real.exp (next * u)
      rw [← hnext]
      exact (hTop u hu).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le)

omit [CompleteSpace E] in
/-- Quantitative composition bound for the moving coefficient
`DB (Y (chi_u x))`. With `g = DB ∘ Y` and `p = chi_u`, the fixed-order
norm bounds follow from Mathlib's Faà di Bruno estimate. The norm bounds
for `g` are only required at `p x`. -/
theorem iterated_composition_exponential_bound
    {X Z : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {g : E → Z} {p : X → E} {x : X} {u C A D : ℝ} (n : ℕ)
    (hg : ContDiff ℝ (n : ℕ) g) (hp : ContDiff ℝ (n : ℕ) p)
    (hG : ∀ i ≤ n, ‖iteratedFDeriv ℝ i g (p x)‖ ≤ C)
    (hP : ∀ i, 1 ≤ i → i ≤ n →
      ‖iteratedFDeriv ℝ i p x‖ ≤ A ^ i * Real.exp ((i : ℝ) * D * u)) :
    ‖iteratedFDeriv ℝ n (g ∘ p) x‖ ≤ (n.factorial : ℝ) * C * A ^ n *
      Real.exp ((n : ℝ) * D * u) := by
  have he (i : ℕ) : (A * Real.exp (D * u)) ^ i = A ^ i * Real.exp ((i : ℝ) * D * u) := by
    rw [mul_pow, ← Real.exp_natCast_mul, mul_assoc (i : ℝ)]
  have h := norm_iteratedFDeriv_comp_le hg hp le_rfl x hG
    (fun i hi hin => (hP i hi hin).trans_eq (he i).symm)
  rw [he n] at h
  simpa only [mul_assoc] using h

/-- Continuous mixed derivative data through `I` normal orders and
`L` tangential orders on an open Cartesian rectangle. -/
structure RectangularJet (Y : ℝ × ℝ → E) (normal tangent : Set ℝ)
    (I L : ℕ) (V : ℕ → ℕ → ℝ × ℝ → E) : Prop where
  value : EqOn (V 0 0) Y (normal ×ˢ tangent)
  continuous : ∀ i ≤ I, ∀ l ≤ L, ContinuousOn (V i l) (normal ×ˢ tangent)
  normalDerivative : ∀ i < I, ∀ l ≤ L, ∀ p ∈ normal ×ˢ tangent,
    HasDerivAt (fun b => V i l (b, p.2)) (V (i + 1) l p) p.1
  tangentialDerivative : ∀ i ≤ I, ∀ l < L, ∀ p ∈ normal ×ˢ tangent,
    HasDerivAt (fun t => V i l (p.1, t)) (V i (l + 1) p) p.2

/-- The inverse-weighted source at one bootstrap step, together with its
one additional normal derivative and a fixed number of tangential
derivatives. The characteristic construction supplies these derivatives
and their estimates. -/
structure BootstrappingIntegral (normal tangent : Set ℝ) (L : ℕ) where
  source : ℕ → ℕ → ℝ × ℝ → ℝ → E
  rate : ℝ
  coefficient : ℕ → ℕ → ℝ
  rate_pos : 0 < rate
  timeContinuous : ∀ i ≤ 1, ∀ l ≤ L, ∀ p ∈ normal ×ˢ tangent,
    ContinuousOn (source i l p) (Ioi (0 : ℝ))
  spaceContinuous : ∀ i ≤ 1, ∀ l ≤ L, ∀ u > 0,
    ContinuousOn (fun p => source i l p u) (normal ×ˢ tangent)
  exponentialBound : ∀ i ≤ 1, ∀ l ≤ L, ∀ u > 0, ∀ p ∈ normal ×ˢ tangent,
    ‖source i l p u‖ ≤ coefficient i l * Real.exp (-rate * u)
  normalDerivative : ∀ i < 1, ∀ l ≤ L, ∀ u > 0, ∀ p ∈ normal ×ˢ tangent,
    HasDerivAt (fun b => source i l (b, p.2) u) (source (i + 1) l p u) p.1
  tangentialDerivative : ∀ i ≤ 1, ∀ l < L, ∀ u > 0, ∀ p ∈ normal ×ˢ tangent,
    HasDerivAt (fun t => source i l (p.1, t) u) (source i (l + 1) p u) p.2

noncomputable def BootstrappingIntegral.integrated {normal tangent : Set ℝ} {L : ℕ}
    (data : BootstrappingIntegral (E := E) normal tangent L)
    (i l : ℕ) (p : ℝ × ℝ) : E := ∫ u in Ioi (0 : ℝ), data.source i l p u

omit [CompleteSpace E] in
private theorem extend_rectangular_jet
    {Y : ℝ × ℝ → E} {normal tangent : Set ℝ}
    {j L : ℕ} {V W : ℕ → ℕ → ℝ × ℝ → E}
    (hOpen : IsOpen normal)
    (hV : RectangularJet Y normal tangent j L V)
    (hW : RectangularJet (W 0 0) normal tangent 1 L W)
    (hRep : ∀ l ≤ L, EqOn (V j l) (W 0 l) (normal ×ˢ tangent)) :
    ∃ V', RectangularJet Y normal tangent (j + 1) L V' := by
  let V' i l := if i ≤ j then V i l else W 1 l
  refine ⟨V', ?_, ?_, ?_, ?_⟩
  · intro p hp
    simpa only [V', ite_eq_left (Nat.zero_le _)] using hV.value hp
  · intro i hi l hl
    by_cases hij : i ≤ j
    · simpa only [V', ite_eq_left hij] using hV.continuous i hij l hl
    · simpa only [V', ite_eq_right hij] using hW.continuous 1 le_rfl l hl
  · intro i hi l hl p hp
    have hij : i ≤ j := Nat.lt_succ_iff.mp hi
    rcases lt_or_eq_of_le hij with hlt | heq
    · have hisucc : i + 1 ≤ j := hlt
      simpa only [V', ite_eq_left hij, ite_eq_left hisucc] using hV.normalDerivative i hlt l hl p hp
    · subst i
      have hlocal : (fun b => V j l (b, p.2)) =ᶠ[𝓝 p.1] (fun b => W 0 l (b, p.2)) := by
        filter_upwards [hOpen.mem_nhds hp.1] with b hb
        exact hRep l hl ⟨hb, hp.2⟩
      have hder := (hW.normalDerivative 0 Nat.zero_lt_one l hl p hp).congr_of_eventuallyEq hlocal
      simpa only [V', ite_eq_left le_rfl, ite_eq_right (Nat.not_succ_le_self j), zero_add] using hder
  · intro i hi l hl p hp
    by_cases hij : i ≤ j
    · simpa only [V', ite_eq_left hij] using hV.tangentialDerivative i hij l hl p hp
    · simpa only [V', ite_eq_right hij] using hW.tangentialDerivative 1 le_rfl l hl p hp

omit [CompleteSpace E] in
/-- Arbitrarily high mixed normal regularity follows from an initial
finite rectangular jet and one valid inverse-kernel construction at
each available order. In the manuscript `L=3`. The induction constructs
the higher derivative; it asks only that the kernel source and its
derivatives be available from the current jet. -/
theorem bootstrap_all_normal_mixed_jets
    {Y : ℝ × ℝ → E} {normal tangent : Set ℝ} {j0 L : ℕ}
    (hNormal : IsOpen normal) (hTangent : IsOpen tangent)
    (hInit : ∃ V, RectangularJet Y normal tangent j0 L V)
    (hProduce : ∀ j ≥ j0, ∀ V, RectangularJet Y normal tangent j L V →
      ∃ data : BootstrappingIntegral (E := E) normal tangent L,
        ∀ l ≤ L, EqOn (V j l) (data.integrated 0 l) (normal ×ˢ tangent)) :
    ∀ j ≥ j0, ∃ V, RectangularJet Y normal tangent j L V := by
  intro j hj
  induction j, hj using Nat.le_induction with
  | base => exact hInit
  | succ j hj ih =>
    obtain ⟨V, hV⟩ := ih
    obtain ⟨data, hRep⟩ := hProduce j hj V hV
    have h := integrated_rectangular_jet hNormal hTangent data.rate_pos
      data.timeContinuous data.spaceContinuous data.exponentialBound
      data.normalDerivative data.tangentialDerivative
    have hW : RectangularJet (data.integrated 0 0) normal tangent 1 L data.integrated :=
      ⟨fun _ _ => rfl, h.1, h.2.1, h.2.2⟩
    exact extend_rectangular_jet hNormal hV hW hRep

/-- The logarithm of the normal contraction coefficient, written in
terms of the scalar backward center flow. -/
noncomputable def logNormalContraction (a : ℝ) (df : ℝ → ℝ) (phi : ℝ → ℝ → ℝ)
    (u t : ℝ) : ℝ := ∫ v in 0..u, df (phi v t) - a

/-- Finite tangential derivatives of the logarithm can be passed into
the time integral. The coefficient is the actual composition with
the scalar flow, evaluated at each time slice. -/
theorem log_normal_contraction_derivatives
    {a left right u : ℝ} {df : ℝ → ℝ} {phi : ℝ → ℝ → ℝ} {N : ℕ}
    (hu : 0 ≤ u)
    (hf : ∀ v ∈ Icc 0 u, ContDiff ℝ (N : ℕ) (fun t => df (phi v t) - a))
    (hCont : ∀ i ≤ N, ContinuousOn
      (fun p : ℝ × ℝ => iteratedDeriv i (fun t => df (phi p.2 t) - a) p.1)
      (Icc left right ×ˢ Icc 0 u)) :
    ∀ i ≤ N, ∀ t ∈ Ioo left right,
      iteratedDeriv i (logNormalContraction a df phi u) t =
        ∫ v in 0..u, iteratedDeriv i (fun z => df (phi v z) - a) t := by
  let J := fun i t v => iteratedDeriv i (fun z => df (phi v z) - a) t
  have hC : ∀ i ≤ N, ContinuousOn (uncurry (J i)) (Icc left right ×ˢ Icc 0 u) := hCont
  have hD : ∀ i < N, ∀ v ∈ Icc 0 u, ∀ t ∈ Ioo left right,
      HasDerivAt (fun z => J i z v) (J (i + 1) t v) t := by
    intro i hi v hv t _
    have hlt : (i : WithTop ENat) < (N : WithTop ENat) := by exact_mod_cast hi
    simpa only [J, iteratedDeriv_succ] using
      ((hf v hv).differentiable_iteratedDeriv i hlt t).hasDerivAt
  intro i hi t ht
  have hres := finite_time_iterated_deriv hu hC hD i hi ht
  have heq : (fun b => ∫ v in 0..u, df (phi v b) - a) = logNormalContraction a df phi u := by
    funext b; unfold logNormalContraction; rfl
  rw [← heq]
  exact hres

/-- Integrating a moving-coefficient derivative with growth
`C exp (D v)` introduces just the time factor `u`. This is used for
each of the positive derivatives of `log beta`. -/
theorem norm_time_integral_le_exponential
    {g : ℝ → ℝ} {u C D : ℝ} (hu : 0 ≤ u) (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hBound : ∀ v ∈ Icc 0 u, ‖g v‖ ≤ C * Real.exp (D * v)) :
    ‖∫ v in 0..u, g v‖ ≤ C * u * Real.exp (D * u) := by
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (f := g) (a := 0) (b := u)
    (C := C * Real.exp (D * u)) (fun v hv => by
      rw [uIoc_of_le hu] at hv
      exact (hBound v (Ioc_subset_Icc_self hv)).trans
        (mul_le_mul_of_nonneg_left
          (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hv.2 hD)) hC))
  simpa only [sub_zero, abs_of_nonneg hu, mul_assoc, mul_comm u] using h

/-- Positive tangential derivatives of the integrated logarithm are
bounded by a constant times `u exp(i ε u)`. The moving-coefficient
bound is for the derivative appearing in the exact integral. -/
theorem log_normal_contraction_derivative_bound
    {a left right u ε C : ℝ} {df : ℝ → ℝ} {phi : ℝ → ℝ → ℝ} {N i : ℕ}
    {t : ℝ} (hu : 0 ≤ u) (hε : 0 ≤ ε) (hC : 0 ≤ C)
    (hi : i ≤ N) (ht : t ∈ Ioo left right)
    (hf : ∀ v ∈ Icc 0 u, ContDiff ℝ (N : ℕ) (fun t => df (phi v t) - a))
    (hCont : ∀ k ≤ N, ContinuousOn
      (fun p : ℝ × ℝ => iteratedDeriv k (fun t => df (phi p.2 t) - a) p.1)
      (Icc left right ×ˢ Icc 0 u))
    (hBound : ∀ v ∈ Icc 0 u,
      ‖iteratedDeriv i (fun z => df (phi v z) - a) t‖ ≤ C * Real.exp ((i : ℝ) * ε * v)) :
    ‖iteratedDeriv i (logNormalContraction a df phi u) t‖ ≤
      C * u * Real.exp ((i : ℝ) * ε * u) := by
  rw [log_normal_contraction_derivatives hu hf hCont i hi t ht]
  exact norm_time_integral_le_exponential hu hC (by positivity) hBound

/-- Exact factorial bound for up to `n` derivatives of `beta^j`. For
`n=3` this gives the factor `(1+j*u)^3`; it also applies at order four.
The assumptions are the bounds on the positive derivatives of the
logarithm that are supplied by the time integral. -/
theorem normal_contraction_power_derivative_bound
    {L : ℝ → ℝ} {u A ε b : ℝ} (j n : ℕ)
    (hu : 0 ≤ u) (hA : 1 ≤ A)
    (hL : ContDiff ℝ (n : ℕ) L)
    (hBound : ∀ i, 1 ≤ i → i ≤ n →
      ‖iteratedDeriv i L b‖ ≤ A * u * Real.exp ((i : ℝ) * ε * u)) :
    ‖iteratedDeriv n (fun t => Real.exp (L t) ^ j) b‖ ≤
      (n.factorial : ℝ) * Real.exp ((j : ℝ) * L b) * A ^ n *
      (1 + (j : ℝ) * u) ^ n * Real.exp ((n : ℝ) * ε * u) := by
  let scale := A * (1 + (j : ℝ) * u)
  have hscale : 1 ≤ scale := by
    have hju : 0 ≤ (j : ℝ) * u := by positivity
    calc
      1 = 1 * 1 := by norm_num
      _ ≤ A * (1 + (j : ℝ) * u) := mul_le_mul hA (by linarith) zero_le_one (by positivity)
  have hexp : (fun t => Real.exp (L t) ^ j) = Real.exp ∘ (fun t => (j : ℝ) * L t) := by
    funext t
    exact (Real.exp_natCast_mul j (L t)).symm
  have hP : ∀ i, 1 ≤ i → i ≤ n →
      ‖iteratedFDeriv ℝ i (fun t => (j : ℝ) * L t) b‖ ≤
        scale ^ i * Real.exp ((i : ℝ) * ε * u) := by
    intro i hi hin
    rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, iteratedDeriv_const_mul_field,
      norm_mul, Real.norm_natCast]
    have hA' : 0 ≤ A := zero_le_one.trans hA
    have hscalePow : scale ≤ scale ^ i := by
      simpa using pow_le_pow_right₀ hscale hi
    calc
      _ ≤ (j : ℝ) * (A * u * Real.exp ((i : ℝ) * ε * u)) :=
        mul_le_mul_of_nonneg_left (hBound i hi hin) (by positivity)
      _ = (A * ((j : ℝ) * u)) * Real.exp ((i : ℝ) * ε * u) := by ring
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
        exact (mul_le_mul_of_nonneg_left (by linarith) hA').trans hscalePow
  have hG : ∀ i ≤ n, ‖iteratedFDeriv ℝ i Real.exp ((j : ℝ) * L b)‖ ≤
      Real.exp ((j : ℝ) * L b) := by
    intro i _
    rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv]
    have eq : iteratedDeriv i Real.exp = Real.exp := by
      simpa only [one_mul, one_pow] using (iteratedDeriv_exp_const_mul i 1)
    rw [eq, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  have h := iterated_composition_exponential_bound (u := u) (D := ε) n
    (Real.contDiff_exp : ContDiff ℝ (n : ℕ) Real.exp) (contDiff_const.mul hL) hG hP
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, ← hexp] at h
  dsimp only [scale] at h
  rw [mul_pow] at h
  simpa only [mul_assoc] using h

omit [CompleteSpace E] in
/-- A Grönwall bound with no fixed additive growth rate. This is useful
when the first derivative of the scalar center vector field is small. -/
theorem norm_le_exp_of_small_derivative_bound
    {f f' : ℝ → E} {M D C A : ℝ}
    (hM : 0 < M) (hD : 0 ≤ D) (hC : 0 ≤ C) (hA : 0 ≤ A)
    (hInit : ‖f 0‖ ≤ A)
    (hContinuous : ContinuousOn f (Ici 0))
    (hDiff : ∀ u ≥ 0, HasDerivWithinAt f (f' u) (Ici 0) u)
    (hBound : ∀ u ≥ 0, ‖f' u‖ ≤ M * ‖f u‖ + C * Real.exp (D * u)) :
    ∀ u ≥ 0, ‖f u‖ ≤ (A + C / M) * Real.exp ((M + D) * u) := by
  intro u hu
  have hc : ContinuousOn f (Icc (0 : ℝ) u) := hContinuous.mono Icc_subset_Ici_self
  have hdc : ∀ t ∈ Ico (0 : ℝ) u, HasDerivWithinAt f (f' t) (Ici t) t :=
    fun t ht => (hDiff t ht.1).mono (Ici_subset_Ici.mpr ht.1)
  have hBound' : ∀ t ∈ Ico (0 : ℝ) u, ‖f' t‖ ≤ M * ‖f t‖ + C * Real.exp (D * u) := by
    intro t ht
    have hExp : Real.exp (D * t) ≤ Real.exp (D * u) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.2.le hD)
    exact (hBound t ht.1).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hExp hC))
  have hG := norm_le_gronwallBound_of_norm_deriv_right_le hc hdc hInit hBound'
    u ⟨hu, le_rfl⟩
  rw [sub_zero, gronwallBound_of_K_ne_0 hM.ne'] at hG
  have hFirst : A * Real.exp (M * u) ≤ A * Real.exp ((M + D) * u) :=
    mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith [mul_nonneg hD hu])) hA
  calc
    _ ≤ A * Real.exp (M * u) + C * Real.exp (D * u) / M * (Real.exp (M * u) - 1) := hG
    _ ≤ A * Real.exp ((M + D) * u) + C * Real.exp (D * u) / M * Real.exp (M * u) :=
      add_le_add hFirst (mul_le_mul_of_nonneg_left (sub_le_self _ zero_le_one) (by positivity))
    _ = _ := by
      rw [add_mul M D u, Real.exp_add (M * u) (D * u)]
      ring

private theorem sum_ordered_partition_sizes {n : ℕ} (c : OrderedFinpartition n) :
    ∑ i, c.partSize i = n := by
  simpa using c.sum_sigma_eq_sum (fun _ => (1 : ℕ))

private theorem ordered_partition_part_lt {n : ℕ} (c : OrderedFinpartition n)
    (h : 2 ≤ c.length) (i : Fin c.length) : c.partSize i < n := by
  letI : Nontrivial (Fin c.length) := Fin.nontrivial_iff_two_le.mpr h
  obtain ⟨j, hj⟩ := exists_ne i
  have hAdd : c.partSize i + c.partSize j ≤ ∑ k, c.partSize k := by
    rw [← Finset.sum_pair hj.symm]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => Nat.zero_le _)
  rw [sum_ordered_partition_sizes] at hAdd
  have hjpos := c.partSize_pos j
  omega

/-- Faà di Bruno with the true highest-order linear term removed.
The remainder is bounded only in terms of lower derivatives of the
inner scalar function. -/
theorem scalar_composition_remainder_bound
    {g p : ℝ → ℝ} {x A C : ℝ} {n : ℕ} (hn : 0 < n) (hA : 0 ≤ A) (hC : 0 ≤ C)
    (hg : ContDiffAt ℝ (n : ℕ) g (p x)) (hp : ContDiffAt ℝ (n : ℕ) p x)
    (hG : ∀ i, 2 ≤ i → i ≤ n → ‖iteratedDeriv i g (p x)‖ ≤ C)
    (hP : ∀ i, 1 ≤ i → i < n → ‖iteratedDeriv i p x‖ ≤ A ^ i) :
    ‖iteratedDeriv n (g ∘ p) x - deriv g (p x) * iteratedDeriv n p x‖ ≤
      (Fintype.card (OrderedFinpartition n) : ℝ) * C * A ^ n := by
  classical
  let m := deriv g (p x)
  let g0 := fun y => g y - m * y
  have hlin : ContDiff ℝ (n : ℕ) (fun y : ℝ => m * y) := by fun_prop
  have hg0 : ContDiffAt ℝ (n : ℕ) g0 (p x) := hg.sub hlin.contDiffAt
  have hzero : iteratedDeriv 1 g0 (p x) = 0 := by
    rw [show (1 : ℕ) = 0 + 1 from rfl, iteratedDeriv_succ]
    simp only [iteratedDeriv_zero]
    have hgd : HasDerivAt g m (p x) :=
      (hg.differentiableAt (by exact_mod_cast (Nat.ne_of_gt hn))).hasDerivAt
    have hmd : HasDerivAt (fun y : ℝ => m * y) m (p x) := by
      simpa using (hasDerivAt_id (p x)).const_mul m
    have hsub := (hgd.sub hmd).deriv
    change deriv (fun y => g y - m * y) (p x) = m - m at hsub
    simpa only [g0, sub_self] using hsub
  have hHigher (i : ℕ) (hi : 2 ≤ i) (hin : i ≤ n) :
      iteratedDeriv i g0 (p x) = iteratedDeriv i g (p x) := by
    have hle : (i : WithTop ENat) ≤ (n : WithTop ENat) := by exact_mod_cast hin
    change iteratedDeriv i (g - fun y : ℝ => m * y) (p x) = _
    rw [iteratedDeriv_sub (hg.of_le hle) ((hlin.of_le hle).contDiffAt),
      iteratedDeriv_const_mul_field, iteratedDeriv_fun_id,
      ite_eq_right (by omega), ite_eq_right (by omega), mul_zero, sub_zero]
  have hComp : (g0 ∘ p) = (g ∘ p) - (fun y => m * p y) := rfl
  have hCompIter : iteratedDeriv n (g0 ∘ p) x =
      iteratedDeriv n (g ∘ p) x - m * iteratedDeriv n p x := by
    rw [hComp, iteratedDeriv_sub (hg.comp x hp) (contDiffAt_const.mul hp),
      iteratedDeriv_const_mul_field]
  rw [← hCompIter, iteratedDeriv_scomp_eq_sum_orderedFinpartition hg0 hp le_rfl]
  apply (norm_sum_le _ _).trans
  rw [show (Fintype.card (OrderedFinpartition n) : ℝ) * C * A ^ n =
      ∑ c : OrderedFinpartition n, C * A ^ n by simp [mul_assoc] ]
  apply Finset.sum_le_sum
  intro c _
  have hlen1 : 1 ≤ c.length := c.length_pos hn
  rcases eq_or_lt_of_le hlen1 with h1 | h2
  · have hz : iteratedDeriv c.length g0 (p x) = 0 := by rw [← h1]; exact hzero
    rw [hz, smul_zero, norm_zero]
    positivity
  · have hlen : 2 ≤ c.length := h2
    have hprod : (∏ i, ‖iteratedDeriv (c.partSize i) p x‖) ≤ A ^ n := by
      calc
        _ ≤ ∏ i, A ^ c.partSize i := by
          gcongr with i
          exact hP (c.partSize i) (c.partSize_pos i) (ordered_partition_part_lt c hlen i)
        _ = _ := by rw [Finset.prod_pow_eq_pow_sum, sum_ordered_partition_sizes c]
    rw [norm_smul, norm_prod, hHigher c.length hlen c.length_le, mul_comm C]
    exact mul_le_mul hprod (hG c.length hlen c.length_le) (norm_nonneg _) (pow_nonneg hA _)

/-- Differentiate an actual scalar-flow identity in its initial
coordinate and then in elapsed time. The interval calculation avoids
assuming a commutation theorem for mixed derivatives. -/
theorem scalar_flow_variational_derivatives
    {g : ℝ → ℝ} {phi : ℝ → ℝ → ℝ} {N : ℕ}
    (hg : ContDiff ℝ (N : ℕ) g)
    (hPhi : ∀ u ≥ 0, ContDiff ℝ (N : ℕ) (phi u))
    (hFlow : ∀ u b : ℝ, HasDerivAt (fun v => phi v b) (g (phi u b)) u)
    (hJets : ∀ j ≤ N, ContinuousOn
      (fun p : ℝ × ℝ => iteratedDeriv j (g ∘ phi p.2) p.1)
      (univ ×ˢ Ici (0 : ℝ))) :
    ∀ j ≤ N, ∀ b u, 0 ≤ u →
      HasDerivWithinAt (fun v => iteratedDeriv j (phi v) b)
        (iteratedDeriv j (g ∘ phi u) b) (Ici 0) u := by
  intro j hj b u hu
  have hChar (U : ℝ) (hU : 0 ≤ U) (x : ℝ) :
      phi U x = phi 0 x - ∫ v in 0..U, -(g (phi v x)) := by
    have hCont : Continuous (fun v => g (phi v x)) :=
      hg.continuous.comp (continuous_iff_continuousAt.mpr fun v => (hFlow v x).continuousAt)
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun v _ => hFlow v x) (hCont.intervalIntegrable 0 U)
    rw [intervalIntegral.integral_neg, h]
    ring
  have hIdentity (U : ℝ) (hU : 0 ≤ U) :
      iteratedDeriv j (phi U) b =
        iteratedDeriv j (phi 0) b + ∫ v in 0..U, iteratedDeriv j (g ∘ phi v) b := by
    let P := fun v x => -(g (phi v x))
    have hP : ∀ v ∈ Icc (0 : ℝ) U, ContDiff ℝ (N : ℕ) (P v) :=
      fun v hv => (hg.comp (hPhi v hv.1)).neg
    have hJ (i : ℕ) (hi : i ≤ N) : ContinuousOn
        (fun p : ℝ × ℝ => (1 : ℝ) ^ i • iteratedDeriv i (P p.2) (1 * p.1))
        (Icc (b-1) (b+1) ×ˢ Icc 0 U) := by
      have hm := (hJets i hi).mono
        (show Icc (b-1) (b+1) ×ˢ Icc 0 U ⊆ univ ×ˢ Ici (0 : ℝ) from
          fun _ hx => ⟨trivial, hx.2.1⟩)
      exact hm.neg.congr (fun p _ => by
        simp only [P, Pi.neg_apply, one_pow, one_mul, one_smul, iteratedDeriv_fun_neg, Function.comp_def])
    have hTransport : ∀ x ∈ Ioo (b-1) (b+1),
        phi U (1 * x) = phi 0 x - ∫ v in 0..U, P v (1 * x) := by
      intro x _
      simpa only [P, one_mul] using hChar U hU x
    have h := finite_time_commuted_characteristic (beta := fun _ => (1 : ℝ))
      hU (fun v hv => hPhi v hv.1) hP hJ hTransport j hj b
      ⟨by linarith, by linarith⟩
    simpa only [P, one_pow, one_mul, one_smul, iteratedDeriv_fun_neg,
      intervalIntegral.integral_neg, sub_neg_eq_add, Function.comp_def] using h
  let q := fun v => iteratedDeriv j (g ∘ phi v) b
  have hQ : ContinuousOn q (Ici 0) := by
    have hmap : Continuous (fun v : ℝ => (b, v)) := continuous_const.prodMk continuous_id
    exact (hJets j hj).comp' hmap.continuousOn (fun _ hv => ⟨trivial, hv⟩)
  let qExt := fun v => q (max 0 v)
  have hQExt : Continuous qExt := by
    have hmax : Continuous (fun v : ℝ => max 0 v) := by fun_prop
    exact hQ.comp_continuous hmax (fun v => show (0 : ℝ) ≤ max 0 v from le_max_left 0 v)
  have hEq (U : ℝ) (hU : U ∈ Ici (0 : ℝ)) :
      iteratedDeriv j (phi U) b = iteratedDeriv j (phi 0) b + ∫ v in 0..U, qExt v := by
    rw [hIdentity U hU]
    congr 1
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le hU]
    intro v hv
    change q v = q (max 0 v)
    rw [max_eq_right hv.1]
  have hd : HasDerivWithinAt
      (fun U => iteratedDeriv j (phi 0) b + ∫ v in 0..U, qExt v) (qExt u) (Ici 0) u :=
    ((hQExt.integral_hasStrictDerivAt 0 u).hasDerivAt.const_add
      (iteratedDeriv j (phi 0) b)).hasDerivWithinAt
  have hval : qExt u = q u := by dsimp [qExt]; rw [max_eq_right hu]
  rw [hval] at hd
  exact hd.congr (fun v hv => hEq v hv) (hEq u hu)

/-- Every fixed finite set of scalar center-flow derivatives has
exponential growth with rate proportional to the bound on `g'`.
The proof uses the exact differentiated ODE and the proved
Faà di Bruno remainder. The rate `i*n*ε` is sufficient for shrinking
the slow-center chart. -/
theorem scalar_flow_fixed_order_growth
    {g : ℝ → ℝ} {phi : ℝ → ℝ → ℝ} {N : ℕ} {b ε A0 C : ℝ}
    (hε : 0 < ε) (hA : 0 ≤ A0) (hC : 0 ≤ C)
    (hg : ContDiff ℝ (N : ℕ) g)
    (hPhi : ∀ u ≥ 0, ContDiff ℝ (N : ℕ) (phi u))
    (hFlow : ∀ u b : ℝ, HasDerivAt (fun v => phi v b) (g (phi u b)) u)
    (hJets : ∀ j ≤ N, ContinuousOn
      (fun p : ℝ × ℝ => iteratedDeriv j (g ∘ phi p.2) p.1)
      (univ ×ˢ Ici (0 : ℝ)))
    (hInit : ∀ j, 1 ≤ j → j ≤ N → ‖iteratedDeriv j (phi 0) b‖ ≤ A0)
    (hFast : ∀ u ≥ 0, ‖deriv g (phi u b)‖ ≤ ε)
    (hHigher : ∀ j, 2 ≤ j → j ≤ N → ∀ u ≥ 0,
      ‖iteratedDeriv j g (phi u b)‖ ≤ C) :
    ∀ n ≤ N, ∃ B ≥ 1, ∀ i, 1 ≤ i → i ≤ n → ∀ u ≥ 0,
      ‖iteratedDeriv i (phi u) b‖ ≤ (B * Real.exp ((n : ℝ) * ε * u)) ^ i := by
  have hVar := scalar_flow_variational_derivatives hg hPhi hFlow hJets
  intro n
  induction n with
  | zero => exact fun _ => ⟨1, le_rfl, fun i hi hi0 _ _ => by omega⟩
  | succ n ih =>
    intro hn
    obtain ⟨B, hB, hPrev⟩ := ih ((Nat.le_succ n).trans hn)
    let j := n + 1
    let R := (n : ℝ) * ε
    let D := (j : ℝ) * R
    let Q := (Fintype.card (OrderedFinpartition j) : ℝ) * C * B ^ j
    have hB0 : 0 ≤ B := zero_le_one.trans hB
    have hR : 0 ≤ R := by dsimp [R]; positivity
    have hD : 0 ≤ D := by dsimp [D]; positivity
    have hQ : 0 ≤ Q := by dsimp [Q]; positivity
    have hj : j ≤ N := hn
    have hjpos : 0 < j := Nat.succ_pos _
    have hle : (j : WithTop ENat) ≤ (N : WithTop ENat) := by exact_mod_cast hj
    have hVar' : ∀ u ≥ 0, HasDerivWithinAt (fun v => iteratedDeriv j (phi v) b)
        (iteratedDeriv j (g ∘ phi u) b) (Ici 0) u :=
      hVar j hj b
    have hJetCont : ContinuousOn (fun v => iteratedDeriv j (phi v) b) (Ici 0) :=
      fun u hu => (hVar' u hu).continuousWithinAt
    have hDerBound (u : ℝ) (hu : 0 ≤ u) :
        ‖iteratedDeriv j (g ∘ phi u) b‖ ≤
          ε * ‖iteratedDeriv j (phi u) b‖ + Q * Real.exp (D * u) := by
      have hRem := scalar_composition_remainder_bound hjpos
        (show 0 ≤ B * Real.exp (R * u) by positivity) hC
        ((hg.of_le hle).contDiffAt) (((hPhi u hu).of_le hle).contDiffAt)
        (fun i hi hij => hHigher i hi (hij.trans hj) u hu)
        (fun i hi hij => hPrev i hi (Nat.lt_succ_iff.mp hij) u hu)
      have he : (Fintype.card (OrderedFinpartition j) : ℝ) * C *
          (B * Real.exp (R * u)) ^ j = Q * Real.exp (D * u) := by
        rw [mul_pow, ← Real.exp_natCast_mul, mul_assoc (j : ℝ)]
        dsimp [Q, D]
        ring
      rw [he] at hRem
      let x := iteratedDeriv j (g ∘ phi u) b
      let y := deriv g (phi u b) * iteratedDeriv j (phi u) b
      calc
        ‖x‖ = ‖y + (x - y)‖ := by congr 1; ring
        _ ≤ ‖y‖ + ‖x - y‖ := norm_add_le _ _
        _ ≤ _ := add_le_add
          (by dsimp [y]; rw [abs_mul]; exact mul_le_mul_of_nonneg_right (hFast u hu) (abs_nonneg _))
          hRem
    have hGrow := norm_le_exp_of_small_derivative_bound hε hD hQ hA
      (hInit j hjpos hj) hJetCont hVar' hDerBound
    set B' := max B (A0 + Q / ε) with hB'def
    have hB' : 1 ≤ B' := hB.trans (le_max_left _ _)
    refine ⟨B', hB', ?_⟩
    intro i hi hij u hu
    rcases lt_or_eq_of_le hij with hlt | heq
    · have hE : Real.exp (R * u) ≤ Real.exp ((j : ℝ) * ε * u) := by
        apply Real.exp_le_exp.mpr
        dsimp [R, j]
        push_cast
        nlinarith [mul_nonneg hε.le hu]
      exact (hPrev i hi (Nat.lt_succ_iff.mp hlt) u hu).trans
        (pow_le_pow_left₀ (by positivity)
          (mul_le_mul (le_max_left _ _) hE (Real.exp_pos _).le (zero_le_one.trans hB')) _)
    · subst i
      have hBase : A0 + Q / ε ≤ B' ^ j := by
        have hstep : A0 + Q / ε ≤ B' := le_max_right _ _
        have hpow : B' ≤ B' ^ j := by
          simpa only [pow_one] using pow_le_pow_right₀ hB' (show 1 ≤ j from hjpos)
        exact hstep.trans hpow
      have hE : Real.exp ((ε + D) * u) ≤ Real.exp ((j : ℝ) * ((j : ℝ) * ε * u)) := by
        apply Real.exp_le_exp.mpr
        dsimp [D, R, j]
        push_cast
        have hnu : 0 ≤ (n : ℝ) * ε * u := by positivity
        nlinarith
      calc
        _ ≤ (A0 + Q / ε) * Real.exp ((ε + D) * u) := hGrow u hu
        _ ≤ B' ^ j * Real.exp ((j : ℝ) * ((j : ℝ) * ε * u)) :=
          mul_le_mul hBase hE (Real.exp_pos _).le (pow_nonneg (zero_le_one.trans hB') _)
        _ = _ := by rw [mul_pow, ← Real.exp_natCast_mul]

set_option backward.isDefEq.respectTransparency false in
omit [CompleteSpace E] in
private theorem contDiffAt_multilinear_evaluation
    {X Z : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {r : WithTop ENat} {x : X} {n : ℕ}
    {A : X → ContinuousMultilinearMap ℝ (fun _ : Fin n => E) Z}
    {v : X → Fin n → E}
    (hA : ContDiffAt ℝ r A x) (hv : ∀ i, ContDiffAt ℝ r (fun y => v y i) x) :
    ContDiffAt ℝ r (fun y => A y (v y)) x := by
  induction n with
  | zero =>
    let empty : Fin 0 → E := fun i => Fin.elim0 i
    have he (y : X) : v y = empty := Subsingleton.elim _ _
    have hcomp := (ContinuousMultilinearMap.apply ℝ (fun _ : Fin 0 => E) Z empty).contDiff.contDiffAt.comp x hA
    exact hcomp.congr_of_eventuallyEq (Eventually.of_forall fun y => by
      simp only [Function.comp_apply, ContinuousMultilinearMap.apply_apply, he])
  | succ n ih =>
    let curryEquiv := continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (n + 1) => E) Z
    let curl : ContinuousMultilinearMap ℝ (fun _ : Fin (n + 1) => E) Z →L[ℝ]
        (E →L[ℝ] ContinuousMultilinearMap ℝ (fun _ : Fin n => E) Z) :=
      curryEquiv.toContinuousLinearEquiv.toContinuousLinearMap
    have hBounded : IsBoundedLinearMap ℝ
        (fun M : ContinuousMultilinearMap ℝ (fun _ : Fin (n + 1) => E) Z => curl M) := by
      refine ⟨⟨fun u v => curl.map_add u v, fun c u => curl.map_smul c u⟩, 1, zero_lt_one, ?_⟩
      intro M
      rw [one_mul]
      exact (curryEquiv.norm_map M).le
    have hC : ContDiffAt ℝ r (fun y => curl (A y)) x := hBounded.contDiff.contDiffAt.comp x hA
    have hLeft : ContDiffAt ℝ r (fun y => curl (A y) (v y 0)) x := hC.clm_apply (hv 0)
    have hTail := ih hLeft (fun i => hv i.succ)
    have he (y : X) : Fin.cons (v y 0) (fun i : Fin n => v y i.succ) = v y :=
      Fin.cons_self_tail _
    simpa only [curl, curryEquiv, ContinuousLinearEquiv.coe_coe, LinearIsometryEquiv.coe_toContinuousLinearEquiv,
      continuousMultilinearCurryLeftEquiv_apply, he] using hTail

omit [CompleteSpace E] in
private theorem higher_fderiv_linear_zero
    {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (L : E →L[ℝ] Z) {i : ℕ} (hi : 2 ≤ i) (y : E) :
    iteratedFDeriv ℝ i (fun z => L z) y = 0 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hi
  have he : (fun z : E => fderiv ℝ (fun w => L w) z) = fun _ => L := by
    funext z
    exact L.hasFDerivAt.fderiv
  rw [show 2 + k = (1 + k) + 1 by omega, iteratedFDeriv_succ_eq_comp_right, he,
    iteratedFDeriv_const_of_ne (by omega : 1 + k ≠ 0)]
  exact (continuousMultilinearCurryRightEquiv' ℝ (1 + k) E Z).symm.map_zero

/-- The nonlinear remainder obtained by retaining the proper
partitions in the vector-valued Faà di Bruno identity. -/
noncomputable def properPartVariation
    {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (B : E → Z) (n : ℕ) (Y : ℝ → E) (b : ℝ) : Z :=
  ∑ c : OrderedFinpartition n, if 2 ≤ c.length then
    iteratedFDeriv ℝ c.length B (Y b) (fun i => iteratedDeriv (c.partSize i) Y b)
    else 0

omit [CompleteSpace E] in
/-- The exact normal derivative is the physical Jacobian applied to
the highest normal jet plus the proper-part remainder. -/
theorem nonlinear_normal_derivative
    {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {B : E → Z} {Y : ℝ → E} {b : ℝ} {n : ℕ} (hn : 0 < n)
    (hB : ContDiffAt ℝ (n : ℕ) B (Y b)) (hY : ContDiffAt ℝ (n : ℕ) Y b) :
    iteratedDeriv n (B ∘ Y) b =
      fderiv ℝ B (Y b) (iteratedDeriv n Y b) + properPartVariation B n Y b := by
  classical
  let L := fderiv ℝ B (Y b)
  let B0 := B - fun z => L z
  have hB0 : ContDiffAt ℝ (n : ℕ) B0 (Y b) := hB.sub L.contDiff.contDiffAt
  have hFirst : fderiv ℝ B0 (Y b) = 0 := by
    have hn' : (n : WithTop ENat) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hn)
    simpa only [B0, L, sub_self] using
      ((hB.differentiableAt hn').hasFDerivAt.sub L.hasFDerivAt).fderiv
  have hHigh (i : ℕ) (hi : 2 ≤ i) (hin : i ≤ n) :
      iteratedFDeriv ℝ i B0 (Y b) = iteratedFDeriv ℝ i B (Y b) := by
    have hle : (i : WithTop ENat) ≤ (n : WithTop ENat) := by exact_mod_cast hin
    change iteratedFDeriv ℝ i (B - fun z => L z) (Y b) = _
    rw [iteratedFDeriv_sub_apply (hB.of_le hle) L.contDiff.contDiffAt,
      higher_fderiv_linear_zero L hi, sub_zero]
  have hSum : iteratedDeriv n (B0 ∘ Y) b = properPartVariation B n Y b := by
    rw [iteratedDeriv_vcomp_eq_sum_orderedFinpartition hB0 hY le_rfl, properPartVariation]
    apply Finset.sum_congr rfl
    intro c _
    by_cases h : 2 ≤ c.length
    · rw [ite_eq_left h, hHigh c.length h c.length_le]
    · have hLen : c.length = 1 := by have hpos := c.length_pos hn; omega
      rw [ite_eq_right h]
      have hzero : iteratedFDeriv ℝ c.length B0 (Y b) = 0 := by
        rw [hLen]
        ext v
        rw [iteratedFDeriv_one_apply, hFirst]
        rfl
      rw [hzero]
      rfl
  have hCLM : iteratedDeriv n (fun x => L (Y x)) b = L (iteratedDeriv n Y b) := by
    simp only [iteratedDeriv_eq_iteratedFDeriv]
    change iteratedFDeriv ℝ n ((L : E → Z) ∘ Y) b _ = _
    rw [L.iteratedFDeriv_comp_left hY le_rfl]
    rfl
  have hFun : (B0 ∘ Y) = (B ∘ Y) - fun x => L (Y x) := rfl
  have hSub : iteratedDeriv n ((B ∘ Y) - fun x => L (Y x)) b =
      iteratedDeriv n (B ∘ Y) b - iteratedDeriv n (fun x => L (Y x)) b :=
    iteratedDeriv_sub (hB.comp b hY) (L.contDiff.contDiffAt.comp b hY)
  rw [hFun, hSub, hCLM] at hSum
  change iteratedDeriv n (B ∘ Y) b = L (iteratedDeriv n Y b) + properPartVariation B n Y b
  calc
    _ = L (iteratedDeriv n Y b) + (iteratedDeriv n (B ∘ Y) b - L (iteratedDeriv n Y b)) := by abel
    _ = _ := by rw [hSum]

omit [CompleteSpace E] in
/-- The proper-part remainder is continuously differentiable in the
normal coordinate with only the available order-`n` jet of the chart.
The highest `(n+1)`st chart derivative is not an input. -/
theorem proper_part_variation_contDiff
    {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {B : E → Z} {Y : ℝ → E} {n : ℕ}
    (hB : ContDiff ℝ ((n + 1 : ℕ) : WithTop ENat) B)
    (hY : ContDiff ℝ (n : ℕ) Y) :
    ContDiff ℝ 1 (properPartVariation B n Y) := by
  apply contDiff_iff_contDiffAt.mpr
  intro b
  unfold properPartVariation
  apply ContDiffAt.sum
  intro c _
  by_cases h : 2 ≤ c.length
  · simp only [ite_eq_left h]
    have hn1 : 1 ≤ n := by linarith [c.length_le]
    have hY1 : ContDiffAt ℝ 1 Y b := hY.contDiffAt.of_le (by exact_mod_cast hn1)
    have hOuter : ContDiffAt ℝ 1 (fun x => iteratedFDeriv ℝ c.length B (Y x)) b :=
      (hB.iteratedFDeriv_right
        (show (1 : WithTop ENat) + c.length ≤ ((n + 1 : ℕ) : WithTop ENat) by
          exact_mod_cast (show 1 + c.length ≤ n + 1 by linarith [c.length_le]))).contDiffAt.comp b hY1
    apply contDiffAt_multilinear_evaluation hOuter
    intro i
    have hlt := ordered_partition_part_lt c h i
    have hI := hY.iteratedFDeriv_right
      (show (1 : WithTop ENat) + c.partSize i ≤ (n : WithTop ENat) by
        exact_mod_cast (show 1 + c.partSize i ≤ n by omega))
    exact ((ContinuousMultilinearMap.apply ℝ (fun _ : Fin (c.partSize i) => ℝ) E
        (fun _ => (1 : ℝ))).contDiff.comp hI).contDiffAt.congr_of_eventuallyEq (Eventually.of_forall fun _ => by
          simp only [Function.comp_apply, ContinuousMultilinearMap.apply_apply, iteratedDeriv_eq_iteratedFDeriv])
  · simpa only [ite_eq_right h] using (contDiffAt_const : ContDiffAt ℝ 1 (fun _ : ℝ => (0 : Z)) b)

omit [CompleteSpace E] in
/-- The exact forced normal equation has the same top linear term.
All of the forcing derivative is part of the inhomogeneity. -/
theorem nonlinear_normal_derivative_with_forcing
    {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {B : E → Z} {Y : ℝ → E} {F : ℝ → Z} {b : ℝ} {n : ℕ} (hn : 0 < n)
    (hB : ContDiffAt ℝ (n : ℕ) B (Y b)) (hY : ContDiffAt ℝ (n : ℕ) Y b)
    (hF : ContDiffAt ℝ (n : ℕ) F b) :
    iteratedDeriv n ((B ∘ Y) + F) b =
      fderiv ℝ B (Y b) (iteratedDeriv n Y b) +
      (properPartVariation B n Y b + iteratedDeriv n F b) := by
  rw [iteratedDeriv_add (hB.comp b hY) hF, nonlinear_normal_derivative hn hB hY, add_assoc]

omit [CompleteSpace E] in
/-- Normal differentiability of the exact inhomogeneity uses the
`n`th derivative of the chart and the `(n+1)`st derivative of the
prescribed forcing. -/
theorem proper_part_source_with_forcing_contDiff
    {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {B : E → Z} {Y : ℝ → E} {F : ℝ → Z} {n : ℕ}
    (hB : ContDiff ℝ ((n + 1 : ℕ) : WithTop ENat) B)
    (hY : ContDiff ℝ (n : ℕ) Y) (hF : ContDiff ℝ ((n + 1 : ℕ) : WithTop ENat) F) :
    ContDiff ℝ 1 (properPartVariation B n Y + iteratedDeriv n F) := by
  apply (proper_part_variation_contDiff hB hY).add
  have hR := hF.iteratedFDeriv_right
    (show (1 : WithTop ENat) + n ≤ ((n + 1 : ℕ) : WithTop ENat) by
      exact_mod_cast (show 1 + n ≤ n + 1 by omega))
  have hEqFun : iteratedDeriv n F =
      (ContinuousMultilinearMap.apply ℝ (fun _ : Fin n => ℝ) Z (fun _ => (1 : ℝ))) ∘
        iteratedFDeriv ℝ n F := by
    funext y
    simp only [Function.comp_apply, ContinuousMultilinearMap.apply_apply, iteratedDeriv_eq_iteratedFDeriv]
  rw [hEqFun]
  exact (ContinuousMultilinearMap.apply ℝ (fun _ : Fin n => ℝ) Z
      (fun _ => (1 : ℝ))).contDiff.comp hR

/-- FTC for the time integral of the commuted characteristic. Only a
right derivative is needed at initial time. -/
theorem right_deriv_of_characteristic_integral
    {W Q : ℝ → E}
    (hCont : ContinuousOn Q (Ici (0 : ℝ)))
    (hEq : ∀ u ≥ 0, W u = W 0 - ∫ v in 0..u, Q v) :
    ∀ u ≥ 0, HasDerivWithinAt W (-Q u) (Ici 0) u := by
  intro u hu
  let Qext := fun v => Q (max 0 v)
  have hmax : Continuous (fun v : ℝ => max 0 v) := by fun_prop
  have hExt : Continuous Qext :=
    hCont.comp_continuous hmax (fun v => show (0 : ℝ) ≤ max 0 v from le_max_left 0 v)
  have hExt_eq (v : ℝ) (hv : 0 ≤ v) : Qext v = Q v := by simp [Qext, max_eq_right hv]
  have hRep (v : ℝ) (hv : 0 ≤ v) : W v = W 0 - ∫ w in 0..v, Qext w := by
    rw [hEq v hv]
    congr 1
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le hv]
    exact fun w hw => (hExt_eq w hw.1).symm
  have hD : HasDerivWithinAt (fun v => W 0 - ∫ w in 0..v, Qext w) (-Q u) (Ici 0) u := by
    exact (((hasDerivAt_const u (W 0)).sub (hExt.integral_hasStrictDerivAt 0 u).hasDerivAt).hasDerivWithinAt).congr_deriv (by
      simp only [hExt_eq u hu, zero_sub])
  exact hD.congr (fun v hv => hRep v hv) (hRep u hu)

omit [CompleteSpace E] in
private theorem inverse_variation_hasDerivWithinAt
    {K C : ℝ → E →L[ℝ] E} {W Q : ℝ → E} {u : ℝ} {s : Set ℝ}
    (hK : HasDerivWithinAt K ((K u).comp (C u)) s u)
    (hW : HasDerivWithinAt W (-C u (W u) - Q u) s u) :
    HasDerivWithinAt (fun v => K v (W v)) (-K u (Q u)) s u := by
  apply (hK.clm_apply hW).congr_deriv
  simp only [ContinuousLinearMap.comp_apply, map_sub, map_neg]
  abel

/-- Variation of constants needs just right continuity at zero. This
version combines directly with the finite characteristic identity. -/
theorem infinite_inverse_variation_right
    {K C : ℝ → E →L[ℝ] E} {W Q : ℝ → E}
    (hK : ∀ u ≥ 0, HasDerivWithinAt K ((K u).comp (C u)) (Ici 0) u)
    (hW : ∀ u ≥ 0, HasDerivWithinAt W (-C u (W u) - Q u) (Ici 0) u)
    (hQ : IntegrableOn (fun u => K u (Q u)) (Ioi 0))
    (hK0 : K 0 = ContinuousLinearMap.id ℝ E)
    (hLim : Tendsto (fun u => K u (W u)) atTop (𝓝 0)) :
    W 0 = ∫ u in Ioi (0 : ℝ), K u (Q u) := by
  have hD (u : ℝ) (hu : 0 ≤ u) :=
    inverse_variation_hasDerivWithinAt (hK u hu) (hW u hu)
  have h := integral_Ioi_of_hasDerivAt_of_tendsto (hD 0 le_rfl).continuousWithinAt
    (fun u hu => (hD u hu.le).hasDerivAt (Ici_mem_nhds hu)) hQ.neg hLim
  rw [integral_neg, zero_sub, hK0, ContinuousLinearMap.id_apply] at h
  exact (neg_injective h).symm

/-- The actual inverse-weighted source representation for a finite
normal order of the nonlinear characteristic. The supplied exact
characteristic is the transport identity at order zero. The theorem
derives its commutation, the proper-part inhomogeneity and the
infinite-time representation. The inverse variational equation,
integrability and its decaying boundary term remain explicit inputs. -/
theorem nonlinear_normal_inverse_representation
    {B : E → E} {Y F : ℝ → ℝ → E} {beta : ℝ → ℝ}
    {K : ℝ → E →L[ℝ] E} {b left right : ℝ} {n : ℕ}
    (hn : 0 < n) (hb : b ∈ Ioo left right) (hBeta0 : beta 0 = 1)
    (hB : ContDiff ℝ (n : ℕ) B)
    (hY : ∀ u ≥ 0, ContDiff ℝ (n : ℕ) (Y u))
    (hF : ∀ u ≥ 0, ContDiff ℝ (n : ℕ) (F u)) :
    let P := fun u => (B ∘ Y u) + F u
    let jet := fun i x u => beta u ^ i • iteratedDeriv i (P u) (beta u * x)
    let X := fun u => beta u ^ n • iteratedDeriv n (Y u) (beta u * b)
    let C := fun u => fderiv ℝ B (Y u (beta u * b))
    let Q := fun u => beta u ^ n •
      (properPartVariation B n (Y u) (beta u * b) + iteratedDeriv n (F u) (beta u * b))
    (∀ U ≥ 0, ∀ x ∈ Ioo left right,
      Y U (beta U * x) = Y 0 x - ∫ u in 0..U, P u (beta u * x)) →
    (∀ U ≥ 0, ∀ i ≤ n, ContinuousOn (uncurry (jet i)) (Icc left right ×ˢ Icc 0 U)) →
    (ContinuousOn (jet n b) (Ici 0)) →
    (∀ u ≥ 0, HasDerivWithinAt K ((K u).comp (C u)) (Ici 0) u) →
    (K 0 = ContinuousLinearMap.id ℝ E) →
    IntegrableOn (fun u => K u (Q u)) (Ioi 0) →
    Tendsto (fun u => K u (X u)) atTop (𝓝 0) →
    iteratedDeriv n (Y 0) b = ∫ u in Ioi (0 : ℝ), K u (Q u) := by
  intro P jet X C Q hChar hCont hTime hK hK0 hInt hLim
  have hP (u : ℝ) (hu : 0 ≤ u) : ContDiff ℝ (n : ℕ) (P u) :=
    (hB.comp (hY u hu)).add (hF u hu)
  have hX0 : X 0 = iteratedDeriv n (Y 0) b := by simp [X, hBeta0]
  have hXEq (U : ℝ) (hU : 0 ≤ U) : X U = X 0 - ∫ u in 0..U, jet n b u := by
    rw [hX0]
    exact finite_time_commuted_characteristic hU (fun u hu => hY u hu.1)
      (fun u hu => hP u hu.1) (hCont U hU) (hChar U hU) n le_rfl b hb
  have hSplit (u : ℝ) (hu : 0 ≤ u) : jet n b u = C u (X u) + Q u := by
    have hp := nonlinear_normal_derivative_with_forcing hn
      (b := beta u * b) (hB.contDiffAt) ((hY u hu).contDiffAt) ((hF u hu).contDiffAt)
    change beta u ^ n • iteratedDeriv n ((B ∘ Y u) + F u) (beta u * b) = _
    rw [hp, smul_add]
    simp only [C, X, Q, map_smul]
  have hVar (u : ℝ) (hu : 0 ≤ u) :
      HasDerivWithinAt X (-C u (X u) - Q u) (Ici 0) u := by
    apply (right_deriv_of_characteristic_integral hTime hXEq u hu).congr_deriv
    rw [hSplit u hu, neg_add, sub_eq_add_neg]
  rw [← hX0]
  exact infinite_inverse_variation_right hK hVar hInt hK0 hLim

end EulerNonexistence.CharacteristicBootstrap
