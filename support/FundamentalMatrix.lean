import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.ODE.PicardLindelof

open Filter Function Set Topology Metric MeasureTheory
open scoped NNReal

namespace EulerNonexistence.FundamentalMatrix

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]

private theorem linear_ode_short_interval
    {A : ℝ → X →L[ℝ] X} {M s t : ℝ}
    (hM : 0 < M) (hs : 0 ≤ s) (hst : s ≤ t)
    (hA : ContinuousOn A (Ici 0)) (hBound : ∀ u ≥ 0, ‖A u‖ ≤ M)
    (hStep : t - s ≤ 1 / (2 * M)) (x : X) :
    ∃ y : ℝ → X, y s = x ∧
      ∀ u ∈ Icc s t, HasDerivWithinAt y (A u (y u)) (Icc s t) u := by
  let m : ℝ≥0 := ⟨M, hM.le⟩
  let r : ℝ≥0 := ‖x‖₊ + 1
  let L : ℝ≥0 := 2 * m * r
  let s0 : Icc s t := ⟨s, ⟨le_rfl, hst⟩⟩
  refine IsPicardLindelof.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
    (t₀ := s0) (x₀ := x) (a := r) (L := L) (K := m) ?_
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro u hu
    apply LipschitzWith.lipschitzOnWith
    apply (A u).lipschitzWith.weaken _
    exact_mod_cast hBound u (hs.trans hu.1)
  · intro y _
    exact (ContinuousLinearMap.apply ℝ X y).continuous.comp_continuousOn
      (hA.mono (fun _ hu => hs.trans hu.1))
  · intro u hu y hy
    have hd : ‖y - x‖ ≤ (r : ℝ) := by simpa [Metric.mem_closedBall, dist_eq_norm] using hy
    have hx : ‖x‖ ≤ (r : ℝ) := by simp [r]
    have hy' : ‖y‖ ≤ 2 * (r : ℝ) := by
      calc
        ‖y‖ = ‖y - x + x‖ := by rw [sub_add_cancel]
        _ ≤ ‖y - x‖ + ‖x‖ := norm_add_le _ _
        _ ≤ _ := by linarith
    calc
      _ ≤ ‖A u‖ * ‖y‖ := (A u).le_opNorm _
      _ ≤ M * (2 * (r : ℝ)) :=
        mul_le_mul (hBound u (hs.trans hu.1)) hy' (norm_nonneg _) hM.le
      _ = L := by
        simp only [L, m, NNReal.coe_mul, NNReal.coe_mk]
        change M * (2 * (r : ℝ)) = 2 * M * (r : ℝ)
        ring
  · simp only [NNReal.coe_zero, sub_zero]
    change (L : ℝ) * max (t - s) (s - s) ≤ (r : ℝ)
    rw [sub_self, max_eq_left (sub_nonneg.mpr hst)]
    have he : (2 * M) * (t - s) ≤ 1 := by
      rw [mul_comm]
      exact (le_div_iff₀ (by positivity)).mp hStep
    change (2 * M * (r : ℝ)) * (t - s) ≤ (r : ℝ)
    calc
      _ = ((2 * M) * (t - s)) * (r : ℝ) := by ring
      _ ≤ 1 * (r : ℝ) := mul_le_mul_of_nonneg_right he r.2
      _ = _ := one_mul _

omit [CompleteSpace X] in
private theorem linear_ode_glue
    {A : ℝ → X →L[ℝ] X} {y z : ℝ → X} {a c b : ℝ}
    (hac : a ≤ c) (hcb : c ≤ b) (heq : y c = z c)
    (hy : ∀ t ∈ Icc a c, HasDerivWithinAt y (A t (y t)) (Icc a c) t)
    (hz : ∀ t ∈ Icc c b, HasDerivWithinAt z (A t (z t)) (Icc c b) t) :
    let w := fun t => if t ≤ c then y t else z t
    EqOn w y (Icc a c) ∧
      ∀ t ∈ Icc a b, HasDerivWithinAt w (A t (w t)) (Icc a b) t := by
  intro w
  have hLeft : EqOn w y (Icc a c) := fun t ht => ite_eq_left ht.2
  have hRight : EqOn w z (Icc c b) := by
    intro t ht
    rcases ht.1.eq_or_lt with he | hlt
    · subst t
      simpa only [w, ite_eq_left le_rfl] using heq
    · exact ite_eq_right (not_le.mpr hlt)
  have hdLeft (t : ℝ) (ht : t ∈ Icc a c) :
      HasDerivWithinAt w (A t (w t)) (Icc a c) t := by
    rw [hLeft ht]
    exact (hy t ht).congr_of_mem (fun _ hx => hLeft hx) ht
  have hdRight (t : ℝ) (ht : t ∈ Icc c b) :
      HasDerivWithinAt w (A t (w t)) (Icc c b) t := by
    rw [hRight ht]
    exact (hz t ht).congr_of_mem (fun _ hx => hRight hx) ht
  refine ⟨hLeft, ?_⟩
  intro t ht
  rcases lt_trichotomy t c with hlt | he | hgt
  · have hLocal : Icc a c ∈ 𝓝[Icc a b] t := by
      have hlt' : Iio c ∈ 𝓝[Icc a b] t := mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hlt)
      filter_upwards [self_mem_nhdsWithin, hlt'] with q hq hq'
      exact ⟨hq.1, hq'.le⟩
    exact (hdLeft t ⟨ht.1, hlt.le⟩).mono_of_mem_nhdsWithin hLocal
  · subst t
    rw [← Icc_union_Icc_eq_Icc hac hcb]
    exact (hdLeft c ⟨hac, le_rfl⟩).union (hdRight c ⟨le_rfl, hcb⟩)
  · have hLocal : Icc c b ∈ 𝓝[Icc a b] t := by
      have hgt' : Ioi c ∈ 𝓝[Icc a b] t := mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hgt)
      filter_upwards [self_mem_nhdsWithin, hgt'] with q hq hq'
      exact ⟨hq'.le, hq.2⟩
    exact (hdRight t ⟨hgt.le, ht.2⟩).mono_of_mem_nhdsWithin hLocal

omit [CompleteSpace X] in
/-- Two solutions to the same bounded linear equation and initial value
agree on every common finite interval. -/
theorem linear_ode_agree_on_interval
    {A : ℝ → X →L[ℝ] X} {M a b : ℝ} {y z : ℝ → X}
    (hM : 0 ≤ M) (hBound : ∀ u ∈ Ico a b, ‖A u‖ ≤ M)
    (hy : ∀ u ∈ Icc a b, HasDerivWithinAt y (A u (y u)) (Icc a b) u)
    (hz : ∀ u ∈ Icc a b, HasDerivWithinAt z (A u (z u)) (Icc a b) u)
    (hInit : y a = z a) :
    EqOn y z (Icc a b) := by
  let m : ℝ≥0 := ⟨M, hM⟩
  have hLip : ∀ u ∈ Ico a b, LipschitzOnWith m (A u) univ := by
    intro u hu
    apply LipschitzWith.lipschitzOnWith
    apply (A u).lipschitzWith.weaken
    exact_mod_cast hBound u hu
  apply ODE_solution_unique_of_mem_Icc_right (v := fun u x => A u x) (s := fun _ => univ)
    hLip (fun u hu => (hy u hu).continuousWithinAt)
    _ (by simp) (fun u hu => (hz u hu).continuousWithinAt) _ (by simp) hInit
  · intro u hu
    exact (hy u (Ico_subset_Icc_self hu)).mono_of_mem_nhdsWithin
      (by
        filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hu.2)] with v hv hv'
        exact ⟨hu.1.trans hv, hv'.le⟩)
  · intro u hu
    exact (hz u (Ico_subset_Icc_self hu)).mono_of_mem_nhdsWithin
      (by
        filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hu.2)] with v hv hv'
        exact ⟨hu.1.trans hv, hv'.le⟩)

/-- A continuous uniformly bounded linear time-dependent vector field
has a solution on the entire nonnegative time axis. The proof stitches
uniform short Picard–Lindelöf intervals and uses uniqueness on overlaps. -/
theorem exists_linear_ode_on_halfline
    {A : ℝ → X →L[ℝ] X} {M : ℝ}
    (hM : 0 < M) (hA : ContinuousOn A (Ici 0))
    (hBound : ∀ u ≥ 0, ‖A u‖ ≤ M) (x : X) :
    ∃ y : ℝ → X, y 0 = x ∧
      ∀ u ≥ 0, HasDerivWithinAt y (A u (y u)) (Ici 0) u := by
  classical
  let δ := 1 / (2 * M)
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hFinite : ∀ n : ℕ, ∃ y : ℝ → X, y 0 = x ∧
      ∀ u ∈ Icc 0 ((n : ℝ) * δ),
        HasDerivWithinAt y (A u (y u)) (Icc 0 ((n : ℝ) * δ)) u := by
    intro n
    induction n with
    | zero =>
      simpa only [Nat.cast_zero, zero_mul] using
        linear_ode_short_interval hM le_rfl le_rfl hA hBound
          (by rw [sub_self]; exact hδ.le) x
    | succ n ih =>
      obtain ⟨y, hy0, hy⟩ := ih
      let s := (n : ℝ) * δ
      let t := ((n + 1 : ℕ) : ℝ) * δ
      have hs : 0 ≤ s := by dsimp [s]; positivity
      have ht : s + δ = t := by dsimp [s, t]; push_cast; ring
      have hst : s ≤ t := by rw [← ht]; linarith
      have hstep : t - s ≤ 1 / (2 * M) := by rw [← ht]; change s + δ - s ≤ δ; linarith
      obtain ⟨z, hz0, hz⟩ := linear_ode_short_interval hM hs hst hA hBound hstep (y s)
      have hg := linear_ode_glue hs hst hz0.symm hy hz
      exact ⟨_, (hg.1 ⟨le_rfl, hs⟩).trans hy0, hg.2⟩
  choose f hf0 hf using hFinite
  have hN (u : ℝ) : ∃ n : ℕ, u < (n : ℝ) * δ := by
    obtain ⟨n, hn⟩ := exists_nat_gt (u / δ)
    exact ⟨n, (div_lt_iff₀ hδ).mp hn⟩
  choose N hN using hN
  let y := fun u => f (N u) u
  have hCompat (n m : ℕ) (hnm : n ≤ m) :
      EqOn (f n) (f m) (Icc 0 ((n : ℝ) * δ)) := by
    have hsub : Icc 0 ((n : ℝ) * δ) ⊆ Icc 0 ((m : ℝ) * δ) :=
      Icc_subset_Icc_right (mul_le_mul_of_nonneg_right (by exact_mod_cast hnm) hδ.le)
    apply linear_ode_agree_on_interval hM.le (fun u hu => hBound u hu.1) (hf n)
      (fun u hu => (hf m u (hsub hu)).mono hsub) ((hf0 n).trans (hf0 m).symm)
  have hAgree (n : ℕ) : EqOn y (f n) (Icc 0 ((n : ℝ) * δ)) := by
    intro u hu
    dsimp only [y]
    rcases le_total (N u) n with h | h
    · exact hCompat _ _ h ⟨hu.1, (hN u).le⟩
    · exact (hCompat _ _ h hu).symm
  refine ⟨y, hf0 (N 0), ?_⟩
  intro u hu
  have hLocal : Icc 0 ((N u : ℝ) * δ) ∈ 𝓝[Ici (0 : ℝ)] u := by
    have hUpper : Iio ((N u : ℝ) * δ) ∈ 𝓝[Ici (0 : ℝ)] u :=
      mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (hN u))
    filter_upwards [self_mem_nhdsWithin, hUpper] with v hv hv'
    exact ⟨hv, hv'.le⟩
  have he : y =ᶠ[𝓝[Ici (0 : ℝ)] u] f (N u) := by
    filter_upwards [hLocal] with v hv
    exact hAgree _ hv
  rw [hAgree (N u) (show u ∈ Icc 0 ((N u : ℝ) * δ) from ⟨hu, (hN u).le⟩)]
  have hd := (hf (N u) u ⟨hu, (hN u).le⟩).mono_of_mem_nhdsWithin hLocal
  exact hd.congr_of_eventuallyEq_of_mem he hu

section Operators

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Bounded right composition on the space of endomorphisms. -/
private noncomputable def rightComposition :
    (E →L[ℝ] E) →L[ℝ] (E →L[ℝ] E) →L[ℝ] (E →L[ℝ] E) :=
  (ContinuousLinearMap.compL ℝ E E E).flip

private theorem opNorm_rightComposition_le (a : E →L[ℝ] E) :
    ‖rightComposition a‖ ≤ ‖a‖ := by
  apply (rightComposition a).opNorm_le_bound (norm_nonneg _)
  intro k
  change ‖k.comp a‖ ≤ ‖a‖ * ‖k‖
  rw [mul_comm]
  exact ContinuousLinearMap.opNorm_comp_le _ _

private theorem opNorm_leftComposition_le (a : E →L[ℝ] E) :
    ‖ContinuousLinearMap.compL ℝ E E E a‖ ≤ ‖a‖ := by
  apply (ContinuousLinearMap.compL ℝ E E E a).opNorm_le_bound (norm_nonneg _)
  intro k
  exact ContinuousLinearMap.opNorm_comp_le _ _

variable [CompleteSpace E]

/-- Existence of the right-multiplication equation used for the
inverse fundamental matrix. Works for bounded operators on a Banach
space, and in particular for matrices on the planar chart. -/
theorem exists_right_fundamental
    {A : ℝ → E →L[ℝ] E} {M : ℝ}
    (hM : 0 < M) (hA : ContinuousOn A (Ici 0))
    (hBound : ∀ u ≥ 0, ‖A u‖ ≤ M) :
    ∃ K : ℝ → E →L[ℝ] E, K 0 = ContinuousLinearMap.id ℝ E ∧
      ∀ u ≥ 0, HasDerivWithinAt K ((K u).comp (A u)) (Ici 0) u := by
  have hR : ContinuousOn (fun u => rightComposition (A u)) (Ici 0) :=
    rightComposition.continuous.comp_continuousOn hA
  have hRBound : ∀ u ≥ 0, ‖rightComposition (A u)‖ ≤ M :=
    fun u hu => (opNorm_rightComposition_le (A u)).trans (hBound u hu)
  exact exists_linear_ode_on_halfline hM hR hRBound (ContinuousLinearMap.id ℝ E)

omit [CompleteSpace E] in
/-- Uniqueness of the inverse fundamental equation on nonnegative times. -/
theorem right_fundamental_unique
    {A K J : ℝ → E →L[ℝ] E} {M : ℝ}
    (hM : 0 ≤ M) (hBound : ∀ u ≥ 0, ‖A u‖ ≤ M)
    (hK : ∀ u ≥ 0, HasDerivWithinAt K ((K u).comp (A u)) (Ici 0) u)
    (hJ : ∀ u ≥ 0, HasDerivWithinAt J ((J u).comp (A u)) (Ici 0) u)
    (hEq : K 0 = J 0) :
    EqOn K J (Ici 0) := by
  intro t ht
  exact linear_ode_agree_on_interval (A := fun u => rightComposition (A u)) hM
    (fun u hu => (opNorm_rightComposition_le (A u)).trans (hBound u hu.1))
    (fun u hu => (hK u hu.1).mono Icc_subset_Ici_self)
    (fun u hu => (hJ u hu.1).mono Icc_subset_Ici_self) hEq
    (show t ∈ Icc (0 : ℝ) t from ⟨ht, le_rfl⟩)

/-- The forward variational equation `F' = -A F` and inverse equation
`K' = K A` admit actual mutually inverse solutions. The second identity
uses uniqueness for the commutator evolution and works in Banach
spaces as well as finite dimension. -/
theorem exists_fundamental_inverse_pair
    {A : ℝ → E →L[ℝ] E} {M : ℝ}
    (hM : 0 < M) (hA : ContinuousOn A (Ici 0))
    (hBound : ∀ u ≥ 0, ‖A u‖ ≤ M) :
    ∃ K F : ℝ → E →L[ℝ] E,
      K 0 = ContinuousLinearMap.id ℝ E ∧ F 0 = ContinuousLinearMap.id ℝ E ∧
      (∀ u ≥ 0, HasDerivWithinAt K ((K u).comp (A u)) (Ici 0) u) ∧
      (∀ u ≥ 0, HasDerivWithinAt F ((-A u).comp (F u)) (Ici 0) u) ∧
      ∀ u ≥ 0, (K u).comp (F u) = ContinuousLinearMap.id ℝ E ∧
        (F u).comp (K u) = ContinuousLinearMap.id ℝ E := by
  obtain ⟨K, hK0, hK⟩ := exists_right_fundamental hM hA hBound
  let L := fun u => ContinuousLinearMap.compL ℝ E E E (-A u)
  have hL : ContinuousOn L (Ici 0) :=
    (ContinuousLinearMap.compL ℝ E E E).continuous.comp_continuousOn hA.neg
  have hLBound : ∀ u ≥ 0, ‖L u‖ ≤ M := by
    intro u hu
    exact (opNorm_leftComposition_le (-A u)).trans (by simpa using hBound u hu)
  obtain ⟨F, hF0, hF⟩ := exists_linear_ode_on_halfline hM hL hLBound (ContinuousLinearMap.id ℝ E)
  have hF' (u : ℝ) (hu : 0 ≤ u) :
      HasDerivWithinAt F ((-A u).comp (F u)) (Ici 0) u := hF u hu
  have hKF (u : ℝ) (hu : 0 ≤ u) :
      HasDerivWithinAt (fun v => (K v).comp (F v)) (0 : E →L[ℝ] E) (Ici 0) u := by
    apply ((hK u hu).clm_comp (hF' u hu)).congr_deriv
    ext x
    simp
  let S := fun u => L u + rightComposition (A u)
  have hS (u : ℝ) (hu : 0 ≤ u) : ‖S u‖ ≤ 2 * M := by
    calc
      _ ≤ ‖L u‖ + ‖rightComposition (A u)‖ := by dsimp only [S]; exact norm_add_le (L u) (rightComposition (A u))
      _ ≤ M + M := add_le_add (hLBound u hu) ((opNorm_rightComposition_le _).trans (hBound u hu))
      _ = 2 * M := by ring
  have hFK (u : ℝ) (hu : 0 ≤ u) :
      HasDerivWithinAt (fun v => (F v).comp (K v)) (S u ((F u).comp (K u))) (Ici 0) u := by
    apply ((hF' u hu).clm_comp (hK u hu)).congr_deriv
    ext x
    rfl
  have hIdentity (u : ℝ) :
      S u (ContinuousLinearMap.id ℝ E) = 0 := by
    ext x
    simp [S, L, rightComposition]
  refine ⟨K, F, hK0, hF0, hK, hF', ?_⟩
  intro u hu
  constructor
  · have hCont : ContinuousOn (fun v => (K v).comp (F v)) (Icc (0 : ℝ) u) :=
      fun v hv => (hKF v hv.1).continuousWithinAt.mono Icc_subset_Ici_self
    have hInterior : ∀ v ∈ Ioo (0 : ℝ) u,
        HasDerivAt (fun v => (K v).comp (F v)) (0 : E →L[ℝ] E) v :=
      fun v hv => (hKF v hv.1.le).hasDerivAt (Ici_mem_nhds hv.1)
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hu hCont hInterior
      (intervalIntegrable_const (c := (0 : E →L[ℝ] E)))
    simpa [hK0, hF0, sub_eq_zero] using h.symm
  · have h0 : (F 0).comp (K 0) = ContinuousLinearMap.id ℝ E := by simp [hF0, hK0]
    have hODE : EqOn (fun v => (F v).comp (K v)) (fun _ => ContinuousLinearMap.id ℝ E) (Icc 0 u) := by
      apply linear_ode_agree_on_interval (A := S) (M := 2 * M) (by positivity)
        (fun v hv => hS v hv.1) (fun v hv => (hFK v hv.1).mono Icc_subset_Ici_self)
        _ h0
      intro v _
      rw [hIdentity]
      exact hasDerivWithinAt_const _ _ _
    exact hODE (show u ∈ Icc (0 : ℝ) u from ⟨hu, le_rfl⟩)

omit [CompleteSpace E] in
/-- The inverse fundamental equation has the homogeneous Grönwall
bound with the coefficient's actual norm bound. -/
theorem right_fundamental_norm_bound
    {A K : ℝ → E →L[ℝ] E} {M u : ℝ}
    (hBound : ∀ v ≥ 0, ‖A v‖ ≤ M)
    (hK : ∀ v ≥ 0, HasDerivWithinAt K ((K v).comp (A v)) (Ici 0) v)
    (hu : 0 ≤ u) :
    ‖K u‖ ≤ ‖K 0‖ * Real.exp (M * u) := by
  have hC : ContinuousOn K (Icc (0 : ℝ) u) :=
    fun v hv => (hK v hv.1).continuousWithinAt.mono Icc_subset_Ici_self
  have hD : ∀ v ∈ Ico (0 : ℝ) u,
      HasDerivWithinAt K ((K v).comp (A v)) (Ici v) v :=
    fun v hv => (hK v hv.1).mono (Ici_subset_Ici.mpr hv.1)
  have hN : ∀ v ∈ Ico (0 : ℝ) u, ‖(K v).comp (A v)‖ ≤ M * ‖K v‖ + 0 := by
    intro v hv
    have h := (ContinuousLinearMap.opNorm_comp_le (K v) (A v)).trans
      (mul_le_mul_of_nonneg_left (hBound v hv.1) (norm_nonneg _))
    simpa [mul_comm] using h
  have h := norm_le_gronwallBound_of_norm_deriv_right_le hC hD le_rfl hN u ⟨hu, le_rfl⟩
  simpa only [sub_zero, gronwallBound_ε0] using h

omit [CompleteSpace E] in
/-- The boundary term in the characteristic formula tends to zero when
normal contraction at order `n` dominates inverse-fundamental growth. -/
theorem contracted_fundamental_boundary_decay
    {A K : ℝ → E →L[ℝ] E} {beta : ℝ → ℝ} {jet : ℝ → E}
    {M kappa C : ℝ} (n : ℕ)
    (hBound : ∀ v ≥ 0, ‖A v‖ ≤ M)
    (hK : ∀ v ≥ 0, HasDerivWithinAt K ((K v).comp (A v)) (Ici 0) v)
    (hBeta : ∀ v ≥ 0, 0 ≤ beta v ∧ beta v ≤ Real.exp (-kappa * v))
    (hJet : ∀ v ≥ 0, ‖jet v‖ ≤ C)
    (hRate : M < (n : ℝ) * kappa) :
    Tendsto (fun v => K v (beta v ^ n • jet v)) atTop (𝓝 0) := by
  let d := (n : ℝ) * kappa - M
  have hd : 0 < d := sub_pos.mpr hRate
  have hLin : Tendsto (fun v => d * v) atTop atTop := by
    simpa [mul_comm] using ((tendsto_mul_const_atTop_of_pos hd).mpr tendsto_id :
      Tendsto (fun v : ℝ => v * d) atTop atTop)
  have hExp : Tendsto (fun v => Real.exp (-d * v)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, neg_mul] using Real.tendsto_exp_neg_atTop_nhds_zero.comp hLin
  have hLimit : Tendsto (fun v => ‖K 0‖ * C * Real.exp (-d * v)) atTop (𝓝 0) := by
    simpa using tendsto_const_nhds.mul hExp
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hLimit
  filter_upwards [Ici_mem_atTop (0 : ℝ)] with v hv
  have hPow := pow_le_pow_left₀ (hBeta v hv).1 (hBeta v hv).2 n
  calc
    _ ≤ ‖K v‖ * ‖beta v ^ n • jet v‖ := (K v).le_opNorm _
    _ = (‖K v‖ * beta v ^ n) * ‖jet v‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (hBeta v hv).1 _), mul_assoc]
    _ ≤ (‖K 0‖ * Real.exp (M * v) * Real.exp (-kappa * v) ^ n) * C :=
      mul_le_mul
        (mul_le_mul (right_fundamental_norm_bound hBound hK hv) hPow
          (pow_nonneg (hBeta v hv).1 _) (by positivity))
        (hJet v hv) (norm_nonneg _) (by positivity)
    _ = _ := by
      rw [← Real.exp_natCast_mul]
      calc
        _ = ‖K 0‖ * C * (Real.exp (M * v) * Real.exp ((n : ℝ) * (-kappa * v))) := by ring
        _ = _ := by
          rw [← Real.exp_add]
          congr 2
          dsimp [d]
          ring

end Operators

end EulerNonexistence.FundamentalMatrix
