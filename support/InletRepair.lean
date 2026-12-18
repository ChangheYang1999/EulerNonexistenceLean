import InletCorrection
import InletJets

/-! Mixed derivative bounds for the repaired inlet formula in real coordinates. -/

open Filter Set Metric
open scoped Topology

namespace CriticalEuler.InletRepair

open InletCorrection InletJets

/-- The correction in the manuscript, using actual tangential and normal derivatives. -/
noncomputable def realCorrection (G : (ℂ × ℂ) → ℂ)
    (τ h a d : ℝ → ℂ) (t b : ℝ) : ℂ :=
  a t * deriv (fun s : ℝ => G (τ s, (b : ℂ) * h s)) t -
    d t * (b : ℂ) * deriv (fun w : ℝ => G (τ t, (w : ℂ) * h t)) b

/-- When the inlet flow is jointly analytic on the indicated neighborhood,
the explicit correction satisfies a mixed factorial estimate in real b and t.
The bounded four tangential chart jets follow from compactness and the
finite-order scalar jets, independently of the manuscript's analytic bootstrap. -/
theorem real_correction_bound_uniform
    {G : (ℂ × ℂ) → ℂ} {τ h a d : ℕ → ℝ → ℂ}
    {I₀ J : Set ℝ} (hI : IsOpen I₀) (hIJ : I₀ ⊆ J) (hJ : IsCompact J)
    {S : Set ℝ} {K : Set ℂ} (hK : IsCompact K) {r A : ℝ} (hr : 0 < r)
    (hRadius : ∀ c ∈ S, closedBall (c : ℂ) (2 * r) ⊆ K)
    (hGK : ∀ t ∈ J, ∀ b ∈ K,
      AnalyticAt ℂ G (τ 0 t, b * h 0 t))
    (hτCont : ∀ j ≤ 4, ContinuousOn (τ j) J)
    (hhCont : ∀ j ≤ 4, ContinuousOn (h j) J)
    (hτ : ∀ j < 4, ∀ s ∈ I₀, HasDerivAt (τ j) (τ (j + 1) s) s)
    (hh : ∀ j < 4, ∀ s ∈ I₀, HasDerivAt (h j) (h (j + 1) s) s)
    (ha : ∀ j < 3, ∀ s ∈ I₀, HasDerivAt (a j) (a (j + 1) s) s)
    (hd : ∀ j < 3, ∀ s ∈ I₀, HasDerivAt (d j) (d (j + 1) s) s)
    (hab : ∀ j ≤ 3, ∀ s ∈ I₀, ‖a j s‖ ≤ A ∧ ‖d j s‖ ≤ A) :
    ∃ M > 0, ∀ c ∈ S, ∀ t ∈ I₀, ∀ (n k : ℕ), k ≤ 3 →
      ‖iteratedDeriv k (fun s : ℝ =>
        iteratedDeriv n (realCorrection G (τ 0) (h 0) (a 0) (d 0) s) c) t‖ ≤
        (2 ^ k * (A * (M + (‖(c : ℂ)‖ + r) * (M / r)))) * (n.factorial : ℝ) / r ^ n := by
  let tower : IsScalarTower ℝ ℂ ℂ :=
    ⟨fun x y z => by simp [Complex.real_smul, smul_eq_mul, mul_assoc]⟩
  let Y := inletJet G τ h
  obtain ⟨M, hMpos, hM⟩ := inletJet_uniform_bound 4 hJ hK hτCont hhCont hGK
  refine ⟨M, hMpos, ?_⟩
  intro c hc
  let D := closedBall (c : ℂ) (2 * r)
  have hDisk : D ⊆ K := hRadius c hc
  have hG : ∀ t ∈ J, ∀ b ∈ D, AnalyticAt ℂ G (τ 0 t, b * h 0 t) :=
    fun t ht b hb => hGK t ht b (hDisk hb)
  have hYan (j : ℕ) (hj : j ≤ 4) (t : ℝ) (ht : t ∈ I₀) :
      AnalyticOnNhd ℂ (Y j t) D := by
    intro b hb
    exact analyticAt_inletJet j (hG t (hIJ ht) b hb)
  have hYtime (j : ℕ) (hj : j < 4) (s : ℝ) (hs : s ∈ I₀) (b : ℂ) (hb : b ∈ D) :
      HasDerivAt (fun q : ℝ => Y j q b) (Y (j + 1) s b) s :=
    hasDerivAt_inletJet j (hG s (hIJ hs) b hb)
      (fun i hi => hτ i (hi.trans_lt hj) s hs) (fun i hi => hh i (hi.trans_lt hj) s hs)
  have hcore (t : ℝ) (ht : t ∈ I₀) (n : ℕ) :
      iteratedDeriv n (realCorrection G (τ 0) (h 0) (a 0) (d 0) t) c =
        iteratedDeriv n (correction (a 0 t) (d 0 t) (Y 0 t) (Y 1 t)) (c : ℂ) := by
    let U := ball (c : ℂ) (2 * r)
    have hsub : U ⊆ D := ball_subset_closedBall
    have hcn : (c : ℂ) ∈ U := mem_ball_self (by positivity)
    let Z := correction (a 0 t) (d 0 t) (Y 0 t) (Y 1 t)
    have hZan : AnalyticOnNhd ℂ Z U := by
      intro b hb
      exact (analyticAt_const.mul (hYan 1 (by decide) t ht b (hsub hb))).sub
        ((analyticAt_const.mul analyticAt_id).mul
          (((hYan 0 (by decide) t ht).deriv) b (hsub hb)))
    have hNeigh : ∀ᶠ b : ℝ in 𝓝 c, (b : ℂ) ∈ U :=
      (isOpen_ball.preimage Complex.continuous_ofReal).mem_nhds hcn
    have hEq : realCorrection G (τ 0) (h 0) (a 0) (d 0) t =ᶠ[𝓝 c]
        fun w : ℝ => Z (w : ℂ) := by
      filter_upwards [hNeigh] with b hb
      have ht' := (hYtime 0 (by decide) t ht (b : ℂ) (hsub hb)).deriv
      have hb' := @iteratedDeriv_real_restriction ℂ _ _ _ _ tower
        (Y 0 t) U isOpen_ball ((hYan 0 (by decide) t ht).mono hsub) 1 b hb
      simp only [iteratedDeriv_one] at hb'
      change deriv (fun s : ℝ => G (τ 0 s, (b : ℂ) * h 0 s)) t = Y 1 t (b : ℂ) at ht'
      change deriv (fun w : ℝ => G (τ 0 t, (w : ℂ) * h 0 t)) b =
        deriv (Y 0 t) (b : ℂ) at hb'
      simp only [realCorrection, Z, correction, ht', hb']
    exact (hEq.iteratedDeriv_eq n).trans (@iteratedDeriv_real_restriction ℂ _ _ _ _ tower Z U isOpen_ball hZan n c hcn)
  intro t ht n k hk
  rw [Set.EqOn.iteratedDeriv_of_isOpen (f := fun s : ℝ =>
      iteratedDeriv n (realCorrection G (τ 0) (h 0) (a 0) (d 0) s) c)
      (g := fun s : ℝ => iteratedDeriv n (correction (a 0 s) (d 0 s)
        (Y 0 s) (Y 1 s)) (c : ℂ))
      (fun s hs => hcore s hs n) hI k ht]
  exact mixed_correction_factorial hI ht hr ha hd hab hYan
    (fun j hj s hs w hw => hM j hj s (hIJ hs) w (hDisk hw)) hYtime n k hk

/-- When the inlet flow is jointly analytic on the indicated neighborhood,
the explicit correction satisfies a mixed factorial estimate in real b and t.
The bounded four tangential chart jets follow from compactness and the
finite-order scalar jets, independently of the manuscript's analytic bootstrap. -/
theorem real_correction_bound
    {G : (ℂ × ℂ) → ℂ} {τ h a d : ℕ → ℝ → ℂ}
    {I₀ J : Set ℝ} (hI : IsOpen I₀) (hIJ : I₀ ⊆ J) (hJ : IsCompact J)
    {c : ℝ} {r A : ℝ} (hr : 0 < r)
    (hG : ∀ t ∈ J, ∀ b ∈ closedBall (c : ℂ) (2 * r),
      AnalyticAt ℂ G (τ 0 t, b * h 0 t))
    (hτCont : ∀ j ≤ 4, ContinuousOn (τ j) J)
    (hhCont : ∀ j ≤ 4, ContinuousOn (h j) J)
    (hτ : ∀ j < 4, ∀ s ∈ I₀, HasDerivAt (τ j) (τ (j + 1) s) s)
    (hh : ∀ j < 4, ∀ s ∈ I₀, HasDerivAt (h j) (h (j + 1) s) s)
    (ha : ∀ j < 3, ∀ s ∈ I₀, HasDerivAt (a j) (a (j + 1) s) s)
    (hd : ∀ j < 3, ∀ s ∈ I₀, HasDerivAt (d j) (d (j + 1) s) s)
    (hab : ∀ j ≤ 3, ∀ s ∈ I₀, ‖a j s‖ ≤ A ∧ ‖d j s‖ ≤ A) :
    ∃ M > 0, ∀ t ∈ I₀, ∀ (n k : ℕ), k ≤ 3 →
      ‖iteratedDeriv k (fun s : ℝ =>
        iteratedDeriv n (realCorrection G (τ 0) (h 0) (a 0) (d 0) s) c) t‖ ≤
        (2 ^ k * (A * (M + (‖(c : ℂ)‖ + r) * (M / r)))) * (n.factorial : ℝ) / r ^ n := by
  obtain ⟨M,hM,h⟩ := real_correction_bound_uniform hI hIJ hJ (S := ({c} : Set ℝ))
    (isCompact_closedBall (c : ℂ) (2 * r)) hr
    (fun w hw => (Set.mem_singleton_iff.mp hw).symm ▸ Subset.rfl)
    hG hτCont hhCont hτ hh ha hd hab
  exact ⟨M,hM,h c (Set.mem_singleton c)⟩

/-- The actual taper coefficients give zero correction strictly before the collar. -/
theorem correction_zero_before_collar (G : (ℂ × ℂ) → ℂ) (τ h : ℝ → ℂ)
    (χ f : ℝ → ℝ) {a t : ℝ} (ht : t < a) (hχ : ∀ s < a, χ s = 1) (b : ℝ) :
    realCorrection G τ h
      (fun s => ((χ s - 1) * f s : ℝ))
      (fun s => (deriv (fun q => (χ q - 1) * f q) s : ℝ)) t b = 0 := by
  have he : (fun q => (χ q - 1) * f q) =ᶠ[𝓝 t] fun _ => (0 : ℝ) := by
    filter_upwards [Iio_mem_nhds ht] with s hs
    simp [hχ s hs]
  have hd : deriv (fun q => (χ q - 1) * f q) t = 0 := by
    rw [he.deriv_eq, deriv_const]
  simp [realCorrection, hχ t ht, hd]

/-- A finite loss of three additional normal derivatives preserves the factorial
class. Together with the mixed estimate, this gives the C³-form bound. -/
theorem mixed_bound_after_three {L : ℕ → ℕ → ℝ} {D B : ℝ} (hD : 0 ≤ D) (hB : 1 ≤ B)
    (hL : ∀ n k : ℕ, k ≤ 3 → L n k ≤ D * B ^ n * n.factorial) :
    ∃ C > 0, ∀ n i k : ℕ, i + k ≤ 3 → L (n + i) k ≤ C ^ (n + 1) * n.factorial := by
  let P := 2 * B
  have hP : 1 ≤ P := by dsimp [P]; linarith
  let C := max P (6 * D * P ^ 3)
  have hCP : P ≤ C := le_max_left _ _
  have hC : 0 < C := zero_lt_one.trans_le (hP.trans hCP)
  refine ⟨C, hC, ?_⟩
  intro n i k hsum
  have hi : i ≤ 3 := by omega
  have hk : k ≤ 3 := by omega
  have hfacN : (n + i).factorial ≤ 2 ^ (n + i) * n.factorial * i.factorial := by
    rw [← Nat.add_choose_mul_factorial_mul_factorial]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.choose_le_two_pow _ _))
  have hfac : ((n + i).factorial : ℝ) ≤ 2 ^ (n + i) * n.factorial * i.factorial := by
    exact_mod_cast hfacN
  have hsmall : (i.factorial : ℝ) ≤ 6 := by
    exact_mod_cast (Nat.factorial_le hi : i.factorial ≤ 6)
  have hB0 : 0 ≤ B := zero_le_one.trans hB
  have hP0 : 0 ≤ P := zero_le_one.trans hP
  have hterm : D * P ^ i * i.factorial ≤ C := by
    calc
      _ ≤ D * P ^ 3 * 6 := by
        gcongr
        exact hP
      _ = 6 * D * P ^ 3 := by ring
      _ ≤ C := le_max_right _ _
  calc
    _ ≤ D * B ^ (n + i) * (n + i).factorial := hL _ _ hk
    _ ≤ D * B ^ (n + i) * (2 ^ (n + i) * n.factorial * i.factorial) :=
      mul_le_mul_of_nonneg_left hfac (mul_nonneg hD (pow_nonneg hB0 _))
    _ = (D * P ^ i * i.factorial) * P ^ n * n.factorial := by
      dsimp [P]
      simp only [pow_add, mul_pow]
      ring
    _ ≤ C * C ^ n * n.factorial := by gcongr
    _ = C ^ (n + 1) * n.factorial := by rw [pow_succ]; ring

end CriticalEuler.InletRepair

#print axioms CriticalEuler.InletRepair.real_correction_bound_uniform
#print axioms CriticalEuler.InletRepair.real_correction_bound
#print axioms CriticalEuler.InletRepair.correction_zero_before_collar

#print axioms CriticalEuler.InletRepair.mixed_bound_after_three
