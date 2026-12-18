import Mathlib

open MeasureTheory Set

namespace EulerNonexistence.NormalKernel

noncomputable section

/-- The scalar kernel obtained after three fixed-order derivatives and an inset loss. -/
def kernel (a E : ℝ) (n : ℕ) (u : ℝ) : ℝ :=
  (1 + (n : ℝ) * u) ^ 3 * Real.exp (-(n : ℝ) * a * u + E * u)

/-- The characteristic estimate with an explicit threshold on the normal order. -/
theorem integral_bound {a : ℝ} (ha : 0 < a) (E : ℝ) :
    ∃ K : ℝ, 0 < K ∧ ∀ n : ℕ, 0 < n → E ≤ (n : ℝ) * a / 2 →
      IntegrableOn (kernel a E n) (Ioi 0) ∧
      (∫ u in Ioi 0, kernel a E n u) ≤ K / (n : ℝ) := by
  let δ := a / 4
  have hδ : 0 < δ := by dsimp only [δ]; positivity
  let A := (6 / δ ^ 3) * Real.exp δ
  have hA : 0 < A := by dsimp only [A]; positivity
  refine ⟨A / δ, by positivity, ?_⟩
  intro n hn hE
  have hnR : 0 < (n : ℝ) := by exact_mod_cast hn
  let d := -((n : ℝ) * δ)
  have hd : d < 0 := by dsimp only [d]; linarith [mul_pos hnR hδ]
  have hdom (u : ℝ) (hu : u ∈ Ioi (0 : ℝ)) : kernel a E n u ≤ A * Real.exp (d * u) := by
    have hu₀ := mem_Ioi.mp hu
    let s := 1 + (n : ℝ) * u
    have hs : 0 < s := by dsimp only [s]; positivity
    have hpoly : s ^ 3 ≤ (6 / δ ^ 3) * Real.exp (δ * s) := by
      have h := Real.pow_div_factorial_le_exp (δ * s) (show 0 ≤ δ * s by positivity) 3
      norm_num [Nat.factorial] at h
      calc
        s ^ 3 = (δ * s) ^ 3 / δ ^ 3 := by
          rw [mul_pow]
          field_simp [hδ.ne']
        _ = (6 / δ ^ 3) * ((δ * s) ^ 3 / 6) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left h (by positivity)
    have hexp : δ * s + (-(n : ℝ) * a * u + E * u) ≤ δ + d * u := by
      have h := mul_le_mul_of_nonneg_right hE hu₀.le
      dsimp only [s, δ, d]
      linarith
    calc
      _ = s ^ 3 * Real.exp (-(n : ℝ) * a * u + E * u) := rfl
      _ ≤ ((6 / δ ^ 3) * Real.exp (δ * s)) * Real.exp (-(n : ℝ) * a * u + E * u) :=
        mul_le_mul_of_nonneg_right hpoly (Real.exp_pos _).le
      _ = (6 / δ ^ 3) * Real.exp (δ * s + (-(n : ℝ) * a * u + E * u)) := by
        rw [Real.exp_add (δ * s) (-(n : ℝ) * a * u + E * u)]
        ring
      _ ≤ (6 / δ ^ 3) * Real.exp (δ + d * u) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp) (by positivity)
      _ = A * Real.exp (d * u) := by rw [Real.exp_add]; dsimp only [A]; ring
  have hdom_ae : ∀ᵐ u ∂volume.restrict (Ioi (0 : ℝ)),
      kernel a E n u ≤ A * Real.exp (d * u) :=
    (ae_restrict_iff' measurableSet_Ioi).2 (Filter.Eventually.of_forall hdom)
  have hpos_ae : ∀ᵐ u ∂volume.restrict (Ioi (0 : ℝ)), 0 ≤ kernel a E n u := by
    apply (ae_restrict_iff' measurableSet_Ioi).2
    apply Filter.Eventually.of_forall
    intro u hu
    have hu₀ := mem_Ioi.mp hu
    unfold kernel
    positivity
  have hg : IntegrableOn (fun u => A * Real.exp (d * u)) (Ioi 0) :=
    (integrableOn_exp_mul_Ioi hd 0).const_mul A
  have hf : IntegrableOn (kernel a E n) (Ioi 0) := by
    have hc : Continuous (kernel a E n) := by unfold kernel; fun_prop
    exact hg.mono_nonneg hc.aestronglyMeasurable hpos_ae hdom_ae
  refine ⟨hf, ?_⟩
  calc
    _ ≤ ∫ u in Ioi 0, A * Real.exp (d * u) := integral_mono_ae hf hg hdom_ae
    _ = (A / δ) / (n : ℝ) := by
      rw [integral_const_mul, integral_exp_mul_Ioi hd]
      simp only [mul_zero, Real.exp_zero]
      dsimp only [d]
      field_simp [hδ.ne', hnR.ne']

/-- The integral in the transverse-analyticity estimate is O(n⁻¹) for large n. -/
theorem backward_kernel_gain {ε : ℝ} (hε : ε < 3 / 4) (E : ℝ) :
    ∃ K : ℝ, 0 < K ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      IntegrableOn (kernel (3 / 2 - 2 * ε) E n) (Ioi 0) ∧
      (∫ u in Ioi 0, kernel (3 / 2 - 2 * ε) E n u) ≤ K / (n : ℝ) := by
  let a : ℝ := 3 / 2 - 2 * ε
  have ha : 0 < a := by dsimp only [a]; linarith
  obtain ⟨K, hK, hcore⟩ := integral_bound ha E
  obtain ⟨N, hN⟩ := exists_nat_gt (2 * E / a)
  refine ⟨K, hK, max N 1, ?_⟩
  intro n hn
  have hn₀ : 0 < n := lt_of_lt_of_le Nat.zero_lt_one ((le_max_right N 1).trans hn)
  have hnN : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast (le_max_left N 1).trans hn
  have hrate : E ≤ (n : ℝ) * a / 2 := by
    have h := (div_lt_iff₀ ha).mp (hN.trans_le hnN)
    linarith
  exact hcore n hn₀ hrate

#print axioms integral_bound
#print axioms backward_kernel_gain

end

end EulerNonexistence.NormalKernel
