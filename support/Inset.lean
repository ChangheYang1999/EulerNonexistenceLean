import Mathlib

namespace EulerNonexistence.Inset

/-- The ratio of nested insets for differentiation order `n = k + 1`. -/
theorem inset_ratio {σ : ℝ} (hσ : 0 < σ) {k : ℕ} (hk : 1 ≤ k) :
    let s := (1 - 1 / ((k : ℝ) + 1)) * σ
    0 < s ∧ s < σ ∧ (σ / s) ^ k ≤ Real.exp 1 ∧ (σ / s) ^ (k + 1) ≤ 2 * Real.exp 1 := by
  dsimp only
  have hkR : 1 ≤ (k : ℝ) := by exact_mod_cast hk
  have hkpos : 0 < (k : ℝ) := by linarith
  let d := 1 - 1 / ((k : ℝ) + 1)
  have hpos : 0 < d := by
    dsimp only [d]
    have h : 1 / ((k : ℝ) + 1) < 1 := (div_lt_iff₀ (by positivity)).mpr (by linarith)
    linarith
  have hd : d < 1 := by
    dsimp only [d]
    linarith [show 0 < 1 / ((k : ℝ) + 1) by positivity]
  change 0 < d * σ ∧ d * σ < σ ∧ (σ / (d * σ)) ^ k ≤ Real.exp 1 ∧
    (σ / (d * σ)) ^ (k + 1) ≤ 2 * Real.exp 1
  have hratio : σ / (d * σ) = 1 + 1 / (k : ℝ) := by
    have hdeq : d = (k : ℝ) / ((k : ℝ) + 1) := by
      dsimp only [d]
      field_simp
      ring
    rw [hdeq]
    field_simp [hσ.ne', hkpos.ne']

  have hexp : (1 + 1 / (k : ℝ)) ^ k ≤ Real.exp 1 := by
    calc
      _ ≤ Real.exp (1 / (k : ℝ)) ^ k :=
        pow_le_pow_left₀ (by positivity) (by simpa [add_comm] using Real.add_one_le_exp (1 / (k : ℝ))) k
      _ = _ := by
        rw [← Real.exp_natCast_mul, one_div, mul_inv_cancel₀ hkpos.ne']
  have htwo : 1 + 1 / (k : ℝ) ≤ 2 := by
    have h : 1 / (k : ℝ) ≤ 1 := (div_le_iff₀ hkpos).mpr (by linarith)
    linarith
  refine ⟨mul_pos hpos hσ, ?_, ?_, ?_⟩
  · simpa using mul_lt_mul_of_pos_right hd hσ
  · rwa [hratio]
  · rw [hratio, pow_succ]
    calc
      _ ≤ Real.exp 1 * 2 := mul_le_mul hexp htwo (by positivity) (Real.exp_pos _).le
      _ = _ := mul_comm _ _

/-- Normalizing the cutoff term of size `n/σ` leaves the preceding-order weight. -/
theorem cutoff_normalization {σ σ' : ℝ} (hσ : σ ≠ 0) (hσ' : σ' ≠ 0) (A : ℝ) (k : ℕ) :
    (σ ^ (k + 1) / ((k + 1).factorial : ℝ)) * (((k : ℝ) + 1) / σ * A) =
    (σ / σ') ^ k * (σ' ^ k / (k.factorial : ℝ) * A) := by
  have hfact : 0 < (k.factorial : ℝ) := by positivity
  have hk : 0 < (k : ℝ) + 1 := by positivity
  rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ, div_pow, pow_succ σ]
  field_simp [hσ, hσ', hfact.ne', hk.ne']

/-- The binomial coefficient in a two-factor Leibniz term cancels its factorial weights. -/
theorem leibniz_normalization (σ a b : ℝ) (i j : ℕ) :
    (σ ^ (i + j) / ((i + j).factorial : ℝ)) * (((i + j).choose i : ℝ) * a * b) =
    (σ ^ i / (i.factorial : ℝ) * a) * (σ ^ j / (j.factorial : ℝ) * b) := by
  have h : (i + j).choose i * i.factorial * j.factorial = (i + j).factorial := by
    simpa using Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right i j)
  have hcast : ((i + j).choose i : ℝ) * (i.factorial : ℝ) * (j.factorial : ℝ) =
      ((i + j).factorial : ℝ) := by exact_mod_cast h
  have hi : 0 < (i.factorial : ℝ) := by positivity
  have hj : 0 < (j.factorial : ℝ) := by positivity
  have hij : 0 < ((i + j).factorial : ℝ) := by positivity
  rw [pow_add]
  field_simp [hi.ne', hj.ne', hij.ne']
  linear_combination (σ ^ i * σ ^ j * a * b) * hcast

/-- Bound the normalized cutoff term by the previous-order majorant. -/
theorem cutoff_reduction {σ A M : ℝ} (hσ : 0 < σ) (hM : 0 ≤ M) {k : ℕ} (hk : 1 ≤ k) :
    let s := (1 - 1 / ((k : ℝ) + 1)) * σ
    s ^ k / (k.factorial : ℝ) * A ≤ M →
    (σ ^ (k + 1) / ((k + 1).factorial : ℝ)) * (((k : ℝ) + 1) / σ * A) ≤ Real.exp 1 * M := by
  intro s hA
  obtain ⟨hs, _, hratio, _⟩ := inset_ratio hσ hk
  change 0 < s at hs
  change (σ / s) ^ k ≤ Real.exp 1 at hratio
  rw [cutoff_normalization hσ.ne' hs.ne' A k]
  exact (mul_le_mul_of_nonneg_left hA (by positivity)).trans (mul_le_mul_of_nonneg_right hratio hM)

/-- Transfer a top-order bound from the larger rectangle to the same normalized weight. -/
theorem inset_top_order {σ A M : ℝ} (hσ : 0 < σ) (hM : 0 ≤ M) {k : ℕ} (hk : 1 ≤ k) :
    let s := (1 - 1 / ((k : ℝ) + 1)) * σ
    s ^ (k + 1) / ((k + 1).factorial : ℝ) * A ≤ M →
    σ ^ (k + 1) / ((k + 1).factorial : ℝ) * A ≤ (2 * Real.exp 1) * M := by
  intro s hA
  obtain ⟨hs, _, _, hratio⟩ := inset_ratio hσ hk
  change 0 < s at hs
  change (σ / s) ^ (k + 1) ≤ 2 * Real.exp 1 at hratio
  calc
    _ = (σ / s) ^ (k + 1) * (s ^ (k + 1) / ((k + 1).factorial : ℝ) * A) := by
      rw [div_pow]
      have hfact : 0 < ((k + 1).factorial : ℝ) := by positivity
      field_simp [hs.ne', hfact.ne']
    _ ≤ (σ / s) ^ (k + 1) * M := mul_le_mul_of_nonneg_left hA (by positivity)
    _ ≤ _ := mul_le_mul_of_nonneg_right hratio hM

/-- The iterated Leibniz coefficients cancel the weights for three factors as well. -/
theorem leibniz_normalization_three (σ a b c : ℝ) (i j k : ℕ) :
    (σ ^ (i + j + k) / ((i + j + k).factorial : ℝ)) *
      (((i + j + k).choose (i + j) : ℝ) * ((i + j).choose i : ℝ) * a * b * c) =
    (σ ^ i / (i.factorial : ℝ) * a) * (σ ^ j / (j.factorial : ℝ) * b) * (σ ^ k / (k.factorial : ℝ) * c) := by
  calc
    _ = (σ ^ (i + j + k) / ((i + j + k).factorial : ℝ)) *
      (((i + j + k).choose (i + j) : ℝ) * (((i + j).choose i : ℝ) * a * b) * c) := by ring
    _ = (σ ^ (i + j) / ((i + j).factorial : ℝ) * (((i + j).choose i : ℝ) * a * b)) *
      (σ ^ k / (k.factorial : ℝ) * c) := leibniz_normalization σ _ c (i + j) k
    _ = _ := by rw [leibniz_normalization σ a b i j]

#print axioms inset_ratio
#print axioms cutoff_normalization
#print axioms leibniz_normalization
#print axioms leibniz_normalization_three
#print axioms cutoff_reduction
#print axioms inset_top_order

end EulerNonexistence.Inset
