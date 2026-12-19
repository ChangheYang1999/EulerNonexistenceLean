import Mathlib

open scoped BigOperators

namespace EulerNonexistence.Majorant

noncomputable section

/-- Polynomial weight used in the normalized factorial estimates. -/
def weight (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1) ^ 2

theorem weight_pos (n : ℕ) : 0 < weight n := by
  unfold weight
  positivity

/-- Finite convolution. The zeroth terms are set to zero when only positive orders occur. -/
def conv (a b : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑ i ∈ Finset.range (n + 1), a i * b (n - i)

theorem conv_nonneg {a b : ℕ → ℝ} (ha : ∀ k, 0 ≤ a k) (hb : ∀ k, 0 ≤ b k) (n : ℕ) :
    0 ≤ conv a b n :=
  Finset.sum_nonneg fun i _ => mul_nonneg (ha i) (hb (n - i))

private theorem weight_mass_aux (n : ℕ) :
    (∑ i ∈ Finset.range n, weight i) ≤ 2 - 2 / ((n : ℝ) + 1) := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    have h : weight n ≤ 2 / ((n : ℝ) + 1) - 2 / ((n : ℝ) + 2) := by
      have h₁ : 0 < (n : ℝ) + 1 := by positivity
      have h₂ : 0 < (n : ℝ) + 2 := by positivity
      unfold weight
      field_simp
      nlinarith [Nat.cast_nonneg (α := ℝ) n]
    rw [Finset.sum_range_succ, Nat.cast_succ]
    have h₂ : (n : ℝ) + 1 + 1 = (n : ℝ) + 2 := by ring
    rw [h₂]
    linarith

theorem weight_mass (n : ℕ) : (∑ i ∈ Finset.range n, weight i) ≤ 2 :=
  (weight_mass_aux n).trans (sub_le_self _ (by positivity))

private theorem weight_le_four {i n : ℕ} (h : (n : ℝ) + 1 ≤ 2 * ((i : ℝ) + 1)) :
    weight i ≤ 4 * weight n := by
  have hi : 0 < (i : ℝ) + 1 := by positivity
  have hn : 0 < (n : ℝ) + 1 := by positivity
  have hsq := pow_le_pow_left₀ hn.le h 2
  unfold weight
  field_simp
  nlinarith

/-- Quadratic convolution bound for the inverse-square weight. -/
theorem weight_conv (n : ℕ) : conv weight weight n ≤ 16 * weight n := by
  have hwn := (weight_pos n).le
  have hterm (i : ℕ) (hi : i ∈ Finset.range (n + 1)) :
      weight i * weight (n - i) ≤ 4 * weight n * (weight i + weight (n - i)) := by
    have hin : i ≤ n := by
      have := Finset.mem_range.mp hi
      omega
    have hadd : (i : ℝ) + ((n - i : ℕ) : ℝ) = (n : ℝ) := by
      rw [Nat.cast_sub hin]
      ring
    by_cases h : (n : ℝ) + 1 ≤ 2 * ((i : ℝ) + 1)
    · calc
        _ ≤ (4 * weight n) * weight (n - i) :=
          mul_le_mul_of_nonneg_right (weight_le_four h) (weight_pos _).le
        _ ≤ _ := mul_le_mul_of_nonneg_left
          (le_add_of_nonneg_left (weight_pos i).le) (by positivity)
    · have h' : (n : ℝ) + 1 ≤ 2 * (((n - i : ℕ) : ℝ) + 1) := by linarith
      calc
        _ ≤ weight i * (4 * weight n) :=
          mul_le_mul_of_nonneg_left (weight_le_four h') (weight_pos _).le
        _ = (4 * weight n) * weight i := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left
          (le_add_of_nonneg_right (weight_pos (n - i)).le) (by positivity)
  have hreflect : (∑ i ∈ Finset.range (n + 1), weight (n - i)) =
      ∑ i ∈ Finset.range (n + 1), weight i := by
    simpa only [Nat.add_sub_cancel] using Finset.sum_range_reflect weight (n + 1)
  calc
    conv weight weight n ≤
        ∑ i ∈ Finset.range (n + 1), 4 * weight n * (weight i + weight (n - i)) :=
      Finset.sum_le_sum hterm
    _ = 4 * weight n * (2 * (∑ i ∈ Finset.range (n + 1), weight i)) := by
      rw [← Finset.mul_sum, Finset.sum_add_distrib, hreflect]
      ring
    _ ≤ 4 * weight n * (2 * 2) :=
      mul_le_mul_of_nonneg_left (by linarith [weight_mass (n + 1)]) (by positivity)
    _ = 16 * weight n := by ring

/-- The convolution constant also controls sequences with a shared exponential factor. -/
theorem conv_bound {a b : ℕ → ℝ} {A B C : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hC : 0 ≤ C)
    (ha0 : ∀ k, 0 ≤ a k) (ha : ∀ k, a k ≤ A * C ^ k * weight k)
    (hb : ∀ k, b k ≤ B * C ^ k * weight k) (n : ℕ) :
    conv a b n ≤ (16 * A * B) * C ^ n * weight n := by
  have hterm (i : ℕ) (hi : i ∈ Finset.range (n + 1)) :
      a i * b (n - i) ≤ (A * B * C ^ n) * (weight i * weight (n - i)) := by
    have hin : i ≤ n := by
      have := Finset.mem_range.mp hi
      omega
    calc
      _ ≤ a i * (B * C ^ (n - i) * weight (n - i)) :=
        mul_le_mul_of_nonneg_left (hb (n - i)) (ha0 i)
      _ ≤ (A * C ^ i * weight i) * (B * C ^ (n - i) * weight (n - i)) := by
        have hweight := (weight_pos (n - i)).le
        exact mul_le_mul_of_nonneg_right (ha i) (by positivity)
      _ = (A * B * (C ^ i * C ^ (n - i))) * (weight i * weight (n - i)) := by ring
      _ = _ := by rw [← pow_add, Nat.add_sub_of_le hin]
  calc
    conv a b n ≤ ∑ i ∈ Finset.range (n + 1), (A * B * C ^ n) * (weight i * weight (n - i)) :=
      Finset.sum_le_sum hterm
    _ = (A * B * C ^ n) * conv weight weight n := by rw [conv, Finset.mul_sum]
    _ ≤ (A * B * C ^ n) * (16 * weight n) :=
      mul_le_mul_of_nonneg_left (weight_conv n) (by positivity)
    _ = _ := by ring

/-- Cubic convolution bound on the same weight. -/
theorem weight_conv_three (n : ℕ) : conv (conv weight weight) weight n ≤ 256 * weight n := by
  have h := conv_bound (a := conv weight weight) (b := weight) (A := 16) (B := 1) (C := 1)
    (by norm_num) (by norm_num) (by norm_num)
    (conv_nonneg (fun k => (weight_pos k).le) (fun k => (weight_pos k).le))
    (fun k => by simpa using weight_conv k) (fun k => by simp) n
  norm_num at h
  exact h

/-- Drop order zero, so the coefficient of order `n` contains only lower-order factors. -/
def positivePart (a : ℕ → ℝ) (k : ℕ) : ℝ := if k = 0 then 0 else a k

private def truncPos (a : ℕ → ℝ) (n k : ℕ) : ℝ := if 0 < k ∧ k < n then a k else 0

private theorem conv_congr_lower {a b c d : ℕ → ℝ} {n : ℕ}
    (ha0 : a 0 = 0) (hb0 : b 0 = 0) (hc0 : c 0 = 0) (hd0 : d 0 = 0)
    (ha : ∀ i < n, a i = c i) (hb : ∀ i < n, b i = d i) : conv a b n = conv c d n := by
  unfold conv
  apply Finset.sum_congr rfl
  intro i hi
  have hin := Finset.mem_range.mp hi
  by_cases hzero : i = 0
  · simp [hzero, ha0, hc0]
  · by_cases heq : i = n
    · simp [heq, hb0, hd0]
    · rw [ha i (by omega), hb (n - i) (by omega)]

private theorem positivePart_truncPos {a : ℕ → ℝ} {n k : ℕ} (h : k < n) :
    positivePart a k = truncPos a n k := by
  by_cases hk : k = 0
  · simp [positivePart, truncPos, hk]
  · simp [positivePart, truncPos, hk, Nat.pos_of_ne_zero hk, h]

private theorem conv_positivePart_truncPos {a : ℕ → ℝ} {n m : ℕ} (h : m ≤ n) :
    conv (positivePart a) (positivePart a) m = conv (truncPos a n) (truncPos a n) m := by
  apply conv_congr_lower
  · simp [positivePart]
  · simp [positivePart]
  · simp [truncPos]
  · simp [truncPos]
  · exact fun k hk => positivePart_truncPos (hk.trans_le h)
  · exact fun k hk => positivePart_truncPos (hk.trans_le h)

private theorem conv_three_positivePart_truncPos (a : ℕ → ℝ) (n : ℕ) :
    conv (conv (positivePart a) (positivePart a)) (positivePart a) n =
    conv (conv (truncPos a n) (truncPos a n)) (truncPos a n) n := by
  apply conv_congr_lower
  · simp [conv, positivePart]
  · simp [positivePart]
  · simp [conv, truncPos]
  · simp [truncPos]
  · exact fun i hi => conv_positivePart_truncPos hi.le
  · exact fun i hi => positivePart_truncPos hi

private theorem one_le_pow_weight (n : ℕ) : 1 ≤ 4 ^ n * weight n := by
  have h : (n : ℝ) + 1 ≤ 2 ^ n := by
    induction n with
    | zero => norm_num
    | succ n ih =>
      rw [Nat.cast_succ, pow_succ]
      nlinarith [Nat.cast_nonneg (α := ℝ) n]
  have hsq := pow_le_pow_left₀ (show 0 ≤ (n : ℝ) + 1 by positivity) h 2
  have hbase : (4 : ℝ) = 2 ^ 2 := by norm_num
  rw [← pow_mul, mul_comm n 2, pow_mul, ← hbase] at hsq
  unfold weight
  field_simp
  linarith

/-- Closure of the normalized quadratic/cubic recurrence, including analytic correction data.
The common nonnegative envelope `A` includes all positive-order correction factors. The forcing
and `A` can have different constants or rates by taking `D` and `L` to dominate both. -/
theorem recurrence_majorant {M A : ℕ → ℝ} {K D L : ℝ} {N : ℕ}
    (hK : 0 ≤ K) (hD : 0 ≤ D) (hL : 0 ≤ L)
    (hM : ∀ n, 0 ≤ M n) (hA : ∀ n, 0 ≤ A n)
    (known : ∀ n, 1 ≤ n → A n ≤ D * L ^ n)
    (recur : ∀ n, N ≤ n → 2 ≤ n →
      let a := positivePart (fun i => M i + A i)
      M n ≤ K * (M (n - 1) + conv a a n + conv (conv a a) a n) + D * L ^ n) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ n, 1 ≤ n → M n ≤ c * C ^ n * weight n := by
  let c : ℝ := 1 / (10000 * (K + 1))
  have hc : 0 < c := by dsimp [c]; positivity
  have hc_norm : c * (10000 * (K + 1)) = 1 := by
    dsimp [c]
    field_simp
  have hc₁ : c ≤ 1 := by nlinarith [mul_nonneg hc.le hK]
  have hKc : K * c ≤ 1 / 10000 := by nlinarith
  have hcoeff : K * (64 * c ^ 2 + 2048 * c ^ 3) ≤ c / 4 := by
    have hc₃ : c ^ 3 ≤ c ^ 2 := by
      calc
        c ^ 3 = c * c ^ 2 := by ring
        _ ≤ 1 * c ^ 2 := mul_le_mul_of_nonneg_right hc₁ (sq_nonneg c)
        _ = c ^ 2 := one_mul _
    calc
      _ ≤ K * (2112 * c ^ 2) :=
        mul_le_mul_of_nonneg_left (by linarith) hK
      _ = 2112 * (K * c) * c := by ring
      _ ≤ 2112 * (1 / 10000) * c := by gcongr
      _ ≤ c / 4 := by linarith
  let d : ℝ := 1 + 4 * D / c
  have hd : 1 ≤ d := by
    dsimp only [d]
    linarith [show 0 ≤ 4 * D / c by positivity]
  have hdD : D ≤ (c / 4) * d := by
    dsimp only [d]
    field_simp
    nlinarith
  let B : ℝ := ∑ k ∈ Finset.range (max N 2), M k / (c * weight k)
  have hB : 0 ≤ B := Finset.sum_nonneg fun k _ =>
    div_nonneg (hM k) (mul_nonneg hc.le (weight_pos k).le)
  let C : ℝ := 1 + 16 * K + 4 * L * d + B
  have hLd : 0 ≤ 4 * L * d := by positivity
  have hC₁ : 1 ≤ C := by dsimp only [C]; linarith
  have hC : 0 < C := by linarith
  have hCK : 16 * K ≤ C := by dsimp only [C]; linarith
  have hCL : 4 * L * d ≤ C := by dsimp only [C]; linarith
  have hCB : B ≤ C := by dsimp only [C]; linarith
  have hforce (n : ℕ) (hn : 1 ≤ n) : D * L ^ n ≤ (c / 4) * C ^ n * weight n := by
    have hdpow : d ≤ d ^ n := le_self_pow₀ hd (by omega)
    have hpow : (4 * L * d) ^ n ≤ C ^ n := pow_le_pow_left₀ hLd hCL n
    have hw := one_le_pow_weight n
    have hw₀ := (weight_pos n).le
    calc
      _ ≤ ((c / 4) * d) * L ^ n := mul_le_mul_of_nonneg_right hdD (by positivity)
      _ ≤ ((c / 4) * d ^ n) * L ^ n := by gcongr
      _ ≤ ((c / 4) * d ^ n) * L ^ n * (4 ^ n * weight n) := by
        simpa only [mul_one] using mul_le_mul_of_nonneg_left hw
          (show 0 ≤ ((c / 4) * d ^ n) * L ^ n by positivity)
      _ = (c / 4) * (4 * L * d) ^ n * weight n := by simp only [mul_pow]; ring
      _ ≤ _ := by gcongr
  have hinit (n : ℕ) (hn : 1 ≤ n) (hnmax : n < max N 2) :
      M n ≤ c * C ^ n * weight n := by
    have hnB : M n / (c * weight n) ≤ B :=
      Finset.single_le_sum (fun k _ => div_nonneg (hM k) (mul_nonneg hc.le (weight_pos k).le))
        (Finset.mem_range.mpr hnmax)
    have hnC : M n / (c * weight n) ≤ C ^ n :=
      hnB.trans (hCB.trans (le_self_pow₀ hC₁ (by omega)))
    calc
      M n ≤ C ^ n * (c * weight n) := (div_le_iff₀ (mul_pos hc (weight_pos n))).mp hnC
      _ = _ := by ring
  refine ⟨c, C, hc, hC, fun n => ?_⟩
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro hn
    by_cases hnmax : n < max N 2
    · exact hinit n hn hnmax
    have hnN : N ≤ n := le_trans (le_max_left N 2) (Nat.le_of_not_gt hnmax)
    have hn₂ : 2 ≤ n := le_trans (le_max_right N 2) (Nat.le_of_not_gt hnmax)
    let a := truncPos (fun i => M i + A i) n
    have ha₀ (i : ℕ) : 0 ≤ a i := by
      by_cases hi : 0 < i ∧ i < n
      · simpa only [a, truncPos, ite_eq_left hi] using add_nonneg (hM i) (hA i)
      · simp [a, truncPos, hi]
    have ha (i : ℕ) : a i ≤ (2 * c) * C ^ i * weight i := by
      have hw₀ := (weight_pos i).le
      by_cases hi : 0 < i ∧ i < n
      · have hi₁ : 1 ≤ i := hi.1
        calc
          a i = M i + A i := by simp [a, truncPos, hi]
          _ ≤ c * C ^ i * weight i + (c / 4) * C ^ i * weight i :=
            add_le_add (ih i hi.2 hi₁) ((known i hi₁).trans (hforce i hi₁))
          _ ≤ _ := by nlinarith [show 0 ≤ c * C ^ i * weight i by positivity]
      · simpa only [a, truncPos, ite_eq_right hi] using
          (show 0 ≤ (2 * c) * C ^ i * weight i by positivity)
    have hq (i : ℕ) : conv a a i ≤ (64 * c ^ 2) * C ^ i * weight i := by
      convert (conv_bound (show 0 ≤ 2 * c by positivity) (show 0 ≤ 2 * c by positivity)
        hC.le ha₀ ha ha i) using 1
      ring
    have ht : conv (conv a a) a n ≤ (2048 * c ^ 3) * C ^ n * weight n := by
      convert (conv_bound (show 0 ≤ 64 * c ^ 2 by positivity) (show 0 ≤ 2 * c by positivity)
        hC.le (conv_nonneg ha₀ ha₀) hq ha n) using 1
      ring
    have hwprev : weight (n - 1) ≤ 4 * weight n := by
      apply weight_le_four
      rw [Nat.cast_sub (show 1 ≤ n by omega), Nat.cast_one]
      linarith [show (2 : ℝ) ≤ n by exact_mod_cast hn₂]
    have hprevpow : C ^ (n - 1) * C = C ^ n := by
      rw [← pow_succ, show n - 1 + 1 = n by omega]
    have hprev : K * M (n - 1) ≤ (c / 4) * C ^ n * weight n := by
      have hwn := (weight_pos n).le
      calc
        _ ≤ K * (c * C ^ (n - 1) * weight (n - 1)) :=
          mul_le_mul_of_nonneg_left (ih (n - 1) (by omega) (by omega)) hK
        _ ≤ K * (c * C ^ (n - 1) * (4 * weight n)) := by gcongr
        _ = (4 * K) * (c * C ^ (n - 1) * weight n) := by ring
        _ ≤ (C / 4) * (c * C ^ (n - 1) * weight n) :=
          mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        _ = (c / 4) * C ^ n * weight n := by rw [← hprevpow]; ring
    have hconvs : K * (conv a a n + conv (conv a a) a n) ≤
        (c / 4) * C ^ n * weight n := by
      have hwn := (weight_pos n).le
      calc
        _ ≤ K * ((64 * c ^ 2) * C ^ n * weight n + (2048 * c ^ 3) * C ^ n * weight n) :=
          mul_le_mul_of_nonneg_left (add_le_add (hq n) ht) hK
        _ = (K * (64 * c ^ 2 + 2048 * c ^ 3)) * C ^ n * weight n := by ring
        _ ≤ _ := by gcongr
    have hstep := recur n hnN hn₂
    dsimp only at hstep
    rw [conv_positivePart_truncPos (le_refl n), conv_three_positivePart_truncPos] at hstep
    change M n ≤ K * (M (n - 1) + conv a a n + conv (conv a a) a n) + D * L ^ n at hstep
    linarith only [hstep, hprev, hconvs, hforce n hn, show 0 ≤ c * C ^ n * weight n by
      have hwn := (weight_pos n).le
      positivity]

/-- Absorb the top-order term after the localized estimates have been made uniform in the inset. -/
theorem recurrence_majorant_after_absorption {M A : ℕ → ℝ} {K D L E : ℝ} {N : ℕ}
    (hK : 0 ≤ K) (hD : 0 ≤ D) (hL : 0 ≤ L)
    (hM : ∀ n, 0 ≤ M n) (hA : ∀ n, 0 ≤ A n)
    (known : ∀ n, 1 ≤ n → A n ≤ D * L ^ n)
    (recur : ∀ n, N ≤ n → 2 ≤ n →
      let a := positivePart (fun i => M i + A i)
      M n ≤ K * (M (n - 1) + conv a a n + conv (conv a a) a n) + D * L ^ n +
        (E / (n : ℝ)) * M n) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ n, 1 ≤ n → M n ≤ c * C ^ n * weight n := by
  obtain ⟨m, hm⟩ := exists_nat_ge (2 * E)
  apply recurrence_majorant (K := 2 * K) (D := 2 * D) (L := L) (N := max N m)
    (by positivity) (by positivity) hL hM hA
  · intro n hn
    calc
      A n ≤ D * L ^ n := known n hn
      _ ≤ (2 * D) * L ^ n := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  · intro n hn hn₂
    have hnN : N ≤ n := (le_max_left N m).trans hn
    have hnm : (m : ℝ) ≤ (n : ℝ) := by exact_mod_cast (le_max_right N m).trans hn
    have hnpos : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
    have hcoeff : E / (n : ℝ) ≤ 1 / 2 := (div_le_iff₀ hnpos).mpr (by linarith)
    have htop := mul_le_mul_of_nonneg_right hcoeff (hM n)
    have hrec := recur n hnN hn₂
    dsimp only at hrec ⊢
    linarith

/-- The uncorrected recurrence is the case of zero analytic correction and zero forcing. -/
theorem recurrence_majorant_uncorrected {M : ℕ → ℝ} {K : ℝ} {N : ℕ}
    (hK : 0 ≤ K) (hM : ∀ n, 0 ≤ M n)
    (recur : ∀ n, N ≤ n → 2 ≤ n →
      let a := positivePart M
      M n ≤ K * (M (n - 1) + conv a a n + conv (conv a a) a n)) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ n, 1 ≤ n → M n ≤ c * C ^ n * weight n := by
  apply recurrence_majorant (A := fun _ => 0) (K := K) (D := 0) (L := 1) (N := N)
  · exact hK
  · norm_num
  · norm_num
  · exact hM
  · simp
  · simp
  · intro n hn hn₂
    simpa only [add_zero, zero_mul] using recur n hn hn₂

#print axioms weight_conv
#print axioms weight_conv_three
#print axioms recurrence_majorant
#print axioms recurrence_majorant_after_absorption
#print axioms recurrence_majorant_uncorrected

end

end EulerNonexistence.Majorant
