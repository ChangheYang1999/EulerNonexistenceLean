import Mathlib

/-! A two-index factorial majorant for a scalar second-order elliptic recurrence. -/

open Finset
open scoped Nat

namespace CriticalEuler.MixedFactorialMajorant

private theorem choose_pair_le (i j a b : ℕ) :
    (i.choose a : ℝ)*(j.choose b : ℝ) ≤ ((i+j).choose (a+b) : ℝ) := by
  have h : i.choose a*j.choose b ≤ (i+j).choose (a+b) := by
    rw [Nat.add_choose_eq]
    exact Finset.single_le_sum (a := (a, b))
      (f := fun p : ℕ × ℕ => i.choose p.1 * j.choose p.2)
      (fun _ _ => Nat.zero_le _)
      (Finset.HasAntidiagonal.mem_antidiagonal.mpr rfl)
  exact_mod_cast h

private theorem choose_factorial_pair_le {i j a b : ℕ} (ha : a ≤ i) (hb : b ≤ j) :
    (i.choose a : ℝ)*(j.choose b : ℝ)*((a+b)! : ℝ)*((i+j-(a+b))! : ℝ) ≤ ((i+j)! : ℝ) := by
  calc
    _ ≤ ((i+j).choose (a+b) : ℝ)*((a+b)! : ℝ)*((i+j-(a+b))! : ℝ) := by
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (choose_pair_le i j a b) (by positivity)) (by positivity)
    _ = _ := by
      exact_mod_cast Nat.choose_mul_factorial_mul_factorial (show a+b ≤ i+j by omega)

private theorem half_geom_le (n : ℕ) : (∑ a ∈ range n, (1/2 : ℝ)^a) ≤ 2 := by
  have h : (∑ a ∈ range n, (1/2 : ℝ)^a) = 2-2*(1/2 : ℝ)^n := by
    induction n with
    | zero => norm_num
    | succ n ih =>
      rw [sum_range_succ,ih,pow_succ]
      ring
  rw [h]
  apply sub_le_self
  positivity

private theorem double_half_geom_le (i j : ℕ) :
    (∑ a ∈ range (i+1), ∑ b ∈ range (j+1), (1/2 : ℝ)^(a+b)) ≤ 4 := by
  simp_rw [pow_add,← mul_sum,← sum_mul]
  calc
    _ ≤ (2 : ℝ)*2 := mul_le_mul (half_geom_le _) (half_geom_le _)
      (Finset.sum_nonneg (fun _ _ => by positivity)) (by norm_num)
    _ = _ := by norm_num

/-- Scale of the analytic estimate. The extra factor (2^j) allows the
same-total-order transfer from the normal derivative to the tangential one. -/
noncomputable def scale (Q B : ℝ) (i j : ℕ) : ℝ :=
  Q*B^(i+j)*(2 : ℝ)^j*((i+j)! : ℝ)

private theorem scale_nonneg {Q B : ℝ} (hQ : 0 ≤ Q) (hB : 0 ≤ B) (i j : ℕ) :
    0 ≤ scale Q B i j := by unfold scale; positivity

private theorem convolution_term_le {W : ℕ → ℕ → ℝ} {Q B A : ℝ}
    (hQ : 0 ≤ Q) (hB : 0 ≤ B) (hA : 0 ≤ A) (hAB : A ≤ B/2)
    {i j a b : ℕ} (ha : a ≤ i) (hb : b ≤ j)
    (hW : W (i-a) (j-b) ≤ scale Q B (i-a) (j-b)) :
    (i.choose a : ℝ)*(j.choose b : ℝ)*A^(a+b)*((a+b)! : ℝ)*W (i-a) (j-b) ≤
      scale Q B i j*(1/2 : ℝ)^(a+b) := by
  let m := i+j
  let k := a+b
  have hk : k ≤ m := by dsimp [k,m]; omega
  have hind : i-a+(j-b) = m-k := by dsimp [k,m]; omega
  have hC : 0 ≤ (i.choose a : ℝ)*(j.choose b : ℝ)*A^k*(k.factorial : ℝ) := by positivity
  have hA' : A^k ≤ (B/2)^k := pow_le_pow_left₀ hA hAB _
  have hTwo : (2 : ℝ)^(j-b) ≤ (2 : ℝ)^j := pow_le_pow_right₀ (by norm_num) (by omega)
  change (i.choose a : ℝ)*(j.choose b : ℝ)*A^k*(k.factorial : ℝ)*W (i-a) (j-b) ≤ _
  calc
    _ ≤ (i.choose a : ℝ)*(j.choose b : ℝ)*A^k*(k.factorial : ℝ)*scale Q B (i-a) (j-b) :=
      mul_le_mul_of_nonneg_left hW hC
    _ ≤ (i.choose a : ℝ)*(j.choose b : ℝ)*(B/2)^k*(k.factorial : ℝ)*
        (Q*B^(m-k)*(2 : ℝ)^j*((m-k)! : ℝ)) := by
      unfold scale
      rw [hind]
      gcongr
    _ = (Q*B^m*(2 : ℝ)^j)*((i.choose a : ℝ)*(j.choose b : ℝ)*(k.factorial : ℝ)*((m-k)! : ℝ))*
        (1/2 : ℝ)^k := by
      have hPow : (B/2)^k * B^(m-k) = B^m*(1/2 : ℝ)^k := by
        rw [show B/2 = B*(1/2) by ring,mul_pow,mul_right_comm,← pow_add,Nat.add_sub_of_le hk]
      calc
        _ = (Q*(2 : ℝ)^j)*((i.choose a : ℝ)*(j.choose b : ℝ)*(k.factorial : ℝ)*((m-k)! : ℝ))*
            ((B/2)^k*B^(m-k)) := by ring
        _ = _ := by rw [hPow]; ring
    _ ≤ _ := by
      unfold scale
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (choose_factorial_pair_le ha hb) (by positivity)) (by positivity)

private theorem convolution_le {W : ℕ → ℕ → ℝ} {Q B A : ℝ}
    (hQ : 0 ≤ Q) (hB : 0 ≤ B) (hA : 0 ≤ A) (hAB : A ≤ B/2)
    (i j : ℕ)
    (hW : ∀ a ≤ i, ∀ b ≤ j, W (i-a) (j-b) ≤ scale Q B (i-a) (j-b)) :
    (∑ a ∈ range (i+1), ∑ b ∈ range (j+1),
      (i.choose a : ℝ)*(j.choose b : ℝ)*A^(a+b)*((a+b)! : ℝ)*W (i-a) (j-b)) ≤
      4*scale Q B i j := by
  calc
    _ ≤ ∑ a ∈ range (i+1), ∑ b ∈ range (j+1), scale Q B i j*(1/2 : ℝ)^(a+b) := by
      apply Finset.sum_le_sum
      intro a ha
      apply Finset.sum_le_sum
      intro b hb
      have ha' : a ≤ i := Nat.le_of_lt_succ (Finset.mem_range.mp ha)
      have hb' : b ≤ j := Nat.le_of_lt_succ (Finset.mem_range.mp hb)
      exact convolution_term_le hQ hB hA hAB ha' hb' (hW a ha' b hb')
    _ = scale Q B i j * (∑ a ∈ range (i+1), ∑ b ∈ range (j+1), (1/2 : ℝ)^(a+b)) := by
      simp_rw [Finset.mul_sum]
    _ ≤ 4*scale Q B i j := by
      rw [mul_comm 4]
      exact mul_le_mul_of_nonneg_left (double_half_geom_le i j) (scale_nonneg hQ hB i j)

private theorem standalone_le_scale {P Q A B : ℝ}
    (hP : 0 ≤ P) (hPQ : P ≤ Q) (hA : 0 ≤ A) (hAB : A ≤ B) (i j : ℕ) :
    P*A^(i+j)*((i+j)! : ℝ) ≤ scale Q B i j := by
  have hSingle : (1 : ℝ) ≤ (2 : ℝ)^j := one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
  have hA' : A^(i+j) ≤ B^(i+j) := pow_le_pow_left₀ hA hAB _
  have hQ : 0 ≤ Q := hP.trans hPQ
  have hB : 0 ≤ B := hA.trans hAB
  calc
    _ = P*A^(i+j)*1*((i+j)! : ℝ) := by ring
    _ ≤ _ := by unfold scale; gcongr

/-- Actual mixed derivative recurrence with two given tangential rows.
The same-total-order term uses a smaller second index; all convolution
terms have smaller total order. -/
theorem mixed_factorial_bound
    {W : ℕ → ℕ → ℝ} {P A : ℝ} (hP : 0 ≤ P) (hA : 0 ≤ A)
    (hBase : ∀ i j, j ≤ 1 → W i j ≤ P*A^(i+j)*((i+j)! : ℝ))
    (hPDE : ∀ i j, W i (j+2) ≤ W (i+2) j + P*A^(i+j)*((i+j)! : ℝ) +
      P*(∑ a ∈ range (i+1), ∑ b ∈ range (j+1),
        (i.choose a : ℝ)*(j.choose b : ℝ)*A^(a+b)*((a+b)! : ℝ)*W (i-a) (j-b))) :
    ∃ Q B : ℝ, 0 < Q ∧ 0 < B ∧ ∀ i j, W i j ≤ Q*B^(i+j)*(2 : ℝ)^j*((i+j)! : ℝ) := by
  let Q := P+1
  let B := 2*(A+P+1)
  have hQ : 0 < Q := by dsimp [Q]; positivity
  have hB : 0 < B := by dsimp [B]; positivity
  have hAB : A ≤ B/2 := by dsimp [B]; linarith
  have hAB' : A ≤ B := by dsimp [B]; linarith
  have hPQ : P ≤ Q := by dsimp [Q]; linarith
  have hB₁ : 1 ≤ B := by dsimp [B]; linarith
  have hB₂ : 1 ≤ B^2 := by nlinarith
  have hBP : 2*P ≤ B^2 := by
    have h := mul_nonneg hB.le (sub_nonneg.mpr hB₁)
    dsimp [B] at *
    nlinarith
  have hBudgets (i j : ℕ) :
      4*scale Q B (i+2) j = scale Q B i (j+2) ∧
      4*scale Q B i j ≤ scale Q B i (j+2) ∧
      8*P*scale Q B i j ≤ scale Q B i (j+2) := by
    have hEq : i+(j+2) = (i+2)+j := by omega
    have hScale : scale Q B i (j+2) = 4*B^2*Q*B^(i+j)*(2 : ℝ)^j*((i+j+2)! : ℝ) := by
      unfold scale
      rw [show i+(j+2) = (i+j)+2 by omega,pow_add,pow_add (2 : ℝ) j 2]
      ring
    constructor
    · unfold scale
      rw [hEq,pow_add (2 : ℝ) j 2]
      ring
    have hFact : ((i+j)! : ℝ) ≤ ((i+j+2)! : ℝ) := by
      exact_mod_cast Nat.factorial_le (show i+j ≤ i+j+2 by omega)
    have hLarge : (4*B^2)*scale Q B i j ≤ scale Q B i (j+2) := by
      rw [hScale]
      unfold scale
      calc
        _ = (4*B^2*Q*B^(i+j)*(2 : ℝ)^j)*((i+j)! : ℝ) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hFact (by positivity)
    have hNonneg := scale_nonneg hQ.le hB.le i j
    exact ⟨(mul_le_mul_of_nonneg_right (by linarith : (4 : ℝ) ≤ 4*B^2) hNonneg).trans hLarge,
      (mul_le_mul_of_nonneg_right (by linarith : 8*P ≤ 4*B^2) hNonneg).trans hLarge⟩
  have hAll (n : ℕ) : ∀ i j, i+j = n → W i j ≤ scale Q B i j := by
    induction n using Nat.strong_induction_on with
    | ind n hn =>
      intro i j
      induction j using Nat.strong_induction_on generalizing i with
      | ind j hj =>
        intro hij
        by_cases hSmall : j ≤ 1
        · exact (hBase i j hSmall).trans (standalone_le_scale hP hPQ hA hAB' i j)
        obtain ⟨k,hk⟩ : ∃ k : ℕ, j = k+2 := ⟨j-2,by omega⟩
        subst j
        have hPrev := hj k (by omega) (i+2) (by omega)
        have hLower (a : ℕ) (ha : a ≤ i) (b : ℕ) (hb : b ≤ k) :
            W (i-a) (k-b) ≤ scale Q B (i-a) (k-b) :=
          hn (i-a+(k-b)) (by omega) (i-a) (k-b) rfl
        have hConv := convolution_le hQ.le hB.le hA hAB i k hLower
        have hSource := standalone_le_scale hP hPQ hA hAB' i k
        obtain ⟨hSame,hSingle,hMixed⟩ := hBudgets i k
        have h := (hPDE i k).trans
          (add_le_add (add_le_add hPrev hSource) (mul_le_mul_of_nonneg_left hConv hP))
        linarith only [h,hSame,hSingle,hMixed]
  exact ⟨Q,B,hQ,hB,fun i j => hAll (i+j) i j rfl⟩

end CriticalEuler.MixedFactorialMajorant
