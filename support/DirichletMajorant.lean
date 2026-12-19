import Mathlib

/-! Linear geometric majorant for factorial-normalized tangential boundary jets. -/

open Finset

namespace CriticalEuler.DirichletMajorant

noncomputable section

/-- The normalized discrete estimate with analytic coefficients propagates
a geometric bound, uniformly in the tangential derivative order. -/
theorem linear_analytic_majorant
    {a : ℕ → ℝ} {C R : ℝ} (hC : 0 < C) (hR : 1 ≤ R)
    (hRec : ∀ n ≥ 1, a n ≤ C*R^n+C*(∑ j ∈ Ico 1 (n+1), R^j*a (n-j))) :
    ∃ P > 0, ∃ B ≥ 1, ∀ n, a n ≤ P*B^n := by
  let d := 2+4*C
  let B := R*d
  let P := max (a 0) (2*C)
  let s : ℝ := 1/d
  have hd : 0 < d := by positivity
  have hR₀ : 0 < R := zero_lt_one.trans_le hR
  have hB : 0 < B := mul_pos hR₀ hd
  have hP : 0 < P := (by positivity : 0 < 2*C).trans_le (le_max_right _ _)
  have hRb : R ≤ B := by
    exact (le_mul_iff_one_le_right hR₀).mpr (show 1 ≤ d by dsimp [d]; linarith)
  have hs : 0 < s := one_div_pos.mpr hd
  have hsB : R = B*s := by
    dsimp [B,s]
    field_simp [hd.ne']
  have hsHalf : s ≤ 1/2 := by
    apply (div_le_iff₀ hd).2
    dsimp [d]
    linarith
  have hsOne : s < 1 := hsHalf.trans_lt (by norm_num)
  have hSum (n : ℕ) : C*(∑ j ∈ Ico 1 (n+1),s^j) ≤ 1/2 := by
    have hGeom := geom_sum_Ico_le_of_lt_one (m := 1) (n := n+1) hs.le hsOne
    rw [pow_one] at hGeom
    have hBound : s/(1-s) ≤ 2*s := by
      apply (div_le_iff₀ (sub_pos.mpr hsOne)).2
      nlinarith [mul_nonneg hs.le (show 0 ≤ 1-2*s by linarith)]
    calc
      _ ≤ C * (s/(1-s)) := mul_le_mul_of_nonneg_left hGeom hC.le
      _ ≤ C * (2*s) := mul_le_mul_of_nonneg_left hBound hC.le
      _ = (2*C)/d := by dsimp [s]; ring
      _ ≤ _ := (div_le_iff₀ hd).mpr (by dsimp [d]; linarith)
  refine ⟨P,hP,B,hR.trans hRb,?_⟩
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hn : n = 0
    · subst n
      simpa only [pow_zero,mul_one] using (le_max_left (a 0) (2*C))
    have hn₁ : 1 ≤ n := Nat.pos_of_ne_zero hn
    have hConvolution :
        (∑ j ∈ Ico 1 (n+1), R^j*a (n-j)) ≤
          (P*B^n)*(∑ j ∈ Ico 1 (n+1),s^j) := by
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro j hj
      have hj₁ : 1 ≤ j := (mem_Ico.mp hj).1
      have hj₂ : j ≤ n := Nat.le_of_lt_succ (mem_Ico.mp hj).2
      calc
        _ ≤ R^j*(P*B^(n-j)) := mul_le_mul_of_nonneg_left
          (ih _ (Nat.sub_lt (Nat.pos_of_ne_zero hn) hj₁)) (pow_nonneg hR₀.le _)
        _ = (P*B^n)*s^j := by
          rw [hsB,mul_pow]
          calc
            _ = (P*(B^(n-j)*B^j))*s^j := by ring
            _ = _ := by rw [← pow_add,Nat.sub_add_cancel hj₂]
    have hForcing : C*R^n ≤ (P*B^n)/2 := by
      have hCP : C ≤ P/2 := by linarith [le_max_right (a 0) (2*C)]
      calc
        _ ≤ (P/2)*B^n := mul_le_mul hCP (pow_le_pow_left₀ hR₀.le hRb _)
          (pow_nonneg hR₀.le _) (by positivity)
        _ = _ := by ring
    have hSeries : C*(∑ j ∈ Ico 1 (n+1), R^j*a (n-j)) ≤ (P*B^n)/2 := by
      calc
        _ ≤ C*((P*B^n)*(∑ j ∈ Ico 1 (n+1),s^j)) :=
          mul_le_mul_of_nonneg_left hConvolution hC.le
        _ = (P*B^n)*(C*(∑ j ∈ Ico 1 (n+1),s^j)) := by ring
        _ ≤ (P*B^n)*(1/2) := mul_le_mul_of_nonneg_left (hSum n) (by positivity)
        _ = _ := by ring
    exact (hRec n hn₁).trans ((add_le_add hForcing hSeries).trans_eq (by ring))

end

end CriticalEuler.DirichletMajorant

#print axioms CriticalEuler.DirichletMajorant.linear_analytic_majorant
