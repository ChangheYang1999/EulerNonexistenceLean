import DirichletMajorant

/-! The normalized factorial estimate with the shrinking half-inset loss. -/

open Set Finset

namespace CriticalEuler.DirichletGapFactorial

noncomputable section

private theorem half_inset_ratio {n : ℕ} (hn : 1 ≤ n) {σ : ℝ} (hσ : 0 < σ) :
    let s := σ*(n:ℝ)/((n:ℝ)+1)
    0 < s ∧ s < σ ∧ σ*(σ-s)⁻¹ = (n:ℝ)+1 ∧
      ∀ k ≤ n, (σ/s)^k ≤ Real.exp 1 := by
  intro s
  have hn₀ : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n from hn)
  have hnp : 0 < (n : ℝ)+1 := by positivity
  have hs : 0 < s := by dsimp [s]; positivity
  have hs' : s < σ := by
    exact (div_lt_iff₀ hnp).2 (by nlinarith)
  have hGap : σ-s = σ/((n:ℝ)+1) := by
    dsimp only [s]
    field_simp
    ring
  have hGap' : σ*(σ-s)⁻¹ = (n:ℝ)+1 := by
    rw [hGap,inv_div]
    field_simp
  have hRat : σ/s = (n:ℝ)⁻¹+1 := by
    dsimp [s]
    field_simp
    ring
  refine ⟨hs,hs',hGap',fun k hk => ?_⟩
  have hPow := pow_le_pow_left₀ (by positivity : 0 ≤ (n:ℝ)⁻¹+1)
    (Real.add_one_le_exp ((n:ℝ)⁻¹)) k
  rw [hRat]
  apply hPow.trans
  rw [← Real.exp_natCast_mul]
  apply Real.exp_le_exp.mpr
  have h : (k:ℝ)/(n:ℝ) ≤ 1 := (div_le_one hn₀).mpr (by exact_mod_cast hk)
  simpa only [div_eq_mul_inv,mul_comm] using h

private theorem elementary_inset_weight {σ s : ℝ} {n k : ℕ} (hs : s ≠ 0) (hk : k ≤ n) :
    σ^n = σ^(n-k)*(σ/s)^k*s^k := by
  rw [mul_assoc,div_pow,div_mul_cancel₀ _ (pow_ne_zero _ hs),← pow_add,Nat.sub_add_cancel hk]

private theorem factorial_predecessor {n : ℕ} (hn : 1 ≤ n) :
    ((n-1).factorial:ℝ) * (n:ℝ) = n.factorial := by
  have h₁ : n-1+1=n := Nat.sub_add_cancel hn
  conv_rhs => rw [← h₁,Nat.factorial_succ,Nat.cast_mul,h₁]
  ring

/-- An honest H² one-derivative cutoff loss and analytic Leibniz coefficient
growth yield a single factorial bound at a fixed positive half-inset. -/
theorem tangential_factorial_of_half_inset_step
    {E : ℕ → ℝ → ℝ} {σ₀ C P A : ℝ} (hσ₀ : 0 < σ₀)
    (hC : 1 ≤ C) (hP : 0 ≤ P) (hA : 0 ≤ A)
    (hNonneg : ∀ n s, s ∈ Ioc 0 σ₀ → 0 ≤ E n s)
    (hUnif : ∀ n, ∃ M, ∀ s ∈ Ioc 0 σ₀, E n s ≤ M)
    (hStep : ∀ n ≥ 1, ∀ s σ, 0 < s → s < σ → σ ≤ σ₀ →
      E n σ ≤ C*(P*A^n*n.factorial +
        (1+(σ-s)⁻¹+P)*E (n-1) s +
        P*(∑ j ∈ Finset.Ico 1 (n+1), (n.choose j : ℝ)*A^j*j.factorial*E (n-j) s))) :
    ∃ Q > 0, ∃ B > 0, ∀ n s, s ∈ Ioc 0 σ₀ → s^n*E n s ≤ Q*B^n*n.factorial := by
  let I := Ioc (0 : ℝ) σ₀
  let val : ℕ → ℝ → ℝ := fun n s => s^n*E n s/n.factorial
  let M : ℕ → ℝ := fun n => sSup (val n '' I)
  let R : ℝ := max 1 (σ₀*A)
  let J : ℝ := σ₀*(1+P)+2
  let e : ℝ := Real.exp 1
  let C₀ : ℝ := C*(P+e*J+P*e)
  have hI : σ₀ ∈ I := ⟨hσ₀,le_rfl⟩
  have hMne (n : ℕ) : (val n '' I).Nonempty := ⟨val n σ₀,⟨σ₀,hI,rfl⟩⟩
  have hMbd (n : ℕ) : BddAbove (val n '' I) := by
    obtain ⟨D,hD⟩ := hUnif n
    have hD₀ : 0 ≤ D := (hNonneg n σ₀ hI).trans (hD σ₀ hI)
    refine ⟨σ₀^n*D/n.factorial,?_⟩
    rintro _ ⟨s,hs,rfl⟩
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact mul_le_mul (pow_le_pow_left₀ hs.1.le hs.2 _) (hD s hs) (hNonneg n s hs)
      (pow_nonneg hσ₀.le _)
  have hAt (n : ℕ) (s : ℝ) (hs : s ∈ I) : s^n*E n s ≤ (n.factorial:ℝ)*M n := by
    have hBound : val n s ≤ M n := le_csSup (hMbd n) ⟨s,hs,rfl⟩
    have hFact : 0 < (n.factorial : ℝ) := by positivity
    exact ((div_le_iff₀ hFact).1 hBound).trans_eq (mul_comm _ _)
  have hM₀ (n : ℕ) : 0 ≤ M n := by
    have hNZ : 0 ≤ val n σ₀ := by
      dsimp [val]
      positivity [hNonneg n σ₀ hI]
    exact hNZ.trans (le_csSup (hMbd n) ⟨σ₀,hI,rfl⟩)
  have hR : 1 ≤ R := le_max_left _ _
  have he : 0 < e := Real.exp_pos _
  have hC₀ : 0 < C₀ := by
    dsimp [C₀,J]
    positivity
  have hRec (n : ℕ) (hn : 1 ≤ n) :
      M n ≤ C₀*R^n+C₀*(∑ j ∈ Finset.Ico 1 (n+1),R^j*M (n-j)) := by
    apply csSup_le (hMne n)
    rintro _ ⟨σ,hσ,rfl⟩
    let s := σ*(n:ℝ)/((n:ℝ)+1)
    obtain ⟨hs,hs',hGap,hRat⟩ := half_inset_ratio hn hσ.1
    have hFs : s ∈ I := ⟨hs,hs'.le.trans hσ.2⟩
    have hFact : 0 < (n.factorial : ℝ) := by positivity
    have hScale (k : ℕ) (hk : k ≤ n) :
        σ^n*E k s ≤ e*σ^(n-k)*k.factorial*M k := by
      rw [elementary_inset_weight hs.ne' hk]
      calc
        _ = (σ/s)^k*σ^(n-k)*(s^k*E k s) := by ring
        _ ≤ e*σ^(n-k)*(s^k*E k s) := by
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (hRat k hk) (pow_nonneg hσ.1.le _))
            (mul_nonneg (pow_nonneg hs.le _) (hNonneg k s hFs))
        _ ≤ e*σ^(n-k)*((k.factorial:ℝ)*M k) :=
          mul_le_mul_of_nonneg_left (hAt k s hFs) (mul_nonneg he.le (pow_nonneg hσ.1.le _))
        _ = _ := by ring
    have hRA : A*σ ≤ R := (mul_le_mul_of_nonneg_left hσ.2 hA).trans
      (by dsimp [R]; exact (mul_comm A σ₀).le.trans (le_max_right _ _))
    have hForce : σ^n*(P*A^n*n.factorial) ≤ n.factorial*(P*R^n) := by
      calc
        _ = (n.factorial:ℝ)*P*(A*σ)^n := by rw [mul_pow]; ring
        _ ≤ _ := by
          rw [← mul_assoc]
          apply mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (mul_nonneg hA hσ.1.le) hRA _)
          positivity
    have hPrevious : σ^n*((1+(σ-s)⁻¹+P)*E (n-1) s) ≤
        n.factorial * (e*J*M (n-1)) := by
      have hLoss : σ*(1+(σ-s)⁻¹+P) ≤ J*(n:ℝ) := by
        have hN : (1:ℝ) ≤ (n:ℝ) := by exact_mod_cast hn
        have hS := mul_le_mul_of_nonneg_right hσ.2 (by positivity : 0 ≤ 1+P)
        calc
          _ = σ*(1+P)+σ*(σ-s)⁻¹ := by ring
          _ = _ := by rw [hGap]
          _ ≤ J*(n:ℝ) := by
            dsimp [J]
            nlinarith [mul_nonneg (show 0 ≤ (n:ℝ)-1 by linarith)
              (show 0 ≤ σ₀*(1+P) by positivity)]
      have hThis := hScale (n-1) (Nat.sub_le _ _)
      rw [show n-(n-1)=1 by omega,pow_one] at hThis
      have hGapPos : 0 ≤ 1+(σ-s)⁻¹+P := by
        exact add_nonneg (add_nonneg zero_le_one (inv_nonneg.mpr (sub_nonneg.mpr hs'.le))) hP
      calc
        _ = (1+(σ-s)⁻¹+P)*(σ^n*E (n-1) s) := by ring
        _ ≤ (1+(σ-s)⁻¹+P)*(e*σ*(n-1).factorial*M (n-1)) :=
          mul_le_mul_of_nonneg_left hThis hGapPos
        _ = (σ*(1+(σ-s)⁻¹+P))*(e*(n-1).factorial*M (n-1)) := by ring
        _ ≤ (J*(n:ℝ))*(e*(n-1).factorial*M (n-1)) :=
          mul_le_mul_of_nonneg_right hLoss (mul_nonneg (mul_nonneg he.le (by positivity)) (hM₀ _))
        _ = _ := by
          calc
            _ = (((n-1).factorial:ℝ)*(n:ℝ))*(e*J*M (n-1)) := by ring
            _ = _ := by rw [factorial_predecessor hn]
    let S := Finset.Ico 1 (n+1)
    have hProduct (j : ℕ) (hj : j ∈ S) :
        σ^n*((n.choose j : ℝ)*A^j*j.factorial*E (n-j) s) ≤
          (n.factorial:ℝ)*e*(R^j*M (n-j)) := by
      have hjₙ : j ≤ n := Nat.le_of_lt_succ (Finset.mem_Ico.mp hj).2
      have hThis := hScale (n-j) (Nat.sub_le _ _)
      rw [show n-(n-j)=j by omega] at hThis
      have hFac : (n.choose j : ℝ)*j.factorial*(n-j).factorial = n.factorial := by
        exact_mod_cast Nat.choose_mul_factorial_mul_factorial hjₙ
      calc
        _ = ((n.choose j : ℝ)*A^j*j.factorial)*(σ^n*E (n-j) s) := by ring
        _ ≤ ((n.choose j : ℝ)*A^j*j.factorial)*(e*σ^j*(n-j).factorial*M (n-j)) :=
          mul_le_mul_of_nonneg_left hThis (by positivity)
        _ = ((n.choose j : ℝ)*j.factorial*(n-j).factorial)*e*((A*σ)^j*M (n-j)) := by
          rw [mul_pow]
          ring
        _ ≤ _ := by
          rw [hFac]
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (mul_nonneg hA hσ.1.le) hRA _) (hM₀ _)
    have hSProduct :
        σ^n*(P*(∑ j ∈ S, (n.choose j : ℝ)*A^j*j.factorial*E (n-j) s)) ≤
          (n.factorial:ℝ)*(P*e*(∑ j ∈ S,R^j*M (n-j))) := by
      have hS := sum_le_sum hProduct
      rw [← Finset.mul_sum,← Finset.mul_sum] at hS
      calc
        _ = P*(σ^n*∑ j ∈ S, (n.choose j : ℝ)*A^j*j.factorial*E (n-j) s) := by ring
        _ ≤ P*((n.factorial:ℝ)*e*∑ j ∈ S,R^j*M (n-j)) :=
          mul_le_mul_of_nonneg_left hS hP
        _ = _ := by ring
    have hSingle : M (n-1) ≤ ∑ j ∈ S,R^j*M (n-j) := by
      have hOne : 1 ∈ S := Finset.mem_Ico.mpr ⟨le_rfl,by omega⟩
      have hB := Finset.single_le_sum (f := fun j : ℕ => R^j*M (n-j))
        (fun j _ => mul_nonneg (pow_nonneg (zero_le_one.trans hR) _) (hM₀ _)) hOne
      change R^1*M (n-1) ≤ ∑ j ∈ S,R^j*M (n-j) at hB
      rw [pow_one] at hB
      exact (le_mul_of_one_le_left (hM₀ _) hR).trans hB
    have hS₀ : 0 ≤ ∑ j ∈ S,R^j*M (n-j) :=
      sum_nonneg (fun j _ => mul_nonneg (pow_nonneg (zero_le_one.trans hR) _) (hM₀ _))
    apply (div_le_iff₀ hFact).2
    change σ^n*E n σ ≤ (C₀*R^n+C₀*(∑ j ∈ S,R^j*M (n-j)))*n.factorial
    have hMain := mul_le_mul_of_nonneg_left (hStep n hn s σ hs hs' hσ.2) (pow_nonneg hσ.1.le n)
    calc
      _ ≤ C*(σ^n*(P*A^n*n.factorial) +
          σ^n*((1+(σ-s)⁻¹+P)*E (n-1) s) +
          σ^n*(P*(∑ j ∈ S, (n.choose j : ℝ)*A^j*j.factorial*E (n-j) s))) := by
        exact hMain.trans_eq (by ring)
      _ ≤ C*((n.factorial:ℝ)*(P*R^n)+
          n.factorial*(e*J*M (n-1))+
          n.factorial*(P*e*(∑ j ∈ S,R^j*M (n-j)))) :=
        mul_le_mul_of_nonneg_left (add_le_add (add_le_add hForce hPrevious) hSProduct)
          (zero_le_one.trans hC)
      _ ≤ C*((n.factorial:ℝ)*(P*R^n)+
          n.factorial*(e*J*(∑ j ∈ S,R^j*M (n-j)))+
          n.factorial*(P*e*(∑ j ∈ S,R^j*M (n-j)))) := by
        apply mul_le_mul_of_nonneg_left _ (zero_le_one.trans hC)
        gcongr
      _ ≤ _ := by
        dsimp only [C₀]
        have hL : 0 ≤ e*J+P*e := by positivity
        have hW : 0 ≤ P*∑ j ∈ S,R^j*M (n-j) := mul_nonneg hP hS₀
        have hU : 0 ≤ (e*J+P*e)*R^n := mul_nonneg hL (pow_nonneg (zero_le_one.trans hR) _)
        have hT : 0 ≤ C*(n.factorial:ℝ)*(P*∑ j ∈ S,R^j*M (n-j) + (e*J+P*e)*R^n) :=
          mul_nonneg (by positivity) (add_nonneg hW hU)
        nlinarith only [hT]
  obtain ⟨Q,hQ,B,hB,hGeom⟩ := DirichletMajorant.linear_analytic_majorant hC₀ hR hRec
  refine ⟨Q,hQ,B,zero_lt_one.trans_le hB,?_⟩
  intro n s hs
  exact (hAt n s hs).trans ((mul_le_mul_of_nonneg_left (hGeom n) (by positivity)).trans_eq (by ring))

end

end CriticalEuler.DirichletGapFactorial

#print axioms CriticalEuler.DirichletGapFactorial.tangential_factorial_of_half_inset_step
