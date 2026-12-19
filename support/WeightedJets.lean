import CharacteristicBootstrap
import NormalGain

/-! Fixed-order derivatives of the actual scalar weighted pullback. -/

open Set Filter
open scoped ContDiff BigOperators Topology

namespace EulerNonexistence.WeightedJets

open CharacteristicBootstrap
open NormalGain (coefficientEnvelope)

theorem snd_iterated_norm_le {g : ℝ → ℝ} {i : ℕ} {p : ℝ × ℝ}
    (hg : ContDiff ℝ (i : ℕ) g) :
    ‖iteratedFDeriv ℝ i (g ∘ Prod.snd) p‖ ≤ ‖iteratedDeriv i g p.2‖ := by
  let L := ContinuousLinearMap.snd ℝ ℝ ℝ
  change ‖iteratedFDeriv ℝ i (g ∘ L) p‖ ≤ _
  rw [L.iteratedFDeriv_comp_right hg p le_rfl, ← norm_iteratedFDeriv_eq_norm_iteratedDeriv]
  have hcomp := ContinuousMultilinearMap.norm_compContinuousLinearMap_le
    (iteratedFDeriv ℝ i g (L p)) (fun _ => L)
  refine hcomp.trans ?_
  have hL : ‖L‖ ≤ 1 := ContinuousLinearMap.norm_snd_le ℝ ℝ ℝ
  refine (mul_le_mul_of_nonneg_left (by
    rw [Finset.prod_const]
    exact pow_le_one₀ (norm_nonneg L) hL)
    (norm_nonneg _)).trans_eq (mul_one _)

private theorem compose_derivative_on_open {P : (ℝ × ℝ) → (ℝ × ℝ)} {w : (ℝ × ℝ) → ℝ}
    {x : ℝ × ℝ} {U V : Set (ℝ × ℝ)} (hU : IsOpen U) (hV : IsOpen V)
    (hx : x ∈ U) (hUV : MapsTo P U V)
    (hP : ContDiff ℝ 3 P) (hw : ContDiffOn ℝ 3 w V)
    {m : ℕ} (hm : m ≤ 3) {C D : ℝ}
    (hC : ∀ i ≤ m, ‖iteratedFDeriv ℝ i w (P x)‖ ≤ C)
    (hD : ∀ i, 1 ≤ i → i ≤ m → ‖iteratedFDeriv ℝ i P x‖ ≤ D ^ i) :
    ‖iteratedFDeriv ℝ m (w ∘ P) x‖ ≤ (m.factorial : ℝ) * C * D ^ m := by
  have hm' : (m : WithTop ℕ∞) ≤ 3 := by exact_mod_cast hm
  have hEqW (i : ℕ) (hi : i ≤ m) :
      iteratedFDerivWithin ℝ i w V (P x) = iteratedFDeriv ℝ i w (P x) :=
    iteratedFDerivWithin_eq_iteratedFDeriv hV.uniqueDiffOn
      ((hw.contDiffAt (hV.mem_nhds (hUV hx))).of_le ((by exact_mod_cast hi : (i : WithTop ℕ∞) ≤ m).trans hm'))
      (hUV hx)
  have hEqP (i : ℕ) (hi : i ≤ m) :
      iteratedFDerivWithin ℝ i P U x = iteratedFDeriv ℝ i P x :=
    iteratedFDerivWithin_eq_iteratedFDeriv hU.uniqueDiffOn
      (hP.contDiffAt.of_le ((by exact_mod_cast hi : (i : WithTop ℕ∞) ≤ m).trans hm')) hx
  have h := norm_iteratedFDerivWithin_comp_le hw hP.contDiffOn hm'
    hV.uniqueDiffOn hU.uniqueDiffOn hUV hx
    (fun i hi => (congrArg norm (hEqW i hi)).le.trans (hC i hi))
    (fun i hi him => (congrArg norm (hEqP i him)).le.trans (hD i hi him))
  rw [iteratedFDerivWithin_eq_iteratedFDeriv hU.uniqueDiffOn
    (((hw.contDiffAt (hV.mem_nhds (hUV hx))).comp x hP.contDiffAt).of_le hm') hx] at h
  exact h

/-- The actual first three derivatives of the kernel have the same order-dependent
exponential and polynomial factor as the manuscript. The source comprises only
the existing first three derivatives of the chosen normal jet. -/
theorem weighted_pullback_derivative_envelope
    {P : (ℝ × ℝ) → (ℝ × ℝ)} {w : (ℝ × ℝ) → ℝ} {L : ℝ → ℝ} {x : ℝ × ℝ}
    {n m : ℕ} (hm : m ≤ 3) {A D ε u : ℝ}
    (hA : 1 ≤ A) (hu : 0 ≤ u) (hD : 0 ≤ D) (hε : ε ≤ D)
    (hL : ContDiff ℝ 3 L) (hP : ContDiff ℝ 3 P) (hw : ContDiffAt ℝ 3 w (P x))
    (hLog : L x.2 ≤ -(3 / 2 - ε) * u)
    (hLogJets : ∀ i, 1 ≤ i → i ≤ 3 →
      ‖iteratedDeriv i L x.2‖ ≤ A * u * Real.exp ((i : ℝ) * ε * u))
    (hPJets : ∀ i, 1 ≤ i → i ≤ 3 →
      ‖iteratedFDeriv ℝ i P x‖ ≤ A ^ i * Real.exp ((i : ℝ) * D * u)) :
    ‖iteratedFDeriv ℝ m (fun p : ℝ × ℝ => Real.exp (L p.2) ^ n * w (P p)) x‖ ≤
      1152 * A ^ 6 * coefficientEnvelope ε (6 * D) n u *
        (∑ i ∈ Finset.range 4, ‖iteratedFDeriv ℝ i w (P x)‖) := by
  let g := fun t => Real.exp (L t) ^ n
  let v : (ℝ × ℝ) → ℝ := g ∘ Prod.snd
  let W := w ∘ P
  let Z := A * Real.exp (D * u)
  let T := 1 + (n : ℝ) * u
  let J := ∑ i ∈ Finset.range 4, ‖iteratedFDeriv ℝ i w (P x)‖
  let E := Real.exp ((n : ℝ) * L x.2)
  have hJ : 0 ≤ J := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hZ : 1 ≤ Z := by
    have hd := Real.one_le_exp (mul_nonneg hD hu)
    simpa using mul_le_mul hA hd zero_le_one (zero_le_one.trans hA)
  have hT : 1 ≤ T := le_add_of_nonneg_right (by positivity)
  have hG : ContDiff ℝ 3 g := ((Real.contDiff_exp.comp hL).pow n)
  have hV : ContDiff ℝ 3 v := hG.comp contDiff_snd
  obtain ⟨V, hVopen, hxV, hwVi⟩ := hw.contDiffOn' (m := 3) le_rfl (by simp)
  have hwV : ContDiffOn ℝ 3 w V := hwVi.mono fun _ hy => ⟨Or.inr trivial, hy⟩
  let U := P ⁻¹' V
  have hUopen : IsOpen U := hVopen.preimage hP.continuous
  have hxU : x ∈ U := hxV
  have hMaps : MapsTo P U V := fun _ h => h
  have hZpow (i : ℕ) : Z ^ i = A ^ i * Real.exp ((i : ℝ) * D * u) := by
    simp only [Z, mul_pow, ← Real.exp_natCast_mul, mul_assoc]
  have hWbound (i : ℕ) (hi : i ≤ 3) : ‖iteratedFDeriv ℝ i W x‖ ≤ 6 * J * Z ^ 3 := by
    have hcmp := compose_derivative_on_open hUopen hVopen hxU hMaps hP hwV hi
      (C := J) (D := Z) (fun j hj => Finset.single_le_sum (f := fun j => ‖iteratedFDeriv ℝ j w (P x)‖)
        (fun _ _ => norm_nonneg _) (Finset.mem_range.mpr (by omega)))
      (fun j hj hj' => (hPJets j hj (hj'.trans hi)).trans_eq (hZpow j).symm)
    have hf : ((i.factorial : ℕ) : ℝ) ≤ 6 := by
      exact_mod_cast (Nat.factorial_le hi : i.factorial ≤ 6)
    exact hcmp.trans (by gcongr)
  have hVbound (i : ℕ) (hi : i ≤ 3) : ‖iteratedFDeriv ℝ i v x‖ ≤ 6 * E * Z ^ 3 * T ^ 3 := by
    have hi' : (i : WithTop ℕ∞) ≤ 3 := by exact_mod_cast hi
    have h1 := snd_iterated_norm_le (p := x) (hG.of_le hi')
    have h2 := normal_contraction_power_derivative_bound (b := x.2) n i hu hA (hL.of_le hi')
      (fun j hj hj' => hLogJets j hj (hj'.trans hi))
    have hExp : Real.exp ((i : ℝ) * ε * u) ≤ Real.exp ((i : ℝ) * D * u) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hε (by positivity)) hu)
    have hf : ((i.factorial : ℕ) : ℝ) ≤ 6 := by
      exact_mod_cast (Nat.factorial_le hi : i.factorial ≤ 6)
    have h3 : (i.factorial : ℝ) * E * A ^ i * T ^ i * Real.exp ((i : ℝ) * ε * u) ≤
        (i.factorial : ℝ) * E * A ^ i * T ^ i * Real.exp ((i : ℝ) * D * u) := by
      gcongr
    have h4 : (i.factorial : ℝ) * E * A ^ i * T ^ i * Real.exp ((i : ℝ) * D * u) =
        (i.factorial : ℝ) * E * Z ^ i * T ^ i := by rw [hZpow]; ring
    exact ((h1.trans h2).trans (h3.trans_eq h4)).trans (by gcongr <;> assumption)
  have hm' : (m : WithTop ℕ∞) ≤ 3 := by exact_mod_cast hm
  have hDx := norm_iteratedFDerivWithin_mul_le hV.contDiffOn (hwV.comp hP.contDiffOn hMaps)
    hUopen.uniqueDiffOn hxU hm'
  have hat {f : (ℝ × ℝ) → ℝ} (hf : ContDiffAt ℝ 3 f x) (i : ℕ) (hi : i ≤ 3) :
      iteratedFDerivWithin ℝ i f U x = iteratedFDeriv ℝ i f x :=
    iteratedFDerivWithin_eq_iteratedFDeriv hUopen.uniqueDiffOn
      (hf.of_le (by exact_mod_cast hi)) hxU
  have hWa : ContDiffAt ℝ 3 W x := hw.comp x hP.contDiffAt
  rw [hat (hV.contDiffAt.mul hWa) m hm] at hDx
  let C := 8 * (6 * E * Z ^ 3 * T ^ 3) * (6 * J * Z ^ 3)
  have hE : 0 ≤ E := (Real.exp_pos _).le
  have hZ₀ := zero_le_one.trans hZ
  have hT₀ := zero_le_one.trans hT
  have hsum : (∑ i ∈ Finset.range (m + 1), (m.choose i : ℝ) *
        ‖iteratedFDerivWithin ℝ i v U x‖ * ‖iteratedFDerivWithin ℝ (m - i) W U x‖) ≤
      (m + 1 : ℝ) * C := by
    calc
      _ ≤ ∑ _i ∈ Finset.range (m + 1), C := by
        apply Finset.sum_le_sum
        intro i hi
        have hi' : i ≤ m := by simpa using hi
        have hhead : (m.choose i : ℝ) ≤ 8 := by
          exact_mod_cast ((Nat.choose_le_two_pow m i).trans (by
            calc (2 : ℕ) ^ m ≤ 2 ^ 3 := Nat.pow_le_pow_right (by decide) hm
                 _ = 8 := by decide))
        rw [hat hV.contDiffAt i (hi'.trans hm), hat hWa (m - i) (by omega)]
        dsimp only [C]
        exact mul_le_mul (mul_le_mul hhead (hVbound i (hi'.trans hm)) (norm_nonneg _) (by norm_num))
          (hWbound (m - i) (by omega)) (norm_nonneg _) (by positivity)
      _ = _ := by simp [nsmul_eq_mul, Nat.cast_add]
  have h4 : (m + 1 : ℝ) ≤ 4 := by exact_mod_cast (show m + 1 ≤ 4 by omega)
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hEbound : E ≤ Real.exp (-(n : ℝ) * (3 / 2 - ε) * u) :=
    Real.exp_le_exp.mpr (by simpa only [mul_neg, neg_mul, mul_assoc] using
      mul_le_mul_of_nonneg_left hLog (show 0 ≤ (n : ℝ) by positivity))
  calc
    _ ≤ (m + 1 : ℝ) * C := hDx.trans hsum
    _ ≤ 4 * C := mul_le_mul_of_nonneg_right h4 hC
    _ = 1152 * A ^ 6 * (T ^ 3 * E * Real.exp (6 * D * u)) * J := by
      have hz : Z ^ 6 = A ^ 6 * Real.exp (6 * D * u) := by
        exact hZpow 6
      have hz' : Z ^ 3 * Z ^ 3 = Z ^ 6 := by ring
      dsimp only [C]
      calc
        _ = 1152 * (Z ^ 3 * Z ^ 3) * (T ^ 3 * E) * J := by ring
        _ = _ := by rw [hz', hz]; ring
    _ ≤ _ := by
      unfold coefficientEnvelope
      rw [Real.exp_add]
      change _ ≤ 1152 * A ^ 6 *
        (T ^ 3 * (Real.exp (-(n : ℝ) * (3 / 2 - ε) * u) * Real.exp (6 * D * u))) * J
      rw [← mul_assoc (T ^ 3)]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hEbound (by positivity))
          (Real.exp_pos _).le) (by positivity)) hJ

/-- Convert the scalar normal contraction and phase estimates into genuine spatial
Fréchet derivative bounds for the triangular backward chart. -/
theorem triangular_pullback_growth_at_finite_order
    {β φ : ℝ → ℝ} {p : ℝ × ℝ} {C B D u : ℝ} {r : ℕ}
    (hC : 1 ≤ C) (hB : ‖p.1‖ ≤ B) (hD : 0 ≤ D) (hu : 0 ≤ u)
    (hβ : ContDiff ℝ (r : ℕ) β) (hφ : ContDiff ℝ (r : ℕ) φ)
    (hβBounds : ∀ k ≤ r, ‖iteratedDeriv k β p.2‖ ≤ C * Real.exp ((k : ℝ) * D * u))
    (hφBounds : ∀ k, 1 ≤ k → k ≤ r → ‖iteratedDeriv k φ p.2‖ ≤ C * Real.exp ((k : ℝ) * D * u))
    (m : ℕ) (hm₁ : 1 ≤ m) (hmr : m ≤ r) :
    ‖iteratedFDeriv ℝ m (fun x : ℝ × ℝ => (x.1 * β x.2, φ x.2)) p‖ ≤
      ((r + 1 : ℝ) * 2^r * (B + 1) * C) ^ m * Real.exp ((m : ℝ) * D * u) := by
  let X := ContinuousLinearMap.fst ℝ ℝ ℝ
  let V : (ℝ × ℝ) → ℝ := β ∘ Prod.snd
  let W : (ℝ × ℝ) → ℝ := φ ∘ Prod.snd
  have hX : ContDiff ℝ (r : ℕ) X := X.contDiff
  have hV : ContDiff ℝ (r : ℕ) V := hβ.comp contDiff_snd
  have hW : ContDiff ℝ (r : ℕ) W := hφ.comp contDiff_snd
  have hB₀ := (norm_nonneg p.1).trans hB
  have hXbound (k : ℕ) : ‖iteratedFDeriv ℝ k X p‖ ≤ B + 1 := by
    cases k with
    | zero => rw [norm_iteratedFDeriv_zero]; exact hB.trans (by linarith)
    | succ k =>
      have he := norm_iteratedFDeriv_fderiv (𝕜 := ℝ) (f := (X : ℝ × ℝ → ℝ)) (x := p) (n := k)
      have hx : fderiv ℝ (X : ℝ × ℝ → ℝ) = fun _ => X := funext fun _ => X.fderiv
      rw [← he, hx]
      cases k with
      | zero =>
        rw [norm_iteratedFDeriv_zero]
        exact (ContinuousLinearMap.norm_fst_le ℝ ℝ ℝ).trans (by linarith)
      | succ k =>
        simp only [iteratedFDeriv_succ_const, Pi.zero_apply, norm_zero]
        linarith
  have hExp (k : ℕ) (hk : k ≤ m) :
      Real.exp ((k : ℝ) * D * u) ≤ Real.exp ((m : ℝ) * D * u) := by
    apply Real.exp_le_exp.mpr
    gcongr
  have hmr' : (m : WithTop ℕ∞) ≤ r := by exact_mod_cast hmr
  have hFirst :
      ‖iteratedFDeriv ℝ m (fun x => X x * V x) p‖ ≤
        ((r + 1 : ℝ) * 2^r * (B + 1) * C) * Real.exp ((m : ℝ) * D * u) := by
    refine (norm_iteratedFDeriv_mul_le hX hV p hmr').trans ?_
    let L := (2 : ℝ)^r * (B + 1) * (C * Real.exp ((m : ℝ) * D * u))
    have hL : 0 ≤ L := by dsimp [L]; positivity
    calc
      _ ≤ ∑ _i ∈ Finset.range (m + 1), L := by
        apply Finset.sum_le_sum
        intro i hi
        have hiM : i ≤ m := by simpa using hi
        have hdiff : m - i ≤ m := Nat.sub_le _ _
        have hdiff' : ((m - i : ℕ) : WithTop ℕ∞) ≤ r := by exact_mod_cast hdiff.trans hmr
        have hVnorm := (snd_iterated_norm_le (p := p) (hβ.of_le hdiff')).trans
          (hβBounds (m - i) (hdiff.trans hmr))
        have hV' := hVnorm.trans (mul_le_mul_of_nonneg_left (hExp (m - i) hdiff)
          (zero_le_one.trans hC))
        have hChoose : (m.choose i : ℝ) ≤ 2^r := by
          exact_mod_cast ((Nat.choose_le_two_pow m i).trans (Nat.pow_le_pow_right (by decide) hmr))
        exact mul_le_mul (mul_le_mul hChoose (hXbound i) (norm_nonneg _) (by positivity))
          hV' (norm_nonneg _) (by positivity)
      _ = (m + 1 : ℝ) * L := by simp [nsmul_eq_mul, Nat.cast_add]
      _ ≤ (r + 1 : ℝ) * L := mul_le_mul_of_nonneg_right
        (by exact_mod_cast Nat.add_le_add_right hmr 1) hL
      _ = _ := by dsimp only [L]; ring
  have hSecond : ‖iteratedFDeriv ℝ m W p‖ ≤ C * Real.exp ((m : ℝ) * D * u) :=
    (snd_iterated_norm_le (p := p) (hφ.of_le hmr')).trans (hφBounds m hm₁ hmr)
  let A₀ := (r + 1 : ℝ) * 2^r * (B + 1)
  let A := A₀ * C
  have hA₀ : 1 ≤ A₀ := one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le (le_add_of_nonneg_left (Nat.cast_nonneg r)) (one_le_pow₀ (by norm_num))) (by linarith)
  have hA : 1 ≤ A := one_le_mul_of_one_le_of_one_le hA₀ hC
  have hCA : C ≤ A := le_mul_of_one_le_left (zero_le_one.trans hC) hA₀
  have hProd : ‖(iteratedFDeriv ℝ m (fun x => X x * V x) p).prod (iteratedFDeriv ℝ m W p)‖ ≤
      A * Real.exp ((m : ℝ) * D * u) := by
    apply ContinuousMultilinearMap.opNorm_le_bound (mul_nonneg (zero_le_one.trans hA) (Real.exp_pos _).le)
    intro v
    rw [ContinuousMultilinearMap.prod_apply, Prod.norm_def]
    exact max_le
      ((ContinuousMultilinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right hFirst
        (Finset.prod_nonneg (fun _ _ => norm_nonneg _))))
      ((ContinuousMultilinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right
        (hSecond.trans (mul_le_mul_of_nonneg_right hCA (Real.exp_pos _).le))
        (Finset.prod_nonneg (fun _ _ => norm_nonneg _))))
  change ‖iteratedFDeriv ℝ m (fun x => (X x * V x, W x)) p‖ ≤ _
  rw [iteratedFDeriv_prodMk (hX.mul hV).contDiffAt hW.contDiffAt hmr']
  exact hProd.trans (mul_le_mul_of_nonneg_right
    (by simpa using pow_le_pow_right₀ hA hm₁) (Real.exp_pos _).le)

/-- Convert the scalar normal contraction and phase estimates into genuine spatial
Fréchet derivative bounds for the triangular backward chart. -/
theorem triangular_pullback_derivative_growth
    {β φ : ℝ → ℝ} {p : ℝ × ℝ} {C B D u : ℝ}
    (hC : 1 ≤ C) (hB : ‖p.1‖ ≤ B) (hD : 0 ≤ D) (hu : 0 ≤ u)
    (hβ : ContDiff ℝ 4 β) (hφ : ContDiff ℝ 4 φ)
    (hβBounds : ∀ k ≤ 4, ‖iteratedDeriv k β p.2‖ ≤ C * Real.exp ((k : ℝ) * D * u))
    (hφBounds : ∀ k, 1 ≤ k → k ≤ 4 → ‖iteratedDeriv k φ p.2‖ ≤ C * Real.exp ((k : ℝ) * D * u))
    (m : ℕ) (hm₁ : 1 ≤ m) (hm₄ : m ≤ 4) :
    ‖iteratedFDeriv ℝ m (fun x : ℝ × ℝ => (x.1 * β x.2, φ x.2)) p‖ ≤
      (80 * (B + 1) * C) ^ m * Real.exp ((m : ℝ) * D * u) := by
  have hβ' : ContDiff ℝ ((4 : ℕ) : WithTop ENat) β := by simpa using hβ
  have hφ' : ContDiff ℝ ((4 : ℕ) : WithTop ENat) φ := by simpa using hφ
  simpa only [Nat.cast_ofNat, show (4 + 1 : ℝ) * 2^4 = 80 by norm_num] using
    triangular_pullback_growth_at_finite_order (r := 4) hC hB hD hu hβ' hφ' hβBounds hφBounds m hm₁ hm₄

end EulerNonexistence.WeightedJets

#print axioms EulerNonexistence.WeightedJets.weighted_pullback_derivative_envelope

#print axioms EulerNonexistence.WeightedJets.triangular_pullback_derivative_growth
