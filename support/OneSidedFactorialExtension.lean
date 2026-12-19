import Mathlib

open Set Filter
open scoped ContDiff NNReal ENNReal Topology

namespace EulerNonexistence.OneSidedFactorialExtension

private theorem finite_le_infty (n : ℕ) : (n : WithTop ENat) ≤ ((⊤ : ENat) : WithTop ENat) :=
  WithTop.coe_le_coe.mpr le_top

private theorem nat_succ_le_two_pow (n : ℕ) : (n : ℝ) + 1 ≤ 2 ^ n := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [Nat.cast_succ,pow_succ]
    linarith [Nat.cast_nonneg (α := ℝ) n]

/-- Factorial bounds available only on a convex set give a full analytic
extension at each point of that set, using Taylor on its one-sided segments. -/
theorem exists_analytic_extension_of_convex_factorial
    {E Z : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] [CompleteSpace Z]
    {f : E → Z} {U S : Set E} (hU : IsOpen U) (hf : ContDiffOn ℝ ∞ f U)
    (hConv : Convex ℝ S) (hSU : S ⊆ U)
    {B C : ℝ} (hB : 0 ≤ B) (hC : 0 < C)
    (hBound : ∀ (n : ℕ) (x : E), x ∈ S → ‖iteratedFDeriv ℝ n f x‖ ≤ B*C^n*n.factorial)
    {x : E} (hx : x ∈ S) :
    ∃ r : ℝ, 0 < r ∧ ∃ F : E → Z, AnalyticOnNhd ℝ F (Metric.ball x r) ∧
      EqOn F f (S ∩ Metric.ball x r) := by
  let r : ℝ≥0 := ⟨1/(4*C),by positivity⟩
  have hr : 0 < r := by change 0 < 1/(4*C); positivity
  have hSmall : C*(r : ℝ) ≤ 1/4 := by
    change C * (1 / (4 * C)) ≤ 1 / 4
    exact le_of_eq (by field_simp)
  let P : FormalMultilinearSeries ℝ E Z :=
    fun n => ((n.factorial : ℝ)⁻¹) • iteratedFDeriv ℝ n f x
  have hP (n : ℕ) : ‖P n‖ ≤ B*C^n := by
    have hN : 0 < (n.factorial : ℝ) := by positivity
    rw [show P n = ((n.factorial : ℝ)⁻¹) • iteratedFDeriv ℝ n f x from rfl,
      norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity : 0 ≤ (n.factorial : ℝ)⁻¹)]
    calc
      _ ≤ (n.factorial : ℝ)⁻¹ * (B * C^n * n.factorial) :=
        mul_le_mul_of_nonneg_left (hBound n x hx) (by positivity)
      _ = _ := by field_simp
  have hRad : (r : ℝ≥0∞) ≤ P.radius := by
    apply P.le_radius_of_bound B
    intro n
    calc
      _ ≤ (B * C^n) * (r : ℝ)^n :=
        mul_le_mul_of_nonneg_right (hP n) (by positivity)
      _ = B*(C*(r : ℝ))^n := by rw [mul_pow]; ring
      _ ≤ B*(1 : ℝ)^n := mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by positivity) (hSmall.trans (by norm_num)) _) hB
      _ = _ := by simp
  let F : E → Z := fun z => P.sum (z-x)
  have hPower : HasFPowerSeriesOnBall F P x (r : ℝ≥0∞) := by
    refine ⟨hRad,by exact_mod_cast hr,?_⟩
    intro y hy
    change HasSum (fun n => P n (fun _ => y)) (P.sum (x+y-x))
    rw [show x+y-x = y by abel]
    simpa only [zero_add] using (P.hasFPowerSeriesOnBall (lt_of_lt_of_le (by exact_mod_cast hr) hRad)).hasSum
      (Metric.eball_subset_eball hRad hy)
  refine ⟨r,by exact_mod_cast hr,F,?_,?_⟩
  · simpa only [Metric.eball_coe] using hPower.analyticOnNhd
  have hEqSum (y : E) (hy' : ‖y‖ < (r : ℝ)) (hyS : x+y ∈ S) :
      HasSum (fun n => P n (fun _ => y)) (f (x+y)) := by
    have hy : y ∈ Metric.eball (0 : E) (r : ℝ≥0∞) := by
      simpa only [Metric.eball_coe,Metric.mem_ball,dist_zero_right] using hy'

    let L : ℝ →L[ℝ] E := (ContinuousLinearMap.id ℝ ℝ).smulRight y
    let A (z : E) := z+x
    let U₀ := A ⁻¹' U
    let f₀ := f ∘ A
    let T := L ⁻¹' U₀
    let g := f₀ ∘ L
    have hA : ContDiff ℝ ∞ A := contDiff_id.add contDiff_const
    have hU₀ : IsOpen U₀ := hU.preimage hA.continuous
    have hT : IsOpen T := hU₀.preimage L.continuous
    have hf₀ : ContDiffOn ℝ ∞ f₀ U₀ := hf.comp hA.contDiffOn (fun _ h => h)
    have hg : ContDiffOn ℝ ∞ g T := hf₀.comp_continuousLinearMap L
    have hMap (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : L t+x ∈ S := by
      have h := hConv hx hyS (sub_nonneg.mpr ht.2) ht.1 (by ring : 1-t+t = 1)
      have he : (1-t) • x+t • (x+y) = L t+x := by
        change _ = t • y+x
        module
      rwa [he] at h
    have hI : Icc (0 : ℝ) 1 ⊆ T := fun t ht => hSU (hMap t ht)
    have hDiff (n : ℕ) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
        iteratedDeriv n g t = iteratedFDeriv ℝ n f (L t+x) (fun _ => y) := by
      have htT := hI ht
      have htS : L t ∈ U₀ := htT
      rw [iteratedDeriv_eq_iteratedFDeriv]
      have h := L.iteratedFDerivWithin_comp_right hf₀ hU₀.uniqueDiffOn hT.uniqueDiffOn
        htS (i := n) (finite_le_infty n)
      rw [iteratedFDerivWithin_of_isOpen n hT htT,iteratedFDerivWithin_of_isOpen n hU₀ htS] at h
      change iteratedFDeriv ℝ n (f₀ ∘ L) t (fun _ => 1) = _
      rw [h]
      change iteratedFDeriv ℝ n (fun z => f (z+x)) (L t) (fun _ => L 1) = _
      rw [iteratedFDeriv_comp_add_right]
      have hL₁ : L 1 = y := by simp [L]
      simp only [hL₁]
    have hWithin (n : ℕ) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
        iteratedDerivWithin n g (Icc (0 : ℝ) 1) t = iteratedDeriv n g t :=
      iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc zero_lt_one)
        ((hg.of_le (finite_le_infty n)).contDiffAt (hT.mem_nhds (hI ht))) ht
    have hCoef (n : ℕ) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
        ‖iteratedDerivWithin n g (Icc (0 : ℝ) 1) t‖ ≤ B*(C*‖y‖)^n*n.factorial := by
      rw [hWithin n t ht,hDiff n t ht]
      calc
        _ ≤ ‖iteratedFDeriv ℝ n f (L t+x)‖ * ‖y‖^n := by
          simpa using (iteratedFDeriv ℝ n f (L t+x)).le_opNorm (fun _ => y)
        _ ≤ (B*C^n*n.factorial) * ‖y‖^n :=
          mul_le_mul_of_nonneg_right (hBound n _ (hMap t ht)) (by positivity)
        _ = _ := by rw [mul_pow]; ring
    have hSum (n : ℕ) : (∑ i ∈ Finset.range (n+1), P i (fun _ => y)) =
        taylorWithinEval g n (Icc (0 : ℝ) 1) 0 1 := by
      rw [taylor_within_apply]
      apply Finset.sum_congr rfl
      intro i _
      have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl,zero_le_one⟩
      rw [hWithin i 0 h0,hDiff i 0 h0]
      simp [P]
    have hq : C*‖y‖ ≤ 1/4 :=
      (mul_le_mul_of_nonneg_left hy'.le hC.le).trans hSmall
    have hRest (n : ℕ) : ‖(∑ i ∈ Finset.range (n+1), P i (fun _ => y))-f (x+y)‖ ≤
        B*(1/2 : ℝ)^(n+1) := by
      rw [hSum,norm_sub_rev]
      have ht : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one,le_rfl⟩
      have hG : ContDiffOn ℝ (n+1) g (Icc (0 : ℝ) 1) := by
        exact (hg.of_le (by simpa using finite_le_infty (n+1))).mono hI
      have hE := taylor_mean_remainder_bound hG ht (hCoef (n+1))
      have hg₁ : g 1 = f (x+y) := by simp [g,f₀,A,L,add_comm]
      rw [hg₁] at hE
      simp only [sub_zero,one_pow,mul_one] at hE
      have hn : (n : ℝ)+1 ≤ 2^(n+1) := by
        have h := nat_succ_le_two_pow (n+1)
        rw [Nat.cast_succ] at h
        linarith
      calc
        _ ≤ (B*(C*‖y‖)^(n+1)*(n+1).factorial)/(n.factorial : ℝ) := hE
        _ = B*((n : ℝ)+1)*(C*‖y‖)^(n+1) := by
          rw [Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ]
          have hN : (n.factorial : ℝ) ≠ 0 := by positivity
          field_simp
        _ ≤ B*(2 : ℝ)^(n+1)*(1/4 : ℝ)^(n+1) := by gcongr
        _ = _ := by rw [mul_assoc,← mul_pow]; norm_num
    have hyp : y ∈ Metric.eball 0 P.radius := Metric.eball_subset_eball hRad hy
    apply (hasSum_iff_tendsto_nat_of_summable_norm (P.summable_norm_apply hyp)).mpr
    apply (tendsto_add_atTop_iff_nat 1).mp
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    have hGeom : Tendsto (fun n : ℕ => B*(1/2 : ℝ)^(n+1)) atTop (𝓝 0) := by
      have h := (tendsto_pow_atTop_nhds_zero_of_lt_one (show 0 ≤ (1/2 : ℝ) by norm_num)
        (by norm_num)).const_mul B
      simpa only [mul_zero] using (tendsto_add_atTop_iff_nat 1).mpr h
    exact squeeze_zero (fun _ => norm_nonneg _) hRest hGeom

  intro z hz
  let y := z-x
  have he : x+y = z := by dsimp [y]; abel
  have hy : ‖y‖ < (r : ℝ) := by
    simpa only [Metric.mem_ball,dist_eq_norm,y] using hz.2
  have hsum := hEqSum y hy (he.symm ▸ hz.1)
  change P.sum y = f z
  rw [← he]
  exact hsum.tsum_eq

end EulerNonexistence.OneSidedFactorialExtension
