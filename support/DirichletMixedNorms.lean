import DirichletMixedPDE
import MixedFactorialMajorant

/-! Mixed L² estimates from the actual second-order equation. -/

open Set Filter MeasureTheory
open scoped ContDiff Topology BigOperators

namespace CriticalEuler.DirichletMixedNorms

open AnalyticClosure InteriorElliptic RectangleNorms RectangleAlgebra
open VacuumSchrodingerGauge DirichletRectangleEnergy FlatDirichletNorms DirichletTangentialPDE
open DirichletMixedPDE MixedFactorialMajorant

noncomputable section

private theorem rectL2_congr {u v : Scalar} {a b : Plane} (h : EqOn u v (Icc a b)) :
    rectL2 a b u = rectL2 a b v := by
  unfold rectL2
  congr 1
  exact setIntegral_congr_fun measurableSet_Icc (fun p hp => by rw [h hp])

private theorem rectL2_neg (a b : Plane) (u : Scalar) :
    rectL2 a b (-u) = rectL2 a b u := by
  simp [rectL2]

private theorem rectL2_second_le_H2 {u : Scalar} {a b : Plane} (hu : ContDiff ℝ ∞ u) :
    rectL2 a b (second u) ≤ H2 a b u := by
  have h₂ : ContDiff ℝ 2 u := hu.of_le (WithTop.coe_le_coe.mpr le_top)
  rw [H2_eq_flat_energy (fun p _ => h₂.contDiffAt)]
  apply Real.sqrt_le_sqrt
  apply integral_mono_ae
    (((second_contDiff_infty hu).continuous.pow 2).continuousOn.integrableOn_compact isCompact_Icc)
    ((flatH2_integrand_continuous h₂).continuousOn.integrableOn_compact isCompact_Icc)
  exact Eventually.of_forall fun p => by
    unfold flatH2Integrand hessianSquares
    nlinarith only [sq_nonneg (u p),sq_nonneg (first u p),sq_nonneg (first (first u) p),
      sq_nonneg (first (second u) p),sq_nonneg (second (second u) p)]

private theorem rectL2_closed_PDE {u V g : Scalar} {a b : Plane} {l r P A : ℝ}
    (hu : ContDiff ℝ ∞ u) (hV : ContDiff ℝ ∞ V) (hg : ContDiff ℝ ∞ g)
    (hl : l < a.1) (hr : b.1 < r) (hy : a.2 < b.2)
    (hP : 0 ≤ P) (hA : 0 ≤ A)
    (hEq : EqOn (cartesianLaplacian u) (V*u+g) (Ioo l r ×ˢ Icc a.2 b.2))
    (hBound : ∀ i j p, p ∈ Icc a b →
      |mixed i j V p| ≤ P*A^(i+j)*(i+j).factorial)
    (i j : ℕ) :
    rectL2 a b (mixed i (j+2) u) ≤ rectL2 a b (mixed (i+2) j u) +
      rectL2 a b (mixed i j g) + P*(∑ s ∈ Finset.range (i+1), ∑ t ∈ Finset.range (j+1),
        (i.choose s : ℝ)*(j.choose t : ℝ)*A^(s+t)*(s+t).factorial*
          rectL2 a b (mixed (i-s) (j-t) u)) := by
  let T (s t : ℕ) : Scalar := fun p =>
    (j.choose t : ℝ)*(i.choose s : ℝ)*mixed s t V p*mixed (i-s) (j-t) u p
  let U := -mixed (i+2) j u + mixed i j g
  let S := ∑ s ∈ Finset.range (i+1), ∑ t ∈ Finset.range (j+1), T s t
  have hU : Continuous U :=
    (mixed_contDiff hu (i+2) j).continuous.neg.add (mixed_contDiff hg i j).continuous
  have hC (s t : ℕ) : Continuous (T s t) := by
    exact ((continuous_const.mul (mixed_contDiff hV s t).continuous).mul
      (mixed_contDiff hu (i-s) (j-t)).continuous)
  have hCT (s : ℕ) : Continuous (∑ t ∈ Finset.range (j+1), T s t) := by
    have hT : (∑ t ∈ Finset.range (j+1), T s t) = fun p => ∑ t ∈ Finset.range (j+1), T s t p := by
      funext p
      rw [Finset.sum_apply]
    rw [hT]
    exact continuous_finset_sum _ (fun t _ => hC s t)
  have hCS : Continuous S := by
    have hS : S = fun p => ∑ s ∈ Finset.range (i+1), (∑ t ∈ Finset.range (j+1), T s t) p := by
      funext p
      dsimp only [S]
      rw [Finset.sum_apply]
    rw [hS]
    exact continuous_finset_sum _ (fun s _ => hCT s)
  have hPDE : EqOn (mixed i (j+2) u) (U+S) (Icc a b) := by
    intro p hp
    simpa only [U,S,Pi.add_apply,Pi.neg_apply,Finset.sum_apply] using
      mixed_schrodinger_equation hu hV hg hl hr hy hEq i j hp
  have hTerm (s t : ℕ) : rectL2 a b (T s t) ≤
      P*((i.choose s : ℝ)*(j.choose t : ℝ)*A^(s+t)*(s+t).factorial*
        rectL2 a b (mixed (i-s) (j-t) u)) := by
    let C := (j.choose t : ℝ)*(i.choose s : ℝ)
    let F : Scalar := fun p => C*mixed s t V p
    have hF : Continuous F := continuous_const.mul (mixed_contDiff hV s t).continuous
    have hFbound (p : Plane) (hp : p ∈ Icc a b) : |F p| ≤ C*(P*A^(s+t)*(s+t).factorial) := by
      change |C*mixed s t V p| ≤ _
      rw [abs_mul,abs_of_nonneg (by dsimp [C]; positivity : 0 ≤ C)]
      exact mul_le_mul_of_nonneg_left (hBound s t p hp) (by dsimp [C]; positivity)
    exact (rectL2_mul_of_abs_le (by dsimp [C]; positivity) hF
      (mixed_contDiff hu (i-s) (j-t)).continuous hFbound).trans_eq (by dsimp [C]; ring)
  have hSbound : rectL2 a b S ≤
      P*(∑ s ∈ Finset.range (i+1), ∑ t ∈ Finset.range (j+1),
        (i.choose s : ℝ)*(j.choose t : ℝ)*A^(s+t)*(s+t).factorial*
          rectL2 a b (mixed (i-s) (j-t) u)) := by
    apply (rectL2_sum_le _ (fun s _ => hCT s)).trans
    apply (Finset.sum_le_sum (fun s _ => rectL2_sum_le _ (fun t _ => hC s t))).trans
    simp_rw [Finset.mul_sum]
    exact Finset.sum_le_sum (fun s _ => Finset.sum_le_sum (fun t _ => hTerm s t))
  have hUbound : rectL2 a b U ≤
      rectL2 a b (mixed (i+2) j u) + rectL2 a b (mixed i j g) := by
    have hT := rectL2_add_le (a := a) (b := b) (mixed_contDiff hu (i+2) j).continuous.neg
      (mixed_contDiff hg i j).continuous
    change rectL2 a b U ≤ rectL2 a b (-mixed (i+2) j u)+rectL2 a b (mixed i j g) at hT
    simpa only [rectL2_neg] using hT
  rw [rectL2_congr hPDE]
  exact (rectL2_add_le hU hCS).trans (add_le_add hUbound hSbound)

/-- The actual mixed L² factorial bound on the closed half rectangle follows
from tangential H² estimates and the full differentiated equation. -/
theorem mixed_rectL2_factorial {u V g : Scalar} {a b : Plane} {l r P A Q B : ℝ}
    (hu : ContDiff ℝ ∞ u) (hV : ContDiff ℝ ∞ V) (hg : ContDiff ℝ ∞ g)
    (hl : l < a.1) (hr : b.1 < r) (hy : a.2 < b.2)
    (hP : 0 ≤ P) (hA : 0 ≤ A) (hQ : 0 < Q) (hB : 0 < B)
    (hEq : EqOn (cartesianLaplacian u) (V*u+g) (Ioo l r ×ˢ Icc a.2 b.2))
    (hBound : ∀ i j p, p ∈ Icc a b →
      |mixed i j V p| ≤ P*A^(i+j)*(i+j).factorial ∧
      |mixed i j g p| ≤ P*A^(i+j)*(i+j).factorial)
    (hTan : ∀ i, H2 a b (rawNormal i u) ≤ Q*B^i*i.factorial) :
    ∃ Q' > 0, ∃ B' ≥ 1, ∀ i j,
      rectL2 a b (mixed i j u) ≤ Q'*(B')^(i+j)*(i+j).factorial := by
  let P' := max Q (P*max 1 (rectL2 a b (fun _ => 1)))
  let A' := max 1 (max A B)
  let W (i j : ℕ) := rectL2 a b (mixed i j u)
  have hPP : P ≤ P' :=
    (le_mul_of_one_le_right hP (le_max_left _ _)).trans (le_max_right _ _)
  have hP' : 0 ≤ P' := hP.trans hPP
  have hA' : 1 ≤ A' := le_max_left _ _
  have hA'A : A ≤ A' := (le_max_left _ _).trans (le_max_right _ _)
  have hBA : B ≤ A' := (le_max_right _ _).trans (le_max_right _ _)
  have hSmall (i j : ℕ) (hj : j ≤ 1) : W i j ≤ P'*A'^(i+j)*(i+j).factorial := by
    have h0 : W i j ≤ H2 a b (rawNormal i u) := by
      obtain rfl | rfl : j = 0 ∨ j = 1 := by omega
      · dsimp only [W]
        rw [mixed_zero]
        exact rectL2_le_H2 ((rawNormal_contDiff_infty hu i).of_le (WithTop.coe_le_coe.mpr le_top))
      · dsimp only [W]
        rw [mixed_one hu]
        exact rectL2_second_le_H2 (rawNormal_contDiff_infty hu i)
    apply (h0.trans (hTan i)).trans
    have hPow : B^i ≤ A'^(i+j) :=
      (pow_le_pow_left₀ hB.le hBA i).trans (pow_le_pow_right₀ hA' (by omega))
    have hFact : (i.factorial : ℝ) ≤ (i+j).factorial := by exact_mod_cast Nat.factorial_le (by omega : i ≤ i+j)
    gcongr
    exact le_max_left _ _
  have hRec (i j : ℕ) : W i (j+2) ≤ W (i+2) j + P'*A'^(i+j)*(i+j).factorial +
      P'*(∑ s ∈ Finset.range (i+1), ∑ t ∈ Finset.range (j+1),
        (i.choose s : ℝ)*(j.choose t : ℝ)*A'^(s+t)*(s+t).factorial*W (i-s) (j-t)) := by
    have hV' (s t : ℕ) (p : Plane) (hp : p ∈ Icc a b) :
        |mixed s t V p| ≤ P'*A'^(s+t)*(s+t).factorial := by
      apply ((hBound s t p hp).1).trans
      gcongr
    have hG' : rectL2 a b (mixed i j g) ≤ P'*A'^(i+j)*(i+j).factorial := by
      have h1 := rectL2_abs_bound (a := a) (b := b) (by positivity : 0 ≤ P*A^(i+j)*(i+j).factorial)
        (mixed_contDiff hg i j).continuous (fun p hp => (hBound i j p hp).2)
      apply h1.trans
      calc
        _ = (P*rectL2 a b (fun _ => 1))*A^(i+j)*(i+j).factorial := by ring
        _ ≤ _ := by
          gcongr
          exact (mul_le_mul_of_nonneg_left (le_max_right _ _) hP).trans (le_max_right _ _)
    have hExact := rectL2_closed_PDE hu hV hg hl hr hy hP' (zero_le_one.trans hA') hEq hV' i j
    exact hExact.trans (add_le_add_left (add_le_add_right hG' _) _)
  obtain ⟨Q',B',hQ',hB',hW⟩ := mixed_factorial_bound hP' (zero_le_one.trans hA') hSmall hRec
  refine ⟨Q',hQ',max 1 (2*B'),le_max_left _ _,?_⟩
  intro i j
  apply (hW i j).trans
  change Q'*B'^(i+j)*(2:ℝ)^j*(i+j).factorial ≤ _
  calc
    _ ≤ Q'*B'^(i+j)*(2:ℝ)^(i+j)*(i+j).factorial := by
      have hPow : (2 : ℝ)^j ≤ 2^(i+j) := pow_le_pow_right₀ (by norm_num) (by omega)
      gcongr
    _ = Q'*(2*B')^(i+j)*(i+j).factorial := by rw [mul_pow]; ring
    _ ≤ _ := by gcongr; exact le_max_right _ _

end

end CriticalEuler.DirichletMixedNorms

#print axioms CriticalEuler.DirichletMixedNorms.mixed_rectL2_factorial
