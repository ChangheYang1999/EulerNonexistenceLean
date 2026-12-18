import InteriorElliptic
import Mathlib.Analysis.Calculus.LineDeriv.Basic

/-! Comparing the operator norm of actual derivatives with the ordered rectangle jets. -/

open Set Filter
open scoped ContDiff Topology BigOperators

namespace CriticalEuler.DirectionalNorm

open EllipticEnergy InteriorElliptic

private def axis : Bool → Plane
  | false => (1, 0)
  | true => (0, 1)

private theorem expanded_axis (x : Plane) : x = x.1 • axis false + x.2 • axis true := by
  ext <;> simp [axis]

/-- A multilinear map on the two coordinate axes controls the operator norm on
the product norm. The simple constant is sufficient at all three fixed orders. -/
theorem multilinear_norm_le_axes {m : ℕ} (L : Plane [×m]→L[ℝ] ℝ) {A : ℝ}
    (hA : 0 ≤ A) (hAxes : ∀ s : Fin m → Bool, ‖L (axis ∘ s)‖ ≤ A) :
    ‖L‖ ≤ (2 : ℝ) ^ m * A := by
  induction m with
  | zero =>
    have heq : ‖L‖ = ‖L (axis ∘ (Fin.elim0 : Fin 0 → Bool))‖ :=
      calc
        ‖L‖ = ‖L 0‖ := by rw [← continuousMultilinearCurryFin0_apply, LinearIsometryEquiv.norm_map]
        _ = _ := by rw [show (0 : Fin 0 → Plane) = axis ∘ Fin.elim0 from Subsingleton.elim _ _]
    rw [heq, pow_zero, one_mul]
    exact hAxes Fin.elim0
  | succ m ih =>
    let K := L.curryLeft
    have hNorm : ‖K‖ = ‖L‖ :=
      (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (m + 1) => Plane) ℝ).norm_map L
    have hAxis (a : Bool) : ‖K (axis a)‖ ≤ (2 : ℝ) ^ m * A := by
      apply ih (K (axis a))
      intro s
      have heq : Fin.cons (axis a) (axis ∘ s) = axis ∘ Fin.cons a s := by
        funext i
        refine Fin.cases ?_ (fun j => ?_) i <;> simp
      simpa only [K, ContinuousMultilinearMap.curryLeft_apply, heq] using hAxes (Fin.cons a s)
    rw [← hNorm]
    apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
    intro x
    have h1 : ‖x.1‖ ≤ ‖x‖ := norm_fst_le x
    have h2 : ‖x.2‖ ≤ ‖x‖ := norm_snd_le x
    have hApply : K x = x.1 • K (axis false) + x.2 • K (axis true) := by
      conv_lhs => rw [expanded_axis x]
      simp only [map_add, map_smul]
    rw [hApply]
    calc
      _ ≤ ‖x.1 • K (axis false)‖ + ‖x.2 • K (axis true)‖ := norm_add_le _ _
      _ = ‖x.1‖ * ‖K (axis false)‖ + ‖x.2‖ * ‖K (axis true)‖ := by simp only [norm_smul]
      _ ≤ ‖x‖ * ((2 : ℝ) ^ m * A) + ‖x‖ * ((2 : ℝ) ^ m * A) := by
        exact add_le_add (mul_le_mul h1 (hAxis false) (norm_nonneg _) (norm_nonneg _))
          (mul_le_mul h2 (hAxis true) (norm_nonneg _) (norm_nonneg _))
      _ = (2 : ℝ) ^ (m + 1) * A * ‖x‖ := by rw [pow_succ]; ring

private noncomputable def word : {m : ℕ} → (Fin m → Bool) → Scalar → Scalar
  | 0, _, w => w
  | _ + 1, s, w => D (s 0) (word (Fin.tail s) w)

private theorem D_eval (i : Bool) (w : Scalar) (x : Plane) :
    D i w x = fderiv ℝ w x (axis i) := by cases i <;> rfl

private theorem word_iteratedFDeriv {m : ℕ} (s : Fin m → Bool)
    {w : Scalar} {x : Plane} (h : ContDiffAt ℝ (m : ℕ) w x) :
    word s w x = iteratedFDeriv ℝ m w x (axis ∘ s) := by
  induction m generalizing x with
  | zero => simp [word]
  | succ m ih =>
    rw [word, D_eval, iteratedFDeriv_succ_apply_left]
    have hLocal : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ (m : ℕ) w y := by
      exact (h.of_le (by exact_mod_cast Nat.le_succ m)).eventually (by simp)
    have hEq : word (Fin.tail s) w =ᶠ[𝓝 x]
        fun y => iteratedFDeriv ℝ m w y (axis ∘ Fin.tail s) :=
      hLocal.mono fun y hy => ih _ hy
    rw [hEq.fderiv_eq, fderiv_continuousMultilinear_apply_const_apply]
    · rfl
    · exact h.differentiableAt_iteratedFDeriv (by exact_mod_cast Nat.lt_succ_self m)

private theorem grad_nonneg (u v : Scalar) (p : Plane) : 0 ≤ gradientSquares u v p := by
  unfold gradientSquares
  positivity

private theorem word_sq_le_H3 {m : ℕ} (h : m ≤ 3) (s : Fin m → Bool)
    (u v : Scalar) (p : Plane) : word s u p ^ 2 ≤ H3Squares u v p := by
  have hD (i : Bool) (J : JetIndex) : D i (jet J u) p ^ 2 ≤ H3Squares u v p := by
    have hj : gradientSquares (jet J u) (jet J v) p ≤
        ∑ J' : JetIndex, gradientSquares (jet J' u) (jet J' v) p :=
      Finset.single_le_sum (f := fun J' => gradientSquares (jet J' u) (jet J' v) p)
        (fun _ _ => grad_nonneg _ _ _) (Finset.mem_univ J)
    have hsum : 0 ≤ pairSquares u v p := by unfold pairSquares; positivity
    have hd : D i (jet J u) p ^ 2 ≤ gradientSquares (jet J u) (jet J v) p := by
      cases i <;> simp only [D, Bool.false_eq_true, ↓reduceIte, gradientSquares] <;>
        linarith [sq_nonneg (first (jet J u) p), sq_nonneg (second (jet J u) p),
          sq_nonneg (first (jet J v) p), sq_nonneg (second (jet J v) p)]
    exact hd.trans (hj.trans (le_add_of_nonneg_left hsum))
  interval_cases m
  · change u p ^ 2 ≤ H3Squares u v p
    unfold H3Squares pairSquares
    exact (le_add_of_nonneg_right (sq_nonneg (v p))).trans
      (le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => grad_nonneg _ _ _))
  · exact hD (s 0) none
  · exact hD (s 0) (some (.inl (s 1)))
  · exact hD (s 0) (some (.inr (s 1, s 2)))

/-- At each point, the operator-norm derivatives used in the characteristic
Faà di Bruno estimate are controlled by the exact div–curl H³ integrand. -/
theorem iteratedFDeriv_norm_sum_le_H3Squares {u v : Scalar} {p : Plane}
    (hu : ContDiffAt ℝ 3 u p) :
    (∑ m ∈ Finset.range 4, ‖iteratedFDeriv ℝ m u p‖) ≤
      15 * Real.sqrt (H3Squares u v p) := by
  have hbound {m : ℕ} (hm : m ≤ 3) : ‖iteratedFDeriv ℝ m u p‖ ≤
      (2 : ℝ) ^ m * Real.sqrt (H3Squares u v p) := by
    apply multilinear_norm_le_axes _ (Real.sqrt_nonneg _)
    intro s
    rw [← word_iteratedFDeriv s (hu.of_le (by exact_mod_cast hm))]
    rw [Real.norm_eq_abs, ← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (word_sq_le_H3 hm s u v p)
  calc
    _ ≤ ∑ m ∈ Finset.range 4, (2 : ℝ) ^ m * Real.sqrt (H3Squares u v p) :=
      Finset.sum_le_sum fun m hm => hbound (by have := Finset.mem_range.mp hm; omega)
    _ = _ := by rw [← Finset.sum_mul]; norm_num [Finset.sum_range_succ]

private theorem axis_norm (i : Bool) : ‖axis i‖ ≤ 1 := by
  cases i <;> simp [axis, Prod.norm_def]

/-- Every ordered H² jet is evaluation of the actual iterated Fréchet derivative
on a fixed unit coordinate tuple. -/
theorem H2_jet_has_unit_evaluation (J : JetIndex) :
    ∃ m ≤ 2, ∃ v : Fin m → Plane, (∀ i, ‖v i‖ ≤ 1) ∧
      ∀ (u : Scalar) (p : Plane), ContDiffAt ℝ 2 u p →
        jet J u p = iteratedFDeriv ℝ m u p v := by
  rcases J with _ | J
  · refine ⟨0, by decide, axis ∘ Fin.elim0, fun i => axis_norm _, ?_⟩
    intro u p hu
    exact word_iteratedFDeriv (Fin.elim0 : Fin 0 → Bool) (hu.of_le (by norm_num))
  · rcases J with j | ⟨j,k⟩
    · refine ⟨1, by decide, axis ∘ ![j], fun i => axis_norm _, ?_⟩
      intro u p hu
      exact word_iteratedFDeriv ![j] (hu.of_le (by norm_num))
    · refine ⟨2, le_rfl, axis ∘ ![j,k], fun i => axis_norm _, ?_⟩
      intro u p hu
      exact word_iteratedFDeriv ![j,k] hu

/-- Taking a single physical chart derivative before the H² jet uses only the
first three actual derivatives and the same unit-coordinate tuples. -/
theorem H2_D_jet_has_unit_evaluation (J : JetIndex) (i : Bool) :
    ∃ m ≤ 3, ∃ v : Fin m → Plane, (∀ j, ‖v j‖ ≤ 1) ∧
      ∀ (u : Scalar) (p : Plane), ContDiffAt ℝ 3 u p →
        jet J (D i u) p = iteratedFDeriv ℝ m u p v := by
  rcases J with _ | J
  · refine ⟨1, by decide, axis ∘ ![i], fun j => axis_norm _, ?_⟩
    intro u p hu
    exact word_iteratedFDeriv ![i] (hu.of_le (by norm_num))
  · rcases J with j | ⟨j,k⟩
    · refine ⟨2, by decide, axis ∘ ![j,i], fun j => axis_norm _, ?_⟩
      intro u p hu
      exact word_iteratedFDeriv ![j,i] (hu.of_le (by norm_num))
    · refine ⟨3, le_rfl, axis ∘ ![j,k,i], fun j => axis_norm _, ?_⟩
      intro u p hu
      exact word_iteratedFDeriv ![j,k,i] hu

end CriticalEuler.DirectionalNorm

#print axioms CriticalEuler.DirectionalNorm.multilinear_norm_le_axes
#print axioms CriticalEuler.DirectionalNorm.iteratedFDeriv_norm_sum_le_H3Squares

#print axioms CriticalEuler.DirectionalNorm.H2_jet_has_unit_evaluation
#print axioms CriticalEuler.DirectionalNorm.H2_D_jet_has_unit_evaluation
