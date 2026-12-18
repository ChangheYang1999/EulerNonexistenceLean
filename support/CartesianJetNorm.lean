import VacuumOrderedDerivatives

open Set Filter
open scoped ContDiff Topology

namespace CriticalEuler.CartesianJetNorm

open InteriorElliptic VacuumOrderedDerivatives

/-- The two actual Cartesian unit vectors. -/
def axis (i : Bool) : Plane := if i then (0,1) else (1,0)

private theorem axis_mul_sum (x : Plane) : x.1 • axis false + x.2 • axis true = x := by
  ext <;> simp [axis]

private theorem axis_fin_cons {n : ℕ} (j : Bool) (w : Fin n → Bool) :
    (fun i => axis (Fin.cons (α := fun _ : Fin (n+1) => Bool) j w i)) =
      Fin.cons (α := fun _ : Fin (n+1) => Plane) (axis j) (fun i => axis (w i)) := by
  funext i
  refine Fin.cases ?_ (fun k => ?_) i <;> simp

/-- Expanding a multilinear map in the two Cartesian axes costs at most 2^n
in its actual operator norm. -/
theorem opNorm_le_two_pow_of_axis_evaluations
    {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {n : ℕ} (A : Plane [×n]→L[ℝ] Z) {B : ℝ} (hB : 0 ≤ B)
    (hA : ∀ w : Fin n → Bool, ‖A (fun i => axis (w i))‖ ≤ B) :
    ‖A‖ ≤ (2 : ℝ)^n*B := by
  induction n with
  | zero =>
    simp only [pow_zero,one_mul]
    apply A.opNorm_le_bound hB
    intro m
    have he : m = fun i : Fin 0 => axis false := Subsingleton.elim _ _
    rw [he]
    simpa using hA (fun _ => false)
  | succ n ih =>
    let L := A.curryLeft
    have hL : ‖L‖ = ‖A‖ := A.curryLeft_norm
    rw [← hL]
    refine ContinuousLinearMap.opNorm_le_bound L (by positivity) (fun x => ?_)
    have hAxis (j : Bool) : ‖L (axis j)‖ ≤ (2 : ℝ)^n*B := by
      apply ih (L (axis j))
      intro w
      have h := hA (Fin.cons j w)
      rw [axis_fin_cons] at h
      exact h
    have hLX : L x = x.1 • L (axis false) + x.2 • L (axis true) := by
      simpa only [map_add,map_smul] using congrArg L (axis_mul_sum x).symm
    rw [hLX]
    calc
      _ ≤ ‖x.1 • L (axis false)‖ + ‖x.2 • L (axis true)‖ := norm_add_le _ _
      _ = ‖x.1‖*‖L (axis false)‖ + ‖x.2‖*‖L (axis true)‖ := by rw [norm_smul,norm_smul]
      _ ≤ ‖x‖*((2 : ℝ)^n*B) + ‖x‖*((2 : ℝ)^n*B) := by
        exact add_le_add (mul_le_mul (norm_fst_le x) (hAxis false) (norm_nonneg _) (norm_nonneg _))
          (mul_le_mul (norm_snd_le x) (hAxis true) (norm_nonneg _) (norm_nonneg _))
      _ = _ := by rw [pow_succ]; ring

/-- The actual Fréchet derivative evaluated on a word of unit vectors
is the corresponding ordered coordinate derivative on an open smooth set. -/
theorem iteratedFDeriv_axes_eq_word {f : Scalar} {O : Set Plane} (hO : IsOpen O)
    (hf : ContDiffOn ℝ ∞ f O) (n : ℕ) (w : Fin n → Bool) :
    EqOn (fun p => iteratedFDeriv ℝ n f p (fun i => axis (w i)))
      (wordDeriv (List.ofFn w) f) O := by
  induction n with
  | zero =>
    intro p _
    simp [iteratedFDeriv_zero_apply]
  | succ n ih =>
    intro p hp
    let tail := fun i : Fin n => w i.succ
    let L := ContinuousMultilinearMap.apply ℝ (fun _ : Fin n => Plane) ℝ
      (fun i => axis (tail i))
    have hN : ((n+1 : ℕ) : WithTop ENat) ≤ ((⊤ : ENat) : WithTop ENat) :=
      WithTop.coe_le_coe.mpr le_top
    have hDiff : DifferentiableAt ℝ (iteratedFDeriv ℝ n f) p :=
      ((hf.of_le hN).contDiffAt (hO.mem_nhds hp)).differentiableAt_iteratedFDeriv
        (by exact_mod_cast Nat.lt_succ_self n)
    have hGerm : L ∘ iteratedFDeriv ℝ n f =ᶠ[𝓝 p] wordDeriv (List.ofFn tail) f :=
      (ih tail).eventuallyEq_of_mem (hO.mem_nhds hp)
    change iteratedFDeriv ℝ (n+1) f p (fun i => axis (w i)) = wordDeriv (List.ofFn w) f p
    rw [iteratedFDeriv_succ_apply_left,List.ofFn_succ,wordDeriv_cons]
    have hEq : fderiv ℝ (L ∘ iteratedFDeriv ℝ n f) p =
        L.comp (fderiv ℝ (iteratedFDeriv ℝ n f) p) := by
      rw [fderiv_comp p L.differentiableAt hDiff,L.fderiv]
    change (L.comp (fderiv ℝ (iteratedFDeriv ℝ n f) p)) (axis (w 0)) =
      D (w 0) (wordDeriv (List.ofFn tail) f) p
    rw [← hEq,hGerm.fderiv_eq]
    cases w 0 <;> rfl

end CriticalEuler.CartesianJetNorm
