import AnalyticClosure

open Set Filter
open scoped ContDiff Topology

namespace CriticalEuler.VacuumOrderedDerivatives

open EllipticEnergy InteriorElliptic RectangleNorms AnalyticClosure

/-- A word of Cartesian derivatives. The Boolean value false denotes S
and true denotes Z. -/
noncomputable def wordDeriv (w : List Bool) (u : Scalar) : Scalar :=
  w.foldr D u

@[simp] theorem wordDeriv_nil (u : Scalar) : wordDeriv [] u = u := rfl
@[simp] theorem wordDeriv_cons (i : Bool) (w : List Bool) (u : Scalar) :
    wordDeriv (i::w) u = D i (wordDeriv w u) := rfl

private theorem D_infty_on_open {u : Scalar} {U : Set Plane} (hU : IsOpen U)
    (hu : ContDiffOn ℝ ∞ u U) (i : Bool) : ContDiffOn ℝ ∞ (D i u) U := by
  cases i <;> exact (hu.fderiv_of_isOpen hU (by simp : (∞ : WithTop ENat)+1 ≤ ∞)).clm_apply contDiffOn_const

theorem wordDeriv_contDiffOn {u : Scalar} {U : Set Plane} (hU : IsOpen U)
    (hu : ContDiffOn ℝ ∞ u U) (w : List Bool) : ContDiffOn ℝ ∞ (wordDeriv w u) U := by
  induction w with
  | nil => exact hu
  | cons i w ih => exact D_infty_on_open hU ih i

private theorem D_const (i : Bool) (c : ℝ) (p : Plane) : D i (fun _ => c) p = 0 := by
  cases i <;> simp [D,first,second]

private theorem D_add {u v : Scalar} {p : Plane} (i : Bool)
    (hu : DifferentiableAt ℝ u p) (hv : DifferentiableAt ℝ v p) :
    D i (fun q => u q+v q) p = D i u p+D i v p := by
  cases i
  · exact (hasDerivAt_first (hu.add hv)).unique ((hasDerivAt_first hu).add (hasDerivAt_first hv))
  · exact (hasDerivAt_second (hu.add hv)).unique ((hasDerivAt_second hu).add (hasDerivAt_second hv))

private theorem D_sub {u v : Scalar} {p : Plane} (i : Bool)
    (hu : DifferentiableAt ℝ u p) (hv : DifferentiableAt ℝ v p) :
    D i (fun q => u q-v q) p = D i u p-D i v p := by
  cases i
  · exact (hasDerivAt_first (hu.sub hv)).unique ((hasDerivAt_first hu).sub (hasDerivAt_first hv))
  · exact (hasDerivAt_second (hu.sub hv)).unique ((hasDerivAt_second hu).sub (hasDerivAt_second hv))

private theorem D_mul {u v : Scalar} {p : Plane} (i : Bool)
    (hu : DifferentiableAt ℝ u p) (hv : DifferentiableAt ℝ v p) :
    D i (fun q => u q*v q) p = D i u p*v p+u p*D i v p := by
  cases i
  · exact (hasDerivAt_first (hu.mul hv)).unique ((hasDerivAt_first hu).mul (hasDerivAt_first hv))
  · exact (hasDerivAt_second (hu.mul hv)).unique ((hasDerivAt_second hu).mul (hasDerivAt_second hv))

private theorem D_comm {u : Scalar} {p : Plane} (i j : Bool) (hu : ContDiffAt ℝ 2 u p) :
    D i (D j u) p = D j (D i u) p := by
  cases i <;> cases j
  · rfl
  · exact first_second hu
  · exact (first_second hu).symm
  · rfl

private theorem D_diff {u : Scalar} {p : Plane} (i : Bool) (hu : ContDiffAt ℝ 2 u p) :
    DifferentiableAt ℝ (D i u) p := by
  cases i
  · exact (first_smooth hu).differentiableAt one_ne_zero
  · exact (second_smooth hu).differentiableAt one_ne_zero

private theorem div_commute_at {u v : Scalar} {p : Plane} (i : Bool)
    (hu : ContDiffAt ℝ 2 u p) (hv : ContDiffAt ℝ 2 v p) :
    divergencePart (D i u) (D i v) p = D i (divergencePart u v) p := by
  change D false (D i u) p + D true (D i v) p =
    D i (fun q => D false u q+D true v q) p
  rw [D_add i (D_diff false hu) (D_diff true hv),D_comm false i hu,D_comm true i hv]

private theorem curl_commute_at {u v : Scalar} {p : Plane} (i : Bool)
    (hu : ContDiffAt ℝ 2 u p) (hv : ContDiffAt ℝ 2 v p) :
    curlPart (D i u) (D i v) p =
      D i (curlPart u v) p + (if i then 0 else 2)*D i v p := by
  let a : Scalar := fun q => 2*q.1
  have ha : DifferentiableAt ℝ a p := differentiableAt_fst.const_mul 2
  have hae : D i a p = if i then 0 else 2 := by
    change D i (fun q => 2*q.1) p = _
    rw [D_const_mul]
    cases i <;> simp [D,first,second,fderiv_fst]
  change D true (D i u) p - a p*D false (D i v) p =
    D i (fun q => D true u q-a q*D false v q) p + _
  have hMul : DifferentiableAt ℝ (fun q => a q * D false v q) p := ha.mul (D_diff false hv)
  rw [D_sub i (D_diff true hu) hMul,
    D_mul i ha (D_diff false hv),hae,D_comm true i hu,D_comm false i hv]
  cases i <;> simp
  ring

/-- The exact differentiated affine-coefficient vacuum equations. Every
normal differentiation contributes two copies of the same-order second
component to the curl; tangential differentiation adds no term. -/
theorem vacuum_word_rows {u v : Scalar} {U : Set Plane} (hU : IsOpen U)
    (hu : ContDiffOn ℝ ∞ u U) (hv : ContDiffOn ℝ ∞ v U)
    (hDiv : EqOn (divergencePart u v) (fun _ => 3/2) U)
    (hCurl : EqOn (curlPart u v) (fun _ => 0) U) (w : List Bool) :
    EqOn (divergencePart (wordDeriv w u) (wordDeriv w v))
      (fun _ => if w.isEmpty then 3/2 else 0) U ∧
    EqOn (curlPart (wordDeriv w u) (wordDeriv w v))
      (fun p => 2*(w.count false : ℝ)*wordDeriv w v p) U := by
  induction w with
  | nil => exact ⟨hDiv,by simpa using hCurl⟩
  | cons i w ih =>
    have h₂ (f : Scalar) (hf : ContDiffOn ℝ ∞ f U) (p : Plane) (hp : p ∈ U) :
        ContDiffAt ℝ 2 (wordDeriv w f) p :=
      ((wordDeriv_contDiffOn hU hf w).contDiffAt (hU.mem_nhds hp)).of_le
        (WithTop.coe_le_coe.mpr le_top)
    constructor
    · intro p hp
      rw [wordDeriv_cons,wordDeriv_cons,div_commute_at i (h₂ u hu p hp) (h₂ v hv p hp)]
      have hg := D_local_eq i (ih.1.eventuallyEq_of_mem (hU.mem_nhds hp))
      rw [hg,D_const]
      rfl
    · intro p hp
      rw [wordDeriv_cons,wordDeriv_cons,curl_commute_at i (h₂ u hu p hp) (h₂ v hv p hp)]
      have hg := D_local_eq i (ih.2.eventuallyEq_of_mem (hU.mem_nhds hp))
      rw [hg,D_const_mul]
      cases i <;> simp
      ring

end CriticalEuler.VacuumOrderedDerivatives
