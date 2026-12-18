import DirichletTangentialPDE
import CartesianJetNorm

/-! Exact mixed Leibniz differentiation of the flat scalar Schrödinger equation. -/

open Filter Set Finset
open scoped Topology ContDiff

namespace CriticalEuler.DirichletMixedPDE

open AnalyticClosure InteriorElliptic VacuumSchrodingerGauge DirichletTangentialPDE
open VacuumOrderedDerivatives DirichletRectangleEnergy

noncomputable section

def vertical (j : ℕ) (u : Scalar) : Scalar :=
  fun p => iteratedDeriv j (fun y => u (p.1,y)) p.2

/-- The order is horizontal first, followed by vertical. -/
def mixed (i j : ℕ) (u : Scalar) : Scalar := vertical j (rawNormal i u)

@[simp] theorem vertical_zero (u : Scalar) : vertical 0 u = u := by
  funext p
  simp [vertical]

theorem vertical_contDiff {u : Scalar} (hu : ContDiff ℝ ∞ u) (j : ℕ) :
    ContDiff ℝ ∞ (vertical j u) := by
  induction j with
  | zero => simpa using hu
  | succ j ih =>
    have he : second (vertical j u) = vertical (j+1) u := by
      funext p
      rw [vertical,iteratedDeriv_succ]
      exact (hasDerivAt_second (ih.differentiable (by simp) p)).deriv.symm
    exact he ▸ second_contDiff_infty ih

theorem second_vertical {u : Scalar} (hu : ContDiff ℝ ∞ u) (j : ℕ) :
    second (vertical j u) = vertical (j+1) u := by
  funext p
  rw [vertical,iteratedDeriv_succ]
  exact (hasDerivAt_second ((vertical_contDiff hu j).differentiable (by simp) p)).deriv.symm

private theorem first_second_comm {u : Scalar} (hu : ContDiff ℝ ∞ u) :
    first (second u) = second (first u) := by
  funext p
  exact first_second ((hu.of_le (WithTop.coe_le_coe.mpr le_top)).contDiffAt)

theorem first_vertical {u : Scalar} (hu : ContDiff ℝ ∞ u) (j : ℕ) :
    first (vertical j u) = vertical j (first u) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [← second_vertical hu j, first_second_comm (vertical_contDiff hu j), ih,
      second_vertical (first_contDiff_infty hu)]

theorem mixed_contDiff {u : Scalar} (hu : ContDiff ℝ ∞ u) (i j : ℕ) :
    ContDiff ℝ ∞ (mixed i j u) :=
  vertical_contDiff (rawNormal_contDiff_infty hu i) j

theorem first_mixed {u : Scalar} (hu : ContDiff ℝ ∞ u) (i j : ℕ) :
    first (mixed i j u) = mixed (i+1) j u := by
  rw [mixed,mixed,first_vertical (rawNormal_contDiff_infty hu i),first_rawNormal hu]

theorem second_mixed {u : Scalar} (hu : ContDiff ℝ ∞ u) (i j : ℕ) :
    second (mixed i j u) = mixed i (j+1) u :=
  second_vertical (rawNormal_contDiff_infty hu i) j

@[simp] theorem mixed_zero (u : Scalar) (i : ℕ) : mixed i 0 u = rawNormal i u :=
  vertical_zero _

@[simp] theorem mixed_one {u : Scalar} (hu : ContDiff ℝ ∞ u) (i : ℕ) :
    mixed i 1 u = second (rawNormal i u) := by
  rw [← second_mixed hu i 0,mixed_zero]

theorem word_eq_mixed {u : Scalar} (hu : ContDiff ℝ ∞ u) (w : List Bool) :
    ∃ i j : ℕ, i+j = w.length ∧ wordDeriv w u = mixed i j u := by
  induction w with
  | nil =>
    refine ⟨0,0,rfl,?_⟩
    funext p
    simp [rawNormal]
  | cons b w ih =>
    obtain ⟨i,j,hlen,he⟩ := ih
    cases b
    · refine ⟨i+1,j,by simp only [List.length_cons]; omega,?_⟩
      rw [wordDeriv_cons,he]
      exact first_mixed hu i j
    · refine ⟨i,j+1,by simp only [List.length_cons]; omega,?_⟩
      rw [wordDeriv_cons,he]
      exact second_mixed hu i j

theorem abs_mixed_le_fderiv {u : Scalar} (hu : ContDiff ℝ ∞ u) (i j : ℕ) (p : Plane) :
    |mixed i j u p| ≤ ‖iteratedFDeriv ℝ (i+j) u p‖ := by
  let w := List.replicate j true ++ List.replicate i false
  have hWord₁ (n : ℕ) : wordDeriv (List.replicate n false) u = rawNormal n u := by
    induction n with
    | zero => funext q; simp [rawNormal]
    | succ n ih =>
      rw [List.replicate_succ,wordDeriv_cons,ih]
      exact first_rawNormal hu n
  have hWord₂ (n : ℕ) : wordDeriv (List.replicate n true ++ List.replicate i false) u =
      mixed i n u := by
    induction n with
    | zero => simpa using hWord₁ i
    | succ n ih =>
      rw [List.replicate_succ,List.cons_append,wordDeriv_cons,ih]
      exact second_mixed hu i n
  have hlen : w.length = i+j := by simp [w, Nat.add_comm]
  let v : Fin (i+j) → Bool := fun k => w[k.val]'(hlen.symm ▸ k.isLt)
  have hList : List.ofFn v = w := by
    apply List.ext_getElem
    · simpa [hlen]
    · intro k hk hk'
      simp [v]
  have hEq := CartesianJetNorm.iteratedFDeriv_axes_eq_word isOpen_univ hu.contDiffOn (i+j) v (mem_univ p)
  rw [hList,hWord₂ j] at hEq
  rw [← hEq,← Real.norm_eq_abs]
  have hh := (iteratedFDeriv ℝ (i+j) u p).le_opNorm (fun k => CartesianJetNorm.axis (v k))
  have hAxis (k : Fin (i+j)) : ‖CartesianJetNorm.axis (v k)‖ = 1 := by
    cases h : v k <;> simp [CartesianJetNorm.axis,Prod.norm_def,h]
  simpa only [hAxis,Finset.prod_const_one,mul_one] using hh

private theorem vertical_add {u v : Scalar} (hu : ContDiff ℝ ∞ u) (hv : ContDiff ℝ ∞ v)
    (j : ℕ) (p : Plane) : vertical j (u+v) p = vertical j u p + vertical j v p := by
  let L : ℝ → Plane := fun y => (p.1,y)
  have hL : ContDiff ℝ (j : ℕ) L := contDiff_const.prodMk contDiff_id
  have hU := ((hu.of_le (WithTop.coe_le_coe.mpr le_top : (j : WithTop ℕ∞) ≤ ∞)).comp hL).contDiffAt (x := p.2)
  have hV := ((hv.of_le (WithTop.coe_le_coe.mpr le_top : (j : WithTop ℕ∞) ≤ ∞)).comp hL).contDiffAt (x := p.2)
  exact iteratedDeriv_add hU hV

private theorem vertical_sum {ι : Type*} {F : ι → Scalar} (S : Finset ι)
    (hF : ∀ k ∈ S, ContDiff ℝ ∞ (F k)) (j : ℕ) (p : Plane) :
    vertical j (fun q => ∑ k ∈ S,F k q) p = ∑ k ∈ S,vertical j (F k) p := by
  let L : ℝ → Plane := fun y => (p.1,y)
  have hL : ContDiff ℝ (j : ℕ) L := contDiff_const.prodMk contDiff_id
  have hF' (k : ι) (hk : k ∈ S) : ContDiffAt ℝ (j : ℕ) (F k ∘ L) p.2 :=
    (((hF k hk).of_le (WithTop.coe_le_coe.mpr le_top : (j : WithTop ℕ∞) ≤ ∞)).comp hL).contDiffAt
  exact iteratedDeriv_fun_sum hF'

private theorem vertical_product {u v : Scalar} (hu : ContDiff ℝ ∞ u) (hv : ContDiff ℝ ∞ v)
    (c : ℝ) (j : ℕ) (p : Plane) :
    vertical j (fun q => c*u q*v q) p =
      ∑ b ∈ Finset.range (j+1), (j.choose b : ℝ)*c*vertical b u p*vertical (j-b) v p := by
  let L : ℝ → Plane := fun y => (p.1,y)
  have hL : ContDiff ℝ (j : ℕ) L := contDiff_const.prodMk contDiff_id
  have hU : ContDiffAt ℝ (j : ℕ) (u ∘ L) p.2 :=
    (((hu.of_le (WithTop.coe_le_coe.mpr le_top : (j : WithTop ℕ∞) ≤ ∞)).comp hL)).contDiffAt
  have hV : ContDiffAt ℝ (j : ℕ) (v ∘ L) p.2 :=
    (((hv.of_le (WithTop.coe_le_coe.mpr le_top : (j : WithTop ℕ∞) ≤ ∞)).comp hL)).contDiffAt
  change iteratedDeriv j ((fun x => c*(u ∘ L) x)*(v ∘ L)) p.2 = _
  rw [iteratedDeriv_mul (contDiffAt_const.mul hU) hV]
  apply Finset.sum_congr rfl
  intro b hb
  have hb' : b ≤ j := by have := Finset.mem_range.mp hb; omega
  have hUb : ContDiffAt ℝ (b : ℕ) (u ∘ L) p.2 :=
    hU.of_le (by exact_mod_cast hb')
  rw [iteratedDeriv_const_mul c hUb]
  change (j.choose b : ℝ)*(c*vertical b u p)*vertical (j-b) v p = _
  ring

private theorem vertical_second {u : Scalar} (hu : ContDiff ℝ ∞ u) (j : ℕ) :
    vertical j (second u) = vertical (j+1) u := by
  induction j with
  | zero => simpa using second_vertical hu 0
  | succ j ih => rw [← second_vertical (second_contDiff_infty hu),ih,second_vertical hu]

private theorem vertical_laplacian_mixed {u : Scalar} (hu : ContDiff ℝ ∞ u) (i j : ℕ)
    (p : Plane) :
    vertical j (cartesianLaplacian (rawNormal i u)) p =
      mixed (i+2) j u p + mixed i (j+2) u p := by
  let v := rawNormal i u
  have hv : ContDiff ℝ ∞ v := rawNormal_contDiff_infty hu i
  change vertical j (first (first v) + second (second v)) p = _
  rw [vertical_add (first_contDiff_infty (first_contDiff_infty hv))
    (second_contDiff_infty (second_contDiff_infty hv)),vertical_second (second_contDiff_infty hv),
    vertical_second hv]
  dsimp only [v,mixed]
  rw [first_rawNormal hu,first_rawNormal hu]

/-- Interior differentiation, then continuity at the horizontal edges,
gives every mixed derivative equation on the closed half rectangle. -/
theorem mixed_schrodinger_equation {u V g : Scalar} {a b : Plane} {l r : ℝ}
    (hu : ContDiff ℝ ∞ u) (hV : ContDiff ℝ ∞ V) (hg : ContDiff ℝ ∞ g)
    (hl : l < a.1) (hr : b.1 < r) (hy : a.2 < b.2)
    (hEq : EqOn (cartesianLaplacian u) (V*u+g) (Ioo l r ×ˢ Icc a.2 b.2))
    (i j : ℕ) :
    EqOn (mixed i (j+2) u)
      (fun p => -mixed (i+2) j u p + mixed i j g p +
        ∑ s ∈ Finset.range (i+1), ∑ t ∈ Finset.range (j+1),
          (j.choose t : ℝ)*(i.choose s : ℝ)*mixed s t V p*mixed (i-s) (j-t) u p) (Icc a b) := by
  let T (s : ℕ) : Scalar := fun q => (i.choose s : ℝ)*rawNormal s V q*rawNormal (i-s) u q
  have hT (s : ℕ) : ContDiff ℝ ∞ (T s) :=
    ((contDiff_const.mul (rawNormal_contDiff_infty hV s))).mul (rawNormal_contDiff_infty hu (i-s))
  have hS : ContDiff ℝ ∞ (fun q => ∑ s ∈ Finset.range (i+1), T s q) :=
    by simpa only [Finset.sum_apply] using
      (ContDiff.sum (s := Finset.range (i+1)) (fun s _ => hT s))
  intro p hp
  let A : ℝ → ℝ := fun y => mixed i (j+2) u (p.1,y)
  let B : ℝ → ℝ := fun y => -mixed (i+2) j u (p.1,y)+mixed i j g (p.1,y) +
    ∑ s ∈ Finset.range (i+1), ∑ t ∈ Finset.range (j+1),
      (j.choose t : ℝ)*(i.choose s : ℝ)*mixed s t V (p.1,y)*mixed (i-s) (j-t) u (p.1,y)
  have hL : Continuous (fun y : ℝ => (p.1,y)) := continuous_const.prodMk continuous_id
  have hA : Continuous A := (mixed_contDiff hu i (j+2)).continuous.comp hL
  have hB : Continuous B := by
    apply (((mixed_contDiff hu (i+2) j).continuous.comp hL).neg.add
      ((mixed_contDiff hg i j).continuous.comp hL)).add
    exact continuous_finset_sum _ (fun s _ => continuous_finset_sum _ (fun t _ =>
      ((continuous_const.mul ((mixed_contDiff hV s t).continuous.comp hL)).mul
        ((mixed_contDiff hu (i-s) (j-t)).continuous.comp hL))))
  have hSide : EqOn A B (Ioo a.2 b.2) := by
    intro y hy'
    let q : Plane := (p.1,y)
    have hG : (fun z => cartesianLaplacian (rawNormal i u) (p.1,z)) =ᶠ[𝓝 y]
        (fun z => (∑ s ∈ Finset.range (i+1),T s (p.1,z)) + rawNormal i g (p.1,z)) := by
      filter_upwards [isOpen_Ioo.mem_nhds hy'] with z hz
      exact tangential_schrodinger_equation hu hV hg hl hr hEq i
        (show (p.1,z) ∈ Icc a b from ⟨⟨hp.1.1,hz.1.le⟩,⟨hp.2.1,hz.2.le⟩⟩)
    have hDiff := hG.iteratedDeriv_eq j
    change vertical j (cartesianLaplacian (rawNormal i u)) q =
      vertical j ((fun q => ∑ s ∈ Finset.range (i+1),T s q) + rawNormal i g) q at hDiff
    rw [vertical_laplacian_mixed hu,vertical_add hS (rawNormal_contDiff_infty hg i),
      vertical_sum _ (fun s _ => hT s)] at hDiff
    have hTerm (s : ℕ) : vertical j (T s) q =
        ∑ t ∈ Finset.range (j+1),
          (j.choose t : ℝ)*(i.choose s : ℝ)*mixed s t V q*mixed (i-s) (j-t) u q :=
      vertical_product (rawNormal_contDiff_infty hV s) (rawNormal_contDiff_infty hu (i-s)) _ j q
    simp_rw [hTerm] at hDiff
    have hLHS : mixed i (j+2) u q =
        -mixed (i+2) j u q + mixed i j g q +
          ∑ s ∈ Finset.range (i+1), ∑ t ∈ Finset.range (j+1),
            (j.choose t : ℝ)*(i.choose s : ℝ)*mixed s t V q*mixed (i-s) (j-t) u q := by
      unfold mixed at hDiff ⊢
      linarith only [hDiff]
    exact hLHS
  have hc : EqOn A B (closure (Ioo a.2 b.2)) := hSide.closure hA hB
  rw [closure_Ioo hy.ne] at hc
  exact hc (show p.2 ∈ Icc a.2 b.2 from ⟨hp.1.2,hp.2.2⟩)

end

end CriticalEuler.DirichletMixedPDE

#print axioms CriticalEuler.DirichletMixedPDE.mixed_schrodinger_equation
#print axioms CriticalEuler.DirichletMixedPDE.abs_mixed_le_fderiv
