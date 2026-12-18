import AnalyticClosure
import DirichletTangentialPDE
import DirichletGapFactorial

/-! True tangential Sobolev factorial estimates at a flat Dirichlet boundary. -/

open Set Finset
open scoped Topology ContDiff

namespace CriticalEuler.DirichletTangentialFactorial

open AnalyticClosure RectangleNorms
open VacuumSchrodingerGauge FlatDirichletNorms DirichletTangentialPDE DirichletGapFactorial

noncomputable section

private theorem half_inset_subset {a b : Plane} {s : ℝ} (hs : 0 ≤ s) :
    Icc (a+(s,0)) (b-(s,s)) ⊆ Icc a b := by
  intro p hp
  have hl := hp.1.2
  change a.2+(0:ℝ) ≤ p.2 at hl
  exact ⟨⟨(le_add_of_nonneg_right hs).trans hp.1.1,by simpa only [add_zero] using hl⟩,
    ⟨hp.2.1.trans (sub_le_self _ hs),hp.2.2.trans (sub_le_self _ hs)⟩⟩

/-- The physical linear analytic edge equation gives an actual H² factorial
bound for every tangential derivative, uniformly to and on the boundary. -/
theorem schrodinger_tangential_H2_factorial
    {u V g : Scalar} {a b : Plane} {l r σ₀ P A : ℝ}
    (hu : ContDiff ℝ ∞ u) (hV : ContDiff ℝ ∞ V) (hg : ContDiff ℝ ∞ g)
    (hσ₀ : 0 < σ₀) (hx : a.1+σ₀ < b.1-σ₀) (hy : a.2 < b.2-σ₀)
    (hl : l < a.1) (hr : b.1 < r) (hP : 0 ≤ P) (hA : 0 ≤ A)
    (hTrace : ∀ x ∈ Icc a.1 b.1, u (x,a.2) = 0)
    (hPDE : EqOn (cartesianLaplacian u) (V*u+g) (Ioo l r ×ˢ Icc a.2 b.2))
    (hBounds : ∀ n p, p ∈ Icc a b →
      |rawNormal n V p| ≤ P*A^n*n.factorial ∧ |rawNormal n g p| ≤ P*A^n*n.factorial) :
    ∃ Q > 0, ∃ B > 0, ∀ n,
      H2 (a+(σ₀,0)) (b-(σ₀,σ₀)) (rawNormal n u) ≤ Q*B^n*n.factorial := by
  let E : ℕ → ℝ → ℝ := fun n s => H2 (a+(s,0)) (b-(s,s)) (rawNormal n u)
  let μ : ℝ := max 1 (rectL2 a b (fun _ => 1))
  let P₀ := P*μ
  have hμ : 1 ≤ μ := le_max_left _ _
  have hP₀ : 0 ≤ P₀ := mul_nonneg hP (zero_le_one.trans hμ)
  have hPP : P ≤ P₀ := le_mul_of_one_le_right hP hμ
  have hNonneg (n : ℕ) (s : ℝ) (_ : s ∈ Ioc 0 σ₀) : 0 ≤ E n s :=
    H2_nonnegative ..
  have hUnif (n : ℕ) : ∃ M, ∀ s ∈ Ioc 0 σ₀, E n s ≤ M := by
    refine ⟨H2 a b (rawNormal n u),fun s hs => ?_⟩
    exact H2_mono_of_rect_subset ((rawNormal_contDiff_infty hu n).of_le
      (WithTop.coe_le_coe.mpr le_top)) (half_inset_subset hs.1.le)
  obtain ⟨C,hC,hLocal⟩ := schrodinger_tangential_H2_step
  have hStep (n : ℕ) (hn : 1 ≤ n) (s σ : ℝ) (hs : 0 < s) (hσ : s < σ)
      (hσs : σ ≤ σ₀) :
      E n σ ≤ C*(P₀*A^n*n.factorial +
        (1+(σ-s)⁻¹+P₀)*E (n-1) s +
        P₀*(∑ j ∈ Finset.Ico 1 (n+1), (n.choose j : ℝ)*A^j*j.factorial*E (n-j) s)) := by
    let a' := a+(s,0)
    let b' := b-(s,s)
    let δ := σ-s
    have hδ : 0 < δ := sub_pos.mpr hσ
    have hs₀ : s ≤ σ₀ := hσ.le.trans hσs
    have hSub : Icc a' b' ⊆ Icc a b := half_inset_subset hs.le
    have hx' : a'.1 < b'.1 := by
      change a.1+s < b.1-s
      linarith
    have hy' : a'.2 < b'.2 := by
      change a.2+0 < b.2-s
      linarith
    have hl' : l < a'.1 := lt_of_lt_of_le hl (le_add_of_nonneg_right hs.le)
    have hr' : b'.1 < r := lt_of_le_of_lt (sub_le_self _ hs.le) hr
    have hTrace' (x : ℝ) (hx : x ∈ Icc a'.1 b'.1) : u (x,a'.2) = 0 := by
      have h := hSub (show (x,a'.2) ∈ Icc a' b' from
        ⟨⟨hx.1,le_rfl⟩,⟨hx.2,hy'.le⟩⟩)
      have hx' : x ∈ Icc a.1 b.1 := ⟨h.1.1,h.2.1⟩
      change u (x,a.2+0) = 0
      simpa only [add_zero] using hTrace x hx'
    have hPDE' : EqOn (cartesianLaplacian u) (V*u+g) (Ioo l r ×ˢ Icc a'.2 b'.2) := by
      apply hPDE.mono
      intro x hx
      have h₂ : a.2+(0:ℝ) ≤ x.2 := hx.2.1
      exact ⟨hx.1,⟨by simpa only [add_zero] using h₂,
        hx.2.2.trans (sub_le_self _ hs.le)⟩⟩
    have hvb (j : ℕ) (p : Plane) (hp : p ∈ Icc a' b') :
        |rawNormal j V p| ≤ P₀*A^j*j.factorial := by
      refine (hBounds j p (hSub hp)).1.trans ?_
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hPP (pow_nonneg hA _)) (by positivity)
    have hLocal' := hLocal hu hV hg hx' hy' hl' hr' hδ hP₀ hA hTrace' hPDE' hvb n hn
    have hL : a'+(δ,0) = a+(σ,0) := by
      apply Prod.ext
      · change a.1+s+(σ-s) = a.1+σ
        ring
      · simp [a',Prod.add_def]
    have hR : b'-(δ,δ) = b-(σ,σ) := by
      apply Prod.ext
      · change b.1-s-(σ-s) = b.1-σ
        ring
      · change b.2-s-(σ-s) = b.2-σ
        ring
    rw [hL,hR] at hLocal'
    have hG : rectL2 a' b' (rawNormal n g) ≤ P₀*A^n*n.factorial := by
      have hM : 0 ≤ P*A^n*n.factorial := by positivity
      have hgC := (rawNormal_contDiff_infty hg n).continuous
      have hG₁ := rectL2_abs_bound hM hgC
        (fun p hp => (hBounds n p (hSub hp)).2)
      have hG₂ : rectL2 a' b' (fun _ => 1) ≤ μ :=
        (rectL2_mono (u := fun _ => 1) continuous_const hSub).trans (le_max_right _ _)
      exact hG₁.trans ((mul_le_mul_of_nonneg_left hG₂ hM).trans_eq (by dsimp [P₀]; ring))
    have hG₃ :
        rectL2 a' b' (rawNormal n g) + (1+δ⁻¹+P₀)*E (n-1) s +
          P₀*(∑ j ∈ Finset.Ico 1 (n+1), (n.choose j : ℝ)*A^j*j.factorial*E (n-j) s) ≤
        P₀*A^n*n.factorial + (1+δ⁻¹+P₀)*E (n-1) s +
          P₀*(∑ j ∈ Finset.Ico 1 (n+1), (n.choose j : ℝ)*A^j*j.factorial*E (n-j) s) :=
      add_le_add_left (add_le_add_left hG _) _
    exact hLocal'.trans (mul_le_mul_of_nonneg_left hG₃ (zero_le_one.trans hC))
  obtain ⟨Q,hQ,B,hB,hBnd⟩ := tangential_factorial_of_half_inset_step hσ₀ hC hP₀ hA
    hNonneg hUnif hStep
  refine ⟨Q,hQ,B/σ₀,div_pos hB hσ₀,?_⟩
  intro n
  have h := hBnd n σ₀ ⟨hσ₀,le_rfl⟩
  have hDiv : E n σ₀ ≤ Q*B^n*n.factorial/σ₀^n :=
    (le_div_iff₀ (pow_pos hσ₀ _)).2 (by simpa only [mul_comm (E n σ₀)] using h)
  exact hDiv.trans_eq (by rw [div_pow]; ring)

end

end CriticalEuler.DirichletTangentialFactorial

#print axioms CriticalEuler.DirichletTangentialFactorial.schrodinger_tangential_H2_factorial
