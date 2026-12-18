import CutoffExtension

/-! Uniform interior div–curl on the entire family of inset rectangles. -/

open Set MeasureTheory
open scoped ContDiff Topology

namespace CriticalEuler.InsetElliptic

open EllipticEnergy ChartElliptic InteriorElliptic CutoffExtension

private theorem inset_subset {l r : Plane} {σ : ℝ} (hσ : 0 ≤ σ) :
    Icc (l + (σ, σ)) (r - (σ, σ)) ⊆ Icc l r := by
  intro p hp
  have ha : l.1 + σ ≤ p.1 := hp.1.1
  have hb : p.1 ≤ r.1 - σ := hp.2.1
  have hc : l.2 + σ ≤ p.2 := hp.1.2
  have hd : p.2 ≤ r.2 - σ := hp.2.2
  exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

private theorem H2Squares_nonneg (u v : Scalar) (p : Plane) : 0 ≤ H2Squares u v p := by
  exact Finset.sum_nonneg fun J _ => add_nonneg (sq_nonneg _) (sq_nonneg _)

private theorem add_inset (l : Plane) {σ' σ : ℝ} :
    l + (σ', σ') + (σ - σ', σ - σ') = l + (σ, σ) := by
  ext <;> simp

private theorem sub_inset (r : Plane) {σ' σ : ℝ} :
    r - (σ', σ') - (σ - σ', σ - σ') = r - (σ, σ) := by
  ext <;> simp

/-- The C³ local estimate holds with a single constant on all pairs of insets of a
fixed area chart, including arbitrary small positive inset gaps. -/
theorem uniform_inset_divCurl_H3 {Y : Plane → Plane} {l r a b : Plane}
    (chart : AreaChart Y l r) (hab : a ≤ b) {δ : ℝ} (hδ : 0 < δ)
    (hpad : Y '' Icc l r ⊆ Icc (a + (δ, δ)) (b - (δ, δ)))
    (hY : ∀ p ∈ Icc l r, ContDiffAt ℝ 3 Y p)
    {m K C : ℝ} (hm : 0 < m) (hma : m ≤ a.1)
    (hK : ∀ p ∈ Icc l r, ‖fderiv ℝ Y p‖ ≤ K)
    (hC₁ : ∀ p ∈ Icc l r, ∀ (k : Bool) ij,
      |D k (divRow Y ij) p| ≤ C ∧ |D k (curlRow Y ij) p| ≤ C)
    (hC₂ : ∀ p ∈ Icc l r, ∀ (k j : Bool) ij,
      |D k (D j (divRow Y ij)) p| ≤ C ∧ |D k (D j (curlRow Y ij)) p| ≤ C) :
    ∃ A > 0, ∀ {σ' σ : ℝ}, 0 ≤ σ' → σ' < σ →
      ∀ {u v : Scalar},
      (∀ p ∈ Icc (l + (σ', σ')) (r - (σ', σ')), ContDiffAt ℝ 3 u p) →
      (∀ p ∈ Icc (l + (σ', σ')) (r - (σ', σ')), ContDiffAt ℝ 3 v p) →
      (∫ p in Icc (l + (σ, σ)) (r - (σ, σ)), H3Squares u v p) ≤ A *
        ((∫ p in Icc (l + (σ', σ')) (r - (σ', σ')), H2Squares
          (chartDivergence Y u v) (chartCurl Y u v) p) +
        (1 + ((σ - σ') ^ 2)⁻¹) *
          (∫ p in Icc (l + (σ', σ')) (r - (σ', σ')), H2Squares u v p)) := by
  obtain ⟨Cχ, hCχ, hEll⟩ := interior_H3_squared_with_rectangle_cutoff
  let c := min 1 (min (4 * m ^ 2) m)
  let a₀ := max (2 * b.1) 1
  let E := 4 * K ^ 2 * (2 + 4 * b.1 ^ 2)
  let A₁ := 28 * K ^ 2 * a₀ * 16
  let A₂ := c + 28 * K ^ 2 * (a₀ * (384 * C ^ 2) + 4 / m)
  let A₃ := 28 * K ^ 2 * a₀ * 2 * E * Cχ
  let N := max A₁ (max A₂ A₃) + 1
  have ha₀ : 0 ≤ a₀ := zero_le_one.trans (le_max_right _ _)
  have hA₁ : 0 ≤ A₁ := by dsimp [A₁]; positivity
  have hN : 0 < N := by dsimp [N]; linarith [le_max_left A₁ (max A₂ A₃)]
  have hc : 0 < c := lt_min zero_lt_one (lt_min (by positivity) hm)
  refine ⟨N / c, div_pos hN hc, ?_⟩
  intro σ' σ hσ hgap u v hu hv
  let l' := l + (σ', σ')
  let r' := r - (σ', σ')
  let R := Icc l' r'
  have hsub : R ⊆ Icc l r := inset_subset hσ
  let subchart : AreaChart Y l' r' :=
    ⟨chart.domain, chart.open_domain, hsub.trans chart.contains_rect, chart.smooth,
      chart.injective_on.mono hsub, fun p hp => chart.determinant_one p (hsub hp)⟩
  have hpad' : Y '' R ⊆ Icc (a + (δ, δ)) (b - (δ, δ)) :=
    (image_mono hsub).trans hpad
  have h := hEll subchart hab hδ hpad' (sub_pos.mpr hgap)
    (fun p hp => hY p (hsub hp)) hu hv hm hma (fun p hp => hK p (hsub hp))
    (fun p hp => hC₁ p (hsub hp)) (fun p hp => hC₂ p (hsub hp))
  dsimp only at h
  have hl : l' + (σ - σ', σ - σ') = l + (σ, σ) := add_inset l
  have hr : r' - (σ - σ', σ - σ') = r - (σ, σ) := sub_inset r
  rw [hl, hr] at h
  let X := ∫ p in Icc (l + (σ, σ)) (r - (σ, σ)), H3Squares u v p
  let U := ∫ p in R, H2Squares u v p
  let L := ∫ p in R, H2Squares (chartDivergence Y u v) (chartCurl Y u v) p
  let g := ((σ - σ') ^ 2)⁻¹
  have hU : 0 ≤ U := integral_nonneg (H2Squares_nonneg u v)
  have hL : 0 ≤ L := integral_nonneg (H2Squares_nonneg _ _)
  have hgU : 0 ≤ g * U := mul_nonneg (by dsimp [g]; positivity) hU
  have hN₁ : A₁ ≤ N := (le_max_left _ _).trans (le_add_of_nonneg_right zero_le_one)
  have hN₂ : A₂ ≤ N := (le_max_left A₂ A₃).trans
    ((le_max_right A₁ _).trans (le_add_of_nonneg_right zero_le_one))
  have hN₃ : A₃ ≤ N := (le_max_right A₂ A₃).trans
    ((le_max_right A₁ _).trans (le_add_of_nonneg_right zero_le_one))
  have hh : c * X ≤ N * (L + (1 + g) * U) := calc
    c * X ≤ c * U + 28 * K ^ 2 *
        (a₀ * (16 * L + (384 * C ^ 2 + 2 * E * (Cχ / (σ - σ') ^ 2)) * U) +
        (4 / m) * U) := h
    _ = A₁ * L + A₂ * U + A₃ * (g * U) := by simp only [A₁, A₂, A₃, g, div_eq_mul_inv]; ring
    _ ≤ N * L + N * U + N * (g * U) := add_le_add
      (add_le_add (mul_le_mul_of_nonneg_right hN₁ hL) (mul_le_mul_of_nonneg_right hN₂ hU))
      (mul_le_mul_of_nonneg_right hN₃ hgU)
    _ = N * (L + (1 + g) * U) := by ring
  change X ≤ N / c * (L + (1 + g) * U)
  exact (le_div_iff₀ hc).2 (by simpa only [mul_comm X] using hh) |>.trans_eq (by ring)

end CriticalEuler.InsetElliptic

#print axioms CriticalEuler.InsetElliptic.uniform_inset_divCurl_H3
