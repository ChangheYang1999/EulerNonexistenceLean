import PhysicalArea

/-! Transport along trajectories and the pointwise weighted vorticity identity. -/

open Set
open scoped ContDiff

namespace CriticalEuler

noncomputable section

def transport (B₁ B₂ u : Scalar) (p : Plane) : ℝ :=
  B₁ p * first u p + B₂ p * second u p

def divergence (B₁ B₂ : Scalar) (p : Plane) : ℝ :=
  first B₁ p + second B₂ p

private lemma first_mul {u v : Scalar} {p : Plane} (hu : DifferentiableAt ℝ u p)
    (hv : DifferentiableAt ℝ v p) :
    first (u * v) p = first u p * v p + u p * first v p :=
  (hasDerivAt_first (hu.mul hv)).unique ((hasDerivAt_first hu).mul (hasDerivAt_first hv))

private lemma second_mul {u v : Scalar} {p : Plane} (hu : DifferentiableAt ℝ u p)
    (hv : DifferentiableAt ℝ v p) :
    second (u * v) p = second u p * v p + u p * second v p :=
  (hasDerivAt_second (hu.mul hv)).unique ((hasDerivAt_second hu).mul (hasDerivAt_second hv))

theorem along_trajectory {B₁ B₂ u : Scalar} {trajectory : ℝ → Plane} {t : ℝ}
    (hu : DifferentiableAt ℝ u (trajectory t))
    (htraj : HasDerivAt trajectory (B₁ (trajectory t), B₂ (trajectory t)) t) :
    HasDerivAt (u ∘ trajectory) (transport B₁ B₂ u (trajectory t)) t := by
  convert hu.hasFDerivAt.comp_hasDerivAt t htraj using 1
  unfold transport first second
  have hp : (B₁ (trajectory t), B₂ (trajectory t)) =
    B₁ (trajectory t) • ((1, 0) : Plane) + B₂ (trajectory t) • ((0, 1) : Plane) := by
      ext <;> simp [Prod.smul_def]
  rw [hp, map_add, map_smul, map_smul]
  rfl

theorem first_integral_constant {B₁ B₂ q : Scalar} {trajectory : ℝ → Plane} {a b : ℝ}
    (hab : a ≤ b) (hq : ∀ t ∈ Icc a b, DifferentiableAt ℝ q (trajectory t))
    (htraj : ∀ t ∈ Icc a b,
      HasDerivAt trajectory (B₁ (trajectory t), B₂ (trajectory t)) t)
    (htransport : ∀ t ∈ Icc a b, transport B₁ B₂ q (trajectory t) = 0) :
    q (trajectory b) = q (trajectory a) := by
  have h (t : ℝ) (ht : t ∈ Icc a b) : HasDerivAt (q ∘ trajectory) 0 t := by
    simpa [htransport t ht] using along_trajectory (hq t ht) (htraj t ht)
  have hnorm := (convex_Icc a b).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f' := fun _ => 0) (C := 0) (fun t ht => (h t ht).hasDerivWithinAt)
    (fun _ _ => by simp) (left_mem_Icc.mpr hab) (right_mem_Icc.mpr hab)
  exact sub_eq_zero.mp (norm_le_zero_iff.mp (by simpa using hnorm))

theorem weighted_vorticity_local {B₁ B₂ q omega source : Scalar} {p : Plane}
    {χ : ℝ → ℝ} (h₁ : DifferentiableAt ℝ B₁ p) (h₂ : DifferentiableAt ℝ B₂ p)
    (hq : DifferentiableAt ℝ q p) (ho : DifferentiableAt ℝ omega p)
    (hχ : DifferentiableAt ℝ χ (q p))
    (hdiv : divergence B₁ B₂ p = 3 / 2) (hcons : transport B₁ B₂ q p = 0)
    (hvort : transport B₁ B₂ omega p + (3 / 2) * omega p = source p) :
    let w : Scalar := (χ ∘ q) * omega ^ 2
    (3 / 2) * w p + divergence (w * B₁) (w * B₂) p =
      2 * χ (q p) * omega p * source p := by
  dsimp only
  have hweight := hχ.comp p hq
  have hweightsq := hweight.mul (ho.pow 2)
  have hfχ : first (χ ∘ q) p = deriv χ (q p) * first q p :=
    (hasDerivAt_first hweight).unique
      (hχ.hasDerivAt.comp p.1 (hasDerivAt_first hq))
  have hsχ : second (χ ∘ q) p = deriv χ (q p) * second q p :=
    (hasDerivAt_second hweight).unique
      (hχ.hasDerivAt.comp p.2 (hasDerivAt_second hq))
  have hfo : first (omega ^ 2) p = 2 * omega p * first omega p := by
    simpa using (hasDerivAt_first (ho.pow 2)).unique ((hasDerivAt_first ho).pow 2)
  have hso : second (omega ^ 2) p = 2 * omega p * second omega p := by
    simpa using (hasDerivAt_second (ho.pow 2)).unique ((hasDerivAt_second ho).pow 2)
  simp only [divergence, first_mul hweightsq h₁, second_mul hweightsq h₂,
    first_mul hweight (ho.pow 2), second_mul hweight (ho.pow 2),
    hfχ, hsχ, hfo, hso, Pi.mul_apply, Pi.pow_apply, Function.comp_apply]
  have hd : first B₁ p + second B₂ p = 3 / 2 := hdiv
  change B₁ p * first q p + B₂ p * second q p = 0 at hcons
  change B₁ p * first omega p + B₂ p * second omega p + (3 / 2) * omega p = source p at hvort
  linear_combination (χ (q p) * omega p ^ 2) * hd +
    (deriv χ (q p) * omega p ^ 2) * hcons + (2 * χ (q p) * omega p) * hvort

end

end CriticalEuler
