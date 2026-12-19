import Mathlib

/-! Liouville's area expansion from the spatial variational equation. -/

open Set MeasureTheory Module
open scoped ENNReal

namespace CriticalEuler.Flow

abbrev Plane := ℝ × ℝ
abbrev End := Plane →L[ℝ] Plane

noncomputable section

def xBasis : Plane := (1, 0)
def zBasis : Plane := (0, 1)

def divergence (A : End) : ℝ := (A xBasis).1 + (A zBasis).2

lemma determinant_entries (A : End) :
    A.det = (A xBasis).1 * (A zBasis).2 - (A zBasis).1 * (A xBasis).2 := by
  rw [ContinuousLinearMap.det,
    ← LinearMap.det_toMatrix (Basis.finTwoProd ℝ), Matrix.det_fin_two]
  simp [LinearMap.toMatrix_apply, Basis.coe_finTwoProd_repr, xBasis, zBasis]

lemma column_decomposition (A : End) (p : Plane) :
    A p = p.1 • A xBasis + p.2 • A zBasis := by
  conv_lhs => rw [show p = p.1 • xBasis + p.2 • zBasis by
    ext <;> simp [xBasis, zBasis]]
  simp only [map_add, map_smul]

theorem determinant_derivative {J : ℝ → End} {A : End} {t : ℝ}
    (hJ : HasDerivAt J (A.comp (J t)) t) :
    HasDerivAt (fun s => (J s).det) (divergence A * (J t).det) t := by
  let evalX := ContinuousLinearMap.apply ℝ Plane xBasis
  let evalZ := ContinuousLinearMap.apply ℝ Plane zBasis
  have hX := evalX.hasFDerivAt.comp_hasDerivAt t hJ
  have hZ := evalZ.hasFDerivAt.comp_hasDerivAt t hJ
  have fx := (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t hX
  have sx := (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t hX
  have fz := (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t hZ
  have sz := (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t hZ
  have hd := (fx.mul sz).sub (fz.mul sx)
  have hfun : (fun s : ℝ => (J s).det) =
      (fun s => (J s xBasis).1 * (J s zBasis).2 -
        (J s zBasis).1 * (J s xBasis).2) := funext fun s => determinant_entries (J s)
  rw [hfun, determinant_entries]
  exact (hd.congr_deriv (by
    simp only [evalX, evalZ, Function.comp_apply, ContinuousLinearMap.apply_apply,
      ContinuousLinearMap.comp_apply]
    rw [column_decomposition A (J t xBasis), column_decomposition A (J t zBasis)]
    simp [divergence, Prod.smul_def, smul_eq_mul]
    ring))

theorem determinant_expansion {J : ℝ → End} {A : ℝ → End} {T : ℝ} (hT : 0 ≤ T)
    (hinit : J 0 = ContinuousLinearMap.id ℝ Plane)
    (hvariational : ∀ t ∈ Icc 0 T, HasDerivAt J ((A t).comp (J t)) t)
    (hdiv : ∀ t ∈ Icc 0 T, divergence (A t) = 3 / 2) :
    (J T).det = Real.exp (3 * T / 2) := by
  let g := fun t : ℝ => Real.exp (-(3 / 2) * t) * (J t).det
  have hg (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) : HasDerivAt g 0 t := by
    have h₁ := ((hasDerivAt_id t).const_mul (-(3 / 2) : ℝ)).exp
    have h₂ := determinant_derivative (hvariational t ht)
    rw [hdiv t ht] at h₂
    exact (h₁.mul h₂).congr_deriv (by
      simp only [id_eq, mul_one]
      ring)
  have hb := (convex_Icc (0 : ℝ) T).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := g) (f' := fun _ => 0) (C := 0) (fun t ht => (hg t ht).hasDerivWithinAt)
    (fun _ _ => by simp) ⟨le_rfl, hT⟩ ⟨hT, le_rfl⟩
  have he : g T = g 0 := sub_eq_zero.mp (norm_le_zero_iff.mp (by simpa using hb))
  change Real.exp (-(3 / 2) * T) * (J T).det =
    Real.exp (-(3 / 2) * 0) * (J 0).det at he
  simp [hinit, ContinuousLinearMap.det] at he
  simp only [ContinuousLinearMap.det]
  rw [mul_comm, ← eq_div_iff (Real.exp_pos (-(3 / 2 * T))).ne', div_eq_mul_inv,
    one_mul, ← Real.exp_neg, neg_neg] at he
  convert he using 2
  ring

/-- Applying change of variables to a time map whose Jacobian is known. -/
theorem area_image {s : Set Plane} {P : Plane → Plane} {J : Plane → End} {t : ℝ}
    (hs : MeasurableSet s) (hi : InjOn P s)
    (hJ : ∀ x ∈ s, HasFDerivWithinAt P (J x) s x)
    (hdet : ∀ x ∈ s, (J x).det = Real.exp (3 * t / 2)) :
    volume (P '' s) = ENNReal.ofReal (Real.exp (3 * t / 2)) * volume s := by
  have h := lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hs hJ hi (fun _ => 1)
  simp only [mul_one, lintegral_const, Measure.restrict_apply_univ, one_mul] at h
  rw [h]
  have he : ∀ᵐ x ∂volume.restrict s, ENNReal.ofReal |(J x).det| =
      ENNReal.ofReal (Real.exp (3 * t / 2)) := by
    filter_upwards [ae_restrict_mem hs] with x hx
    rw [hdet x hx, abs_of_pos (Real.exp_pos _)]
  rw [lintegral_congr_ae he, lintegral_const, Measure.restrict_apply_univ]

end

end CriticalEuler.Flow
