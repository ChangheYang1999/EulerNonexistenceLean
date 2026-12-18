import PhysicalArea

/-! Divergence and the normal drift once a phase chart has been chosen. -/

open Set
open scoped ContDiff

namespace CriticalEuler.Phase

noncomputable section

def chart (S Z : Scalar) (p : Plane) : Plane := (S p, Z p)

lemma apply_planar_functional (A : Plane →L[ℝ] ℝ) (u : Plane) :
    A u = u.1 * A (1, 0) + u.2 * A (0, 1) := by
  have e : u = u.1 • ((1, 0) : Plane) + u.2 • ((0, 1) : Plane) := by
    ext <;> simp [Prod.smul_def]
  conv_lhs => rw [e, map_add, map_smul, map_smul]
  rfl

lemma first_composed {S Z g : Scalar} {p : Plane}
    (hS : DifferentiableAt ℝ S p) (hZ : DifferentiableAt ℝ Z p)
    (hg : DifferentiableAt ℝ g (chart S Z p)) :
    first (g ∘ chart S Z) p =
      first S p * first g (chart S Z p) + first Z p * second g (chart S Z p) := by
  have hd := hg.hasFDerivAt.comp p (hS.hasFDerivAt.prodMk hZ.hasFDerivAt)
  unfold first
  change fderiv ℝ (g ∘ chart S Z) p (1, 0) = _
  rw [show fderiv ℝ (g ∘ chart S Z) p = _ from hd.fderiv]
  simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply, first, second]
    using apply_planar_functional (fderiv ℝ g (chart S Z p))
      (first S p, first Z p)

lemma second_composed {S Z g : Scalar} {p : Plane}
    (hS : DifferentiableAt ℝ S p) (hZ : DifferentiableAt ℝ Z p)
    (hg : DifferentiableAt ℝ g (chart S Z p)) :
    second (g ∘ chart S Z) p =
      second S p * first g (chart S Z p) + second Z p * second g (chart S Z p) := by
  have hd := hg.hasFDerivAt.comp p (hS.hasFDerivAt.prodMk hZ.hasFDerivAt)
  unfold second
  change fderiv ℝ (g ∘ chart S Z) p (0, 1) = _
  rw [show fderiv ℝ (g ∘ chart S Z) p = _ from hd.fderiv]
  simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply, first, second]
    using apply_planar_functional (fderiv ℝ g (chart S Z p))
      (second S p, second Z p)

def pullbackNormal (S Z B₁ B₂ : Scalar) : Scalar :=
  second Z * (B₁ ∘ chart S Z) - second S * (B₂ ∘ chart S Z)

def pullbackCenter (S Z B₁ B₂ : Scalar) : Scalar :=
  -(first Z * (B₁ ∘ chart S Z)) + first S * (B₂ ∘ chart S Z)

/-- For a unit-Jacobian chart these are the usual pulled-back components of the
vector field. The formula itself shows the determinant factor for general charts. -/
theorem pullback_divergence {S Z B₁ B₂ : Scalar} {p : Plane}
    (hS : ContDiffAt ℝ 2 S p) (hZ : ContDiffAt ℝ 2 Z p)
    (hB₁ : DifferentiableAt ℝ B₁ (chart S Z p))
    (hB₂ : DifferentiableAt ℝ B₂ (chart S Z p)) :
    first (pullbackNormal S Z B₁ B₂) p + second (pullbackCenter S Z B₁ B₂) p =
      (first S p * second Z p - second S p * first Z p) *
        (first B₁ (chart S Z p) + second B₂ (chart S Z p)) := by
  have hsd := hS.differentiableAt (by norm_num)
  have hzd := hZ.differentiableAt (by norm_num)
  have hY : DifferentiableAt ℝ (chart S Z) p := hsd.prodMk hzd
  have hS₁ := (first_smooth hS).differentiableAt one_ne_zero
  have hS₂ := (second_smooth hS).differentiableAt one_ne_zero
  have hZ₁ := (first_smooth hZ).differentiableAt one_ne_zero
  have hZ₂ := (second_smooth hZ).differentiableAt one_ne_zero
  have hU := hB₁.comp p hY
  have hV := hB₂.comp p hY
  have hNormal : DifferentiableAt ℝ (pullbackNormal S Z B₁ B₂) p :=
    (hZ₂.mul hU).sub (hS₂.mul hV)
  have hCenter : DifferentiableAt ℝ (pullbackCenter S Z B₁ B₂) p :=
    (hZ₁.mul hU).neg.add (hS₁.mul hV)
  rw [(hasDerivAt_first hNormal).unique
    (((hasDerivAt_first hZ₂).mul (hasDerivAt_first hU)).sub
      ((hasDerivAt_first hS₂).mul (hasDerivAt_first hV))),
    (hasDerivAt_second hCenter).unique
      ((((hasDerivAt_second hZ₁).mul (hasDerivAt_second hU)).neg).add
        ((hasDerivAt_second hS₁).mul (hasDerivAt_second hV)))]
  simp only [Function.comp_apply]
  rw [first_second hS, first_second hZ,
    first_composed hsd hzd hB₁, second_composed hsd hzd hB₁,
    first_composed hsd hzd hB₂, second_composed hsd hzd hB₂]
  ring

/-- On a fixed t-fiber, the divergence and the value at b=0 determine the normal drift. -/
theorem linear_normal_drift {a slope b : ℝ} {v : ℝ → ℝ}
    (hv₀ : v 0 = 0) (hderiv : ∀ s ∈ uIcc 0 b, HasDerivAt v (a - slope) s) :
    v b = (a - slope) * b := by
  let w := fun s : ℝ => v s - (a - slope) * s
  have hw (s : ℝ) (hs : s ∈ uIcc 0 b) : HasDerivAt w 0 s := by
    convert (hderiv s hs).sub ((hasDerivAt_id s).const_mul (a - slope)) using 1
    simp
  have hnorm := (convex_uIcc (0 : ℝ) b).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f' := fun _ => 0) (C := 0) (fun s hs => (hw s hs).hasDerivWithinAt)
    (fun _ _ => by simp) left_mem_uIcc right_mem_uIcc
  have heq := sub_eq_zero.mp (norm_le_zero_iff.mp (by simpa using hnorm))
  simpa [w, hv₀, sub_eq_zero] using heq

end

end CriticalEuler.Phase
