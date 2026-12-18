import Mathlib

/-! The exact Laplacian factor under a holomorphic change of planar coordinate. -/

open Complex Filter Function InnerProductSpace Laplacian
open scoped Topology ContDiff

namespace CriticalEuler.ConformalLaplacian

noncomputable section

set_option backward.isDefEq.respectTransparency false

private lemma second_direction_comp {u : ℂ → ℝ} {F : ℂ → ℂ} {p d : ℂ}
    (hu : ContDiffAt ℝ 2 u (F p)) (hF : ContDiffAt ℝ 2 F p) :
    fderiv ℝ (fderiv ℝ (u ∘ F)) p d d =
      fderiv ℝ (fderiv ℝ u) (F p) (fderiv ℝ F p d) (fderiv ℝ F p d) +
      fderiv ℝ u (F p) (fderiv ℝ (fderiv ℝ F) p d d) := by
  let C : ℂ → (ℂ →L[ℝ] ℝ) := fderiv ℝ u ∘ F
  let D : ℂ → ℂ := fun z => fderiv ℝ F z d
  let L := ContinuousLinearMap.apply ℝ ℂ d
  have hFd : DifferentiableAt ℝ F p := hF.differentiableAt (by norm_num)
  have hU₁ : ContDiffAt ℝ 1 (fderiv ℝ u) (F p) := hu.fderiv_right (by norm_num)
  have hF₁ : ContDiffAt ℝ 1 (fderiv ℝ F) p := hF.fderiv_right (by norm_num)
  have hC : HasFDerivAt C ((fderiv ℝ (fderiv ℝ u) (F p)).comp (fderiv ℝ F p)) p :=
    (hU₁.differentiableAt one_ne_zero).hasFDerivAt.comp p hFd.hasFDerivAt
  have hD : HasFDerivAt D (L.comp (fderiv ℝ (fderiv ℝ F) p)) p :=
    L.hasFDerivAt.comp p (hF₁.differentiableAt one_ne_zero).hasFDerivAt
  have hBg : ∀ᶠ q in 𝓝 p, ContDiffAt ℝ 2 u (F q) :=
    hFd.continuousAt.eventually (hu.eventually (by norm_num))
  have hEq : (fun z => fderiv ℝ (u ∘ F) z d) =ᶠ[𝓝 p] fun z => C z (D z) := by
    filter_upwards [hBg,hF.eventually (by norm_num)] with q hUq hFq
    rw [fderiv_comp q (hUq.differentiableAt (by norm_num)) (hFq.differentiableAt (by norm_num))]
    rfl
  have hEval : fderiv ℝ (fun z => fderiv ℝ (u ∘ F) z d) p d =
      fderiv ℝ (fderiv ℝ (u ∘ F)) p d d := by
    let M := ContinuousLinearMap.apply ℝ ℝ d
    have hComp : ContDiffAt ℝ 2 (u ∘ F) p := hu.comp p hF
    have hDer : ContDiffAt ℝ 1 (fderiv ℝ (u ∘ F)) p := hComp.fderiv_right (by norm_num)
    have h := M.hasFDerivAt.comp p (hDer.differentiableAt one_ne_zero).hasFDerivAt
    have h' := DFunLike.congr_fun h.fderiv d
    exact h'
  rw [← hEval,hEq.fderiv_eq,(hC.clm_apply hD).fderiv]
  change fderiv ℝ u (F p) (fderiv ℝ (fderiv ℝ F) p d d) +
    fderiv ℝ (fderiv ℝ u) (F p) (fderiv ℝ F p d) (fderiv ℝ F p d) = _
  exact add_comm _ _

private lemma hessian_similarity (H : ℂ →L[ℝ] ℂ →L[ℝ] ℝ) (a : ℂ) :
    H a a + H (a*I) (a*I) = normSq a * (H 1 1 + H I I) := by
  have h₁ : a = a.re • (1 : ℂ) + a.im • I := by
    simpa [Complex.real_smul] using (Complex.re_add_im a).symm
  have h₂ : a*I = (-a.im) • (1 : ℂ) + a.re • I := by
    apply Complex.ext <;> simp [Complex.real_smul,Complex.mul_re,Complex.mul_im]
  conv_lhs =>
    rw [h₂]
    congr
    · rw [h₁]
  simp only [map_add,map_smul,ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,
    smul_eq_mul,normSq_apply]
  ring

/-- The real Laplacian transforms with exactly the squared complex conformal
factor, even when the function to be composed is only C². -/
theorem laplacian_comp_holomorphic {u : ℂ → ℝ} {F : ℂ → ℂ} {p : ℂ}
    (hF : AnalyticAt ℂ F p) (hu : ContDiffAt ℝ 2 u (F p)) :
    (Δ (u ∘ F)) p = normSq (deriv F p) * (Δ u) (F p) := by
  have hF₂ : ContDiffAt ℝ 2 F p :=
    (show ContDiffAt ℂ 2 F p from hF.contDiffAt).restrict_scalars ℝ
  have hFder := hF.differentiableAt.hasDerivAt.complexToReal_fderiv.fderiv
  have hD (d : ℂ) : fderiv ℝ F p d = deriv F p * d := by
    rw [hFder]
    rfl
  have hLapF := hF.harmonicAt.2.eq_of_nhds
  simp only [laplacian_eq_iteratedFDeriv_complexPlane,iteratedFDeriv_two_apply,Fin.isValue,
    Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_fin_one,Pi.zero_apply] at hLapF ⊢
  rw [second_direction_comp hu hF₂,second_direction_comp hu hF₂]
  have hPlus : fderiv ℝ u (F p) (fderiv ℝ (fderiv ℝ F) p 1 1) +
    fderiv ℝ u (F p) (fderiv ℝ (fderiv ℝ F) p I I) = 0 := by
    rw [← map_add,hLapF,map_zero]
  rw [show fderiv ℝ F p 1 = deriv F p by rw [hD,mul_one], hD I]
  linear_combination hessian_similarity (fderiv ℝ (fderiv ℝ u) (F p)) (deriv F p) + hPlus

/-- Pull back a planar Schrödinger equation and subtract an analytic
extension of its boundary data. The resulting equation has an analytic
potential and analytic forcing. -/
theorem laplacian_zero_edge_reduction
    {u V g : ℂ → ℝ} {F : ℂ → ℂ} {p : ℂ}
    (hF : AnalyticAt ℂ F p) (hu : ContDiffAt ℝ 2 u (F p))
    (hEq : (Δ u) (F p) = V (F p) * u (F p)) (hg : AnalyticAt ℝ g p)
    (hV : AnalyticAt ℝ V (F p)) :
    let a : ℂ → ℝ := fun z => normSq (deriv F z) * V (F z)
    let v := u ∘ F - g
    (Δ v) p = a p * v p + (a p*g p - (Δ g) p) ∧
      AnalyticAt ℝ a p := by
  intro a v
  have hFR : AnalyticAt ℝ F p := hF.restrictScalars
  have huF : ContDiffAt ℝ 2 (u ∘ F) p := hu.comp p hFR.contDiffAt
  constructor
  · rw [show v = u ∘ F - g from rfl,huF.laplacian_sub hg.contDiffAt,
      laplacian_comp_holomorphic hF hu,hEq]
    change normSq (deriv F p) * (V (F p)*u (F p)) - (Δ g) p =
      (normSq (deriv F p)*V (F p)) * (u (F p)-g p) +
        (normSq (deriv F p)*V (F p)*g p - (Δ g) p)
    ring
  · have hd : AnalyticAt ℝ (deriv F) p := hF.deriv.restrictScalars
    have hr := (Complex.reCLM.analyticAt (deriv F p)).comp hd
    have hi := (Complex.imCLM.analyticAt (deriv F p)).comp hd
    simpa only [a,normSq_apply,Function.comp_apply] using (hr.mul hr).add (hi.mul hi) |>.mul (hV.comp hFR)

end

end CriticalEuler.ConformalLaplacian

#print axioms CriticalEuler.ConformalLaplacian.laplacian_comp_holomorphic
#print axioms CriticalEuler.ConformalLaplacian.laplacian_zero_edge_reduction
