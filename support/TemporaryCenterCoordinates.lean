import FiniteAreaCoordinates

/-! Temporary center coordinates from an actual finite-order invariant graph. -/

open Set Filter Function MeasureTheory Module
open scoped ContDiff Topology Interval

namespace CriticalEuler.TemporaryCenterCoordinates

open StationaryLinearization FiniteAreaCoordinates PhaseAreaNormalization

/-- Turn the two exact eigendirections into the linear coordinate equivalence:
the first coordinate is expanding and the second is central. -/
theorem stationary_eigenbasis {B : Plane → Plane} {p : Plane} {a : ℝ}
    (hB : ContDiffAt ℝ 1 B p) (hAccum : AccPt p (𝓟 (B ⁻¹' {0}))) (ha : 0 < a)
    (hDiv : (fderiv ℝ B p (1,0)).1 + (fderiv ℝ B p (0,1)).2 = a) :
    ∃ E : Plane ≃L[ℝ] Plane, ∀ v, fderiv ℝ B p (E v) = E (a*v.1,0) := by
  obtain ⟨c,e,_,_,hc,he,hIndependent⟩ := stationary_center_and_expanding_directions hB hAccum ha hDiv
  let L : Plane →ₗ[ℝ] Plane :=
    (LinearMap.snd ℝ ℝ ℝ).smulRight c + (LinearMap.fst ℝ ℝ ℝ).smulRight e
  have hL (x : Plane) : L x = x.2 • c + x.1 • e := rfl
  have hInj : Injective L := by
    apply LinearMap.ker_eq_bot.mp
    rw [Submodule.eq_bot_iff]
    intro x hx
    have h := hIndependent x.2 x.1 ((hL x).symm.trans (LinearMap.mem_ker.mp hx))
    exact Prod.ext h.2 h.1
  let E := (LinearEquiv.ofInjectiveEndo L hInj).toContinuousLinearEquiv
  refine ⟨E,fun v => ?_⟩
  change fderiv ℝ B p (L v) = L (a*v.1,0)
  rw [hL,hL,map_add,map_smul,map_smul,hc,he]
  simp [smul_smul,mul_comm]

noncomputable def straightenCenter (c : ℝ → ℝ) (q : Plane) : Plane := (q.1+c q.2,q.2)

private theorem straighten_injective (c : ℝ → ℝ) : Injective (straightenCenter c) := by
  intro x y h
  have h₂' : (straightenCenter c x).2 = (straightenCenter c y).2 := congrArg Prod.snd h
  have h₂ : x.2 = y.2 := h₂'
  have h₁' : (straightenCenter c x).1 = (straightenCenter c y).1 := congrArg Prod.fst h
  have h₁ : x.1+c x.2 = y.1+c y.2 := h₁'
  rw [h₂] at h₁
  exact Prod.ext (add_right_cancel h₁) h₂

private theorem straighten_derivative {c : ℝ → ℝ} {q : Plane} (hc : DifferentiableAt ℝ c q.2)
    (v : Plane) :
    fderiv ℝ (straightenCenter c) q v = (v.1+deriv c q.2*v.2,v.2) := by
  have h₁ := (hasFDerivAt_fst (𝕜 := ℝ) (p := q)).add (hc.hasDerivAt.hasFDerivAt.comp q hasFDerivAt_snd)
  have h₂ := h₁.prodMk (hasFDerivAt_snd (𝕜 := ℝ) (p := q))
  have hDerivative : HasFDerivAt (straightenCenter c) _ q := h₂
  rw [hDerivative.fderiv]
  simp [ContinuousLinearMap.prod_apply,ContinuousLinearMap.comp_apply,smul_eq_mul,mul_comm]

/-- Straighten the input invariant center graph in its exact linear
eigenbasis, construct the pushed drift and compute its linearization. -/
theorem actual_chart_from_invariant_graph {n : ℕ}
    {B : Plane → Plane} {p : Plane} {a : ℝ} {c : ℝ → ℝ} (E : Plane ≃L[ℝ] Plane)
    (hB : ContDiffAt ℝ ((n+2 : ℕ) : WithTop ENat) B p) (hB₀ : B p = 0)
    (hc : ContDiffAt ℝ ((n+2 : ℕ) : WithTop ENat) c 0) (hc₀ : c 0 = 0) (hdc₀ : deriv c 0 = 0)
    (hEig : ∀ v, fderiv ℝ B p (E v) = E (a*v.1,0))
    (hGraph : ∀ᶠ w in 𝓝 (0 : ℝ),
      let V := E.symm (B (p + E (c w,w)))
      V.1 = deriv c w*V.2) :
    ∃ Y g : Plane → Plane,
      ContDiffAt ℝ ((n+2 : ℕ) : WithTop ENat) Y 0 ∧ Function.Injective Y ∧ Y 0 = p ∧
      (fderiv ℝ Y 0).det ≠ 0 ∧ ContDiffAt ℝ ((n+1 : ℕ) : WithTop ENat) g 0 ∧ g 0 = 0 ∧
      (∀ v, fderiv ℝ g 0 v = (a*v.1,0)) ∧
      (∀ᶠ q in 𝓝 (0 : Plane), fderiv ℝ Y q (g q) = B (Y q)) ∧
      ∀ᶠ t in 𝓝 (0 : ℝ), (g (0,t)).1 = 0 := by
  let P := straightenCenter c
  let Y : Plane → Plane := fun q => p + E (P q)
  let V : Plane → Plane := E.symm ∘ B ∘ Y
  let g : Plane → Plane := fun q => ((V q).1-deriv c q.2*(V q).2,(V q).2)
  have hP₀ : P 0 = 0 := by simp [P,straightenCenter,hc₀]
  have hY₀ : Y 0 = p := by simp [Y,hP₀]
  have hV₀ : V 0 = 0 := by simp [V,hY₀,hB₀]
  have hG₀ : g 0 = 0 := by simp [g,hV₀]
  have hcX : ContDiffAt ℝ ((n+2 : ℕ) : WithTop ENat) (fun q : Plane => c q.2) 0 :=
    hc.comp (0 : Plane) contDiffAt_snd
  have hP : ContDiffAt ℝ ((n+2 : ℕ) : WithTop ENat) P 0 :=
    (contDiffAt_fst.add hcX).prodMk contDiffAt_snd
  have hY : ContDiffAt ℝ ((n+2 : ℕ) : WithTop ENat) Y 0 :=
    contDiffAt_const.add (E.contDiff.contDiffAt.comp 0 hP)
  have hV : ContDiffAt ℝ ((n+2 : ℕ) : WithTop ENat) V 0 :=
    E.symm.contDiff.contDiffAt.comp 0 ((hY₀ ▸ hB).comp 0 hY)
  have hc' : ContDiffAt ℝ ((n+1 : ℕ) : WithTop ENat) (deriv c) 0 := by
    have h := hc.fderiv_right (m := ((n+1 : ℕ) : WithTop ENat)) (by exact_mod_cast le_rfl)
    simpa only [fderiv_apply_one_eq_deriv] using h.clm_apply (contDiffAt_const (c := (1 : ℝ)))
  have hc'D : ContDiffAt ℝ ((n+1 : ℕ) : WithTop ENat) (fun q : Plane => deriv c q.2) 0 := by
    change ContDiffAt ℝ ((n+1 : ℕ) : WithTop ENat) (deriv c ∘ Prod.snd) (0 : Plane)
    exact hc'.comp (0 : Plane) contDiffAt_snd
  have hV₁ : ContDiffAt ℝ ((n+1 : ℕ) : WithTop ENat) V 0 :=
    hV.of_le (by exact_mod_cast Nat.le_succ (n+1))
  have hg : ContDiffAt ℝ ((n+1 : ℕ) : WithTop ENat) g 0 :=
    (hV₁.fst.sub (hc'D.mul hV₁.snd)).prodMk hV₁.snd
  have hn₂ : ((n+2 : ℕ) : WithTop ENat) ≠ 0 := by exact_mod_cast (show n+2 ≠ 0 by omega)
  have hn₁ : ((n+1 : ℕ) : WithTop ENat) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  have hYCol (q : Plane) (hq : DifferentiableAt ℝ c q.2) (v : Plane) :
      fderiv ℝ Y q v = E (v.1+deriv c q.2*v.2,v.2) := by
    have hPq : DifferentiableAt ℝ P q :=
      (differentiableAt_fst.add (hq.comp q differentiableAt_snd)).prodMk differentiableAt_snd
    have hF := (E : Plane →L[ℝ] Plane).hasFDerivAt.comp q hPq.hasFDerivAt
    have hF' := (hF.const_add p).fderiv
    change fderiv ℝ Y q = _ at hF'
    rw [hF',ContinuousLinearMap.comp_apply]
    rw [show fderiv ℝ P q v = _ from straighten_derivative hq v]
    rfl
  have hDE : fderiv ℝ Y 0 = (E : Plane →L[ℝ] Plane) := by
    apply ContinuousLinearMap.ext
    intro v
    simpa [hdc₀] using hYCol 0 (hc.differentiableAt hn₂) v
  have hVD : ∀ v, fderiv ℝ V 0 v = (a*v.1,0) := by
    intro v
    have hBY : DifferentiableAt ℝ B (Y 0) := hY₀ ▸ hB.differentiableAt hn₂
    rw [show fderiv ℝ V 0 = (E.symm : Plane →L[ℝ] Plane).comp
      ((fderiv ℝ B (Y 0)).comp (fderiv ℝ Y 0)) from
      ((E.symm : Plane →L[ℝ] Plane).hasFDerivAt.comp 0
        (hBY.hasFDerivAt.comp 0 (hY.differentiableAt hn₂).hasFDerivAt)).fderiv]
    simp only [ContinuousLinearMap.comp_apply,hY₀,hDE,ContinuousLinearEquiv.coe_coe,hEig,
      ContinuousLinearEquiv.symm_apply_apply]
  have hGVD : fderiv ℝ g 0 = fderiv ℝ V 0 := by
    have hd₁ := (hV₁.fst.differentiableAt hn₁).hasFDerivAt
    have hd₂ := (hV₁.snd.differentiableAt hn₁).hasFDerivAt
    have hdc := (hc'D.differentiableAt hn₁).hasFDerivAt
    have hProd : HasFDerivAt (fun q : Plane => deriv c q.2*(V q).2) (0 : Plane →L[ℝ] ℝ) 0 := by
      convert hdc.mul hd₂ using 1
      simp [hdc₀,hV₀]
    have hG := (hd₁.sub hProd).prodMk hd₂
    have hG' := hG.fderiv
    have hV' := (hd₁.prodMk hd₂).fderiv
    change fderiv ℝ V 0 = _ at hV'
    change fderiv ℝ g 0 = _ at hG'
    rw [hG',hV',sub_zero]
  refine ⟨Y,g,hY,fun x y h => straighten_injective c (E.injective (add_left_cancel h)),hY₀,
    hDE ▸ (E.toLinearEquiv.isUnit_det').ne_zero,hg,hG₀,fun v => hGVD ▸ hVD v,?_,?_⟩
  · have hcNear : ∀ᶠ t in 𝓝 (0 : ℝ), ContDiffAt ℝ ((n+2 : ℕ) : WithTop ENat) c t := by
      have hn : ((n+2 : ℕ) : WithTop ENat) ≠ ∞ := by
        change (((n+2 : ℕ) : ENat) : WithTop ENat) ≠ ((⊤ : ENat) : WithTop ENat)
        intro he
        exact ENat.natCast_ne_top (n+2) (WithTop.coe_injective he)
      simpa [contDiffWithinAt_univ] using (hc.contDiffWithinAt (s := univ)).eventually hn
    have hN := continuous_snd.continuousAt (x := (0 : Plane)) hcNear
    filter_upwards [hN] with q hq
    change ContDiffAt ℝ ((n+2 : ℕ) : WithTop ENat) c q.2 at hq
    rw [hYCol q (hq.differentiableAt hn₂)]
    have hC : ((g q).1+deriv c q.2*(g q).2,(g q).2) = V q := by
      apply Prod.ext
      · simp [g]
      · rfl
    rw [hC]
    simp [V]
  · filter_upwards [hGraph] with t ht
    change (V (0,t)).1-deriv c t*(V (0,t)).2 = 0
    exact sub_eq_zero.mpr (by simpa [V,Y,P,straightenCenter] using ht)

end CriticalEuler.TemporaryCenterCoordinates

