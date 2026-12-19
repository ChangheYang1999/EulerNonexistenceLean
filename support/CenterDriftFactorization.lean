import TemporaryCenterCoordinates

/-! Exact finite-order factorization of the two drift components normal to the center. -/

open Set Filter Function MeasureTheory
open scoped ContDiff Topology Interval

namespace CriticalEuler.CenterDriftFactorization

open FiniteAreaCoordinates PhaseAreaNormalization

/-- A genuine divided difference, defined by an integral, retains the
prescribed finite regularity and extends across the zero normal coordinate. -/
theorem normal_difference_factor {n : ℕ} {u : Scalar} (hu : ContDiff ℝ ((n+1 : ℕ) : WithTop ENat) u) :
    ∃ a : Scalar, ContDiff ℝ (n : ℕ) a ∧
      (∀ p, u p = u (0,p.2)+p.1*a p) ∧ ∀ w, a (0,w) = first u (0,w) := by
  let v := first u
  have hv : ContDiff ℝ (n : ℕ) v :=
    (hu.fderiv_right (by exact_mod_cast le_rfl : (n : WithTop ENat)+1 ≤ ((n+1 : ℕ) : WithTop ENat))).clm_apply contDiff_const
  let a := fun p : Plane => ∫ x : ℝ in 0..1, v (x*p.1,p.2)
  have ha : ContDiff ℝ (n : ℕ) a := normal_segment_average_contDiff hv
  refine ⟨a,ha,fun p => ?_,fun w => by simp [a,v]⟩
  have hx (s : ℝ) : HasDerivAt (fun x : ℝ => u (x,p.2)) (v (s,p.2)) s :=
    hasDerivAt_first (hu.differentiable (by exact_mod_cast Nat.succ_ne_zero n) (s,p.2))
  have hvp : Continuous (fun x : ℝ => v (x,p.2)) :=
    hv.continuous.comp (continuous_id.prodMk continuous_const)
  have hInt := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hx x)
    (hvp.intervalIntegrable 0 p.1)
  have hA : p.1*a p = ∫ x in (0 : ℝ)..p.1, v (x,p.2) := by
    simpa [a,smul_eq_mul] using (intervalIntegral.smul_integral_comp_mul_right
      (a := (0 : ℝ)) (b := 1) (f := fun y => v (y,p.2)) p.1)
  rw [hA,hInt]
  ring

/-- From the actual tangent drift and its linearization obtain genuine
finite-order coefficients, agreeing with the local physical drift and
with the required values and derivatives at the stationary point. -/
theorem local_triangular_center_coefficients {n : ℕ} {g : Plane → Plane} {α : ℝ}
    (hg : ContDiffAt ℝ ((n+1 : ℕ) : WithTop ENat) g 0) (hg₀ : g 0 = 0)
    (hLin : ∀ v, fderiv ℝ g 0 v = (α*v.1,0))
    (hCenter : ∀ᶠ w in 𝓝 (0 : ℝ), (g (0,w)).1 = 0) :
    ∃ (f : ℝ → ℝ) (A H : Scalar), ContDiff ℝ ((n+1 : ℕ) : WithTop ENat) f ∧
      ContDiff ℝ (n : ℕ) A ∧ ContDiff ℝ (n : ℕ) H ∧ f 0 = 0 ∧ deriv f 0 = 0 ∧
      A 0 = α ∧ H 0 = 0 ∧
      ∀ᶠ p in 𝓝 (0 : Plane), g p = (p.1*A p,f p.2+p.1*H p) := by
  obtain ⟨G,hG,hEG⟩ := finite_germ_extension hg
  let f : ℝ → ℝ := fun w => (G (0,w)).2
  have hf : ContDiff ℝ ((n+1 : ℕ) : WithTop ENat) f :=
    hG.snd.comp (contDiff_const.prodMk contDiff_id)
  have hG₀ : G 0 = 0 := hEG.eq_of_nhds.trans hg₀
  have hD : ∀ v, fderiv ℝ G 0 v = (α*v.1,0) := by intro v; rw [hEG.fderiv_eq]; exact hLin v
  have hGAt : DifferentiableAt ℝ G (0 : Plane) :=
    hG.differentiable (by exact_mod_cast Nat.succ_ne_zero n) 0
  have hF₁ : first (fun p => (G p).1) 0 = α := by
    have h := ((hasFDerivAt_fst (𝕜 := ℝ) (p := G 0)).comp 0 hGAt.hasFDerivAt).fderiv
    change fderiv ℝ (fun p : Plane => (G p).1) (0 : Plane) = _ at h
    rw [first,h,ContinuousLinearMap.comp_apply,hD]
    simp
  have hF₂ : first (fun p => (G p).2) 0 = 0 := by
    have h := ((hasFDerivAt_snd (𝕜 := ℝ) (p := G 0)).comp 0 hGAt.hasFDerivAt).fderiv
    change fderiv ℝ (fun p : Plane => (G p).2) (0 : Plane) = _ at h
    rw [first,h,ContinuousLinearMap.comp_apply,hD]
    rfl
  have hf' : deriv f 0 = 0 := by
    have h := ((hasFDerivAt_snd (𝕜 := ℝ) (p := G 0)).comp 0 hGAt.hasFDerivAt).comp_hasDerivAt
      0 ((hasFDerivAt_prodMk_right (𝕜 := ℝ) (0 : ℝ) (0 : ℝ)).hasDerivAt)
    have hd : HasDerivAt f 0 0 := by
      refine h.congr_deriv ?_
      rw [ContinuousLinearMap.comp_apply]
      change (fderiv ℝ G 0 (0,1)).2 = 0
      rw [hD]
    exact hd.deriv
  obtain ⟨A,hA,hAeq,hA0⟩ := normal_difference_factor hG.fst
  obtain ⟨H,hH,hHeq,hH0⟩ := normal_difference_factor hG.snd
  have hf₀ : f 0 = 0 := by
    change (G 0).2 = 0
    rw [hG₀]
    rfl
  refine ⟨f,A,H,hf,hA,hH,hf₀,hf', (hA0 0).trans hF₁,(hH0 0).trans hF₂,?_⟩
  have hC : Continuous (fun x : Plane => ((0 : ℝ),x.2)) := continuous_const.prodMk continuous_snd
  have hGcenter : ∀ᶠ q in 𝓝 (0 : Plane), (G (0,q.2)).1 = 0 := by
    have h1 := (hEG.comp_tendsto (hC.continuousAt (x := (0 : Plane))))
    have h2 := continuous_snd.continuousAt (x := (0 : Plane)) hCenter
    filter_upwards [h1,h2] with q he hz
    change G (0,q.2) = g (0,q.2) at he
    change (g (0,q.2)).1 = 0 at hz
    simpa only [he] using hz
  filter_upwards [hEG,hGcenter] with q hq hc
  apply Prod.ext
  · rw [← hq,hAeq q,hc,zero_add]
  · rw [← hq,hHeq q]

end CriticalEuler.CenterDriftFactorization

