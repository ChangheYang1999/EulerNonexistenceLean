import CharacteristicGains
import DirectionalNorm

/-! Match each jet of the five actual chart factors to a differentiated chart integral. -/

open Set Filter MeasureTheory
open scoped ContDiff Topology ENNReal

namespace CriticalEuler.ChartGainAssembly

open EllipticEnergy InteriorElliptic AnalyticClosure TransverseRecurrence
open RectangleNorms DirectionalNorm CharacteristicGains PDEAnalyticClosure
open EulerNonexistence.NormalPullback (insetRectangle)

/-- The two scalar functions making up the actual coordinate chart. -/
def chartComponent (Y : Plane → Plane) (j : Bool) : Scalar :=
  if j then Prod.snd ∘ Y else Prod.fst ∘ Y

private theorem component_normal_zero (Y : Plane → Plane) (j : Bool) :
    rawNormal 0 (chartComponent Y j) = chartComponent Y j := by
  funext p
  simp [rawNormal]

private theorem chart_derivative_component {Y : Plane → Plane} {p : Plane}
    (hY : DifferentiableAt ℝ Y p) (i j : Bool) :
    chartFactor Y (some (i,j)) p = D i (chartComponent Y j) p := by
  have hf : fderiv ℝ (Prod.fst ∘ Y) p =
      (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (fderiv ℝ Y p) := by
    rw [fderiv_comp p differentiable_fst.differentiableAt hY, fderiv_fst]
  have hs : fderiv ℝ (Prod.snd ∘ Y) p =
      (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (fderiv ℝ Y p) := by
    rw [fderiv_comp p differentiable_snd.differentiableAt hY, fderiv_snd]
  cases i <;> cases j <;> simp [chartFactor, D, chartComponent, first, second, hf, hs]

private theorem jet_eq_on_open {U : Set Plane} (hU : IsOpen U) {f g : Scalar}
    (h : EqOn f g U) (J : JetIndex) : EqOn (jet J f) (jet J g) U := by
  have hd (i : Bool) {u v : Scalar} (heq : EqOn u v U) : EqOn (D i u) (D i v) U := by
    intro p hp
    exact D_local_eq i (heq.eventuallyEq_of_mem (hU.mem_nhds hp))
  rcases J with _ | J
  · exact h
  · rcases J with i | ⟨i,j⟩
    · exact hd i h
    · exact hd i (hd j h)

/-- The exact chart-factor jet is evaluation of a normalized normal derivative
of one coordinate function on a fixed unit tuple of length at most three. -/
theorem chart_factor_jet_has_unit_evaluation {l r : Plane} {Y : Plane → Plane}
    (hReg : ∀ j n, ClassicalH3 l r (rawNormal n (chartComponent Y j)))
    (F : Option (Bool × Bool)) (J : JetIndex) :
    ∃ j : Bool, ∃ m ≤ 3, ∃ v : Fin m → Plane, (∀ i, ‖v i‖ ≤ 1) ∧
      ∀ (σ : ℝ) (n : ℕ) (p : Plane), p ∈ openRectangle l r →
        jet J (normalJet σ n (chartFactor Y F)) p =
          iteratedFDeriv ℝ m (normalJet σ n (chartComponent Y j)) p v := by
  have hU : IsOpen (openRectangle l r) := isOpen_Ioo.prod isOpen_Ioo
  have hComponent (j : Bool) (σ : ℝ) (n : ℕ) (p : Plane) (hp : p ∈ openRectangle l r) :
      ContDiffAt ℝ 3 (normalJet σ n (chartComponent Y j)) p := by
    rw [weighted_eq]
    exact contDiffAt_const.mul (hReg j n p (openRectangle_in_box l r hp))
  rcases F with _ | ⟨i,j⟩
  · obtain ⟨m,hm,v,hv,h⟩ := H2_jet_has_unit_evaluation J
    refine ⟨false, m, hm.trans (by decide), v, hv, ?_⟩
    intro σ n p hp
    exact h _ p ((hComponent false σ n p hp).of_le (by norm_num))
  · obtain ⟨m,hm,v,hv,h⟩ := H2_D_jet_has_unit_evaluation J i
    refine ⟨j,m,hm,v,hv,?_⟩
    intro σ n p hp
    have hFactor : EqOn (chartFactor Y (some (i,j))) (D i (chartComponent Y j)) (openRectangle l r) := by
      intro q hq
      have hh := openRectangle_in_box l r hq
      have h₁ := hReg false 0 q hh
      have h₂ := hReg true 0 q hh
      rw [component_normal_zero] at h₁ h₂
      exact chart_derivative_component ((h₁.differentiableAt (by norm_num)).prodMk
        (h₂.differentiableAt (by norm_num))) i j
    have hWeighted : EqOn (normalJet σ n (chartFactor Y (some (i,j))))
        (D i (normalJet σ n (chartComponent Y j))) (openRectangle l r) := by
      intro q hq
      have hLine : (fun x => chartFactor Y (some (i,j)) (x,q.2)) =ᶠ[𝓝 q.1]
          (fun x => D i (chartComponent Y j) (x,q.2)) :=
        Filter.mem_of_superset (isOpen_Ioo.mem_nhds (show q.1 ∈ Ioo l.1 r.1 from hq.1))
          (fun x hx => hFactor (show (x,q.2) ∈ openRectangle l r from ⟨hx,hq.2⟩))
      rw [weighted_eq, weighted_eq, D_const_mul]
      change weightFactor σ n * iteratedDeriv n (fun x => chartFactor Y (some (i,j)) (x,q.2)) q.1 =
        weightFactor σ n * D i (rawNormal n (chartComponent Y j)) q
      rw [hLine.iteratedDeriv_eq]
      exact congrArg (_ * ·) (rawNormal_mixed_commutation (hReg j) i n hq)
    exact (jet_eq_on_open hU hWeighted J hp).trans (h _ p (hComponent j σ n p hp))

/-- A gain for the actual directional integrals of the two chart components
supplies, after the characteristic identity, the normalized H² chart-factor gain. -/
theorem chart_factor_gain_from_actual_directions {b₀ left right σ₀ C : ℝ}
    {Y : Plane → Plane} {u w f g : Scalar} {N : ℕ}
    (hC : 0 ≤ C)
    (hReg : ∀ j n, ClassicalH3 (-b₀,left) (b₀,right) (rawNormal n (chartComponent Y j)))
    (hu : ∀ n, ClassicalH3 (-b₀,left) (b₀,right) (rawNormal n (scalarAdd u f)))
    (hw : ∀ n, ClassicalH3 (-b₀,left) (b₀,right) (rawNormal n (scalarAdd w g)))
    (hIntegral : ∀ σ ∈ Ioc 0 σ₀, ∀ j n, N ≤ n → 1 ≤ n →
      ∀ m ≤ 3, ∀ v : Fin m → Plane, (∀ i, ‖v i‖ ≤ 1) →
      let W := fun p => iteratedFDeriv ℝ m (normalJet σ n (chartComponent Y j)) p v
      let μ := volume.restrict (insetRectangle b₀ left right σ)
      MemLp W 2 μ ∧ eLpNorm W 2 μ ≤ ENNReal.ofReal
        (C * (M (-b₀,left) (b₀,right) σ₀ (scalarAdd u f) (scalarAdd w g) n / (n : ℝ)))) :
    ∀ σ ∈ Ioc 0 σ₀, ∀ F n, N ≤ n → 1 ≤ n →
      H2 (lowerInset (-b₀,left) σ) (upperInset (b₀,right) σ) (normalJet σ n (chartFactor Y F)) ≤
        (7 * C) * (M (-b₀,left) (b₀,right) σ₀ (scalarAdd u f) (scalarAdd w g) n / (n : ℝ)) := by
  apply factorGain_of_directional_L2 hC hu hw
  intro σ hσ F n hn h1 J
  obtain ⟨j,m,hm,v,hv,hEval⟩ := chart_factor_jet_has_unit_evaluation hReg F J
  refine ⟨fun p => iteratedFDeriv ℝ m (normalJet σ n (chartComponent Y j)) p v, ?_,
    hIntegral σ hσ j n hn h1 m hm v hv⟩
  intro p hp
  have hbₗ : -b₀ + σ < p.1 := hp.1.1
  have hbᵣ : p.1 < b₀ - σ := hp.1.2
  have htₗ : left + σ < p.2 := hp.2.1
  have htᵣ : p.2 < right - σ := hp.2.2
  exact hEval σ n p ⟨⟨by linarith [hσ.1],by linarith [hσ.1]⟩,
    ⟨by linarith [hσ.1],by linarith [hσ.1]⟩⟩

end CriticalEuler.ChartGainAssembly

#print axioms CriticalEuler.ChartGainAssembly.chart_factor_jet_has_unit_evaluation
#print axioms CriticalEuler.ChartGainAssembly.chart_factor_gain_from_actual_directions
