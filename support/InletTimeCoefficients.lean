import Inlet
import InletRepair
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-! Actual time change, label scale, and taper jets in the repaired inlet. -/

open Set Filter MeasureTheory Metric
open scoped Topology ContDiff

namespace CriticalEuler.InletTimeCoefficients

open EulerNonexistence.Inlet
open InletRepair

noncomputable section

/-- The integral defining the actual inlet time. -/
def inletTime (f : ℝ → ℝ) (ti t : ℝ) : ℝ := ∫ x in ti..t, (f x)⁻¹

/-- The actual taper on the scale of the inlet time label. -/
def inletTaper (ti t : ℝ) : ℝ := 1 - Real.smoothTransition (6 * t / ti - 2)

theorem inlet_taper_smooth_and_values {ti : ℝ} (hti : 0 < ti) :
    ContDiff ℝ ∞ (inletTaper ti) ∧
      (∀ t ≤ ti / 3, inletTaper ti t = 1) ∧
      (∀ t ≥ ti / 2, inletTaper ti t = 0) := by
  refine ⟨by unfold inletTaper; fun_prop, ?_, ?_⟩
  · intro t ht
    have h : 6 * t / ti - 2 ≤ 0 := sub_nonpos.mpr ((div_le_iff₀ hti).mpr (by linarith))
    simp [inletTaper, Real.smoothTransition.zero_of_nonpos h]
  · intro t ht
    have h : 1 ≤ 6 * t / ti - 2 := by
      linarith [(le_div_iff₀ hti).mpr (show 3 * ti ≤ 6 * t by linarith)]
    simp [inletTaper, Real.smoothTransition.one_of_one_le h]

/-- The path integral gains one actual time derivative, and the true label scale
retains the Cᵏ regularity of the center drift wherever the drift is nonzero. -/
theorem inlet_time_and_scale_contDiff
    {f : ℝ → ℝ} {J : Set ℝ} (hJ : IsOpen J) (hord : OrdConnected J)
    {ti : ℝ} (hi : ti ∈ J) {k : ℕ}
    (hf : ContDiffOn ℝ (k : ℕ) f J) (hnz : ∀ t ∈ J, f t ≠ 0) :
    (∀ t ∈ J, HasDerivAt (inletTime f ti) (f t)⁻¹ t) ∧
    ContDiffOn ℝ ((k : WithTop ℕ∞) + 1) (inletTime f ti) J ∧
    ContDiffOn ℝ (k : ℕ) (inletLabelScale (inletTime f ti) f (f ti)) J := by
  have hInv := hf.inv hnz
  have hDerivative (t : ℝ) (ht : t ∈ J) : HasDerivAt (inletTime f ti) (f t)⁻¹ t := by
    apply intervalIntegral.integral_hasDerivAt_right
    · exact (hInv.continuousOn.mono (hord.uIcc_subset hi ht)).intervalIntegrable
    · exact hInv.continuousOn.stronglyMeasurableAtFilter hJ _ ht
    · exact hInv.continuousOn.continuousAt (hJ.mem_nhds ht)
  have hτ : ContDiffOn ℝ ((k : WithTop ℕ∞) + 1) (inletTime f ti) J := by
    apply (contDiffOn_succ_iff_deriv_of_isOpen hJ).mpr
    refine ⟨fun t ht => (hDerivative t ht).differentiableAt.differentiableWithinAt,
      ?_, hInv.congr fun t ht => (hDerivative t ht).deriv⟩
    simp
  have hτk := hτ.of_le (le_add_of_nonneg_right (zero_le_one : (0 : WithTop ℕ∞) ≤ 1))
  refine ⟨hDerivative, hτ, ?_⟩
  exact (((Real.contDiff_exp.contDiffOn).comp (contDiffOn_const.mul hτk)
    (mapsTo_univ _ _)).mul hf).div_const (f ti)

private def realJet (f : ℝ → ℝ) (j : ℕ) (t : ℝ) : ℂ :=
  (iteratedDeriv j f t : ℝ)

private theorem realJet_continuousOn
    {f : ℝ → ℝ} {J : Set ℝ} (hJ : IsOpen J) {j k : ℕ}
    (hf : ContDiffOn ℝ (k : ℕ) f J) (hj : j ≤ k) :
    ContinuousOn (realJet f j) J := by
  apply Complex.continuous_ofReal.comp_continuousOn
  have h := hf.continuousOn_iteratedDerivWithin (by exact_mod_cast hj : (j : WithTop ℕ∞) ≤ k)
    hJ.uniqueDiffOn
  exact h.congr fun x hx => (iteratedDerivWithin_of_isOpen hJ hx).symm

private theorem realJet_hasDerivAt
    {f : ℝ → ℝ} {J : Set ℝ} (hJ : IsOpen J) {j k : ℕ}
    (hf : ContDiffOn ℝ (k : ℕ) f J) (hj : j < k) {t : ℝ} (ht : t ∈ J) :
    HasDerivAt (realJet f j) (realJet f (j + 1) t) t := by
  have hwin := hf.differentiableOn_iteratedDerivWithin
    (by exact_mod_cast hj : (j : WithTop ℕ∞) < k) hJ.uniqueDiffOn
  have hline := hwin.congr (f₁ := iteratedDeriv j f)
    (fun x hx => (iteratedDerivWithin_of_isOpen hJ hx).symm)
  have h := hline.differentiableAt (hJ.mem_nhds ht)
  have hd : HasDerivAt (iteratedDeriv j f) (iteratedDeriv (j + 1) f t) t := by
    rw [iteratedDeriv_succ]
    exact h.hasDerivAt
  have hComp := Complex.ofRealCLM.hasDerivAt.scomp t hd
  apply hComp.congr_deriv
  change iteratedDeriv (j + 1) f t • (1 : ℂ) = Complex.ofReal (iteratedDeriv (j + 1) f t)
  rw [Complex.real_smul, mul_one]

/-- On the compact vacuum collar, the time, scale, and taper in the
manuscript itself produce the stronger C³ factorial bound for the actual
correction. The uniform analytic neighborhood of the physical inlet
evolution is the only analytic extension input. -/
theorem actual_inlet_correction_factorial
    {f : ℝ → ℝ} {G : ℂ × ℂ → ℂ} {I J V : Set ℝ}
    (hI : IsOpen I) (hIJ : I ⊆ J) (hJ : IsCompact J) (hJV : J ⊆ V)
    (hV : IsOpen V) (hOrd : OrdConnected V)
    {S : Set ℝ} {K : Set ℂ} (hK : IsCompact K)
    {ti r B : ℝ} (hti : ti ∈ V) (hr : 0 < r) (hB : 0 ≤ B)
    (hRadius : ∀ c ∈ S, closedBall (c : ℂ) (2 * r) ⊆ K)
    (hCenter : ∀ c ∈ S, ‖(c : ℂ)‖ ≤ B)
    (hf : ContDiffOn ℝ 4 f V) (hnz : ∀ t ∈ V, f t ≠ 0)
    (hFlow : ∀ t ∈ J, ∀ b ∈ K,
      AnalyticAt ℂ G
        ((inletTime f ti t : ℝ), b * (inletLabelScale (inletTime f ti) f (f ti) t : ℝ))) :
    let τ : ℝ → ℂ := fun t => inletTime f ti t
    let h : ℝ → ℂ := fun t => inletLabelScale (inletTime f ti) f (f ti) t
    let a := fun t : ℝ => (inletTaper ti t - 1) * f t
    let d := deriv a
    ∃ C > 0, ∀ c ∈ S, ∀ t ∈ I, ∀ n i k : ℕ, i + k ≤ 3 →
      ‖iteratedDeriv k (fun s : ℝ =>
        iteratedDeriv (n + i) (realCorrection G τ h (fun x => a x) (fun x => d x) s) c) t‖ ≤
        C ^ (n + 1) * n.factorial := by
  intro τ h a d
  obtain ⟨_, hτ₅, hh₄⟩ := inlet_time_and_scale_contDiff hV hOrd hti (k := 4) hf hnz
  have hτ₄ : ContDiffOn ℝ 4 (inletTime f ti) V := hτ₅.of_le (by norm_num)
  have hχ : ContDiff ℝ ∞ (inletTaper ti) := by unfold inletTaper; fun_prop
  have ha₄ : ContDiffOn ℝ 4 a V :=
    (((hχ.of_le (WithTop.coe_le_coe.mpr le_top : (4 : WithTop ℕ∞) ≤ ∞)).contDiffOn).sub contDiffOn_const).mul hf
  have hd₃ : ContDiffOn ℝ 3 d V := ha₄.deriv_of_isOpen hV (by norm_num)
  let τj := realJet (inletTime f ti)
  let hj := realJet (inletLabelScale (inletTime f ti) f (f ti))
  let aj := realJet a
  let dj := realJet d
  let weight := fun t : ℝ => ∑ j ∈ Finset.range 4, (‖aj j t‖ + ‖dj j t‖)
  have hw : ContinuousOn weight V := by
    apply continuousOn_finset_sum
    intro j hj'
    have hlt : j ≤ 3 := by have := Finset.mem_range.mp hj'; omega
    exact (realJet_continuousOn hV ha₄ (hlt.trans (by decide))).norm.add
      (realJet_continuousOn hV hd₃ hlt).norm
  obtain ⟨A₀,hA₀⟩ := hJ.bddAbove_image (hw.mono hJV)
  let A := max A₀ 1
  have hA : 0 ≤ A := zero_le_one.trans (le_max_right _ _)
  have hCoeff (j : ℕ) (hj' : j ≤ 3) (t : ℝ) (ht : t ∈ I) :
      ‖aj j t‖ ≤ A ∧ ‖dj j t‖ ≤ A := by
    have hterm : ‖aj j t‖ + ‖dj j t‖ ≤ weight t :=
      Finset.single_le_sum (f := fun j => ‖aj j t‖ + ‖dj j t‖)
        (fun _ _ => add_nonneg (norm_nonneg _) (norm_nonneg _))
        (Finset.mem_range.mpr (by omega))
    have hAt : weight t ≤ A := (hA₀ (mem_image_of_mem weight (hIJ ht))).trans (le_max_left _ _)
    exact ⟨(le_add_of_nonneg_right (norm_nonneg _)).trans (hterm.trans hAt),
      (le_add_of_nonneg_left (norm_nonneg _)).trans (hterm.trans hAt)⟩
  obtain ⟨M, hM, hbound⟩ := real_correction_bound_uniform
    (τ := τj) (h := hj) (a := aj) (d := dj) (A := A) hI hIJ hJ hK hr hRadius
    (by simpa [τj, hj, realJet] using hFlow)
    (fun j hJt => (realJet_continuousOn hV hτ₄ hJt).mono hJV)
    (fun j hJt => (realJet_continuousOn hV hh₄ hJt).mono hJV)
    (fun _ hj' _ ht => realJet_hasDerivAt hV hτ₄ hj' (hJV (hIJ ht)))
    (fun _ hj' _ ht => realJet_hasDerivAt hV hh₄ hj' (hJV (hIJ ht)))
    (fun _ hj' _ ht => realJet_hasDerivAt hV ha₄ (hj'.trans (by decide)) (hJV (hIJ ht)))
    (fun _ hj' _ ht => realJet_hasDerivAt hV hd₃ hj' (hJV (hIJ ht))) hCoeff
  let R := max 1 r⁻¹
  let D := 8 * (A * (M + (B + r) * (M / r)))
  have hR : 1 ≤ R := le_max_left _ _
  have hD : 0 ≤ D := by dsimp [D]; positivity
  let L (c t : ℝ) (n k : ℕ) := ‖iteratedDeriv k (fun s : ℝ =>
    iteratedDeriv n (realCorrection G τ h (fun x => a x) (fun x => d x) s) c) t‖
  have hLift (c : ℝ) (hc : c ∈ S) (t : ℝ) (ht : t ∈ I) (n k : ℕ) (hk : k ≤ 3) :
      L c t n k ≤ D * R ^ n * n.factorial := by
    have hh := hbound c hc t ht n k hk
    change L c t n k ≤ _ at hh
    have hCenterBound := hCenter c hc
    have hPow : (2 : ℝ) ^ k ≤ 8 := by
      calc
        _ ≤ (2 : ℝ) ^ 3 := pow_le_pow_right₀ (by norm_num) hk
        _ = 8 := by norm_num
    have hrPow : (r⁻¹) ^ n ≤ R ^ n := pow_le_pow_left₀ (by positivity) (le_max_right _ _) n
    refine hh.trans ?_
    rw [div_eq_mul_inv, ← inv_pow]
    calc
      _ = ((2 : ℝ) ^ k * (A * (M + (‖(c : ℂ)‖ + r) * (M / r)))) * (r⁻¹) ^ n * n.factorial := by ring
      _ ≤ _ := by dsimp only [D]; gcongr
  -- The shift constant is uniform in t. Use the supremum of the same global
  -- numeric envelopes independently of the center label.
  obtain ⟨C,hC,hshift⟩ := mixed_bound_after_three (L := fun n _ => D * R ^ n * n.factorial)
    hD hR (fun _ _ _ => le_rfl)
  refine ⟨C,hC,?_⟩
  intro c hc t ht n i k hsum
  exact (hLift c hc t ht (n + i) k (by omega)).trans (hshift n i k hsum)

/-- Even the closed support of the correction restricted to the truncated chart is
contained in the compact collar used for the stronger factorial estimate. -/
theorem actual_inlet_correction_support
    {ti : ℝ} (hti : 0 < ti) (G : ℂ × ℂ → ℂ) (f : ℝ → ℝ) (τ h : ℝ → ℂ) :
    let a := fun t : ℝ => (inletTaper ti t - 1) * f t
    let d := deriv a
    let block := {p : ℝ × ℝ | p.2 ≤ 2 * ti / 3}
    let F := fun p : ℝ × ℝ => realCorrection G τ h (fun x => a x) (fun x => d x) p.2 p.1
    tsupport (block.indicator F) ⊆ Prod.snd ⁻¹' Icc (ti / 3) (2 * ti / 3) := by
  classical
  intro a d block F
  apply closure_minimal
  · intro p hp
    have hIn : p ∈ block := by
      by_contra hn
      exact hp (Set.indicator_of_notMem hn _)
    have hRight : p.2 ≤ 2 * ti / 3 := hIn
    have hLeft : ti / 3 ≤ p.2 := by
      by_contra! hlt
      have hzero := correction_zero_before_collar G τ h (inletTaper ti) f hlt
        (fun t ht => (inlet_taper_smooth_and_values hti).2.1 t ht.le) p.1
      exact hp ((Set.indicator_of_mem hIn F).trans hzero)
    exact ⟨hLeft,hRight⟩
  · exact isClosed_Icc.preimage continuous_snd

end

end CriticalEuler.InletTimeCoefficients

#print axioms CriticalEuler.InletTimeCoefficients.inlet_taper_smooth_and_values
#print axioms CriticalEuler.InletTimeCoefficients.inlet_time_and_scale_contDiff
#print axioms CriticalEuler.InletTimeCoefficients.actual_inlet_correction_factorial

#print axioms CriticalEuler.InletTimeCoefficients.actual_inlet_correction_support
