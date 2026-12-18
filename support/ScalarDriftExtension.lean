import Mathlib
import ScalarFlowUpgrade
import ScalarPhaseDerivative
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-! Compact smooth extensions of the finite-order scalar center drift. -/

open Set Filter Metric
open scoped ContDiff Topology NNReal

namespace EulerNonexistence.ScalarDriftExtension

/-- Extend the Cᵏ drift from an open neighborhood of the closed center interval.
The extension agrees as a germ on the whole interval and has compact support. -/
theorem exists_compact_contDiff_extension
    {f : ℝ → ℝ} {U : Set ℝ} (hU : IsOpen U) {a b : ℝ} (hab : a ≤ b)
    (hsub : Icc a b ⊆ U) {k : ℕ} (hf : ContDiffOn ℝ (k : ℕ) f U) :
    ∃ F : ℝ → ℝ, ContDiff ℝ (k : ℕ) F ∧ HasCompactSupport F ∧
      ∀ t ∈ Icc a b, F =ᶠ[𝓝 t] f := by
  obtain ⟨ra,hra,ha⟩ := Metric.mem_nhds_iff.mp (hU.mem_nhds (hsub (left_mem_Icc.mpr hab)))
  obtain ⟨rb,hrb,hb⟩ := Metric.mem_nhds_iff.mp (hU.mem_nhds (hsub (right_mem_Icc.mpr hab)))
  let δ := min ra rb / 2
  have hδ : 0 < δ := div_pos (lt_min hra hrb) (by norm_num)
  have hδa : δ < ra := by dsimp [δ]; linarith [min_le_left ra rb]
  have hδb : δ < rb := by dsimp [δ]; linarith [min_le_right ra rb]
  let K := Icc (a - δ) (b + δ)
  have hK : K ⊆ U := by
    intro t ht
    by_cases hta : t < a
    · apply ha
      rw [mem_ball, Real.dist_eq, abs_of_neg (sub_neg.mpr hta)]
      linarith [ht.1]
    by_cases htb : b < t
    · apply hb
      rw [mem_ball, Real.dist_eq, abs_of_pos (sub_pos.mpr htb)]
      linarith [ht.2]
    exact hsub ⟨le_of_not_gt hta, le_of_not_gt htb⟩
  let χ := fun t => Real.smoothTransition (2 * (t - a + δ) / δ) *
    Real.smoothTransition (2 * (b + δ - t) / δ)
  let F := fun t => χ t * f t
  have hχ : ContDiff ℝ ∞ χ := by dsimp [χ]; fun_prop
  have hχ₁ : ContDiff ℝ (k : ℕ) χ := hχ.of_le (WithTop.coe_le_coe.mpr le_top)
  have hSupp : Function.support F ⊆ K := by
    intro t ht
    constructor
    · by_contra! h
      apply ht
      have harg : 2 * (t - a + δ) / δ ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hδ.le
      simp [F,χ,Real.smoothTransition.zero_of_nonpos harg]
    · by_contra! h
      apply ht
      have harg : 2 * (b + δ - t) / δ ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hδ.le
      simp [F,χ,Real.smoothTransition.zero_of_nonpos harg]
  have hSupport : tsupport F ⊆ K := closure_minimal hSupp isClosed_Icc
  refine ⟨F, contDiff_iff_contDiffAt.mpr ?_,
    isCompact_Icc.of_isClosed_subset isClosed_closure hSupport, ?_⟩
  · intro t
    by_cases ht : t ∈ K
    · exact hχ₁.contDiffAt.mul (hf.contDiffAt (hU.mem_nhds (hK ht)))
    · apply (contDiffAt_const : ContDiffAt ℝ (k : ℕ) (fun _ : ℝ => (0 : ℝ)) t).congr_of_eventuallyEq
      filter_upwards [isClosed_Icc.isOpen_compl.mem_nhds ht] with s hs
      exact Function.notMem_support.mp (fun h => hs (hSupp h))
  · intro t ht
    have hts : t ∈ Ioo (a - δ / 2) (b + δ / 2) := ⟨by linarith [ht.1],by linarith [ht.2]⟩
    filter_upwards [isOpen_Ioo.mem_nhds hts] with s hs
    have h₁ : 1 ≤ 2 * (s - a + δ) / δ := (le_div_iff₀ hδ).mpr (by linarith [hs.1])
    have h₂ : 1 ≤ 2 * (b + δ - s) / δ := (le_div_iff₀ hδ).mpr (by linarith [hs.2])
    simp [F,χ,Real.smoothTransition.one_of_one_le h₁,Real.smoothTransition.one_of_one_le h₂]

/-- A globally C¹ compactly supported scalar drift is bounded and globally Lipschitz. -/
theorem compact_contDiff_bounded_lipschitz {F : ℝ → ℝ} (hF : ContDiff ℝ 1 F)
    (hComp : HasCompactSupport F) : ∃ L : ℝ≥0, ∃ M : ℝ, LipschitzWith L F ∧ ∀ x, ‖F x‖ ≤ M := by
  let K := tsupport F
  obtain ⟨M,hM⟩ := hComp.exists_bound_of_continuousOn (hF.continuous.continuousOn (s := K))
  have hdC : Continuous (deriv F) := hF.continuous_deriv (by norm_num)
  obtain ⟨L₀,hL₀⟩ := hComp.exists_bound_of_continuousOn (hdC.continuousOn (s := K))
  let L : ℝ≥0 := ⟨max 0 L₀, le_max_left _ _⟩
  have hZero (x : ℝ) (hx : x ∉ K) : F =ᶠ[𝓝 x] (fun _ => 0) := by
    filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hx] with y hy
    exact Function.notMem_support.mp (fun h => hy (subset_closure h))
  refine ⟨L,max 0 M, lipschitzWith_of_nnnorm_deriv_le (hF.differentiable one_ne_zero) ?_, ?_⟩
  · intro x
    change ‖deriv F x‖ ≤ (L : ℝ)
    by_cases hx : x ∈ K
    · exact (hL₀ x hx).trans (le_max_right _ _)
    · rw [(hZero x hx).deriv_eq, deriv_const, norm_zero]
      exact L.coe_nonneg
  · intro x
    by_cases hx : x ∈ K
    · exact (hM x hx).trans (le_max_right _ _)
    · rw [(hZero x hx).eq_of_nhds, norm_zero]
      exact le_max_left _ _

/-- The actual scalar flow on a finite time window, as a smooth path-valued
map of the initial label. The drift may have only finite smoothness. -/
theorem global_scalar_flow_finite_path {g : ℝ → ℝ} {Φ : ℝ → ℝ → ℝ}
    {K : ℝ≥0} {k : ℕ} {U : ℝ} (hU : 0 ≤ U)
    (hg : ContDiff ℝ ((k + 1 : ℕ) : WithTop ℕ∞) g) (hLip : LipschitzWith K g)
    (h0 : ∀ x, Φ x 0 = x) (hD : ∀ x u, HasDerivAt (Φ x) (g (Φ x u)) u)
    (hAdd : ∀ x u v, Φ x (u + v) = Φ (Φ x u) v) :
    ∃ A : ℝ → C(Icc (0 : ℝ) U,ℝ), ContDiff ℝ ((k + 1 : ℕ) : WithTop ℕ∞) A ∧
      ∀ x t, A x t = Φ x t := by
  have hg₁ : ContDiff ℝ 1 g := hg.of_le (by exact_mod_cast Nat.succ_pos k)
  have hDg : ContDiff ℝ (k : ℕ) (deriv g) := by
    rw [← contDiffOn_univ]
    exact hg.contDiffOn.deriv_of_isOpen isOpen_univ (by exact_mod_cast le_rfl)
  obtain ⟨A,hA,hEq⟩ := ScalarFlowUpgrade.actual_scalar_flow_has_contDiff_finite_path
    (φ := fun u x => Φ x u) hU isOpen_univ hDg
    (ScalarPhaseDerivative.autonomous_flow_continuousOn_timeSlab hLip h0 hD U)
    (fun x _ u hu => ScalarPhaseDerivative.autonomous_flow_hasDerivAt_label hLip h0 hD hAdd hu.1
      (fun t _ => ((hg₁.differentiable one_ne_zero) (Φ x t)).hasDerivAt))
  exact ⟨A,contDiffOn_univ.mp hA,fun x t => hEq x trivial t⟩

/-- A finite-order center drift specified only near its closed trapped interval
has an actual global backward flow extension whose fixed-time label maps have
the same prescribed finite regularity, including both interval endpoints. -/
theorem exists_trapped_phase_with_global_finite_regularity
    {f : ℝ → ℝ} {V : Set ℝ} (hV : IsOpen V) {left right : ℝ} (h : left ≤ right)
    (hSub : Icc left right ⊆ V) {k : ℕ}
    (hf : ContDiffOn ℝ ((k + 1 : ℕ) : WithTop ℕ∞) f V)
    (hl : f left ≤ 0) (hr : 0 ≤ f right) :
    ∃ Φ : ℝ → ℝ → ℝ, (∀ x, Φ x 0 = x) ∧
      (∀ x u v, Φ x (u + v) = Φ (Φ x u) v) ∧
      (∀ u ≥ 0, ContDiff ℝ ((k + 1 : ℕ) : WithTop ℕ∞) (fun x => Φ x u)) ∧
      ∀ x ∈ Icc left right, ∀ u ≥ 0,
        Φ x u ∈ Icc left right ∧ HasDerivAt (Φ x) (-f (Φ x u)) u := by
  classical
  obtain ⟨a,ha,hComp,hMatch⟩ := exists_compact_contDiff_extension hV h hSub hf
  let g := fun x => -a x
  have hg : ContDiff ℝ ((k + 1 : ℕ) : WithTop ℕ∞) g := ha.neg
  have hg₁ : ContDiff ℝ 1 g := hg.of_le (by exact_mod_cast (show 1 ≤ k + 1 by omega))
  have hgSupp : HasCompactSupport g := by
    exact hComp.neg
  obtain ⟨K,M,hLip,hM⟩ := compact_contDiff_bounded_lipschitz hg₁ hgSupp
  let M₀ : ℝ≥0 := ⟨max 0 M, le_max_left _ _⟩
  obtain ⟨Φ,h0,hD,hAdd⟩ := ScalarCenterFlow.exists_global_autonomous_flow hLip
    (M := M₀) (fun x => (hM x).trans (le_max_right _ _))
  have hEq (x : ℝ) (hx : x ∈ Icc left right) : g x = -f x :=
    congrArg Neg.neg ((hMatch x hx).eq_of_nhds)
  have hΦSmooth (U : ℝ) (hU : 0 ≤ U) :
      ContDiff ℝ ((k + 1 : ℕ) : WithTop ℕ∞) (fun x => Φ x U) := by
    obtain ⟨A,hA,hEq⟩ := global_scalar_flow_finite_path hU hg hLip h0 hD hAdd
    let t : Icc (0 : ℝ) U := ⟨U, hU, le_rfl⟩
    let L := ContinuousMap.evalCLM (R := ℝ) (M := ℝ) t
    have hFun : (fun x => Φ x U) = L ∘ A := by
      funext x
      exact (hEq x t).symm
    rw [hFun]
    exact L.contDiff.comp hA
  refine ⟨Φ,h0,hAdd,hΦSmooth,?_⟩
  intro x hx u hu
  have ⟨hTrap,_⟩ := CenterOrbit.trapped_center_trajectory hLip (hD x)
    ((h0 x).symm ▸ hx)
    (by rw [hEq left (left_mem_Icc.mpr h)]; linarith)
    (by rw [hEq right (right_mem_Icc.mpr h)]; linarith)
  exact ⟨hTrap u hu, by simpa only [hEq _ (hTrap u hu)] using hD x u⟩

end EulerNonexistence.ScalarDriftExtension

#print axioms EulerNonexistence.ScalarDriftExtension.exists_compact_contDiff_extension
#print axioms EulerNonexistence.ScalarDriftExtension.compact_contDiff_bounded_lipschitz

#print axioms EulerNonexistence.ScalarDriftExtension.global_scalar_flow_finite_path
#print axioms EulerNonexistence.ScalarDriftExtension.exists_trapped_phase_with_global_finite_regularity
