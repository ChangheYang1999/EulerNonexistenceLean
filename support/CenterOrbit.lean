import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.MonotoneConvergence
import Mathlib.Tactic

open Filter Set Topology MeasureTheory

namespace EulerNonexistence.CenterOrbit

private theorem root_of_convergent_trajectory
    {g gamma : ℝ → ℝ} {p : ℝ}
    (hg : ContinuousAt g p)
    (hD : ∀ u, HasDerivAt gamma (g (gamma u)) u)
    (hlim : Tendsto gamma atTop (𝓝 p)) :
    g p = 0 := by
  classical
  have hc : Continuous gamma := continuous_iff_continuousAt.mpr (fun u => (hD u).continuousAt)
  have hseg (u : ℝ) : ∃ x ∈ Ioo u (u + 1), g (gamma x) = gamma (u + 1) - gamma u := by
    have hlength : u + 1 - u = 1 := by ring
    simpa [Function.comp_def, hlength] using
      exists_hasDerivAt_eq_slope gamma (g ∘ gamma) (lt_add_one u)
        hc.continuousOn (fun x _ => hD x)
  choose w hw hdiff using hseg
  have hwt : Tendsto w atTop atTop :=
    tendsto_atTop_mono (fun x => (hw x).1.le) tendsto_id
  have h₁ : Tendsto (fun u => g (gamma (w u))) atTop (𝓝 (g p)) :=
    hg.tendsto.comp (hlim.comp hwt)
  have hshift : Tendsto (fun u : ℝ => u + 1) atTop atTop :=
    tendsto_atTop_mono (fun x => le_add_of_nonneg_right zero_le_one) tendsto_id
  have h₂ : Tendsto (fun u => gamma (u + 1) - gamma u) atTop (𝓝 0) := by
    simpa using (hlim.comp hshift).sub hlim
  exact tendsto_nhds_unique_of_eventuallyEq h₁ h₂ (Eventually.of_forall hdiff)

private theorem trajectory_constant_if_root
    {g gamma : ℝ → ℝ} {K : NNReal}
    (hg : LipschitzWith K g)
    (hD : ∀ u, HasDerivAt gamma (g (gamma u)) u)
    {u : ℝ} (hu : g (gamma u) = 0) :
    gamma = fun _ => gamma u := by
  apply ODE_solution_unique_univ (v := fun _ => g) (s := fun _ => univ) (t₀ := u)
  · exact fun _ => hg.lipschitzOnWith
  · exact fun t => ⟨hD t, trivial⟩
  · exact fun t => ⟨by simpa [hu] using hasDerivAt_const t (gamma u), trivial⟩
  · rfl

/-- A scalar characteristic of the backward drift remains between inward
pointing endpoints and converges to a root. The Lipschitz extension
of the scalar drift and its full trajectory are given. -/
theorem trapped_center_trajectory
    {g gamma : ℝ → ℝ} {K : NNReal} {left right : ℝ}
    (hg : LipschitzWith K g)
    (hD : ∀ u, HasDerivAt gamma (g (gamma u)) u)
    (hinit : gamma 0 ∈ Icc left right)
    (hleft : 0 ≤ g left) (hright : g right ≤ 0) :
    (∀ u ≥ 0, gamma u ∈ Icc left right) ∧
      ∃ p ∈ Icc left right, g p = 0 ∧ Tendsto gamma atTop (𝓝 p) := by
  classical
  have hc : Continuous gamma := continuous_iff_continuousAt.mpr (fun u => (hD u).continuousAt)
  by_cases hroot : ∃ u, g (gamma u) = 0
  · obtain ⟨u, hu⟩ := hroot
    have hconst := trajectory_constant_if_root hg hD hu
    have hvalue : gamma 0 = gamma u := congrFun hconst 0
    have hmem : gamma u ∈ Icc left right := hvalue ▸ hinit
    refine ⟨fun t _ => (congrFun hconst t).symm ▸ hmem, gamma u, hmem, hu, ?_⟩
    exact tendsto_const_nhds.congr (fun t => (congrFun hconst t).symm)
  push Not at hroot
  have hgc : Continuous (g ∘ gamma) := hg.continuous.comp hc
  rcases lt_or_gt_of_ne (hroot 0) with hneg | hpos
  · have hsign (u : ℝ) : g (gamma u) < 0 := by
      by_contra! hu
      have hz : 0 ∈ uIcc (g (gamma 0)) (g (gamma u)) := by
        rw [uIcc_of_le (hneg.le.trans hu)]
        exact ⟨hneg.le, hu⟩
      rcases intermediate_value_uIcc hgc.continuousOn hz with ⟨x, _, hx⟩
      exact hroot x hx
    have hmono : Antitone gamma := antitone_of_hasDerivAt_nonpos hD (fun t => (hsign t).le)
    have hstay (u : ℝ) (hu : 0 ≤ u) : gamma u ∈ Icc left right := by
      refine ⟨?_, (hmono hu).trans hinit.2⟩
      by_contra! hbad
      obtain ⟨x, _, hx⟩ := intermediate_value_Icc' hu hc.continuousOn
        (show left ∈ Icc (gamma u) (gamma 0) from ⟨hbad.le, hinit.1⟩)
      exact not_lt_of_ge hleft (hx ▸ hsign x)
    have hbdd : BddBelow (range gamma) := by
      refine ⟨left, ?_⟩
      rintro _ ⟨u, rfl⟩
      by_cases hu : 0 ≤ u
      · exact (hstay u hu).1
      · exact hinit.1.trans (hmono (le_of_not_ge hu))
    have hlim := tendsto_atTop_ciInf hmono hbdd
    have hmem := isClosed_Icc.mem_of_tendsto hlim (by
      filter_upwards [Ici_mem_atTop (0 : ℝ)] with u hu
      exact hstay u hu)
    exact ⟨hstay, _, hmem, root_of_convergent_trajectory hg.continuous.continuousAt hD hlim, hlim⟩
  · have hsign (u : ℝ) : 0 < g (gamma u) := by
      by_contra! hu
      have hz : 0 ∈ uIcc (g (gamma 0)) (g (gamma u)) := by
        rw [uIcc_of_ge (hu.trans hpos.le)]
        exact ⟨hu, hpos.le⟩
      rcases intermediate_value_uIcc hgc.continuousOn hz with ⟨x, _, hx⟩
      exact hroot x hx
    have hmono : Monotone gamma := monotone_of_hasDerivAt_nonneg hD (fun t => (hsign t).le)
    have hstay (u : ℝ) (hu : 0 ≤ u) : gamma u ∈ Icc left right := by
      refine ⟨hinit.1.trans (hmono hu), ?_⟩
      by_contra! hbad
      obtain ⟨x, _, hx⟩ := intermediate_value_Icc hu hc.continuousOn
        (show right ∈ Icc (gamma 0) (gamma u) from ⟨hinit.2, hbad.le⟩)
      exact not_lt_of_ge hright (hx ▸ hsign x)
    have hbdd : BddAbove (range gamma) := by
      refine ⟨right, ?_⟩
      rintro _ ⟨u, rfl⟩
      by_cases hu : 0 ≤ u
      · exact (hstay u hu).2
      · exact (hmono (le_of_not_ge hu)).trans hinit.2
    have hlim := tendsto_atTop_ciSup hmono hbdd
    have hmem := isClosed_Icc.mem_of_tendsto hlim (by
      filter_upwards [Ici_mem_atTop (0 : ℝ)] with u hu
      exact hstay u hu)
    exact ⟨hstay, _, hmem, root_of_convergent_trajectory hg.continuous.continuousAt hD hlim, hlim⟩

/-- The normal contraction factor in the chart. -/
noncomputable def normalContraction (rate gamma : ℝ → ℝ) (u : ℝ) : ℝ :=
  Real.exp (-(∫ v in (0 : ℝ)..u, rate (gamma v)))

theorem normalContraction_hasDerivAt
    {rate gamma : ℝ → ℝ} (hc : Continuous (rate ∘ gamma)) (u : ℝ) :
    HasDerivAt (normalContraction rate gamma)
      (-rate (gamma u) * normalContraction rate gamma u) u := by
  exact (((hc.integral_hasStrictDerivAt 0 u).hasDerivAt.neg).exp).congr_deriv (by
    simp only [normalContraction, Function.comp_def, Pi.neg_apply]; ring)

/-- The contraction factor decays exponentially if the rate has a positive
lower bound on the trapped trajectory. -/
theorem normalContraction_bound
    {rate gamma : ℝ → ℝ} {d u : ℝ}
    (hc : Continuous (rate ∘ gamma)) (hu : 0 ≤ u)
    (hD : ∀ v ≥ 0, d ≤ rate (gamma v)) :
    0 < normalContraction rate gamma u ∧
      normalContraction rate gamma u ≤ Real.exp (-d * u) := by
  constructor
  · exact Real.exp_pos _
  have h := intervalIntegral.integral_mono_on (μ := volume) hu
    (intervalIntegrable_const (c := d)) (hc.intervalIntegrable 0 u)
    (fun v hv => hD v hv.1)
  simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul, Function.comp_def] at h
  apply Real.exp_le_exp.mpr
  simpa [mul_comm, neg_mul] using neg_le_neg h

/-- The whole backward chart trajectory stays in its rectangle and
converges to the same center point for every initial normal coordinate. -/
theorem trapped_chart_characteristic
    {g gamma rate : ℝ → ℝ} {K : NNReal} {left right d b : ℝ}
    (hg : LipschitzWith K g) (hD : ∀ u, HasDerivAt gamma (g (gamma u)) u)
    (hinit : gamma 0 ∈ Icc left right)
    (hleft : 0 ≤ g left) (hright : g right ≤ 0)
    (hc : Continuous rate) (hd : 0 < d) (hRate : ∀ t ∈ Icc left right, d ≤ rate t) :
    (∀ u ≥ 0, |b * normalContraction rate gamma u| ≤ |b| ∧ gamma u ∈ Icc left right) ∧
    ∃ p ∈ Icc left right, g p = 0 ∧
      Tendsto (fun u => (b * normalContraction rate gamma u, gamma u)) atTop (𝓝 (0, p)) := by
  have hgc : Continuous gamma := continuous_iff_continuousAt.mpr (fun u => (hD u).continuousAt)
  obtain ⟨hstay, p, hp, hz, hlim⟩ := trapped_center_trajectory hg hD hinit hleft hright
  have hcb u (hu : 0 ≤ u) := normalContraction_bound (hc.comp hgc) hu
    (fun v hv => hRate (gamma v) (hstay v hv))
  constructor
  · intro u hu
    refine ⟨?_, hstay u hu⟩
    rw [abs_mul, abs_of_pos (hcb u hu).1]
    calc
      _ ≤ |b| * Real.exp (-d * u) := mul_le_mul_of_nonneg_left (hcb u hu).2 (abs_nonneg _)
      _ ≤ |b| := by
        have h1 : Real.exp (-d * u) ≤ 1 := by
          rw [← Real.exp_zero]
          exact Real.exp_le_exp.mpr (by nlinarith)
        simpa using mul_le_mul_of_nonneg_left h1 (abs_nonneg b)
  · refine ⟨p, hp, hz, ?_⟩
    have hlin : Tendsto (fun u => d * u) atTop atTop := by
      simpa [mul_comm] using ((tendsto_mul_const_atTop_of_pos hd).mpr tendsto_id :
        Tendsto (fun u : ℝ => u * d) atTop atTop)
    have hexp : Tendsto (fun u => Real.exp (-d * u)) atTop (𝓝 0) := by
      simpa [Function.comp_def, neg_mul] using Real.tendsto_exp_neg_atTop_nhds_zero.comp hlin
    have hbeta : Tendsto (normalContraction rate gamma) atTop (𝓝 0) := by
      refine squeeze_zero' ?_ ?_ hexp
      · filter_upwards [Ici_mem_atTop (0 : ℝ)] with u hu
        exact (hcb u hu).1.le
      · filter_upwards [Ici_mem_atTop (0 : ℝ)] with u hu
        exact (hcb u hu).2
    have hb : Tendsto (fun u => b * normalContraction rate gamma u) atTop (𝓝 0) := by
      simpa using tendsto_const_nhds.mul hbeta
    exact hb.prodMk_nhds hlim

end EulerNonexistence.CenterOrbit
