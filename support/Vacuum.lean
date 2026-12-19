import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Ring
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Topology.Order.LeftRightNhds

open Filter Set MeasureTheory
open scoped Topology

namespace CriticalEuler.Vacuum

/-- The cutoff weights in the manuscript, sampled along scales κ = 1 / (n + 1). -/
def truncationWeight (χ : ℝ → ℝ) (r c : ℝ) (n : ℕ) : ℝ :=
  χ (((n : ℝ) + 1) * (r - c))

private theorem truncationWeight_eventually_zero {χ : ℝ → ℝ} {r c : ℝ}
    (hsupp : ∀ t : ℝ, 1 ≤ |t| → χ t = 0) (hne : r ≠ c) :
    ∀ᶠ n in atTop, truncationWeight χ r c n = 0 := by
  have hd : 0 < |r - c| := abs_pos.mpr (sub_ne_zero.mpr hne)
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / |r - c|)
  have hN' := (div_lt_iff₀ hd).mp hN
  filter_upwards [eventually_ge_atTop N] with n hn
  apply hsupp
  rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ (n : ℝ) + 1)]
  have hn' : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  exact hN'.le.trans (mul_le_mul_of_nonneg_right (by linarith) hd.le)

/-- Dominated convergence for the sampled weights, with the exact level-set integral as limit. -/
theorem tendsto_integral_truncation {α : Type*} [MeasurableSpace α] (μ : Measure α)
    {q h : α → ℝ} {χ : ℝ → ℝ} {c : ℝ}
    (hq : Measurable q) (hh : Integrable h μ) (hχ : Measurable χ) (hχ0 : χ 0 = 1)
    (hχrange : ∀ t : ℝ, 0 ≤ χ t ∧ χ t ≤ 1)
    (hχsupp : ∀ t : ℝ, 1 ≤ |t| → χ t = 0) :
    Tendsto
      (fun n ↦ ∫ x, truncationWeight χ (q x) c n * h x ∂μ) atTop
      (𝓝 (∫ x in {x | q x = c}, h x ∂μ)) := by
  let level := {x | q x = c}
  have hlevel : MeasurableSet level := hq (measurableSet_singleton c)
  rw [← integral_indicator hlevel]
  apply tendsto_integral_of_dominated_convergence (fun x ↦ ‖h x‖)
  · intro n
    have hw : Measurable (fun x ↦ truncationWeight χ (q x) c n) :=
      hχ.comp (measurable_const.mul (hq.sub measurable_const))
    exact hw.aestronglyMeasurable.mul hh.aestronglyMeasurable
  · exact hh.norm
  · intro n
    exact Eventually.of_forall fun x ↦ by
      obtain ⟨h0, h1⟩ := hχrange (((n : ℝ) + 1) * (q x - c))
      rw [truncationWeight, norm_mul, Real.norm_eq_abs, abs_of_nonneg h0]
      exact mul_le_of_le_one_left (norm_nonneg _) h1
  · apply Eventually.of_forall
    intro x
    by_cases hx : q x = c
    · simp [level, hx, truncationWeight, hχ0]
    · have ht : Tendsto (fun _ : ℕ ↦ (0 : ℝ)) atTop (𝓝 (level.indicator h x)) := by
        simp [level, hx]
      apply ht.congr'
      filter_upwards [truncationWeight_eventually_zero hχsupp hx] with n hn
      simp [hn]

/-- Weighted vorticity energy implies zero vorticity almost everywhere on the chosen level.

The integrated Euler identity and nonnegative outward flux are explicit inputs. The right-hand
side source vanishes almost everywhere on the level, which is proved separately below for a
coordinate derivative by slicing. The measure μ can be the area measure restricted to the domain. -/
theorem ae_zero_on_level_of_weighted_flux {α : Type*} [MeasurableSpace α] (μ : Measure α)
    {q Ω source : α → ℝ} {χ : ℝ → ℝ} {c : ℝ} {flux : ℕ → ℝ}
    (hq : Measurable q) (henergy : Integrable (fun x ↦ Ω x ^ 2) μ)
    (hsource : Integrable (fun x ↦ 2 * Ω x * source x) μ)
    (hsource_zero : ∀ᵐ x ∂(μ.restrict {x | q x = c}), source x = 0)
    (hχ : Measurable χ) (hχ0 : χ 0 = 1)
    (hχrange : ∀ t : ℝ, 0 ≤ χ t ∧ χ t ≤ 1)
    (hχsupp : ∀ t : ℝ, 1 ≤ |t| → χ t = 0)
    (hflux : ∀ n, 0 ≤ flux n)
    (hidentity : ∀ n,
      (3 / 2 : ℝ) * (∫ x, truncationWeight χ (q x) c n * Ω x ^ 2 ∂μ) + flux n =
        ∫ x, truncationWeight χ (q x) c n * (2 * Ω x * source x) ∂μ) :
    ∀ᵐ x ∂(μ.restrict {x | q x = c}), Ω x = 0 := by
  have hL := tendsto_integral_truncation μ (c := c) hq henergy hχ hχ0 hχrange hχsupp
  have hR := tendsto_integral_truncation μ (c := c) hq hsource hχ hχ0 hχrange hχsupp
  have hr0 : (∫ x in {x | q x = c}, 2 * Ω x * source x ∂μ) = 0 := by
    rw [← integral_zero (α := α) (G := ℝ) (μ := μ.restrict {x | q x = c})]
    apply integral_congr_ae
    filter_upwards [hsource_zero] with x hx
    simp [hx]
  rw [hr0] at hR
  have hnonpos : (3 / 2 : ℝ) * (∫ x in {x | q x = c}, Ω x ^ 2 ∂μ) ≤ 0 := by
    apply le_of_tendsto_of_tendsto' (hL.const_mul (3 / 2 : ℝ)) hR
    intro n
    linarith [hidentity n, hflux n]
  have hn : 0 ≤ ∫ x in {x | q x = c}, Ω x ^ 2 ∂μ :=
    integral_nonneg (fun x ↦ sq_nonneg (Ω x))
  have hres : (∫ x in {x | q x = c}, Ω x ^ 2 ∂μ) = 0 := by linarith
  have hae := (integral_eq_zero_iff_of_nonneg (fun x ↦ sq_nonneg (Ω x))
    (henergy.mono_measure Measure.restrict_le_self)).mp hres
  filter_upwards [hae] with x hx
  simpa using hx

/-- Agreement almost everywhere on a level gives pointwise vanishing on the closure of an open
constant-level region, for continuous vorticity and a measure positive on nonempty open sets. -/
theorem eq_zero_on_closure_of_ae_zero_on_level {α : Type*}
    [TopologicalSpace α] [MeasurableSpace α] (μ : Measure α) [μ.IsOpenPosMeasure]
    {Ω : α → ℝ} {U level : Set α}
    (hU : IsOpen U) (hUlevel : U ⊆ level)
    (hΩ : ContinuousOn Ω (closure U)) (hz : ∀ᵐ x ∂(μ.restrict level), Ω x = 0) :
    ∀ x ∈ closure U, Ω x = 0 := by
  have hzero : EqOn Ω (0 : α → ℝ) U :=
    Measure.eqOn_open_of_ae_eq (ae_restrict_of_ae_restrict_of_subset hUlevel hz)
      hU (hΩ.mono subset_closure) continuousOn_const
  exact hzero.of_subset_closure hΩ continuousOn_const subset_closure Subset.rfl

/-- In an area-coordinate level set, points with a nonzero vertical derivative form a null set.
For a fixed first coordinate the corresponding points are isolated on their one-dimensional
level set and hence countable. Fubini then yields the result. -/
theorem measure_level_nonzero_partial_eq_zero
    {q dz : ℝ × ℝ → ℝ} {D : Set (ℝ × ℝ)} {c : ℝ}
    (hq : Measurable q) (hdz : Measurable dz) (hD : MeasurableSet D)
    (hd : ∀ p ∈ D, HasDerivAt (fun z ↦ q (p.1, z)) (dz p) p.2) :
    (volume : Measure ℝ).prod volume {p | p ∈ D ∧ q p = c ∧ dz p ≠ 0} = 0 := by
  apply Measure.measure_prod_null_of_ae_null
  · exact hD.inter ((hq (measurableSet_singleton c)).inter
      (hdz (measurableSet_singleton 0)).compl)
  · apply Eventually.of_forall
    intro S
    let level := {z : ℝ | q (S, z) = c}
    have hcount : (Prod.mk S ⁻¹' {p | p ∈ D ∧ q p = c ∧ dz p ≠ 0}).Countable := by
      apply (countable_setOfPred_isolated_right_within (s := level)).mono
      intro z hz
      simp only [mem_preimage, mem_ofPred_eq] at hz
      refine ⟨hz.2.1, ?_⟩
      rw [← empty_mem_iff_bot]
      have hsub : level ∩ Ioi z ⊆ ({z} : Set ℝ)ᶜ :=
        fun y hy ↦ mem_compl_singleton_iff.mpr (ne_of_gt hy.2)
      have hne : ∀ᶠ w in 𝓝[≠] z, q (S, w) ≠ c := by
        simpa only [hz.2.1] using (hd (S, z) hz.1).eventually_ne hz.2.2
      filter_upwards [hne.filter_mono (nhdsWithin_mono _ hsub), self_mem_nhdsWithin] with w hw hw'
      exact (hw hw'.1).elim
    exact hcount.measure_zero volume

/-- If the bulk source vanishes wherever the vertical derivative does, then it vanishes
almost everywhere on each level within the domain. -/
theorem source_ae_zero_on_level_of_vertical_derivative
    {q dz source : ℝ × ℝ → ℝ} {D : Set (ℝ × ℝ)} {c : ℝ}
    (hq : Measurable q) (hdz : Measurable dz) (hD : MeasurableSet D)
    (hd : ∀ p ∈ D, HasDerivAt (fun z ↦ q (p.1, z)) (dz p) p.2)
    (hsource : ∀ p ∈ D, dz p = 0 → source p = 0) :
    ∀ᵐ p ∂((volume : Measure (ℝ × ℝ)).restrict D |>.restrict {p | q p = c}), source p = 0 := by
  have hnull := measure_level_nonzero_partial_eq_zero (D := D) (c := c) hq hdz hD hd
  rw [← Measure.volume_eq_prod] at hnull
  have hae : ∀ᵐ p ∂(volume : Measure (ℝ × ℝ)), ¬(p ∈ D ∧ q p = c ∧ dz p ≠ 0) := by
    rw [ae_iff]
    simpa only [not_not] using hnull
  have hlevel : MeasurableSet {p | q p = c} := hq (measurableSet_singleton c)
  rw [ae_restrict_iff' hlevel, ae_restrict_iff' hD]
  filter_upwards [hae] with p hp hpD hpc
  apply hsource p hpD
  by_contra hdne
  exact hp ⟨hpD, hpc, hdne⟩

/-- The constant-level vorticity conclusion on a planar domain. The integrated flux identity,
its outward sign, and the bulk source's dependence on the vertical derivative are assumptions. -/
theorem vorticity_zero_on_closure_of_open_constant_level
    {q Ω dz source : ℝ × ℝ → ℝ} {D U : Set (ℝ × ℝ)} {c : ℝ}
    {χ : ℝ → ℝ} {flux : ℕ → ℝ}
    (hD : MeasurableSet D) (hU : IsOpen U) (hUD : U ⊆ D)
    (hUq : ∀ p ∈ U, q p = c) (hΩ : ContinuousOn Ω (closure U))
    (hq : Measurable q) (hdz : Measurable dz)
    (hd : ∀ p ∈ D, HasDerivAt (fun z ↦ q (p.1, z)) (dz p) p.2)
    (hsource : ∀ p ∈ D, dz p = 0 → source p = 0)
    (henergy : Integrable (fun p ↦ Ω p ^ 2) (volume.restrict D))
    (hsource_int : Integrable (fun p ↦ 2 * Ω p * source p) (volume.restrict D))
    (hχ : Measurable χ) (hχ0 : χ 0 = 1) (hχrange : ∀ t, 0 ≤ χ t ∧ χ t ≤ 1)
    (hχsupp : ∀ t, 1 ≤ |t| → χ t = 0) (hflux : ∀ n, 0 ≤ flux n)
    (hidentity : ∀ n,
      (3 / 2 : ℝ) * (∫ p in D, truncationWeight χ (q p) c n * Ω p ^ 2) + flux n =
        ∫ p in D, truncationWeight χ (q p) c n * (2 * Ω p * source p)) :
    ∀ p ∈ closure U, Ω p = 0 := by
  have hsrc := source_ae_zero_on_level_of_vertical_derivative (c := c) hq hdz hD hd hsource
  have hz := ae_zero_on_level_of_weighted_flux (volume.restrict D) hq henergy hsource_int
    hsrc hχ hχ0 hχrange hχsupp hflux hidentity
  have hlevel : MeasurableSet {p | q p = c} := hq (measurableSet_singleton c)
  rw [Measure.restrict_restrict hlevel] at hz
  exact eq_zero_on_closure_of_ae_zero_on_level volume (level := {p | q p = c} ∩ D) hU
    (fun p hp ↦ ⟨hUq p hp, hUD hp⟩) hΩ hz

/-- A bounded scalar profile satisfying the growing mode ODE for all backward times has
zero initial value. -/
theorem eq_zero_of_bounded_backward_mode
    {f : ℝ → ℝ} {a M : ℝ} (ha : 0 < a)
    (hode : ∀ t ≥ 0, HasDerivAt f (a * f t) t) (hbound : ∀ t ≥ 0, |f t| ≤ M) :
    f 0 = 0 := by
  let g := fun t ↦ Real.exp (-a * t) * f t
  have hg (t : ℝ) (ht : t ∈ Ici (0 : ℝ)) : HasDerivWithinAt g 0 (Ici 0) t := by
    have he : HasDerivAt (fun t ↦ Real.exp (-a * t))
        (Real.exp (-a * t) * (-a)) t := by
      simpa using ((hasDerivAt_id t).const_mul (-a)).exp
    have hm := he.mul (hode t ht)
    convert hm.hasDerivWithinAt using 1
    ring
  have hconst (t : ℝ) (ht : 0 ≤ t) : g t = g 0 := by
    have hn := (convex_Ici (0 : ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le (C := 0)
      hg (fun _ _ ↦ by simp) (mem_Ici.mpr (le_rfl : (0 : ℝ) ≤ 0)) (mem_Ici.mpr ht)
    simpa [sub_eq_zero] using hn
  have h0 (t : ℝ) (ht : 0 ≤ t) : |f 0| ≤ M * Real.exp (-a * t) := by
    have hg0 : g 0 = f 0 := by simp [g]
    rw [← hg0, ← hconst t ht]
    change |Real.exp (-a * t) * f t| ≤ _
    rw [abs_mul, abs_of_nonneg (Real.exp_pos _).le, mul_comm]
    exact mul_le_mul_of_nonneg_right (hbound t ht) (Real.exp_pos _).le
  have hlim : Tendsto (fun t : ℝ ↦ M * Real.exp (-a * t)) atTop (𝓝 0) := by
    have he := Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr ha))
    simpa using he.const_mul M
  have habs : |f 0| ≤ 0 := ge_of_tendsto hlim ((eventually_ge_atTop 0).mono h0)
  exact abs_eq_zero.mp (le_antisymm habs (abs_nonneg _))

/-- An alternative to weighted truncation for the open plateau conclusion. Every backward
image of an open constant-level region is open and lies in the same level. The source vanishes
along its backward trajectories, so boundedness excludes the growing mode. -/
theorem vorticity_zero_on_closure_of_backward_transport
    {X : Type*} [TopologicalSpace X] {q Ω source : X → ℝ} {D U : Set X} {c M : ℝ}
    (backward : ℝ → X ≃ₜ X)
    (hU : IsOpen U) (hUD : U ⊆ D) (hUq : ∀ x ∈ U, q x = c)
    (hΩ : ContinuousOn Ω (closure U)) (hbounded : ∀ x ∈ D, |Ω x| ≤ M)
    (hzero : ∀ x ∈ D, backward 0 x = x)
    (hD : ∀ t ≥ 0, MapsTo (backward t) D D)
    (hq : ∀ t ≥ 0, ∀ x ∈ D, q (backward t x) = q x)
    (hsource : ∀ x ∈ D, (∀ᶠ y in 𝓝 x, q y = q x) → source x = 0)
    (hode : ∀ x ∈ D, ∀ t ≥ 0,
      HasDerivAt (fun s ↦ Ω (backward s x))
        ((3 / 2 : ℝ) * Ω (backward t x) - source (backward t x)) t) :
    ∀ x ∈ closure U, Ω x = 0 := by
  have hΩU : EqOn Ω (0 : X → ℝ) U := by
    intro x hx
    have hxD := hUD hx
    have hsrc (t : ℝ) (ht : 0 ≤ t) : source (backward t x) = 0 := by
      apply hsource _ (hD t ht hxD)
      have ho := (backward t).isOpenMap U hU
      have hx' : backward t x ∈ backward t '' U := mem_image_of_mem _ hx
      filter_upwards [ho.mem_nhds hx'] with y hy
      obtain ⟨z, hz, rfl⟩ := hy
      rw [hq t ht z (hUD hz), hq t ht x hxD, hUq z hz, hUq x hx]
    have hmode (t : ℝ) (ht : 0 ≤ t) :
        HasDerivAt (fun s ↦ Ω (backward s x)) ((3 / 2 : ℝ) * Ω (backward t x)) t := by
      simpa [hsrc t ht] using hode x hxD t ht
    have hz := eq_zero_of_bounded_backward_mode (by positivity : 0 < (3 / 2 : ℝ)) hmode
      (fun t ht ↦ hbounded _ (hD t ht hxD))
    simpa [hzero x hxD] using hz
  exact hΩU.of_subset_closure hΩ continuousOn_const subset_closure Subset.rfl

end CriticalEuler.Vacuum

#print axioms CriticalEuler.Vacuum.tendsto_integral_truncation
#print axioms CriticalEuler.Vacuum.ae_zero_on_level_of_weighted_flux
#print axioms CriticalEuler.Vacuum.eq_zero_on_closure_of_ae_zero_on_level
#print axioms CriticalEuler.Vacuum.measure_level_nonzero_partial_eq_zero
#print axioms CriticalEuler.Vacuum.source_ae_zero_on_level_of_vertical_derivative
#print axioms CriticalEuler.Vacuum.vorticity_zero_on_closure_of_open_constant_level
#print axioms CriticalEuler.Vacuum.eq_zero_of_bounded_backward_mode
#print axioms CriticalEuler.Vacuum.vorticity_zero_on_closure_of_backward_transport
