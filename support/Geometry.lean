import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.Tactic.Linarith
import Mathlib.Topology.Order.Monotone
import Mathlib.Topology.Perfect

open Filter Set MeasureTheory
open scoped Topology ENNReal ContDiff

namespace CriticalEuler.Geometry

/-- Every neighborhood of the base point contains a distinct zero. -/
def HasAccumulatingZeros (f : ℝ → ℝ) (x : ℝ) : Prop :=
  ∀ ε > 0, ∃ y, y ≠ x ∧ dist y x < ε ∧ f y = 0

private theorem zero_of_accumulatingZeros {f : ℝ → ℝ} {x : ℝ}
    (hf : ContinuousAt f x) (hz : HasAccumulatingZeros f x) :
    f x = 0 := by
  by_contra hn
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (hf.eventually_ne hn)
  obtain ⟨y, _, hy, hyz⟩ := hz ε hε
  exact hball (Metric.mem_ball.mpr hy) hyz

private theorem accumulatingZeros_deriv {f : ℝ → ℝ} {s : Set ℝ} {x : ℝ}
    (hs : IsOpen s) (hx : x ∈ s) (hf : ContinuousOn f s)
    (hz : HasAccumulatingZeros f x) : HasAccumulatingZeros (deriv f) x := by
  have hx0 := zero_of_accumulatingZeros (hf.continuousAt (hs.mem_nhds hx)) hz
  intro ε hε
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (hs.mem_nhds hx)
  obtain ⟨y, hne, hy, hyz⟩ := hz (min r ε) (lt_min hr hε)
  rw [Real.dist_eq] at hy
  have hbound := abs_lt.mp hy
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hinterval : Icc y x ⊆ s := by
      intro z hz'
      apply hball
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      exact ⟨by linarith [hz'.1, hbound.1, min_le_left r ε], by linarith [hz'.2]⟩
    obtain ⟨z, hzg, hzd⟩ :=
      exists_deriv_eq_zero hlt (hf.mono hinterval) (hyz.trans hx0.symm)
    refine ⟨z, ne_of_lt hzg.2, ?_, hzd⟩
    rw [Real.dist_eq, abs_lt]
    exact ⟨by linarith [hzg.1, hbound.1, min_le_right r ε], by linarith [hzg.2]⟩
  · have hinterval : Icc x y ⊆ s := by
      intro z hz'
      apply hball
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      exact ⟨by linarith [hz'.1], by linarith [hz'.2, hbound.2, min_le_left r ε]⟩
    obtain ⟨z, hzg, hzd⟩ :=
      exists_deriv_eq_zero hgt (hf.mono hinterval) (hx0.trans hyz.symm)
    refine ⟨z, ne_of_gt hzg.1, ?_, hzd⟩
    rw [Real.dist_eq, abs_lt]
    exact ⟨by linarith [hzg.1], by linarith [hzg.2, hbound.2, min_le_right r ε]⟩

private theorem natCast_le_smoothOrder (n : ℕ) :
    (n : WithTop ℕ∞) ≤ (↑(⊤ : ℕ∞) : WithTop ℕ∞) := by
  rw [← WithTop.coe_natCast, WithTop.coe_le_coe]
  exact le_top

private theorem iteratedDeriv_eq_zero_of_accumulatingZeros_finite
    {f : ℝ → ℝ} {s : Set ℝ} {x : ℝ} {n : ℕ}
    (hs : IsOpen s) (hx : x ∈ s) (hf : ContDiffOn ℝ n f s)
    (hz : HasAccumulatingZeros f x) : iteratedDeriv n f x = 0 := by
  have hcont (k : ℕ) (hk : k ≤ n) : ContinuousOn (iteratedDeriv k f) s := by
    rw [iteratedDeriv_eq_equiv_comp]
    apply Continuous.comp_continuousOn
      (ContinuousMultilinearMap.piFieldEquiv ℝ (Fin k) ℝ).symm.continuous
    exact ContinuousOn.continuousOn_iteratedFDeriv hf hs (by exact_mod_cast hk)
  have hzeros (k : ℕ) (hk : k ≤ n) : HasAccumulatingZeros (iteratedDeriv k f) x := by
    induction k with
    | zero => simpa using hz
    | succ k ih =>
      rw [iteratedDeriv_succ]
      have hkn : k ≤ n := Nat.le_of_succ_le hk
      exact accumulatingZeros_deriv hs hx (hcont k hkn) (ih hkn)
  exact zero_of_accumulatingZeros ((hcont n le_rfl).continuousAt (hs.mem_nhds hx))
    (hzeros n le_rfl)

/-- An accumulating zero of a smooth one-variable residual has zero derivatives of all orders. -/
theorem iteratedDeriv_eq_zero_of_accumulatingZeros {f : ℝ → ℝ} {x : ℝ}
    (hf : ContDiffAt ℝ ∞ f x) (hz : HasAccumulatingZeros f x) (n : ℕ) :
    iteratedDeriv n f x = 0 := by
  obtain ⟨s, hs, hx, hfs⟩ := hf.contDiffOn' (natCast_le_smoothOrder n) (by simp)
  exact iteratedDeriv_eq_zero_of_accumulatingZeros_finite hs hx (by simpa using hfs) hz

/-- The analytic comparison residual vanishes near the base point if its one-variable jet
equals the jet of the smooth residual with accumulating zeros. The geometric construction of the
two nullclines and the jet equality are hypotheses of this scalar statement. -/
theorem analytic_residual_zero_of_matching_derivatives
    {f g : ℝ → ℝ} {x : ℝ}
    (hf : ContDiffAt ℝ ∞ f x) (hz : HasAccumulatingZeros f x)
    (hg : AnalyticAt ℝ g x)
    (hjets : ∀ n : ℕ, iteratedDeriv n g x = iteratedDeriv n f x) :
    ∀ᶠ y in 𝓝 x, g y = 0 := by
  have hzero (n : ℕ) : iteratedDeriv n g x = 0 :=
    (hjets n).trans (iteratedDeriv_eq_zero_of_accumulatingZeros hf hz n)
  have hp := hg.hasFPowerSeriesAt
  have hseries :
      FormalMultilinearSeries.ofScalars ℝ
        (fun n ↦ iteratedDeriv n g x / n.factorial) = 0 := by
    rw [FormalMultilinearSeries.ofScalars_series_eq_zero]
    funext n
    simp [hzero n]
  exact (hseries ▸ hp).eventually_eq_zero

/-- Smooth drifts that agree on an open side have the same full Fréchet jet at a boundary
point. The smooth neighborhood includes the boundary point for both drifts. -/
theorem iteratedFDeriv_eq_of_eqOn_open_side
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f g : E → F} {s : Set E} {x : E}
    (hs : IsOpen s) (hxs : x ∈ closure s)
    (hf : ContDiffAt ℝ ∞ f x) (hg : ContDiffAt ℝ ∞ g x) (heq : EqOn f g s)
    (n : ℕ) : iteratedFDeriv ℝ n f x = iteratedFDeriv ℝ n g x := by
  have horder := natCast_le_smoothOrder n
  have hcontf := hf.continuousAt_iteratedFDeriv horder
  have hcontg := hg.continuousAt_iteratedFDeriv horder
  haveI : (𝓝[s] x).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hxs
  apply tendsto_nhds_unique_of_eventuallyEq (l := 𝓝[s] x)
    hcontf.continuousWithinAt hcontg.continuousWithinAt
  apply EqOn.eventuallyEq_of_mem _ self_mem_nhdsWithin
  intro y hy
  exact ((heq.eventuallyEq_of_mem (hs.mem_nhds hy)).iteratedFDeriv ℝ n).eq_of_nhds

/-- The residuals of two implicit graphs can be compared by their agreement on the vacuum side.
An analytic comparison residual then vanishes near the endpoint of the side. -/
theorem analytic_residual_zero_of_one_sided_eq
    {f g : ℝ → ℝ} {x : ℝ}
    (hf : ContDiffAt ℝ ∞ f x) (hz : HasAccumulatingZeros f x)
    (hg : AnalyticAt ℝ g x) (heq : f =ᶠ[𝓝[>] x] g) :
    ∀ᶠ y in 𝓝 x, g y = 0 := by
  obtain ⟨u, hu, huo, hxu⟩ := eventually_nhds_iff.mp
    (eventually_nhdsWithin_iff.mp heq)
  have hxu' : x ∈ closure (u ∩ Ioi x) := by
    rw [mem_closure_iff_nhdsWithin_neBot, nhdsWithin_inter_of_mem]
    · infer_instance
    · exact nhdsWithin_le_nhds (huo.mem_nhds hxu)
  apply analytic_residual_zero_of_matching_derivatives hf hz hg
  intro n
  rw [iteratedDeriv_eq_iteratedFDeriv, iteratedDeriv_eq_iteratedFDeriv]
  rw [iteratedFDeriv_eq_of_eqOn_open_side (huo.inter isOpen_Ioi) hxu'
    hf hg.contDiffAt (fun y hy ↦ hu y hy.1 hy.2)]

/-- The wall continuation step after flattening the wall to the vertical axis and constructing
the two implicit nullclines. The two drifts agree to the right of the wall, and zeros of the true
residual accumulate at the base point. Then the analytic comparison graph gives true stationary
points on the vacuum side. -/
theorem stationary_on_vacuum_side_of_analytic_comparison_graph
    {B C : ℝ × ℝ → ℝ × ℝ} {u v : ℝ → ℝ}
    (hu : ContinuousAt u 0) (hu0 : u 0 = 0) (hv : ContinuousAt v 0) (hv0 : v 0 = 0)
    (htrue : ∀ᶠ x in 𝓝 (0 : ℝ), (B (x, u x)).1 = 0)
    (hcomp : ∀ᶠ p in 𝓝 ((0, 0) : ℝ × ℝ), (C p).1 = 0 ↔ p.2 = v p.1)
    (hagree : B =ᶠ[𝓝[{p : ℝ × ℝ | 0 < p.1}] (0, 0)] C)
    (hsm : ContDiffAt ℝ ∞ (fun x ↦ (B (x, u x)).2) 0)
    (hacc : HasAccumulatingZeros (fun x ↦ (B (x, u x)).2) 0)
    (han : AnalyticAt ℝ (fun x ↦ (C (x, v x)).2) 0) :
    ∀ᶠ x in 𝓝[>] (0 : ℝ), B (x, v x) = 0 := by
  have graph_limit (w : ℝ → ℝ) (hw : ContinuousAt w 0) (hw0 : w 0 = 0) :
      Tendsto (fun x ↦ (x, w x)) (𝓝[>] (0 : ℝ))
        (𝓝[{p : ℝ × ℝ | 0 < p.1}] (0, 0)) := by
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · simpa [hw0] using (continuousAt_id.prodMk hw).tendsto.mono_left
        (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝 (0 : ℝ))
    · exact self_mem_nhdsWithin
  have hult := graph_limit u hu hu0
  have hvlt := graph_limit v hv hv0
  have huC : ∀ᶠ x in 𝓝[>] (0 : ℝ), (C (x, u x)).1 = 0 ↔ u x = v x :=
    (hult.mono_right nhdsWithin_le_nhds).eventually hcomp
  have hvC : ∀ᶠ x in 𝓝[>] (0 : ℝ), (C (x, v x)).1 = 0 ↔ v x = v x :=
    (hvlt.mono_right nhdsWithin_le_nhds).eventually hcomp
  have heq : (fun x ↦ (B (x, u x)).2) =ᶠ[𝓝[>] (0 : ℝ)] (fun x ↦ (C (x, v x)).2) := by
    filter_upwards [hult.eventually hagree, huC, htrue.filter_mono nhdsWithin_le_nhds]
      with x hd hcurve hcomponent
    have huv : u x = v x := hcurve.mp (by simpa only [← hd] using hcomponent)
    simpa only [huv] using congrArg Prod.snd hd
  have hzero := analytic_residual_zero_of_one_sided_eq hsm hacc han heq
  filter_upwards [hvlt.eventually hagree, hvC, hzero.filter_mono nhdsWithin_le_nhds]
    with x hd hcurve hcomponent
  rw [hd]
  exact Prod.ext (hcurve.mpr rfl) hcomponent

private theorem vertical_derivative_isInvertible (f : ℝ × ℝ → ℝ)
    (h : fderiv ℝ f (0, 0) (0, 1) ≠ 0) :
    ((fderiv ℝ f (0, 0)) ∘L ContinuousLinearMap.inr ℝ ℝ ℝ).IsInvertible := by
  let L := (fderiv ℝ f (0, 0)) ∘L ContinuousLinearMap.inr ℝ ℝ ℝ
  have hL : L 1 ≠ 0 := h
  let e := ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 (L 1) hL)
  have he : (e : ℝ →L[ℝ] ℝ) = L := by
    apply ContinuousLinearMap.ext_ring
    simp [e, ContinuousLinearEquiv.unitsEquivAut_apply]
  change L.IsInvertible
  rw [← he]
  exact ContinuousLinearMap.isInvertible_equiv

/-- Analytic continuation of a stationary half-arc after straightening the analytic wall.

The input comparison drift is analytic and agrees with the true drift in the vacuum side of
the wall. The true drift vanishes at the base point, and its first component has nonzero
vertical partial derivative there. One-sided agreement transfers these properties to the
comparison's first component. The implicit function theorem constructs both nullclines, and the
graph on the vacuum side is analytic. -/
theorem analytic_stationary_half_arc_in_flattened_wall
    {B C : ℝ × ℝ → ℝ × ℝ}
    (hB : ContDiffAt ℝ ∞ B ((0, 0) : ℝ × ℝ)) (hC : AnalyticAt ℝ C ((0, 0) : ℝ × ℝ))
    (hB0 : B (0, 0) = 0)
    (hBd : fderiv ℝ (fun p ↦ (B p).1) (0, 0) (0, 1) ≠ 0)
    (hagree : B =ᶠ[𝓝[{p : ℝ × ℝ | 0 < p.1}] (0, 0)] C)
    (hacc : ∀ ε > 0, ∃ p : ℝ × ℝ, p ≠ (0, 0) ∧ dist p (0, 0) < ε ∧ B p = 0) :
    ∃ v : ℝ → ℝ, v 0 = 0 ∧ AnalyticAt ℝ v 0 ∧
      ∀ᶠ x in 𝓝[>] (0 : ℝ), B (x, v x) = 0 := by
  have hB1 : ContDiffAt ℝ ∞ (fun p ↦ (B p).1) ((0, 0) : ℝ × ℝ) :=
    contDiffAt_fst.comp _ hB
  have hC1 : ContDiffAt ℝ ω (fun p ↦ (C p).1) ((0, 0) : ℝ × ℝ) :=
    (analyticAt_fst.comp hC).contDiffAt
  let side := {p : ℝ × ℝ | 0 < p.1}
  have hside : IsOpen side := isOpen_lt continuous_const continuous_fst
  have hclosure : ((0, 0) : ℝ × ℝ) ∈ closure side := by
    have hs : side = Ioi (0 : ℝ) ×ˢ (univ : Set ℝ) := by
      ext p
      simp [side]
    simp [hs, closure_prod_eq, closure_Ioi]
  obtain ⟨U, hU, hUo, hU0⟩ := eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp hagree)
  have hUclosure : ((0, 0) : ℝ × ℝ) ∈ closure (U ∩ side) := by
    rw [mem_closure_iff_nhdsWithin_neBot, nhdsWithin_inter_of_mem]
    · exact mem_closure_iff_nhdsWithin_neBot.mp hclosure
    · exact nhdsWithin_le_nhds (hUo.mem_nhds hU0)
  have hjets (n : ℕ) :
      iteratedFDeriv ℝ n (fun p ↦ (B p).1) (0, 0) =
        iteratedFDeriv ℝ n (fun p ↦ (C p).1) (0, 0) :=
    iteratedFDeriv_eq_of_eqOn_open_side (hUo.inter hside) hUclosure hB1
      (hC1.of_le le_top) (fun p hp ↦ congrArg Prod.fst (hU p hp.1 hp.2)) n
  have hBfirst : (B (0, 0)).1 = 0 := by simp [hB0]
  have hCfirst : (C (0, 0)).1 = 0 := by
    have heq := DFunLike.congr_fun (hjets 0) (fun _ : Fin 0 ↦ ((0, 0) : ℝ × ℝ))
    simpa only [iteratedFDeriv_zero_apply, hBfirst] using heq.symm
  have hCd : fderiv ℝ (fun p ↦ (C p).1) (0, 0) (0, 1) ≠ 0 := by
    have h := DFunLike.congr_fun (hjets 1) (fun _ : Fin 1 ↦ ((0, 1) : ℝ × ℝ))
    simp only [iteratedFDeriv_one_apply] at h
    rwa [h] at hBd
  have hBi := vertical_derivative_isInvertible (fun p ↦ (B p).1) hBd
  have hCi := vertical_derivative_isInvertible (fun p ↦ (C p).1) hCd
  let u := hB1.implicitFunction (by simp) hBi
  let v := hC1.implicitFunction (by simp) hCi
  have hu0 : u 0 = 0 := hB1.implicitFunction_apply_self _ hBi
  have hv0 : v 0 = 0 := hC1.implicitFunction_apply_self _ hCi
  have hu : ContDiffAt ℝ ∞ u 0 := hB1.contDiffAt_implicitFunction _ hBi
  have hv : ContDiffAt ℝ ω v 0 := hC1.contDiffAt_implicitFunction _ hCi
  have hUroot : ∀ᶠ x in 𝓝 (0 : ℝ), (B (x, u x)).1 = 0 := by
    simpa only [hBfirst] using hB1.eventually_apply_implicitFunction (by simp) hBi
  have hUgraph : ∀ᶠ p in 𝓝 ((0, 0) : ℝ × ℝ), (B p).1 = 0 ↔ p.2 = u p.1 := by
    filter_upwards [hB1.eventually_apply_eq_iff_implicitFunction (by simp) hBi] with p hp
    change (B p).1 = (B (0, 0)).1 ↔ u p.1 = p.2 at hp
    rw [hBfirst] at hp
    exact hp.trans eq_comm
  have hVgraph : ∀ᶠ p in 𝓝 ((0, 0) : ℝ × ℝ), (C p).1 = 0 ↔ p.2 = v p.1 := by
    filter_upwards [hC1.eventually_apply_eq_iff_implicitFunction (by simp) hCi] with p hp
    change (C p).1 = (C (0, 0)).1 ↔ v p.1 = p.2 at hp
    rw [hCfirst] at hp
    exact hp.trans eq_comm
  have hUacc : HasAccumulatingZeros (fun x ↦ (B (x, u x)).2) 0 := by
    intro ε hε
    obtain ⟨r, hr, hrg⟩ := Metric.mem_nhds_iff.mp hUgraph
    obtain ⟨p, hp0, hpd, hpB⟩ := hacc (min r ε) (lt_min hr hε)
    have hpS : p.2 = u p.1 :=
      (hrg (Metric.mem_ball.mpr (hpd.trans_le (min_le_left _ _)))).mp (by simp [hpB])
    have hpn : p.1 ≠ 0 := by
      intro h
      exact hp0 (Prod.ext h (by simpa [h, hu0] using hpS))
    refine ⟨p.1, hpn, ?_, ?_⟩
    · have hh : dist p.1 0 ≤ dist p (0, 0) := by
        change dist p.1 0 ≤ max (dist p.1 0) (dist p.2 0)
        exact le_max_left _ _
      exact (hh.trans_lt hpd).trans_le (min_le_right _ _)
    · have hp' : (p.1, u p.1) = p := Prod.ext rfl hpS.symm
      simp [hp', hpB]
  have hBres : ContDiffAt ℝ ∞ (fun x ↦ (B (x, u x)).2) 0 := by
    have hBsnd : ContDiffAt ℝ ∞ (fun p ↦ (B p).2) (0, u 0) := by
      rw [hu0]
      exact contDiffAt_snd.comp _ hB
    have huGraph : ContDiffAt ℝ ∞ (fun t : ℝ ↦ (t, u t)) 0 := contDiffAt_id.prodMk hu
    have hres := hBsnd.fun_comp 0 huGraph
    exact hres
  have hCres : AnalyticAt ℝ (fun x ↦ (C (x, v x)).2) 0 := by
    have hCsnd : ContDiffAt ℝ ω (fun p ↦ (C p).2) (0, v 0) := by
      rw [hv0]
      exact contDiffAt_snd.comp _ hC.contDiffAt
    have hvGraph : ContDiffAt ℝ ω (fun t : ℝ ↦ (t, v t)) 0 := contDiffAt_id.prodMk hv
    exact (hCsnd.fun_comp 0 hvGraph).analyticAt
  exact ⟨v, hv0, hv.analyticAt,
    stationary_on_vacuum_side_of_analytic_comparison_graph
      hu.continuousAt hu0 hv.continuousAt hv0 hUroot hVgraph hagree hBres hUacc hCres⟩

/-- Interior points of the closure of stationary plateaus are accumulating roots, even before
any regularity of the center drift is used. -/
theorem accumulatingZeros_of_mem_closure_plateau {f : ℝ → ℝ} {x : ℝ}
    (hx : x ∈ closure (interior {y | f y = 0})) : HasAccumulatingZeros f x := by
  let W := interior {y | f y = 0}
  have hpre : Preperfect W := by
    simpa using (PerfectSpace.univ_preperfect (α := ℝ)).open_inter
      (show IsOpen W from isOpen_interior)
  have hacc : AccPt x (𝓟 W) := by
    by_cases h : x ∈ W
    · exact hpre x h
    · have heq : ({x} : Set ℝ)ᶜ ∩ W = W := by simp [h]
      rw [AccPt, nhdsWithin, inf_assoc, inf_principal, heq]
      exact mem_closure_iff_clusterPt.mp hx
  intro ε hε
  obtain ⟨y, hy, hyx⟩ := accPt_iff_nhds.mp hacc (Metric.ball x ε) (Metric.ball_mem_nhds x hε)
  exact ⟨y, hyx, hy.1, (show y ∈ {z | f z = 0} from interior_subset hy.2)⟩

/-- The center source and the center drift cannot simultaneously be nonzero. If the local
vacuum strips turn accumulating stationary roots into stationary plateaus, then the accumulating
roots in the interval are precisely the closure of the plateaus. -/
theorem stationary_accumulation_iff_plateau_closure
    {f source : ℝ → ℝ} {l r : ℝ}
    (hsource : ContinuousOn source (Ioo l r))
    (hproduct : ∀ y ∈ Ioo l r, f y * source y = 0)
    (hvacuum : ∀ x ∈ Ioo l r, HasAccumulatingZeros f x →
      (∀ᶠ y in 𝓝 x, source y = 0) → x ∈ interior {y | f y = 0}) :
    ∀ x ∈ Ioo l r, HasAccumulatingZeros f x ↔ x ∈ closure (interior {y | f y = 0}) := by
  intro x hx
  refine ⟨?_, accumulatingZeros_of_mem_closure_plateau⟩
  intro hacc
  by_contra hxA
  have hsrc_zero (y : ℝ) (hy : y ∈ Ioo l r)
      (hyA : y ∉ closure (interior {z | f z = 0})) : source y = 0 := by
    by_contra hne
    have hsn := (hsource.continuousAt (isOpen_Ioo.mem_nhds hy)).eventually_ne hne
    have hplateau : ∀ᶠ z in 𝓝 y, f z = 0 := by
      filter_upwards [hsn, isOpen_Ioo.mem_nhds hy] with z hsz hz
      exact (mul_eq_zero.mp (hproduct z hz)).resolve_right hsz
    exact hyA (subset_closure (mem_interior_iff_mem_nhds.mpr hplateau))
  have hAopen : IsOpen (closure (interior {z | f z = 0}))ᶜ := isClosed_closure.isOpen_compl
  have hsrc : ∀ᶠ y in 𝓝 x, source y = 0 := by
    filter_upwards [isOpen_Ioo.mem_nhds hx, hAopen.mem_nhds hxA] with y hy hyA
    exact hsrc_zero y hy hyA
  exact hxA (subset_closure (hvacuum x hx hacc hsrc))

private theorem interval_covered_by_closed_without_gaps
    {A : Set ℝ} {l r : ℝ} (hA : IsClosed A)
    (hn : (A ∩ Ioo l r).Nonempty)
    (hright : ∀ p ∈ Ioo l r, p ∈ A → ∀ x ∈ Ioo l r, p < x → ¬ Ioo p x ⊆ Aᶜ)
    (hleft : ∀ p ∈ Ioo l r, p ∈ A → ∀ x ∈ Ioo l r, x < p → ¬ Ioo x p ⊆ Aᶜ) :
    Ioo l r ⊆ A := by
  intro x hx
  by_contra hxA
  obtain ⟨a, ha, haI⟩ := hn
  have hax : a ≠ x := fun heq ↦ hxA (heq ▸ ha)
  rcases lt_or_gt_of_ne hax with hlt | hgt
  · let C := A ∩ Icc a x
    have hc : IsClosed C := hA.inter isClosed_Icc
    have hC : C.Nonempty := ⟨a, ha, le_rfl, hlt.le⟩
    have hb : BddAbove C := ⟨x, fun y hy ↦ hy.2.2⟩
    have hp : sSup C ∈ C := hc.csSup_mem hC hb
    have hpI : sSup C ∈ Ioo l r := ⟨haI.1.trans_le hp.2.1, hp.2.2.trans_lt hx.2⟩
    have hpx : sSup C < x := lt_of_le_of_ne hp.2.2 (fun heq ↦ hxA (heq ▸ hp.1))
    apply hright (sSup C) hpI hp.1 x hx hpx
    intro y hy hyA
    have hyC : y ∈ C := ⟨hyA, hp.2.1.trans hy.1.le, hy.2.le⟩
    exact (not_lt_of_ge (le_csSup hb hyC)) hy.1
  · let C := A ∩ Icc x a
    have hc : IsClosed C := hA.inter isClosed_Icc
    have hC : C.Nonempty := ⟨a, ha, hgt.le, le_rfl⟩
    have hb : BddBelow C := ⟨x, fun y hy ↦ hy.2.1⟩
    have hp : sInf C ∈ C := hc.csInf_mem hC hb
    have hpI : sInf C ∈ Ioo l r := ⟨hx.1.trans_le hp.2.1, hp.2.2.trans_lt haI.2⟩
    have hxp : x < sInf C := lt_of_le_of_ne hp.2.1 (fun heq ↦ hxA (heq.symm ▸ hp.1))
    apply hleft (sInf C) hpI hp.1 x hx hxp
    intro y hy hyA
    have hyC : y ∈ C := ⟨hyA, hy.1.le, hy.2.le.trans hp.2.2⟩
    exact (not_lt_of_ge (csInf_le hb hyC)) hy.2

/-- When the wall continuation forbids a vacuum gap adjoining an interior accumulating root,
the center drift vanishes on the whole interval, or has no accumulating roots inside it. -/
theorem stationary_interval_dichotomy
    {f : ℝ → ℝ} {l r : ℝ}
    (hf : ContinuousOn f (Ioo l r))
    (hacc : ∀ x ∈ Ioo l r, HasAccumulatingZeros f x ↔ x ∈ closure (interior {y | f y = 0}))
    (hright : ∀ p ∈ Ioo l r, HasAccumulatingZeros f p →
      ∀ x ∈ Ioo l r, p < x → ¬ Ioo p x ⊆ (closure (interior {y | f y = 0}))ᶜ)
    (hleft : ∀ p ∈ Ioo l r, HasAccumulatingZeros f p →
      ∀ x ∈ Ioo l r, x < p → ¬ Ioo x p ⊆ (closure (interior {y | f y = 0}))ᶜ) :
    (∀ x ∈ Ioo l r, f x = 0) ∨ (∀ x ∈ Ioo l r, ¬ HasAccumulatingZeros f x) := by
  let A := closure (interior {y | f y = 0})
  by_cases hn : (A ∩ Ioo l r).Nonempty
  · left
    have hcover : Ioo l r ⊆ A :=
      interval_covered_by_closed_without_gaps isClosed_closure hn
        (fun p hp hpA ↦ hright p hp ((hacc p hp).mpr hpA))
        (fun p hp hpA ↦ hleft p hp ((hacc p hp).mpr hpA))
    intro x hx
    exact zero_of_accumulatingZeros (hf.continuousAt (isOpen_Ioo.mem_nhds hx))
      ((hacc x hx).mpr (hcover hx))
  · right
    intro x hx hxa
    exact hn ⟨x, (hacc x hx).mp hxa, hx⟩

/-- A free right end of a stationary interval is incoming if the stationary dichotomy holds
on every backward-trapped subinterval. -/
theorem right_free_end_incoming_of_trapped_dichotomy
    {f : ℝ → ℝ} {a e b : ℝ}
    (hae : a < e) (hstationary : ∀ t ∈ Icc a e, f t = 0)
    (hgap : ∀ t ∈ Ioo e b, f t ≠ 0)
    (hdichotomy : ∀ l r, a ≤ l → r ≤ b → l < r → f l ≤ 0 → 0 ≤ f r →
      (∀ x ∈ Ioo l r, f x = 0) ∨ (∀ x ∈ Ioo l r, ¬ HasAccumulatingZeros f x)) :
    ∀ t ∈ Ioo e b, f t < 0 := by
  intro t ht
  by_contra! hpos
  have hal : f a = 0 := hstationary a ⟨le_rfl, hae.le⟩
  rcases hdichotomy a t le_rfl ht.2.le (hae.trans ht.1) hal.le hpos with hz | hno
  · apply hgap ((e + t) / 2) ⟨by linarith [ht.1], by linarith [ht.1, ht.2]⟩
    exact hz ((e + t) / 2) ⟨by linarith [ht.1], by linarith [ht.1]⟩
  · have hy : (a + e) / 2 ∈ Ioo a e := ⟨by linarith, by linarith⟩
    apply hno ((a + e) / 2) ⟨hy.1, hy.2.trans ht.1⟩
    apply accumulatingZeros_of_mem_closure_plateau
    apply subset_closure
    apply mem_interior_iff_mem_nhds.mpr
    filter_upwards [isOpen_Ioo.mem_nhds hy] with x hx
    exact hstationary x ⟨hx.1.le, hx.2.le⟩

/-- A forward-inverse flow relation and the time-n contraction of the cap's measure imply
the set of points staying in the cap for all integer forward times has measure zero. -/
theorem measure_forward_trapped_eq_zero {α : Type*} [MeasurableSpace α]
    (μ : Measure α) (A : Set α) (forward backward : ℕ → α → α) {r : ℝ≥0∞}
    (hr : r < 1) (hA : μ A ≠ ⊤)
    (hinverse : ∀ n : ℕ, Function.LeftInverse (backward n) (forward n))
    (hscale : ∀ n : ℕ, μ (backward n '' A) ≤ r ^ n * μ A) :
    μ {x | ∀ n : ℕ, forward n x ∈ A} = 0 := by
  have hlim : Tendsto (fun n : ℕ ↦ r ^ n * μ A) atTop (𝓝 0) := by
    simpa using
      ENNReal.Tendsto.mul_const (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hr) (Or.inr hA)
  apply le_antisymm ?_ (zero_le _)
  apply ge_of_tendsto' hlim
  intro n
  apply (measure_mono ?_).trans (hscale n)
  intro x hx
  exact ⟨forward n x, hx n, hinverse n x⟩

/-- The numerical contradiction at the end of the cap flux proof. Area is bounded below
uniformly and above by a fixed multiple of connector lengths tending to zero. -/
theorem flux_incompatible_with_positive_area_lower_bound
    (area length : ℕ → ℝ) (C δ : ℝ) (hδ : 0 < δ)
    (hlength : Tendsto length atTop (𝓝 0))
    (hlower : ∀ n, δ ≤ area n)
    (hflux : ∀ n, (3 / 2 : ℝ) * area n ≤ C * length n) : False := by
  have hlim : Tendsto (fun n ↦ C * length n) atTop (𝓝 0) := by
    simpa using hlength.const_mul C
  have hzero : (3 / 2 : ℝ) * δ ≤ 0 := by
    apply ge_of_tendsto' hlim
    intro n
    linarith [hlower n, hflux n]
  linarith

end CriticalEuler.Geometry

#print axioms CriticalEuler.Geometry.iteratedDeriv_eq_zero_of_accumulatingZeros
#print axioms CriticalEuler.Geometry.analytic_residual_zero_of_matching_derivatives
#print axioms CriticalEuler.Geometry.iteratedFDeriv_eq_of_eqOn_open_side
#print axioms CriticalEuler.Geometry.analytic_residual_zero_of_one_sided_eq
#print axioms CriticalEuler.Geometry.stationary_on_vacuum_side_of_analytic_comparison_graph
#print axioms CriticalEuler.Geometry.analytic_stationary_half_arc_in_flattened_wall
#print axioms CriticalEuler.Geometry.accumulatingZeros_of_mem_closure_plateau
#print axioms CriticalEuler.Geometry.stationary_accumulation_iff_plateau_closure
#print axioms CriticalEuler.Geometry.stationary_interval_dichotomy
#print axioms CriticalEuler.Geometry.right_free_end_incoming_of_trapped_dichotomy
#print axioms CriticalEuler.Geometry.measure_forward_trapped_eq_zero
#print axioms CriticalEuler.Geometry.flux_incompatible_with_positive_area_lower_bound
