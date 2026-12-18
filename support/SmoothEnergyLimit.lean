import MollifierC1
import EllipticEnergy
import Mathlib.Topology.UniformSpace.UniformConvergenceTopology

/-! The physical first-order div–curl estimate for C¹ fields supported inside a box. -/

open Filter MeasureTheory Metric Set
open scoped Topology

namespace CriticalEuler.SmoothEnergyLimit

open EllipticEnergy

private theorem integral_tendsto_of_uniform {s : Set Plane} (hs : IsCompact s)
    {F : ℕ → Scalar} {f : Scalar} (hf : ContinuousOn f s)
    (hF : ∀ n, ContinuousOn (F n) s) (hconv : TendstoUniformlyOn F f atTop s) :
    Tendsto (fun n => ∫ x in s, F n x) atTop (𝓝 (∫ x in s, f x)) := by
  rw [Metric.tendsto_nhds, tendstoUniformlyOn_iff] at *
  intro ε hε
  let δ := ε / (volume.real s + 1)
  have hδ : 0 < δ := by dsimp [δ]; positivity
  filter_upwards [hconv δ hδ] with n hn
  rw [dist_eq_norm, ← integral_sub ((hF n).integrableOn_compact hs) (hf.integrableOn_compact hs)]
  have h := norm_setIntegral_le_of_norm_le_const (μ := volume)
    (f := fun x => F n x - f x) (C := δ) hs.measure_lt_top
    (fun x hx => by simpa [dist_eq_norm, norm_sub_rev] using (hn x hx).le)
  apply h.trans_lt
  have he : δ * (volume.real s + 1) = ε := by
    dsimp [δ]
    field_simp
  linarith

private theorem uniform_continuous_expression {E : Type*} [NormedAddCommGroup E]
    [ProperSpace E] {s : Set Plane} (hs : IsCompact s)
    {F : ℕ → Plane → E} {f : Plane → E} (hf : ContinuousOn f s)
    (hconv : TendstoUniformlyOn F f atTop s) (g : E → ℝ) (hg : Continuous g) :
    TendstoUniformlyOn (fun n x => g (F n x)) (fun x => g (f x)) atTop s := by
  obtain ⟨C, hC⟩ := hs.bddAbove_image (continuous_norm.comp_continuousOn hf)
  let R := |C| + 1
  have hmaps (x : Plane) (hx : x ∈ s) : f x ∈ closedBall (0 : E) R := by
    rw [mem_closedBall, dist_zero_right]
    have h := hC (mem_image_of_mem (fun x => ‖f x‖) hx)
    dsimp [R]
    linarith [le_abs_self C]
  have hev : ∀ᶠ n in atTop, ∀ x ∈ s, F n x ∈ closedBall (0 : E) R := by
    rw [tendstoUniformlyOn_iff] at hconv
    filter_upwards [hconv 1 zero_lt_one] with n hn x hx
    rw [mem_closedBall, dist_zero_right]
    have ht : ‖F n x‖ ≤ ‖f x‖ + ‖F n x - f x‖ := by
      simpa only [add_comm (f x) (F n x - f x), sub_add_cancel] using
        norm_add_le (f x) (F n x - f x)
    have he := hn x hx
    rw [dist_eq_norm, norm_sub_rev] at he
    have hb := hC (mem_image_of_mem (fun x => ‖f x‖) hx)
    dsimp [R]
    linarith [le_abs_self C]
  have hu : UniformContinuousOn g (closedBall (0 : E) R) :=
    (isCompact_closedBall _ _).uniformContinuousOn_of_continuous hg.continuousOn
  exact UniformContinuousOn.comp_tendstoUniformlyOn_eventually hev hmaps hu hconv

private theorem uniform_prod_same {E F : Type*} [PseudoMetricSpace E] [PseudoMetricSpace F]
    {U : ℕ → Plane → E} {u : Plane → E} {V : ℕ → Plane → F} {v : Plane → F}
    {s : Set Plane} (hu : TendstoUniformlyOn U u atTop s)
    (hv : TendstoUniformlyOn V v atTop s) :
    TendstoUniformlyOn (fun n x => (U n x, V n x)) (fun x => (u x, v x)) atTop s := by
  rw [tendstoUniformlyOn_iff] at *
  intro ε hε
  filter_upwards [hu ε hε, hv ε hε] with n h₁ h₂ x hx
  rw [Prod.dist_eq, max_lt_iff]
  exact ⟨h₁ x hx, h₂ x hx⟩

private abbrev Payload := ℝ × ℝ × ℝ × ℝ × ℝ × ℝ

private noncomputable def dataAt (u v : Scalar) (p : Plane) : Payload :=
  (p.1, u p, first u p, second u p, first v p, second v p)

private noncomputable def gradSq (p : Payload) : ℝ :=
  p.2.2.1 ^ 2 + p.2.2.2.1 ^ 2 + p.2.2.2.2.1 ^ 2 + p.2.2.2.2.2 ^ 2

private noncomputable def opSq (p : Payload) : ℝ :=
  (p.2.2.1 + p.2.2.2.2.2) ^ 2 + (p.2.2.2.1 - 2 * p.1 * p.2.2.2.2.1) ^ 2

private noncomputable def massSq (p : Payload) : ℝ := p.2.1 ^ 2

private theorem data_continuous {u v : Scalar} (hu : ContDiff ℝ 1 u) (hv : ContDiff ℝ 1 v) :
    Continuous (dataAt u v) := by
  have h₁ := hu.continuous_fderiv one_ne_zero
  have h₂ := hv.continuous_fderiv one_ne_zero
  exact continuous_fst.prodMk (hu.continuous.prodMk
    ((h₁.clm_apply continuous_const).prodMk ((h₁.clm_apply continuous_const).prodMk
      ((h₂.clm_apply continuous_const).prodMk (h₂.clm_apply continuous_const)))))

private theorem support_zeroTrace {u : Scalar} {a b : Plane}
    (hs : Function.support u ⊆ Ioo a.1 b.1 ×ˢ Ioo a.2 b.2) : ZeroTrace u a b := by
  constructor <;> intro x hx
  · by_contra! h
    exact (hs h).1.1.false
  · by_contra! h
    exact (hs h).1.2.false
  · by_contra! h
    exact (hs h).2.1.false
  · by_contra! h
    exact (hs h).2.2.false

/-- The exact coercive div–curl estimate passes to C¹ fields with compact support
strictly inside the box. Both components can be mollified without changing the
boundary trace; all integrals converge by simultaneous uniform C¹ convergence. -/
theorem rectangle_elliptic_energy_C1 {u v : Scalar}
    (hu : ContDiff ℝ 1 u) (hv : ContDiff ℝ 1 v) {a b : Plane} (hab : a ≤ b)
    {δ m : ℝ} (hδ : 0 < δ) (hm : 0 < m) (hma : m ≤ a.1)
    (hsu : Function.support u ⊆ Icc (a + (δ, δ)) (b - (δ, δ)))
    (hsv : Function.support v ⊆ Icc (a + (δ, δ)) (b - (δ, δ))) :
    let c := min 1 (min (4 * m ^ 2) m)
    0 < c ∧ c * (∫ p in Icc a b, gradientSquares u v p) ≤
      max (2 * b.1) 1 * (∫ p in Icc a b, operatorSquares u v p) +
      (4 / m) * (∫ p in Icc a b, u p ^ 2) := by
  intro c
  obtain ⟨U, hUc, hUs, hU, hU1, hU2⟩ := MollifierC1.compact_box_C1_approximation hδ hu hsu
  obtain ⟨V, hVc, hVs, hV, hV1, hV2⟩ := MollifierC1.compact_box_C1_approximation hδ hv hsv
  let R := Icc a b
  have huOn : TendstoUniformlyOn U u atTop R := hU.tendstoUniformlyOn
  have hU1On : TendstoUniformlyOn (fun n => first (U n)) (first u) atTop R :=
    hU1.tendstoUniformlyOn
  have hU2On : TendstoUniformlyOn (fun n => second (U n)) (second u) atTop R :=
    hU2.tendstoUniformlyOn
  have hV1On : TendstoUniformlyOn (fun n => first (V n)) (first v) atTop R :=
    hV1.tendstoUniformlyOn
  have hV2On : TendstoUniformlyOn (fun n => second (V n)) (second v) atTop R :=
    hV2.tendstoUniformlyOn
  have hS : TendstoUniformlyOn (fun _ : ℕ => Prod.fst : ℕ → Plane → ℝ) Prod.fst atTop R :=
    tendstoUniformlyOn_iff.mpr (fun ε hε => Eventually.of_forall fun _ _ _ => by simpa using hε)
  have hData : TendstoUniformlyOn (fun n => dataAt (U n) (V n)) (dataAt u v) atTop R :=
    uniform_prod_same hS (uniform_prod_same huOn (uniform_prod_same hU1On
      (uniform_prod_same hU2On (uniform_prod_same hV1On hV2On))))
  have hDataCont := (data_continuous hu hv).continuousOn (s := R)
  have hDataContN : ∀ n, ContinuousOn (dataAt (U n) (V n)) R := fun n =>
    (data_continuous ((hUc n).of_le (by decide)) ((hVc n).of_le (by decide))).continuousOn
  have hL (g : Payload → ℝ) (hg : Continuous g) :
      Tendsto (fun n => ∫ x in R, g (dataAt (U n) (V n) x)) atTop
        (𝓝 (∫ x in R, g (dataAt u v x))) :=
    integral_tendsto_of_uniform isCompact_Icc (hg.comp_continuousOn hDataCont)
      (fun n => hg.comp_continuousOn (hDataContN n))
      (uniform_continuous_expression isCompact_Icc hDataCont hData g hg)
  have hg : Continuous gradSq := by unfold gradSq; fun_prop
  have ho : Continuous opSq := by unfold opSq; fun_prop
  have hmass : Continuous massSq := by unfold massSq; fun_prop
  have hComp (n : ℕ) := rectangle_elliptic_energy (hUc n) (hVc n) hab
    (support_zeroTrace (hUs n)) hm hma
  refine ⟨(hComp 0).1, ?_⟩
  exact le_of_tendsto_of_tendsto ((hL gradSq hg).const_mul c)
    (((hL opSq ho).const_mul (max (2 * b.1) 1)).add ((hL massSq hmass).const_mul (4 / m)))
    (Eventually.of_forall fun n => (hComp n).2)

end CriticalEuler.SmoothEnergyLimit

#print axioms CriticalEuler.SmoothEnergyLimit.rectangle_elliptic_energy_C1
