import UniformFlowGerm
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Convex.PathConnected

/-! Glue uniformly bounded complex representatives of a real trajectory family. -/

open Complex Filter Function Metric Set
open scoped Topology

namespace CriticalEuler.GlobalFlowGerm

open HolomorphicFlowContinuation UniformFlowGerm

noncomputable section

set_option backward.isDefEq.respectTransparency false

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

private theorem realPair_dist (p q : ℝ × ℝ) : dist (realPair p) (realPair q) = dist p q := by
  change max (dist (p.1 : ℂ) (q.1 : ℂ)) (dist (p.2 : ℂ) (q.2 : ℂ)) =
    max (dist p.1 q.1) (dist p.2 q.2)
  rw [Complex.isometry_ofReal.dist_eq, Complex.isometry_ofReal.dist_eq]

private theorem mem_pair_ball {X Z : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Z]
    {p q : X × Z} {r : ℝ} : p ∈ ball q r ↔
      p.1 ∈ ball q.1 r ∧ p.2 ∈ ball q.2 r := by
  change max (dist p.1 q.1) (dist p.2 q.2) < r ↔ _
  exact max_lt_iff

private theorem real_re_in_ball {w : ℂ × ℂ} {p : ℝ × ℝ} {r : ℝ}
    (h : w ∈ ball (realPair p) r) : realPair (w.1.re,w.2.re) ∈ ball (realPair p) r := by
  have hOne (z : ℂ) (a : ℝ) : dist (z.re : ℂ) (a : ℂ) ≤ dist z (a : ℂ) := by
    rw [Complex.isometry_ofReal.dist_eq, Real.dist_eq, dist_eq_norm]
    simpa using Complex.abs_re_le_norm (z - (a : ℂ))
  obtain ⟨h₁,h₂⟩ := mem_pair_ball.mp h
  exact mem_pair_ball.mpr ⟨(hOne _ _).trans_lt h₁,(hOne _ _).trans_lt h₂⟩

private theorem eqOn_complex_ball_of_eqOn_real {F G : ℂ → E} {a r : ℝ} (hr : 0 < r)
    (hF : AnalyticOnNhd ℂ F (ball (a : ℂ) r)) (hG : AnalyticOnNhd ℂ G (ball (a : ℂ) r))
    (hEq : ∀ x ∈ ball a r, F (x : ℂ) = G (x : ℂ)) :
    EqOn F G (ball (a : ℂ) r) := by
  have hMap : Tendsto ((↑) : ℝ → ℂ) (𝓝[≠] a) (𝓝[≠] (a : ℂ)) := by
    refine tendsto_nhdsWithin_iff.mpr
      ⟨Complex.continuous_ofReal.continuousAt.tendsto.mono_left nhdsWithin_le_nhds,?_⟩
    filter_upwards [self_mem_nhdsWithin] with z hz
    simpa using hz
  apply hF.eqOn_of_preconnected_of_frequently_eq hG (convex_ball _ _).isPreconnected (mem_ball_self hr)
  apply hMap.frequently
  apply Eventually.frequently
  have hNear : ∀ᶠ x : ℝ in 𝓝[≠] a, x ∈ ball a r := mem_nhdsWithin_of_mem_nhds (ball_mem_nhds a hr)
  exact hNear.mono hEq

/-- Two holomorphic functions of two variables which coincide on the real
rectangle in a ball also coincide on the full complex ball. -/
theorem eqOn_joint_ball_of_eqOn_real {F G : ℂ × ℂ → E} {p : ℝ × ℝ} {r : ℝ} (hr : 0 < r)
    (hF : AnalyticOnNhd ℂ F (ball (realPair p) r))
    (hG : AnalyticOnNhd ℂ G (ball (realPair p) r))
    (hEq : EqOn (F ∘ realPair) (G ∘ realPair) (ball p r)) :
    EqOn F G (ball (realPair p) r) := by
  have hOne (y : ℝ) (hy : y ∈ ball p.2 r) :
      EqOn (fun z : ℂ => F (z,(y : ℂ))) (fun z : ℂ => G (z,(y : ℂ))) (ball (p.1 : ℂ) r) := by
    have hy' : (y : ℂ) ∈ ball (p.2 : ℂ) r := by
      simpa only [Metric.mem_ball, Complex.isometry_ofReal.dist_eq] using hy
    apply eqOn_complex_ball_of_eqOn_real hr
    · intro z hz
      exact (hF (z,(y : ℂ)) (mem_pair_ball.mpr ⟨hz,hy'⟩)).comp
        (f := fun z : ℂ => (z,(y : ℂ))) (analyticAt_id.prod analyticAt_const)
    · intro z hz
      exact (hG (z,(y : ℂ)) (mem_pair_ball.mpr ⟨hz,hy'⟩)).comp
        (f := fun z : ℂ => (z,(y : ℂ))) (analyticAt_id.prod analyticAt_const)
    · intro x hx
      exact hEq (show (x,y) ∈ ball p r from mem_pair_ball.mpr ⟨hx,hy⟩)
  intro z hz
  obtain ⟨hz₁,hz₂⟩ := mem_pair_ball.mp hz
  have hTwo : EqOn (fun a : ℂ => F (z.1,a)) (fun a : ℂ => G (z.1,a)) (ball (p.2 : ℂ) r) := by
    apply eqOn_complex_ball_of_eqOn_real hr
    · intro v hv
      exact (hF (z.1,v) (mem_pair_ball.mpr ⟨hz₁,hv⟩)).comp
        (f := fun v : ℂ => (z.1,v)) (analyticAt_const.prod analyticAt_id)
    · intro v hv
      exact (hG (z.1,v) (mem_pair_ball.mpr ⟨hz₁,hv⟩)).comp
        (f := fun v : ℂ => (z.1,v)) (analyticAt_const.prod analyticAt_id)
    · exact fun y hy => hOne y hy hz₁
  exact hTwo hz₂

private theorem eqOn_joint_overlap {Y : ℝ × ℝ → E} {F G : ℂ × ℂ → E}
    {p q : ℝ × ℝ} {r s : ℝ}
    (hF : AnalyticOnNhd ℂ F (ball (realPair p) r))
    (hG : AnalyticOnNhd ℂ G (ball (realPair q) s))
    (hFp : EqOn (F ∘ realPair) Y (ball p r))
    (hGq : EqOn (G ∘ realPair) Y (ball q s)) :
    EqOn F G (ball (realPair p) r ∩ ball (realPair q) s) := by
  let U := ball (realPair p) r ∩ ball (realPair q) s
  intro z hz
  let a := (z.1.re,z.2.re)
  have ha : realPair a ∈ U := ⟨real_re_in_ball hz.1,real_re_in_ball hz.2⟩
  have hUF : AnalyticOnNhd ℂ F U := hF.mono inter_subset_left
  have hUG : AnalyticOnNhd ℂ G U := hG.mono inter_subset_right
  have hUC : IsPreconnected U := ((convex_ball _ _).inter (convex_ball _ _)).isPreconnected
  obtain ⟨ε,hε,hSubset⟩ := Metric.mem_nhds_iff.mp ((isOpen_ball.inter isOpen_ball).mem_nhds ha)
  have hReal : EqOn (F ∘ realPair) (G ∘ realPair) (ball a ε) := by
    intro b hb
    have hbr : realPair b ∈ ball (realPair a) ε := by
      simpa only [Metric.mem_ball,realPair_dist] using hb
    have hbu := hSubset hbr
    have hbp : b ∈ ball p r := by simpa only [Metric.mem_ball,realPair_dist] using hbu.1
    have hbq : b ∈ ball q s := by simpa only [Metric.mem_ball,realPair_dist] using hbu.2
    exact (hFp hbp).trans (hGq hbq).symm
  have hEq := eqOn_joint_ball_of_eqOn_real hε (hUF.mono hSubset) (hUG.mono hSubset) hReal
  have hNear : ∀ᶠ w in 𝓝 (realPair a), w ∈ ball (realPair a) ε := ball_mem_nhds _ hε
  have hEq' : F =ᶠ[𝓝 (realPair a)] G := hNear.mono hEq
  exact hUF.eqOn_of_preconnected_of_eventuallyEq hUG hUC ha hEq' hz

variable [CompleteSpace E]

/-- Locally matched bounded representatives extend to one holomorphic map on
a common complex neighborhood of the compact real set. -/
theorem global_uniform_joint_extension {Y : ℝ × ℝ → E} {K : Set (ℝ × ℝ)}
    (hK : IsCompact K) (hG : ∀ p ∈ K, HasJointGerm Y p.1 p.2) :
    ∃ (G : ℂ × ℂ → E) (r M : ℝ), 0 < r ∧ 0 < M ∧ ∀ p ∈ K,
      AnalyticOnNhd ℂ G (closedBall (realPair p) r) ∧
      EqOn (G ∘ realPair) Y (closedBall p r) ∧
      ∀ z ∈ closedBall (realPair p) r, ‖G z‖ ≤ M := by
  classical
  obtain ⟨r,hr,M,hM,hLocal⟩ := uniform_bounded_joint_germs hK hG
  choose H hH using fun p : K => hLocal p.val p.2
  let D := ⋃ p : K, ball (realPair p.val) (2*r)
  let G (z : ℂ × ℂ) : E := if hz : z ∈ D then H (Classical.choose (mem_iUnion.mp hz)) z else 0
  have hEq (p : K) : EqOn G (H p) (ball (realPair p.val) (2*r)) := by
    intro z hz
    have hzD : z ∈ D := mem_iUnion.mpr ⟨p,hz⟩
    dsimp only [G]
    rw [dite_eq_left hzD]
    let q := Classical.choose (mem_iUnion.mp hzD)
    have hq : z ∈ ball (realPair q.val) (2*r) := Classical.choose_spec (mem_iUnion.mp hzD)
    have h := eqOn_joint_overlap ((hH q).1.mono ball_subset_closedBall)
      ((hH p).1.mono ball_subset_closedBall) ((hH q).2.1.mono ball_subset_closedBall)
      ((hH p).2.1.mono ball_subset_closedBall)
    exact h ⟨hq,hz⟩
  have hSubC (p : ℝ × ℝ) : closedBall (realPair p) r ⊆ ball (realPair p) (2*r) := by
    exact closedBall_subset_ball (by linarith)
  have hSubR (p : ℝ × ℝ) : closedBall p r ⊆ ball p (2*r) := by
    exact closedBall_subset_ball (by linarith)
  refine ⟨G,r,M,hr,hM,?_⟩
  intro p hp
  let q : K := ⟨p,hp⟩
  have hq := hEq q
  refine ⟨?_,?_,?_⟩
  · intro z hz
    have hb := hSubC p hz
    have hAn := (hH q).1 z (ball_subset_closedBall hb)
    exact hAn.congr ((hq.eventuallyEq_of_mem (isOpen_ball.mem_nhds hb)).symm)
  · intro x hx
    have hxR : realPair x ∈ ball (realPair p) (2*r) :=
      (show dist (realPair x) (realPair p) < 2*r from by rw [realPair_dist]; exact hSubR p hx)
    exact (hq hxR).trans ((hH q).2.1 (ball_subset_closedBall (hSubR p hx)))
  · intro z hz
    rw [hq (hSubC p hz)]
    exact (hH q).2.2 z (ball_subset_closedBall (hSubC p hz))

/-- The real analytic entrance trace and analytic ODE drift supply one
holomorphic flow extension with uniform local radius throughout a compact collar. -/
theorem global_uniform_joint_extension_along_flow {B : E → E} {Y : ℝ × ℝ → E}
    {T I : Set ℝ} (hT : IsOpen T) (hOrd : OrdConnected T) (hI : IsOpen I)
    (hY : ContinuousOn Y (T ×ˢ I))
    (hODE : ∀ t ∈ T, ∀ b ∈ I, HasDerivAt (fun u => Y (u,b)) (B (Y (t,b))) t)
    {a : ℝ} (ha : a ∈ T) (hB : ∀ t ∈ T, ∀ b ∈ I, AnalyticAt ℂ B (Y (t,b)))
    (hEntrance : ∀ b ∈ I, HasSliceGerm Y a b)
    {K : Set (ℝ × ℝ)} (hK : IsCompact K) (hKT : K ⊆ T ×ˢ I) :
    ∃ (G : ℂ × ℂ → E) (r M : ℝ), 0 < r ∧ 0 < M ∧ ∀ p ∈ K,
      AnalyticOnNhd ℂ G (closedBall (realPair p) r) ∧
      EqOn (G ∘ realPair) Y (closedBall p r) ∧
      ∀ z ∈ closedBall (realPair p) r, ‖G z‖ ≤ M := by
  apply global_uniform_joint_extension hK
  intro p hp
  have hm := hKT hp
  exact joint_germs_along_real_trajectory hT hOrd hI hY hODE ha hm.2
    (fun t ht => hB t ht p.2 hm.2) (hEntrance p.2 hm.2) p.1 hm.1


end

end CriticalEuler.GlobalFlowGerm

#print axioms CriticalEuler.GlobalFlowGerm.eqOn_joint_ball_of_eqOn_real
#print axioms CriticalEuler.GlobalFlowGerm.global_uniform_joint_extension

#print axioms CriticalEuler.GlobalFlowGerm.global_uniform_joint_extension_along_flow
