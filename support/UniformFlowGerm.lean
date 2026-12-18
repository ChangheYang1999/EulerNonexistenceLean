import HolomorphicFlowContinuation

/-! Compactness gives uniform holomorphic disks without choosing a global extension. -/

open Complex Filter Function Metric Set
open scoped Topology

namespace CriticalEuler.UniformFlowGerm

open HolomorphicFlowContinuation

noncomputable section

set_option backward.isDefEq.respectTransparency false

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

private theorem realPair_dist (p q : ℝ × ℝ) : dist (realPair p) (realPair q) = dist p q := by
  change max (dist (p.1 : ℂ) (q.1 : ℂ)) (dist (p.2 : ℂ) (q.2 : ℂ)) =
    max (dist p.1 q.1) (dist p.2 q.2)
  rw [Complex.isometry_ofReal.dist_eq, Complex.isometry_ofReal.dist_eq]

private theorem joint_germ_bound_at {Y : ℝ × ℝ → E} {p : ℝ × ℝ} (h : HasJointGerm Y p.1 p.2) :
    ∃ R > 0, ∃ H : ℂ × ℂ → E,
      AnalyticOnNhd ℂ H (ball (realPair p) (3*R)) ∧
      EqOn (H ∘ realPair) Y (ball p (3*R)) ∧
      ∀ z ∈ ball (realPair p) (3*R), ‖H z‖ ≤ ‖Y p‖ + 1 := by
  obtain ⟨H,hH,hEq⟩ := h
  have hY : H (realPair p) = Y p := hEq.eq_of_nhds
  obtain ⟨r₁,hr₁,hA⟩ := Metric.mem_nhds_iff.mp hH.eventually_analyticAt
  obtain ⟨r₂,hr₂,hR⟩ := Metric.mem_nhds_iff.mp hEq
  have hNear : ∀ᶠ z in 𝓝 (realPair p), ‖H z‖ < ‖Y p‖ + 1 := by
    apply hH.continuousAt.norm.eventually_lt continuousAt_const
    rw [hY]
    linarith
  obtain ⟨r₃,hr₃,hB⟩ := Metric.mem_nhds_iff.mp hNear
  let R := min r₁ (min r₂ r₃) / 3
  refine ⟨R,div_pos (lt_min hr₁ (lt_min hr₂ hr₃)) (by norm_num),H,?_⟩
  have hrad : 3 * R = min r₁ (min r₂ r₃) := by dsimp [R]; ring
  rw [hrad]
  refine ⟨fun z hz => hA (ball_subset_ball (min_le_left _ _) hz),
    fun z hz => hR (ball_subset_ball ((min_le_right _ _).trans (min_le_left _ _)) hz),
    fun z hz => ?_⟩
  have hlt : ‖H z‖ < ‖Y p‖ + 1 :=
    hB (ball_subset_ball ((min_le_right _ _).trans (min_le_right _ _)) hz)
  exact hlt.le

/-- Every point of the compact real collar has a holomorphic representative on
a complex ball with a common radius and bound. The representatives agree with
the given real flow on the corresponding closed real balls. -/
theorem uniform_bounded_joint_germs {Y : ℝ × ℝ → E} {K : Set (ℝ × ℝ)}
    (hK : IsCompact K) (hG : ∀ p ∈ K, HasJointGerm Y p.1 p.2) :
    ∃ r > 0, ∃ M > 0, ∀ p ∈ K, ∃ H : ℂ × ℂ → E,
      AnalyticOnNhd ℂ H (closedBall (realPair p) (2*r)) ∧
      EqOn (H ∘ realPair) Y (closedBall p (2*r)) ∧
      ∀ z ∈ closedBall (realPair p) (2*r), ‖H z‖ ≤ M := by
  classical
  by_cases hKn : K.Nonempty
  · choose R HR H hH using fun p : K => joint_germ_bound_at (hG p p.2)
    let U := fun p : K => ball p.val (R p)
    have hCover : K ⊆ ⋃ p, U p := by
      intro p hp
      exact mem_iUnion.mpr ⟨⟨p,hp⟩,mem_ball_self (HR ⟨p,hp⟩)⟩
    obtain ⟨S,hS⟩ := hK.elim_finite_subcover U (fun _ => isOpen_ball) hCover
    have hSnonempty : S.Nonempty := by
      obtain ⟨p,hp⟩ := hKn
      have hm := hS hp
      simp only [mem_iUnion] at hm
      obtain ⟨k,hk,_⟩ := hm
      exact ⟨k,hk⟩
    obtain ⟨k,hk,hMin⟩ := S.exists_min_image R hSnonempty
    let r := R k
    let M := 1 + ∑ d ∈ S, (‖Y d.val‖ + 1)
    have hM : 0 < M := by unfold M; positivity
    refine ⟨r,HR k,M,hM,?_⟩
    intro p hp
    have hpS := hS hp
    simp only [mem_iUnion] at hpS
    obtain ⟨d,hd,hpd⟩ := hpS
    have hrd : r ≤ R d := hMin d hd
    have hDist : dist p d.val < R d := hpd
    have hDistC : dist (realPair p) (realPair d.val) < R d := by rw [realPair_dist]; exact hDist
    have hrSub : closedBall p (2*r) ⊆ ball d.val (3*R d) := by
      intro q hq
      change dist q d.val < 3*R d
      have hq' : dist q p ≤ 2*r := hq
      exact (dist_triangle q p d.val).trans_lt (by linarith)
    have hrSubC : closedBall (realPair p) (2*r) ⊆ ball (realPair d.val) (3*R d) := by
      intro z hz
      change dist z (realPair d.val) < 3*R d
      have hz' : dist z (realPair p) ≤ 2*r := hz
      exact (dist_triangle z (realPair p) (realPair d.val)).trans_lt (by linarith)
    have hMd : ‖Y d.val‖ + 1 ≤ M := by
      have hs := Finset.single_le_sum (f := fun d : K => ‖Y d.val‖ + 1)
        (fun i _ => by positivity) hd
      exact hs.trans (le_add_of_nonneg_left (by norm_num))
    exact ⟨H d, (hH d).1.mono hrSubC, (hH d).2.1.mono hrSub,
      fun z hz => ((hH d).2.2 z (hrSubC hz)).trans hMd⟩
  · refine ⟨1,by norm_num,1,by norm_num,?_⟩
    exact fun p hp => False.elim (hKn ⟨p,hp⟩)

/-- A compact set of the real entrance family has uniformly bounded local
holomorphic representatives as soon as its entrance trace is analytic. -/
theorem uniform_joint_germs_along_real_flow {B : E → E} {Y : ℝ × ℝ → E}
    {T I : Set ℝ} (hT : IsOpen T) (hOrd : OrdConnected T) (hI : IsOpen I)
    (hY : ContinuousOn Y (T ×ˢ I))
    (hODE : ∀ t ∈ T, ∀ b ∈ I, HasDerivAt (fun u => Y (u,b)) (B (Y (t,b))) t)
    {a : ℝ} (ha : a ∈ T) (hB : ∀ t ∈ T, ∀ b ∈ I, AnalyticAt ℂ B (Y (t,b)))
    (hEntrance : ∀ b ∈ I, HasSliceGerm Y a b)
    {K : Set (ℝ × ℝ)} (hK : IsCompact K) (hKT : K ⊆ T ×ˢ I) :
    ∃ r > 0, ∃ M > 0, ∀ p ∈ K, ∃ H : ℂ × ℂ → E,
      AnalyticOnNhd ℂ H (closedBall (realPair p) (2*r)) ∧
      EqOn (H ∘ realPair) Y (closedBall p (2*r)) ∧
      ∀ z ∈ closedBall (realPair p) (2*r), ‖H z‖ ≤ M := by
  apply uniform_bounded_joint_germs hK
  intro p hp
  have hm := hKT hp
  exact joint_germs_along_real_trajectory hT hOrd hI hY hODE ha hm.2
    (fun t ht => hB t ht p.2 hm.2) (hEntrance p.2 hm.2) p.1 hm.1


end

end CriticalEuler.UniformFlowGerm

#print axioms CriticalEuler.UniformFlowGerm.uniform_bounded_joint_germs

#print axioms CriticalEuler.UniformFlowGerm.uniform_joint_germs_along_real_flow
