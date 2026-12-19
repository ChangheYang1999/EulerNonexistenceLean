import Mathlib
import Section2Global
import Section3Chart

/-!
# Section 3.3: Confinement near a minimum (`lem:confinement`)

Formalizes Lemma 14 (`lem:confinement`) of `main.tex`: shrinking the transverse chart
`X(b, s)` from Lemma 12 (`lem:fibers`) to a smaller open rectangle `Q₁ = (-b₁, b₁) × I`
inside `A`, every backward trajectory starting at `X(b, s)` on a positive regular level of `Θ`
is trapped in `X(Q₂)` and must satisfy `s ∈ S`. Consequently, `Θ(X(b, s)) = F(s) := Θ(q(s))`
on `Q₁` with `F'(s) = 0` for `s ∈ I \ S`.
-/

open Filter Set Function MeasureTheory Metric Topology
open scoped ContDiff NNReal

namespace CurrentEuler.Section3

open CurrentEuler.Section2
open CriticalEuler
open CriticalEuler.HalfDiskFlux
open CriticalEuler.ActualHalfDiskEnergy
open CriticalEuler.OffAxisChartEquations
open CriticalEuler.ActualEulerCap
open CriticalEuler.CapLevels
open scoped Classical

noncomputable section

/-- Confinement chart `Q₁ = (-b₁, b₁) × I` inside `chart.Q_star` satisfying Lemma 14
(`lem:confinement`, `eq:confinement-implication`, and `eq:fiber-source`). -/
structure ConfinementChart (U Ψ : Scalar) (L : ℝ) (E : EulerCap U Ψ L) (e : Plane) where
  chart : TransverseChart Ψ L E.domain e
  b₁ : ℝ
  s₁ : ℝ
  hb₁ : 0 < b₁
  hs₁ : 0 < s₁
  hb₁_lt : b₁ < chart.b_star
  hs₁_lt : s₁ < chart.s_star
  I : Set ℝ := Ioo (-s₁) s₁
  Q₁ : Set Plane := Ioo (-b₁) b₁ ×ˢ I
  hI_eq : I = Ioo (-s₁) s₁
  hQ₁_eq : Q₁ = Ioo (-b₁) b₁ ×ˢ I
  hI_sub : I ⊆ chart.I_star
  hQ₁_sub : Q₁ ⊆ chart.Q_star
  F_theta : ℝ → ℝ := fun s => angularMomentumSq U (chart.geom.q s)
  hF_eq : F_theta = fun s => angularMomentumSq U (chart.geom.q s)
  confinement_implication : ∀ p ∈ Q₁,
    IsPositiveRegularValue U L (angularMomentumSq U (chart.X p)) → p.2 ∈ chart.geom.S
  theta_eq_F : ∀ p ∈ Q₁, angularMomentumSq U (chart.X p) = F_theta p.2
  F_deriv_zero_off_S : ∀ s ∈ I \ chart.geom.S, deriv F_theta s = 0

private lemma not_countable_Ioo {a b : ℝ} (hab : a < b) : ¬ (Ioo a b).Countable := by
  intro hC
  haveI : Countable (Ioo a b) := Set.countable_coe_iff.mpr hC
  have hLe := Cardinal.mk_le_aleph0 (α := Ioo a b)
  rw [Cardinal.mk_Ioo_real hab] at hLe
  exact (not_le_of_gt Cardinal.aleph0_lt_continuum) hLe

private lemma countable_isolated_sub_Ioo {G : Plane → Plane} {q : ℝ → Plane} {I_st : Set ℝ}
    (hI_open : IsOpen I_st) (hq_cont : ContinuousOn q I_st) (hq_inj : InjOn q I_st) :
    {s ∈ I_st | G (q s) = 0 ∧ ¬ NonisolatedStationary G (q s)}.Countable := by
  let IsoSet : Set ℝ := {s ∈ I_st | G (q s) = 0 ∧ ¬ NonisolatedStationary G (q s)}
  have hStep : ∀ s : IsoSet, ∃ p : ℚ × ℚ,
      (p.1 : ℝ) < s.1 ∧ s.1 < (p.2 : ℝ) ∧ ∀ t ∈ IsoSet, (p.1 : ℝ) < t → t < (p.2 : ℝ) → t = s.1 := by
    rintro ⟨s, hs⟩
    have hs_notK : ¬ NonisolatedStationary G (q s) := hs.2.2
    have hs_notCl : q s ∉ closure ({p : Plane | G p = 0} \ {q s}) := fun hCl =>
      hs_notK ⟨hs.2.1, hCl⟩
    obtain ⟨V, hV_open, hqsV, hV_disj⟩ : ∃ V : Set Plane, IsOpen V ∧ q s ∈ V ∧
        V ∩ ({p : Plane | G p = 0} \ {q s}) = ∅ := by
      rw [mem_closure_iff_nhds] at hs_notCl
      push Not at hs_notCl
      rcases hs_notCl with ⟨W, hW, hDisj⟩
      rcases _root_.mem_nhds_iff.mp hW with ⟨V, hVW, hVo, hqsV⟩
      refine ⟨V, hVo, hqsV, eq_empty_iff_forall_notMem.mpr fun p hp => ?_⟩
      exact Set.eq_empty_iff_forall_notMem.mp hDisj p ⟨hVW hp.1, hp.2⟩
    have hPre_nhds : q ⁻¹' V ∩ I_st ∈ 𝓝 s :=
      Filter.inter_mem ((hq_cont.continuousAt (hI_open.mem_nhds hs.1)).preimage_mem_nhds
        (hV_open.mem_nhds hqsV)) (hI_open.mem_nhds hs.1)
    rcases Metric.mem_nhds_iff.mp hPre_nhds with ⟨ε, hε, hε_sub⟩
    obtain ⟨a, ha1, ha2⟩ := exists_rat_btwn (show s - ε < s by linarith)
    obtain ⟨b, hb1, hb2⟩ := exists_rat_btwn (show s < s + ε by linarith)
    refine ⟨(a, b), ha2, hb1, fun t ht hat htb => ?_⟩
    have ht_ball : t ∈ ball s ε := by
      rw [mem_ball, Real.dist_eq, abs_lt]
      exact ⟨by linarith, by linarith⟩
    have ht_V : q t ∈ V := (hε_sub ht_ball).1
    have ht_Ist : t ∈ I_st := (hε_sub ht_ball).2
    have hqt_eq : q t = q s := by
      by_contra hne
      have hMem : q t ∈ V ∩ ({p : Plane | G p = 0} \ {q s}) := ⟨ht_V, ht.2.1, hne⟩
      rw [hV_disj] at hMem
      exact hMem
    exact hq_inj ht_Ist hs.1 hqt_eq
  choose ratPair hRat using hStep
  have hInj : Function.Injective ratPair := by
    intro s₁ s₂ hEq
    have h1 := hRat s₁
    have h2 := hRat s₂
    rw [hEq] at h1
    exact Subtype.ext (h1.2.2 s₂.1 s₂.2 h2.1 h2.2.1).symm
  exact Set.countable_coe_iff.mp hInj.countable

private lemma stationaryArcAt_open_interval_in_S {Ψ : Scalar} {L : ℝ} {U_open : Set Plane} {e : Plane}
    (chart : TransverseChart Ψ L U_open e) {s_x : ℝ} (hsx : s_x ∈ chart.I_star)
    (hStat : StationaryArcAt (physicalAreaDrift Ψ) (chart.geom.q s_x)) :
    ∃ ε > 0, Ioo (s_x - ε) (s_x + ε) ⊆ chart.geom.S ∩ chart.I_star := by
  let G := physicalAreaDrift Ψ
  obtain ⟨e_arc, O_arc, hO_open, hp_O, hO_sub, he_snd, _, hArc_iff⟩ := hStat
  let r₀ : ℝ := (e_arc (chart.geom.q s_x)).1
  have he_eq : e_arc (chart.geom.q s_x) = (r₀, 0) := by ext <;> [rfl; exact he_snd]
  have hq_mem_UX : chart.geom.q s_x ∈ chart.U_X := by
    rw [← chart.X_init s_x hsx, chart.hU_X_eq]
    refine ⟨((0 : ℝ), s_x), ?_, rfl⟩
    rw [chart.hQ_star_eq]
    exact ⟨⟨neg_lt_zero.mpr chart.hb_star, chart.hb_star⟩, hsx⟩
  let U_c : Set Plane := O_arc ∩ chart.U_X ∩ e_arc.source
  have hU_c_open : IsOpen U_c := (hO_open.inter chart.U_X_open).inter e_arc.open_source
  have hq_Uc : chart.geom.q s_x ∈ U_c := ⟨⟨hp_O, hq_mem_UX⟩, hO_sub hp_O⟩
  have hr₀_tgt : (r₀, (0 : ℝ)) ∈ e_arc.target := by
    rw [← he_eq]
    exact e_arc.map_source (hO_sub hp_O)
  have hPre_open : IsOpen (e_arc.target ∩ e_arc.symm ⁻¹' U_c) :=
    e_arc.continuousOn_symm.isOpen_inter_preimage e_arc.open_target hU_c_open
  have hr₀_pre : (r₀, (0 : ℝ)) ∈ e_arc.target ∩ e_arc.symm ⁻¹' U_c := by
    refine ⟨hr₀_tgt, ?_⟩
    rw [mem_preimage, ← he_eq, e_arc.left_inv (hO_sub hp_O)]
    exact hq_Uc
  rcases Metric.mem_nhds_iff.mp (hPre_open.mem_nhds hr₀_pre) with ⟨δ_r, hδ_r, hδ_sub⟩
  let α : ℝ → Plane := fun r => e_arc.symm (r, 0)
  let φ : ℝ → ℝ := fun r => (chart.X_inv (α r)).2
  have hBall_sub : ∀ r ∈ Ioo (r₀ - δ_r) (r₀ + δ_r), (r, (0 : ℝ)) ∈ e_arc.target ∩ e_arc.symm ⁻¹' U_c := by
    intro r hr
    refine hδ_sub ?_
    change max (dist r r₀) (dist (0 : ℝ) 0) < δ_r
    rw [dist_self, max_eq_left dist_nonneg, Real.dist_eq, abs_lt]
    exact ⟨by linarith [hr.1], by linarith [hr.2]⟩
  have hα_U : ∀ r ∈ Ioo (r₀ - δ_r) (r₀ + δ_r), α r ∈ U_c := fun r hr => (hBall_sub r hr).2
  have hα_G0 : ∀ r ∈ Ioo (r₀ - δ_r) (r₀ + δ_r), G (α r) = 0 := by
    intro r hr
    rw [hArc_iff (α r) (hα_U r hr).1.1]
    have hE := e_arc.right_inv (hBall_sub r hr).1
    change (e_arc (α r)).2 = 0
    rw [hE]
  have hφ_Q : ∀ r ∈ Ioo (r₀ - δ_r) (r₀ + δ_r),
      chart.X_inv (α r) ∈ chart.Q_star ∧ (chart.X_inv (α r)).1 = 0 ∧ α r = chart.geom.q (φ r) := by
    intro r hr
    have hα_UX : α r ∈ chart.U_X := (hα_U r hr).1.2
    have hp_Q : chart.X_inv (α r) ∈ chart.Q_star := by
      rcases (chart.hU_X_eq ▸ hα_UX) with ⟨p, hpQ, hpEq⟩
      rw [← hpEq, chart.left_inv p hpQ]
      exact hpQ
    have hX_eq : chart.X (chart.X_inv (α r)) = α r := chart.right_inv (α r) hα_UX
    have hg0 : chart.geom.g (chart.X (chart.X_inv (α r))) = 0 := by
      rw [hX_eq]
      exact chart.geom.g_zero_of_G_zero _ (chart.U_X_sub hα_UX) (hα_G0 r hr)
    have hp1 : (chart.X_inv (α r)).1 = 0 := (chart.g_zero_eq_axis _ hp_Q).mp hg0
    have hp_I : φ r ∈ chart.I_star := by
      have hpQ' := hp_Q
      rw [chart.hQ_star_eq] at hpQ'
      exact hpQ'.2
    have hp_pair : chart.X_inv (α r) = ((0 : ℝ), φ r) := by ext <;> [exact hp1; rfl]
    refine ⟨hp_Q, hp1, ?_⟩
    rw [← hX_eq, hp_pair, chart.X_init (φ r) hp_I]
  have hα_inj : InjOn α (Ioo (r₀ - δ_r) (r₀ + δ_r)) := by
    intro r₁ hr₁ r₂ hr₂ hEq
    have h1 : e_arc (α r₁) = (r₁, (0 : ℝ)) := e_arc.right_inv (hBall_sub r₁ hr₁).1
    have h2 : e_arc (α r₂) = (r₂, (0 : ℝ)) := e_arc.right_inv (hBall_sub r₂ hr₂).1
    have h3 : (r₁, (0 : ℝ)) = (r₂, (0 : ℝ)) := h1.symm.trans ((congrArg e_arc hEq).trans h2)
    exact congrArg Prod.fst h3
  have hφ_S : ∀ r ∈ Ioo (r₀ - δ_r) (r₀ + δ_r), φ r ∈ chart.geom.S ∩ chart.I_star := by
    intro r hr
    have hp_Q := (hφ_Q r hr).1
    have hp_I : φ r ∈ chart.I_star := by rw [chart.hQ_star_eq] at hp_Q; exact hp_Q.2
    have hq_eq : chart.geom.q (φ r) = α r := (hφ_Q r hr).2.2.symm
    have hα_cont : ContinuousAt α r := by
      have hSymm_cont : ContinuousAt e_arc.symm (r, (0 : ℝ)) :=
        e_arc.continuousOn_symm.continuousAt (e_arc.open_target.mem_nhds (hBall_sub r hr).1)
      exact hSymm_cont.tendsto.comp (continuous_id.prodMk continuous_const).continuousAt.tendsto
    have hAcc : α r ∈ closure ({p : Plane | G p = 0} \ {α r}) := by
      rw [Metric.mem_closure_iff]
      intro η hη
      rcases Metric.mem_nhds_iff.mp
          (Filter.inter_mem (hα_cont.preimage_mem_nhds (ball_mem_nhds (α r) hη))
            (isOpen_Ioo.mem_nhds hr)) with ⟨γ, hγ, hγ_sub⟩
      let η₁ := min (γ / 2) ((r₀ + δ_r - r) / 2)
      have hη₁_pos : 0 < η₁ := lt_min (by positivity) (by linarith [hr.2])
      let r₁ := r + η₁
      have hr₁_ball : r₁ ∈ ball r γ := by
        rw [mem_ball, Real.dist_eq, abs_lt]
        have hLe : η₁ ≤ γ / 2 := min_le_left _ _
        exact ⟨by linarith, by linarith⟩
      have hr₁_Ioo : r₁ ∈ Ioo (r₀ - δ_r) (r₀ + δ_r) := (hγ_sub hr₁_ball).2
      have hr₁_ne : r₁ ≠ r := by linarith
      have hα_ne : α r₁ ≠ α r := fun hEq => hr₁_ne (hα_inj hr₁_Ioo hr hEq)
      exact ⟨α r₁, ⟨hα_G0 r₁ hr₁_Ioo, hα_ne⟩, dist_comm (α r₁) (α r) ▸ (hγ_sub hr₁_ball).1⟩
    have hK : NonisolatedStationary G (chart.geom.q (φ r)) := by
      rw [hq_eq]
      exact ⟨hα_G0 r hr, hAcc⟩
    have hMemS : φ r ∈ chart.geom.S := by
      rw [chart.geom.hS_eq]
      exact ⟨chart.hI_star_sub hp_I, hK⟩
    exact ⟨hMemS, hp_I⟩
  have hφ_cont : ContinuousOn φ (Ioo (r₀ - δ_r) (r₀ + δ_r)) := by
    intro r hr
    have hSymm_c : ContinuousAt e_arc.symm (r, (0 : ℝ)) :=
      e_arc.continuousOn_symm.continuousAt (e_arc.open_target.mem_nhds (hBall_sub r hr).1)
    have hα_c : ContinuousAt α r :=
      hSymm_c.tendsto.comp (continuous_id.prodMk continuous_const).continuousAt.tendsto
    have hXinv_c : ContinuousAt chart.X_inv (α r) :=
      chart.X_inv_smooth.continuousOn.continuousAt (chart.U_X_open.mem_nhds (hα_U r hr).1.2)
    have hφ_c : ContinuousAt φ r :=
      continuous_snd.continuousAt.tendsto.comp (hXinv_c.tendsto.comp hα_c.tendsto)
    exact hφ_c.continuousWithinAt
  have hφ_inj : InjOn φ (Ioo (r₀ - δ_r) (r₀ + δ_r)) := by
    intro r₁ hr₁ r₂ hr₂ hEq
    have hEqα : α r₁ = α r₂ := by rw [(hφ_Q r₁ hr₁).2.2, hEq, ← (hφ_Q r₂ hr₂).2.2]
    exact hα_inj hr₁ hr₂ hEqα
  have hφ_r₀ : φ r₀ = s_x := by
    dsimp [φ, α]
    rw [← he_eq, e_arc.left_inv (hO_sub hp_O), ← chart.X_init s_x hsx]
    have h0sx : ((0 : ℝ), s_x) ∈ chart.Q_star := by
      rw [chart.hQ_star_eq]
      exact ⟨⟨neg_lt_zero.mpr chart.hb_star, chart.hb_star⟩, hsx⟩
    rw [chart.left_inv _ h0sx]
  let δ' := δ_r / 2
  have hδ'_pos : 0 < δ' := by positivity
  have hr₀_l : r₀ - δ' ∈ Ioo (r₀ - δ_r) (r₀ + δ_r) := ⟨by dsimp [δ']; linarith, by dsimp [δ']; linarith⟩
  have hr₀_m : r₀ ∈ Ioo (r₀ - δ_r) (r₀ + δ_r) := ⟨by linarith, by linarith⟩
  have hr₀_r : r₀ + δ' ∈ Ioo (r₀ - δ_r) (r₀ + δ_r) := ⟨by dsimp [δ']; linarith, by dsimp [δ']; linarith⟩
  have hIcc_l : Icc (r₀ - δ') r₀ ⊆ Ioo (r₀ - δ_r) (r₀ + δ_r) := fun r hr =>
    ⟨by dsimp [δ'] at *; linarith [hr.1], by dsimp [δ'] at *; linarith [hr.2]⟩
  have hIcc_r : Icc r₀ (r₀ + δ') ⊆ Ioo (r₀ - δ_r) (r₀ + δ_r) := fun r hr =>
    ⟨by dsimp [δ'] at *; linarith [hr.1], by dsimp [δ'] at *; linarith [hr.2]⟩
  have hφ_l_ne : φ (r₀ - δ') ≠ s_x := fun h => by
    have hEq := hφ_inj hr₀_l hr₀_m (h.trans hφ_r₀.symm)
    linarith
  have hφ_r_ne : φ (r₀ + δ') ≠ s_x := fun h => by
    have hEq := hφ_inj hr₀_r hr₀_m (h.trans hφ_r₀.symm)
    linarith
  have hOpp : (φ (r₀ - δ') < s_x ∧ s_x < φ (r₀ + δ')) ∨ (φ (r₀ + δ') < s_x ∧ s_x < φ (r₀ - δ')) := by
    rcases lt_or_gt_of_ne hφ_l_ne with hL | hL <;> rcases lt_or_gt_of_ne hφ_r_ne with hR | hR
    · exfalso
      let y := max (φ (r₀ - δ')) (φ (r₀ + δ'))
      have hy_lt : y < s_x := max_lt hL hR
      have hy_l : y ∈ Icc (φ (r₀ - δ')) (φ r₀) := ⟨le_max_left _ _, hφ_r₀ ▸ hy_lt.le⟩
      have hy_r : y ∈ Icc (φ (r₀ + δ')) (φ r₀) := ⟨le_max_right _ _, hφ_r₀ ▸ hy_lt.le⟩
      obtain ⟨a, ha, ha_eq⟩ := intermediate_value_Icc (by linarith : r₀ - δ' ≤ r₀)
        (hφ_cont.mono hIcc_l) hy_l
      obtain ⟨b, hb, hb_eq⟩ := intermediate_value_Icc' (by linarith : r₀ ≤ r₀ + δ')
        (hφ_cont.mono hIcc_r) ⟨hy_r.1, hy_r.2⟩
      have ha_lt_r₀ : a < r₀ := by
        rcases eq_or_lt_of_le ha.2 with rfl | hlt
        · linarith [ha_eq, hφ_r₀]
        · exact hlt
      have hr₀_lt_b : r₀ < b := by
        rcases eq_or_lt_of_le hb.1 with rfl | hlt
        · linarith [hb_eq, hφ_r₀]
        · exact hlt
      have hab : a = b := hφ_inj (hIcc_l ha) (hIcc_r hb) (ha_eq.trans hb_eq.symm)
      linarith
    · exact Or.inl ⟨hL, hR⟩
    · exact Or.inr ⟨hR, hL⟩
    · exfalso
      let y := min (φ (r₀ - δ')) (φ (r₀ + δ'))
      have hy_gt : s_x < y := lt_min hL hR
      have hy_l : y ∈ Icc (φ r₀) (φ (r₀ - δ')) := ⟨hφ_r₀ ▸ hy_gt.le, min_le_left _ _⟩
      have hy_r : y ∈ Icc (φ r₀) (φ (r₀ + δ')) := ⟨hφ_r₀ ▸ hy_gt.le, min_le_right _ _⟩
      obtain ⟨a, ha, ha_eq⟩ := intermediate_value_Icc' (by linarith : r₀ - δ' ≤ r₀)
        (hφ_cont.mono hIcc_l) hy_l
      obtain ⟨b, hb, hb_eq⟩ := intermediate_value_Icc (by linarith : r₀ ≤ r₀ + δ')
        (hφ_cont.mono hIcc_r) hy_r
      have ha_lt_r₀ : a < r₀ := by
        rcases eq_or_lt_of_le ha.2 with rfl | hlt
        · linarith [ha_eq, hφ_r₀]
        · exact hlt
      have hr₀_lt_b : r₀ < b := by
        rcases eq_or_lt_of_le hb.1 with rfl | hlt
        · linarith [hb_eq, hφ_r₀]
        · exact hlt
      have hab : a = b := hφ_inj (hIcc_l ha) (hIcc_r hb) (ha_eq.trans hb_eq.symm)
      linarith
  let ε := min |φ (r₀ - δ') - s_x| |φ (r₀ + δ') - s_x|
  have hε_pos : 0 < ε := lt_min (abs_pos.mpr (sub_ne_zero.mpr hφ_l_ne))
    (abs_pos.mpr (sub_ne_zero.mpr hφ_r_ne))
  refine ⟨ε, hε_pos, fun s hs => ?_⟩
  have hIcc_all : Icc (r₀ - δ') (r₀ + δ') ⊆ Ioo (r₀ - δ_r) (r₀ + δ_r) := fun r hr =>
    ⟨by dsimp [δ'] at *; linarith [hr.1], by dsimp [δ'] at *; linarith [hr.2]⟩
  have hs_range : s ∈ Icc (φ (r₀ - δ')) (φ (r₀ + δ')) ∨ s ∈ Icc (φ (r₀ + δ')) (φ (r₀ - δ')) := by
    have hs1 : s_x - ε < s := hs.1
    have hs2 : s < s_x + ε := hs.2
    rcases hOpp with ⟨hL, hR⟩ | ⟨hR, hL⟩
    · left
      have h1 : ε ≤ s_x - φ (r₀ - δ') := by
        calc ε ≤ |φ (r₀ - δ') - s_x| := min_le_left _ _
          _ = s_x - φ (r₀ - δ') := (abs_of_neg (by linarith)).trans (neg_sub _ _)
      have h2 : ε ≤ φ (r₀ + δ') - s_x := by
        calc ε ≤ |φ (r₀ + δ') - s_x| := min_le_right _ _
          _ = φ (r₀ + δ') - s_x := abs_of_pos (by linarith)
      exact ⟨by linarith, by linarith⟩
    · right
      have h1 : ε ≤ φ (r₀ - δ') - s_x := by
        calc ε ≤ |φ (r₀ - δ') - s_x| := min_le_left _ _
          _ = φ (r₀ - δ') - s_x := abs_of_pos (by linarith)
      have h2 : ε ≤ s_x - φ (r₀ + δ') := by
        calc ε ≤ |φ (r₀ + δ') - s_x| := min_le_right _ _
          _ = s_x - φ (r₀ + δ') := (abs_of_neg (by linarith)).trans (neg_sub _ _)
      exact ⟨by linarith, by linarith⟩
  have hs_img : ∃ r ∈ Icc (r₀ - δ') (r₀ + δ'), φ r = s := by
    rcases hs_range with hs_in | hs_in
    · exact intermediate_value_Icc (by linarith : r₀ - δ' ≤ r₀ + δ') (hφ_cont.mono hIcc_all) hs_in
    · exact intermediate_value_Icc' (by linarith : r₀ - δ' ≤ r₀ + δ') (hφ_cont.mono hIcc_all) hs_in
  rcases hs_img with ⟨r, hr, rfl⟩
  exact hφ_S r (hIcc_all hr)

set_option maxHeartbeats 800000 in
/-- **Lemma 14 (`lem:confinement`)**: Confinement near a minimum `e ∈ M ∩ A` (`E.domain`),
yielding `eq:confinement-implication` and `eq:fiber-source` on an open rectangle `Q₁ = (-b₁, b₁) × I`. -/
theorem lemma14_confinement {L : ℝ} (hL : 0 < L) {U Ω Ψ : Scalar}
    (hU : SmoothAxisRegular U) (hΨ : SmoothAxisRegular Ψ)
    (hEq : CriticalEquationsOn U Ω Ψ {p | 0 < p.1 ∧ radiusSquared p < L ^ 2})
    (hOut : StrictlyOutward Ψ L) (F : HalfDiskFlow Ψ L) (E : EulerCap U Ψ L)
    {H : Plane → ℝ} (hHCont : ContinuousOn H (areaHalfDiskInterior L))
    {m L_G : ℝ} (hLG : 0 < L_G)
    (hSpeed : ∀ x ∈ E.domain, IsPositiveRegularValue U L (angularMomentumSq U x) →
      ∀ t ≤ (0 : ℝ), sqNorm (physicalAreaDrift Ψ (F.flow x t)) ≤ 2 * L_G * (H x - m))
    {e : Plane} (heE : e ∈ E.domain)
    (heK : NonisolatedStationary (physicalAreaDrift Ψ) e)
    (hHe : H e = m) :
    Nonempty (ConfinementChart U Ψ L E e) := by
  let G := physicalAreaDrift Ψ
  let D := areaHalfDiskInterior L
  obtain ⟨chart⟩ := lemma12_transverse_fibers hΨ E.open_domain heE (E.domain_interior heE) heK
  have hQ_open : IsOpen chart.Q_star := by
    rw [chart.hQ_star_eq, chart.hI_star_eq]
    exact isOpen_Ioo.prod isOpen_Ioo
  have hI_open : IsOpen chart.I_star := by
    rw [chart.hI_star_eq]
    exact isOpen_Ioo
  have hG_zero_axis : ∀ p ∈ chart.Q_star, G (chart.X p) = 0 → p.1 = 0 := fun p hp hGp =>
    (chart.g_zero_eq_axis p hp).mp (chart.geom.g_zero_of_G_zero _ (chart.U_X_sub (chart.hU_X_eq ▸ ⟨p, hp, rfl⟩)) hGp)
  have hU_X_sub_E : chart.U_X ⊆ E.domain := fun x hx => (chart.geom.hU_q_sub (chart.U_X_sub hx)).1
  -- Step 1: Choice of `Q₂` and `Q₁`.
  let IsoSet : Set ℝ := {s ∈ chart.I_star | G (chart.geom.q s) = 0 ∧ ¬ NonisolatedStationary G (chart.geom.q s)}
  have hIso_cnt : IsoSet.Countable := countable_isolated_sub_Ioo hI_open
    (chart.geom.q_smooth.continuousOn.mono chart.hI_star_sub)
    (chart.geom.q_inj.mono chart.hI_star_sub)
  have hs_minus_ex : ∃ s ∈ Ioo (-chart.s_star) 0, s ∉ IsoSet := by
    by_contra hAll
    push Not at hAll
    exact not_countable_Ioo (neg_lt_zero.mpr chart.hs_star) (hIso_cnt.mono hAll)
  have hs_plus_ex : ∃ s ∈ Ioo 0 chart.s_star, s ∉ IsoSet := by
    by_contra hAll
    push Not at hAll
    exact not_countable_Ioo chart.hs_star (hIso_cnt.mono hAll)
  obtain ⟨s_minus, hs_minus, hs_minus_nIso⟩ := hs_minus_ex
  obtain ⟨s_plus, hs_plus, hs_plus_nIso⟩ := hs_plus_ex
  let b₂ := chart.b_star / 2
  have hb₂_pos : 0 < b₂ := half_pos chart.hb_star
  have hb₂_lt : b₂ < chart.b_star := by dsimp [b₂]; linarith [chart.hb_star]
  let Q₂ : Set Plane := Icc (-b₂) b₂ ×ˢ Icc s_minus s_plus
  have hQ₂_sub : Q₂ ⊆ chart.Q_star := fun p hp => by
    rw [chart.hQ_star_eq, chart.hI_star_eq]
    exact ⟨⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩,
      ⟨by linarith [hp.2.1, hs_minus.1], by linarith [hp.2.2, hs_plus.2]⟩⟩
  have hIntQ₂ : interior Q₂ = Ioo (-b₂) b₂ ×ˢ Ioo s_minus s_plus := by
    dsimp [Q₂]
    rw [interior_prod_eq, interior_Icc, interior_Icc]
  have h00_intQ₂ : ((0 : ℝ), (0 : ℝ)) ∈ interior Q₂ := by
    rw [hIntQ₂]
    exact ⟨⟨neg_lt_zero.mpr hb₂_pos, hb₂_pos⟩, ⟨hs_minus.2, hs_plus.1⟩⟩
  have hs_minus_star : s_minus ∈ chart.I_star := by
    rw [chart.hI_star_eq]
    exact ⟨hs_minus.1, by linarith [hs_minus.2, chart.hs_star]⟩
  have hs_plus_star : s_plus ∈ chart.I_star := by
    rw [chart.hI_star_eq]
    exact ⟨by linarith [hs_plus.1, chart.hs_star], hs_plus.2⟩
  let E_top : Set Plane := {b₂} ×ˢ Icc s_minus s_plus
  let E_bot : Set Plane := {-b₂} ×ˢ Icc s_minus s_plus
  let E_left : Set Plane := if s_minus ∈ chart.geom.S then ∅ else Icc (-b₂) b₂ ×ˢ {s_minus}
  let E_right : Set Plane := if s_plus ∈ chart.geom.S then ∅ else Icc (-b₂) b₂ ×ˢ {s_plus}
  let ZeroFreeEdges : Set Plane := E_top ∪ E_bot ∪ E_left ∪ E_right
  have hZFE_compact : IsCompact ZeroFreeEdges := by
    have h1 : IsCompact E_top := isCompact_singleton.prod isCompact_Icc
    have h2 : IsCompact E_bot := isCompact_singleton.prod isCompact_Icc
    have h3 : IsCompact E_left := by
      dsimp only [E_left]
      split_ifs
      · exact isCompact_empty
      · exact isCompact_Icc.prod isCompact_singleton
    have h4 : IsCompact E_right := by
      dsimp only [E_right]
      split_ifs
      · exact isCompact_empty
      · exact isCompact_Icc.prod isCompact_singleton
    exact ((h1.union h2).union h3).union h4
  have hZFE_sub : ZeroFreeEdges ⊆ Q₂ := by
    intro p hp
    rcases hp with ((hp | hp) | hp) | hp
    · rcases hp with ⟨hp1, hs⟩; rw [mem_singleton_iff] at hp1; exact ⟨⟨by linarith [hp1], by linarith [hp1]⟩, hs⟩
    · rcases hp with ⟨hp1, hs⟩; rw [mem_singleton_iff] at hp1; exact ⟨⟨by linarith [hp1], by linarith [hp1]⟩, hs⟩
    · dsimp only [E_left] at hp
      split_ifs at hp with h
      · exact False.elim hp
      · simp only [mem_prod, mem_singleton_iff] at hp
        exact ⟨hp.1, hp.2.symm ▸ ⟨le_rfl, by linarith [hs_minus.2, hs_plus.1]⟩⟩
    · dsimp only [E_right] at hp
      split_ifs at hp with h
      · exact False.elim hp
      · simp only [mem_prod, mem_singleton_iff] at hp
        exact ⟨hp.1, hp.2.symm ▸ ⟨by linarith [hs_minus.2, hs_plus.1], le_rfl⟩⟩
  have hZFE_ne : ZeroFreeEdges.Nonempty :=
    ⟨(b₂, 0), Or.inl <| Or.inl <| Or.inl ⟨rfl, ⟨hs_minus.2.le, hs_plus.1.le⟩⟩⟩
  have hZFE_pos : ∀ p ∈ ZeroFreeEdges, 0 < sqNorm (G (chart.X p)) := by
    intro p hp
    have hpQ : p ∈ chart.Q_star := hQ₂_sub (hZFE_sub hp)
    suffices hNe : G (chart.X p) ≠ 0 by
      have h0 : 0 ≤ sqNorm (G (chart.X p)) := by dsimp [sqNorm]; positivity
      refine lt_of_le_of_ne h0 (fun hEq => hNe ?_)
      dsimp [sqNorm] at hEq
      have h1 : (G (chart.X p)).1 ^ 2 = 0 := by nlinarith [sq_nonneg (G (chart.X p)).1, sq_nonneg (G (chart.X p)).2]
      have h2 : (G (chart.X p)).2 ^ 2 = 0 := by nlinarith [sq_nonneg (G (chart.X p)).1, sq_nonneg (G (chart.X p)).2]
      ext <;> exact sq_eq_zero_iff.mp (by assumption)
    intro hG0
    have hp1 : p.1 = 0 := hG_zero_axis p hpQ hG0
    rcases hp with ((hp | hp) | hp) | hp
    · rcases hp with ⟨hb, _⟩; rw [mem_singleton_iff] at hb; linarith
    · rcases hp with ⟨hb, _⟩; rw [mem_singleton_iff] at hb; linarith
    · dsimp only [E_left] at hp
      split_ifs at hp with h
      · exact False.elim hp
      · simp only [mem_prod, mem_singleton_iff] at hp
        have hp_eq : p = (0, s_minus) := by ext <;> [exact hp1; exact hp.2]
        rw [hp_eq, chart.X_init s_minus hs_minus_star] at hG0
        have hnK : ¬ NonisolatedStationary G (chart.geom.q s_minus) := fun hK =>
          h (chart.geom.hS_eq ▸ ⟨chart.hI_star_sub hs_minus_star, hK⟩)
        exact hs_minus_nIso ⟨hs_minus_star, hG0, hnK⟩
    · dsimp only [E_right] at hp
      split_ifs at hp with h
      · exact False.elim hp
      · simp only [mem_prod, mem_singleton_iff] at hp
        have hp_eq : p = (0, s_plus) := by ext <;> [exact hp1; exact hp.2]
        rw [hp_eq, chart.X_init s_plus hs_plus_star] at hG0
        have hnK : ¬ NonisolatedStationary G (chart.geom.q s_plus) := fun hK =>
          h (chart.geom.hS_eq ▸ ⟨chart.hI_star_sub hs_plus_star, hK⟩)
        exact hs_plus_nIso ⟨hs_plus_star, hG0, hnK⟩
  have hG_X_cont : ContinuousOn (fun p => sqNorm (G (chart.X p))) chart.Q_star := by
    have hX_cont : ContinuousOn chart.X chart.Q_star := chart.X_smooth.continuousOn
    have hG_cont : ContinuousOn G D := fun x hx =>
      (physicalAreaDrift_contDiffAt hx.1 hΨ.1.contDiffAt).continuousAt.continuousWithinAt
    have hComp : ContinuousOn (G ∘ chart.X) chart.Q_star :=
      hG_cont.comp hX_cont fun p hp => (chart.geom.hU_q_sub (chart.U_X_sub (chart.hU_X_eq ▸ ⟨p, hp, rfl⟩))).2
    exact (continuous_fst.comp_continuousOn hComp).pow 2 |>.add
      ((continuous_snd.comp_continuousOn hComp).pow 2)
  obtain ⟨p_min, hp_min_ZFE, hp_min⟩ :=
    hZFE_compact.exists_isMinOn hZFE_ne (hG_X_cont.mono (hZFE_sub.trans hQ₂_sub))
  let δ := Real.sqrt (sqNorm (G (chart.X p_min)))
  have hδ_sq_pos : 0 < sqNorm (G (chart.X p_min)) := hZFE_pos p_min hp_min_ZFE
  have hδ_pos : 0 < δ := Real.sqrt_pos.mpr hδ_sq_pos
  have hδ_sq : δ ^ 2 = sqNorm (G (chart.X p_min)) := Real.sq_sqrt hδ_sq_pos.le
  have hZFE_lb : ∀ p ∈ ZeroFreeEdges, δ ^ 2 ≤ sqNorm (G (chart.X p)) := fun p hp => by
    rw [hδ_sq]; exact hp_min hp
  have hX00_e : chart.X (0, 0) = e := by
    rw [chart.X_init 0 (by rw [chart.hI_star_eq]; exact ⟨neg_lt_zero.mpr chart.hs_star, chart.hs_star⟩),
      chart.geom.q_zero]
  have hHX_cont0 : ContinuousAt (fun p => H (chart.X p)) ((0 : ℝ), (0 : ℝ)) := by
    have hHc : ContinuousAt H (chart.X (0, 0)) := by
      rw [hX00_e]
      exact hHCont.continuousAt ((ActualHalfDiskEnergy.interior_open L).mem_nhds (E.domain_interior heE))
    have h00_Q : ((0 : ℝ), (0 : ℝ)) ∈ chart.Q_star := by
      rw [chart.hQ_star_eq, chart.hI_star_eq]
      exact ⟨⟨neg_lt_zero.mpr chart.hb_star, chart.hb_star⟩,
        ⟨neg_lt_zero.mpr chart.hs_star, chart.hs_star⟩⟩
    exact hHc.tendsto.comp (chart.X_smooth.continuousOn.continuousAt (hQ_open.mem_nhds h00_Q)).tendsto
  have hSpeed_nhds : (fun p => 2 * L_G * |H (chart.X p) - m|) ⁻¹' Iio (δ ^ 2) ∈ 𝓝 ((0 : ℝ), (0 : ℝ)) := by
    have hSc : ContinuousAt (fun p => 2 * L_G * |H (chart.X p) - m|) ((0 : ℝ), (0 : ℝ)) :=
      continuousAt_const.mul ((hHX_cont0.sub continuousAt_const).abs)
    apply hSc.preimage_mem_nhds
    rw [hX00_e, hHe, sub_self, abs_zero, mul_zero]
    exact isOpen_Iio.mem_nhds (sq_pos_of_pos hδ_pos)
  rcases Metric.mem_nhds_iff.mp
      (Filter.inter_mem hSpeed_nhds ((isOpen_Ioo.prod isOpen_Ioo).mem_nhds
        ⟨⟨neg_lt_zero.mpr hb₂_pos, hb₂_pos⟩, ⟨hs_minus.2, hs_plus.1⟩⟩)) with
    ⟨r₁, hr₁_pos, hr₁_sub⟩
  let b₁ := min (b₂ / 2) (r₁ / 2)
  let s₁ := min ((-s_minus) / 2) (min (s_plus / 2) (r₁ / 2))
  have hb₁_pos : 0 < b₁ := lt_min (half_pos hb₂_pos) (half_pos hr₁_pos)
  have hs₁_pos : 0 < s₁ := lt_min (by linarith [hs_minus.2]) (lt_min (half_pos hs_plus.1) (half_pos hr₁_pos))
  have hb₁_lt : b₁ < chart.b_star := lt_of_le_of_lt (min_le_left _ _) (by linarith [hb₂_lt])
  have hs₁_lt : s₁ < chart.s_star := by
    have h1 : s₁ ≤ s_plus / 2 := (min_le_right _ _).trans (min_le_left _ _)
    linarith [hs_plus.2]
  let I : Set ℝ := Ioo (-s₁) s₁
  let Q₁ : Set Plane := Ioo (-b₁) b₁ ×ˢ I
  have hQ₁_intQ₂ : Q₁ ⊆ interior Q₂ := by
    intro p hp
    rw [hIntQ₂]
    have h1 : b₁ ≤ b₂ / 2 := min_le_left _ _
    have h2 : s₁ ≤ (-s_minus) / 2 := min_le_left _ _
    have h3 : s₁ ≤ s_plus / 2 := (min_le_right _ _).trans (min_le_left _ _)
    exact ⟨⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩,
      ⟨by linarith [hp.2.1], by linarith [hp.2.2]⟩⟩
  have hQ₁_sub : Q₁ ⊆ chart.Q_star := fun p hp => hQ₂_sub (interior_subset (hQ₁_intQ₂ hp))
  have hI_sub : I ⊆ chart.I_star := fun s hs => by
    have h := hQ₁_sub (⟨⟨neg_lt_zero.mpr hb₁_pos, hb₁_pos⟩, hs⟩ : ((0 : ℝ), s) ∈ Q₁)
    rw [chart.hQ_star_eq] at h
    exact h.2
  have hQ₁_speed : ∀ p ∈ Q₁, 2 * L_G * (H (chart.X p) - m) < δ ^ 2 := by
    intro p hp
    have hp_ball : p ∈ ball ((0 : ℝ), (0 : ℝ)) r₁ := by
      change max (dist p.1 0) (dist p.2 0) < r₁
      rw [dist_zero_right, dist_zero_right, Real.norm_eq_abs, Real.norm_eq_abs]
      have h1 : b₁ ≤ r₁ / 2 := min_le_right _ _
      have h2 : s₁ ≤ r₁ / 2 := (min_le_right _ _).trans (min_le_right _ _)
      exact max_lt (abs_lt.mpr ⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩)
        (abs_lt.mpr ⟨by linarith [hp.2.1], by linarith [hp.2.2]⟩)
    have hAbs := (hr₁_sub hp_ball).1
    have hLe : H (chart.X p) - m ≤ |H (chart.X p) - m| := le_abs_self _
    exact (mul_le_mul_of_nonneg_left hLe (by positivity)).trans_lt hAbs
  -- Topological facts about `chart.X '' Q₂` and `chart.X '' interior Q₂`.
  have hQ₂_compact : IsCompact Q₂ := isCompact_Icc.prod isCompact_Icc
  have hXQ₂_compact : IsCompact (chart.X '' Q₂) :=
    hQ₂_compact.image_of_continuousOn (chart.X_smooth.continuousOn.mono hQ₂_sub)
  have hXQ₂_closed : IsClosed (chart.X '' Q₂) := hXQ₂_compact.isClosed
  have hXintQ₂_open : IsOpen (chart.X '' interior Q₂) := by
    have hEq : chart.X '' interior Q₂ = chart.X_inv ⁻¹' interior Q₂ ∩ chart.U_X := by
      ext x
      constructor
      · rintro ⟨p, hp, rfl⟩
        refine ⟨?_, chart.hU_X_eq ▸ ⟨p, hQ₂_sub (interior_subset hp), rfl⟩⟩
        rw [mem_preimage, chart.left_inv p (hQ₂_sub (interior_subset hp))]
        exact hp
      · rintro ⟨hxI, hxU⟩
        refine ⟨chart.X_inv x, hxI, chart.right_inv x hxU⟩
    rw [hEq, inter_comm]
    exact chart.X_inv_smooth.continuousOn.isOpen_inter_preimage chart.U_X_open isOpen_interior
  -- Step 2: Confinement trap (`eq:confinement-trap`) and `eq:confinement-implication`.
  have hTrap : ∀ p₀ ∈ Q₁, IsPositiveRegularValue U L (angularMomentumSq U (chart.X p₀)) →
      ∀ t ≤ (0 : ℝ), F.flow (chart.X p₀) t ∈ chart.X '' Q₂ := by
    intro p₀ hp₀ hxReg
    let x := chart.X p₀
    have hxE : x ∈ E.domain := hU_X_sub_E (chart.hU_X_eq ▸ ⟨p₀, hQ₁_sub hp₀, rfl⟩)
    have hSpd : ∀ t ≤ (0 : ℝ), sqNorm (G (F.flow x t)) < δ ^ 2 := fun t ht =>
      (hSpeed x hxE hxReg t ht).trans_lt (hQ₁_speed p₀ hp₀)
    by_contra hNot
    push Not at hNot
    obtain ⟨t_bad, ht_bad_le, ht_bad_out⟩ := hNot
    let S_bad : Set ℝ := {u ≥ (0 : ℝ) | F.flow x (-u) ∉ chart.X '' Q₂}
    have hS_bad_ne : S_bad.Nonempty := ⟨-t_bad, neg_nonneg.mpr ht_bad_le, by simpa using ht_bad_out⟩
    have hx_int : x ∈ chart.X '' interior Q₂ := ⟨p₀, hQ₁_intQ₂ hp₀, rfl⟩
    have hContNeg : Continuous (fun u : ℝ => F.flow x (-u)) :=
      (continuous_iff_continuousAt.mpr fun t => (F.ode x t).continuousAt).comp continuous_neg
    have hNb0 : (fun u : ℝ => F.flow x (-u)) ⁻¹' (chart.X '' interior Q₂) ∈ 𝓝 (0 : ℝ) :=
      hContNeg.continuousAt.preimage_mem_nhds (hXintQ₂_open.mem_nhds (by simpa [F.at_zero] using hx_int))
    rcases Metric.mem_nhds_iff.mp hNb0 with ⟨u₀, hu₀_pos, hu₀_sub⟩
    have hLb : ∀ u ∈ S_bad, u₀ ≤ u := by
      intro u hu
      by_contra! hlt
      have hu_ball : u ∈ ball (0 : ℝ) u₀ := by
        rw [mem_ball, dist_zero_right, Real.norm_eq_abs, abs_of_nonneg hu.1]
        exact hlt
      exact hu.2 (image_mono interior_subset (hu₀_sub hu_ball))
    let u_star := sInf S_bad
    have hu_star_pos : 0 < u_star := lt_of_lt_of_le hu₀_pos (le_csInf hS_bad_ne hLb)
    have hFlow_in_Q₂ : F.flow x (-u_star) ∈ chart.X '' Q₂ := by
      let seq : ℕ → ℝ := fun k => u_star * (1 - 1 / ((k : ℝ) + 2))
      have hSeq_in : ∀ k : ℕ, F.flow x (-(seq k)) ∈ chart.X '' Q₂ := by
        intro k
        have hlt : seq k < u_star := by
          have hk : (0 : ℝ) < 1 / ((k : ℝ) + 2) := by positivity
          have hk1 : 1 - 1 / ((k : ℝ) + 2) < 1 := by linarith
          dsimp [seq]; nlinarith [hu_star_pos]
        have hge : 0 ≤ seq k := by
          have hk : 1 / ((k : ℝ) + 2) ≤ 1 := by
            rw [div_le_one (by positivity)]; linarith
          exact mul_nonneg hu_star_pos.le (sub_nonneg.mpr hk)
        by_contra hOut
        exact (not_le_of_gt hlt) (csInf_le ⟨u₀, hLb⟩ ⟨hge, hOut⟩)
      have hSeq_lim : Tendsto seq atTop (𝓝 u_star) := by
        have hInv : Tendsto (fun k : ℕ => (1 : ℝ) / ((k : ℝ) + 2)) atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
        have h1 : Tendsto (fun k : ℕ => 1 - (1 : ℝ) / ((k : ℝ) + 2)) atTop (𝓝 (1 - 0)) :=
          tendsto_const_nhds.sub hInv
        simpa [seq, one_div] using h1.const_mul u_star
      exact hXQ₂_closed.mem_of_tendsto (hContNeg.continuousAt.tendsto.comp hSeq_lim)
        (Eventually.of_forall hSeq_in)
    have hFlow_not_int : F.flow x (-u_star) ∉ chart.X '' interior Q₂ := by
      intro hIn
      have hNb_star : (fun u : ℝ => F.flow x (-u)) ⁻¹' (chart.X '' interior Q₂) ∈ 𝓝 u_star :=
        hContNeg.continuousAt.preimage_mem_nhds (hXintQ₂_open.mem_nhds hIn)
      rcases Metric.mem_nhds_iff.mp hNb_star with ⟨η, hη_pos, hη_sub⟩
      have hBdd : ∀ u ∈ S_bad, u_star + η / 2 ≤ u := by
        intro u hu
        by_contra! hlt
        have hu_le : u_star ≤ u := csInf_le ⟨u₀, hLb⟩ hu
        have hu_ball : u ∈ ball u_star η := by
          rw [mem_ball, Real.dist_eq, abs_lt]
          exact ⟨by linarith, by linarith⟩
        exact hu.2 (image_mono interior_subset (hη_sub hu_ball))
      linarith [le_csInf hS_bad_ne hBdd]
    rcases hFlow_in_Q₂ with ⟨p_star, hp_star_Q₂, hp_star_eq⟩
    have hp_star_not_int : p_star ∉ interior Q₂ := fun hInt =>
      hFlow_not_int ⟨p_star, hInt, hp_star_eq⟩
    have hp_star_not_ZFE : p_star ∉ ZeroFreeEdges := fun hZ => by
      have h1 := hZFE_lb p_star hZ
      have h2 := hSpd (-u_star) (neg_nonpos.mpr hu_star_pos.le)
      rw [← hp_star_eq] at h2
      linarith
    have hp_star_S : p_star.2 ∈ chart.geom.S ∩ chart.I_star := by
      rw [hIntQ₂] at hp_star_not_int
      have hInQ₂ := hp_star_Q₂
      have hI_mem : p_star.2 ∈ chart.I_star := by
        have h := hQ₂_sub hInQ₂
        rw [chart.hQ_star_eq] at h
        exact h.2
      have hb_not_top : p_star.1 ≠ b₂ := fun h => hp_star_not_ZFE
        (Or.inl <| Or.inl <| Or.inl ⟨h, hInQ₂.2⟩)
      have hb_not_bot : p_star.1 ≠ -b₂ := fun h => hp_star_not_ZFE
        (Or.inl <| Or.inl <| Or.inr ⟨h, hInQ₂.2⟩)
      have hb_Ioo : p_star.1 ∈ Ioo (-b₂) b₂ :=
        ⟨lt_of_le_of_ne hInQ₂.1.1 hb_not_bot.symm, lt_of_le_of_ne hInQ₂.1.2 hb_not_top⟩
      have hs_edge : p_star.2 = s_minus ∨ p_star.2 = s_plus := by
        by_contra hNotEdge
        push Not at hNotEdge
        exact hp_star_not_int ⟨hb_Ioo,
          ⟨lt_of_le_of_ne hInQ₂.2.1 hNotEdge.1.symm, lt_of_le_of_ne hInQ₂.2.2 hNotEdge.2⟩⟩
      rcases hs_edge with hs_eq | hs_eq
      · have hsS : s_minus ∈ chart.geom.S := by
          by_contra hnS
          apply hp_star_not_ZFE
          exact Or.inl <| Or.inr (by simp only [E_left, ite_eq_right hnS]; exact ⟨hInQ₂.1, hs_eq⟩)
        exact ⟨hs_eq ▸ hsS, hI_mem⟩
      · have hsS : s_plus ∈ chart.geom.S := by
          by_contra hnS
          apply hp_star_not_ZFE
          exact Or.inr (by simp only [E_right, ite_eq_right hnS]; exact ⟨hInQ₂.1, hs_eq⟩)
        exact ⟨hs_eq ▸ hsS, hI_mem⟩
    have hp_star_pair : p_star = (p_star.1, p_star.2) := rfl
    have hb_star_Ioo : p_star.1 ∈ Ioo (-chart.b_star) chart.b_star := by
      have h := hQ₂_sub hp_star_Q₂
      rw [chart.hQ_star_eq] at h
      exact h.1
    have hFib := (backward_fiber_flow F chart hp_star_S hb_star_Ioo).1
    have hNoBad : ∀ u ≥ u_star, u ∉ S_bad := by
      intro u hu ⟨_, hOut⟩
      apply hOut
      let τ := u_star - u
      have hτ : τ ≤ 0 := by dsimp [τ]; linarith
      have hFlow_u : F.flow x (-u) = F.flow (F.flow x (-u_star)) τ := by
        rw [← F.add_time x (-u_star) τ]
        congr 1; dsimp [τ]; ring
      rw [hFlow_u, ← hp_star_eq, hFib τ hτ]
      refine ⟨(p_star.1 * Real.exp ((3 / 2 : ℝ) * τ), p_star.2), ?_, rfl⟩
      have hExp_pos : 0 < Real.exp ((3 / 2 : ℝ) * τ) := Real.exp_pos _
      have hExp_le : Real.exp ((3 / 2 : ℝ) * τ) ≤ 1 :=
        Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos (by positivity) hτ)
      have hb_abs : |p_star.1| ≤ b₂ := abs_le.mpr hp_star_Q₂.1
      have hProd_le : |p_star.1 * Real.exp ((3 / 2 : ℝ) * τ)| ≤ b₂ := by
        rw [abs_mul, abs_of_pos hExp_pos]
        exact (mul_le_of_le_one_right (abs_nonneg _) hExp_le).trans hb_abs
      exact ⟨abs_le.mp hProd_le, hp_star_Q₂.2⟩
    rcases hS_bad_ne with ⟨u₁, hu₁⟩
    rcases lt_or_ge u₁ u_star with hlt | hge
    · exact (not_le_of_gt hlt) (csInf_le ⟨u₀, hLb⟩ hu₁)
    · exact hNoBad u₁ hge hu₁
  have hConf : ∀ p ∈ Q₁, IsPositiveRegularValue U L (angularMomentumSq U (chart.X p)) → p.2 ∈ chart.geom.S := by
    intro p₀ hp₀ hxReg
    by_contra hs_notS
    let x := chart.X p₀
    have hOrbit_Q₂ : ∀ t ≤ (0 : ℝ), F.flow x t ∈ chart.X '' Q₂ := hTrap p₀ hp₀ hxReg
    have hxD : x ∈ D := (chart.geom.hU_q_sub (chart.U_X_sub (chart.hU_X_eq ▸ ⟨p₀, hQ₁_sub hp₀, rfl⟩))).2
    obtain ⟨arc, _, _, _, hLim_G0, hLim_stat, _, hLim_flow⟩ :=
      lemma8_part_ii_regular_level_arc hL hU hΨ hEq hOut hxReg hxD rfl F
    let p_lim := arc.curve 0
    have hp_lim_XQ₂ : p_lim ∈ chart.X '' Q₂ :=
      hXQ₂_closed.mem_of_tendsto hLim_flow (eventually_le_atBot (0 : ℝ) |>.mono hOrbit_Q₂)
    rcases hp_lim_XQ₂ with ⟨p_x, hp_x_Q₂, hp_x_eq⟩
    have hp_x_1 : p_x.1 = 0 := hG_zero_axis p_x (hQ₂_sub hp_x_Q₂) (hp_x_eq.symm ▸ hLim_G0)
    let s_x := p_x.2
    have hs_x_star : s_x ∈ chart.I_star := by
      have h := hQ₂_sub hp_x_Q₂
      rw [chart.hQ_star_eq] at h
      exact h.2
    have hp_x_pair : p_x = (0, s_x) := by ext <;> [exact hp_x_1; rfl]
    have hp_lim_q : p_lim = chart.geom.q s_x := by
      rw [← hp_x_eq, hp_x_pair, chart.X_init s_x hs_x_star]
    have hLim_stat_q : StationaryArcAt G (chart.geom.q s_x) := hp_lim_q ▸ hLim_stat
    obtain ⟨ε, hε_pos, hε_sub⟩ := stationaryArcAt_open_interval_in_S chart hs_x_star hLim_stat_q
    let s_t : ℝ → ℝ := fun t => (chart.X_inv (F.flow x t)).2
    have hs_t_0 : s_t 0 = p₀.2 := by
      dsimp [s_t, x]
      rw [F.at_zero, chart.left_inv p₀ (hQ₁_sub hp₀)]
    have hs_t_mem : ∀ t ≤ (0 : ℝ), chart.X_inv (F.flow x t) ∈ Q₂ := fun t ht => by
      rcases hOrbit_Q₂ t ht with ⟨p_t, hp_t, hp_t_eq⟩
      rw [← hp_t_eq, chart.left_inv p_t (hQ₂_sub hp_t)]
      exact hp_t
    have hs_t_cont : ContinuousOn s_t (Iic 0) := by
      intro t ht
      have hF_c : ContinuousAt (F.flow x) t := (F.ode x t).continuousAt
      have hFt_U : F.flow x t ∈ chart.U_X := by
        rcases hOrbit_Q₂ t ht with ⟨p_t, hp_t, hp_t_eq⟩
        rw [← hp_t_eq, chart.hU_X_eq]
        exact ⟨p_t, hQ₂_sub hp_t, rfl⟩
      have hXinv_c : ContinuousAt chart.X_inv (F.flow x t) :=
        chart.X_inv_smooth.continuousOn.continuousAt (chart.U_X_open.mem_nhds hFt_U)
      exact (continuous_snd.continuousAt.tendsto.comp
        (hXinv_c.tendsto.comp hF_c.tendsto)).mono_left nhdsWithin_le_nhds
    have hs_t_lim : Tendsto s_t atBot (𝓝 s_x) := by
      have hp_lim_U : p_lim ∈ chart.U_X := by
        rw [hp_lim_q, ← chart.X_init s_x hs_x_star, chart.hU_X_eq]
        exact ⟨(0, s_x), hQ₂_sub (hp_x_pair ▸ hp_x_Q₂), rfl⟩
      have hXinv_c : ContinuousAt chart.X_inv p_lim :=
        chart.X_inv_smooth.continuousOn.continuousAt (chart.U_X_open.mem_nhds hp_lim_U)
      have hT : Tendsto (fun t => chart.X_inv (F.flow x t)) atBot (𝓝 (chart.X_inv p_lim)) :=
        hXinv_c.tendsto.comp hLim_flow
      have hT2 := continuous_snd.continuousAt.tendsto.comp hT
      have hSnd : (chart.X_inv p_lim).2 = s_x := by
        rw [← hp_x_eq, chart.left_inv p_x (hQ₂_sub hp_x_Q₂)]
      rwa [hSnd] at hT2
    have hDist0 : ε ≤ |s_t 0 - s_x| := by
      rw [hs_t_0]
      by_contra! hlt
      apply hs_notS
      have hp₀_S : p₀.2 ∈ chart.geom.S ∩ chart.I_star :=
        hε_sub (abs_sub_lt_iff.mp hlt |> fun h => ⟨by linarith [h.2], by linarith [h.1]⟩)
      exact hp₀_S.1
    obtain ⟨T, hT_le, hT_dist⟩ : ∃ T ≤ (0 : ℝ), |s_t T - s_x| < ε / 2 := by
      have hEv1 : ∀ᶠ t in atBot, |s_t t - s_x| < ε / 2 := by
        have hSub_lim : Tendsto (fun t => |s_t t - s_x|) atBot (𝓝 |s_x - s_x|) :=
          (hs_t_lim.sub tendsto_const_nhds).abs
        rw [sub_self, abs_zero] at hSub_lim
        exact hSub_lim (Iio_mem_nhds (half_pos hε_pos))
      rcases ((eventually_le_atBot (0 : ℝ)).and hEv1).exists with ⟨T, hT1, hT2⟩
      exact ⟨T, hT1, hT2⟩
    have hDist_cont : ContinuousOn (fun t => |s_t t - s_x|) (Icc T 0) :=
      ((hs_t_cont.mono fun (_ : ℝ) (ht : _ ∈ Icc T 0) => ht.2).sub continuousOn_const).abs
    have hHalf_mem : ε / 2 ∈ Icc |s_t T - s_x| |s_t 0 - s_x| := ⟨hT_dist.le, by linarith⟩
    obtain ⟨t₁, ht₁_Icc, ht₁_eq⟩ := intermediate_value_Icc hT_le hDist_cont hHalf_mem
    let p_t₁ := chart.X_inv (F.flow x t₁)
    have hp_t₁_Q₂ : p_t₁ ∈ Q₂ := hs_t_mem t₁ ht₁_Icc.2
    have hp_t₁_Q : p_t₁ ∈ chart.Q_star := hQ₂_sub hp_t₁_Q₂
    have hp_t₁_2_S : p_t₁.2 ∈ chart.geom.S ∩ chart.I_star := by
      apply hε_sub
      change p_t₁.2 ∈ Ioo (s_x - ε) (s_x + ε)
      have hEq' : |p_t₁.2 - s_x| = ε / 2 := ht₁_eq
      rw [abs_eq (half_pos hε_pos).le] at hEq'
      rcases hEq' with h1 | h1 <;> exact ⟨by linarith, by linarith⟩
    have hp_t₁_ne : p_t₁.2 ≠ s_x := by
      intro hEq
      have h1 : |p_t₁.2 - s_x| = ε / 2 := ht₁_eq
      rw [hEq, sub_self, abs_zero] at h1
      linarith
    have hp_t₁_X : chart.X p_t₁ = F.flow x t₁ := by
      rcases hOrbit_Q₂ t₁ ht₁_Icc.2 with ⟨q₁, hq₁, hq₁_eq⟩
      dsimp [p_t₁]
      rw [← hq₁_eq, chart.right_inv _ (chart.hU_X_eq ▸ ⟨q₁, hQ₂_sub hq₁, rfl⟩)]
    have hb_t₁_Ioo : p_t₁.1 ∈ Ioo (-chart.b_star) chart.b_star := by
      have h := hp_t₁_Q
      rw [chart.hQ_star_eq] at h
      exact h.1
    have hFib_t₁ := (backward_fiber_flow F chart hp_t₁_2_S hb_t₁_Ioo).2
    have hp_t₁_pair : chart.X (p_t₁.1, p_t₁.2) = F.flow x t₁ := hp_t₁_X
    rw [hp_t₁_pair] at hFib_t₁
    have hShift : Tendsto (fun τ => F.flow x (t₁ + τ)) atBot (𝓝 (chart.geom.q p_t₁.2)) := by
      refine hFib_t₁.congr' (Eventually.of_forall fun τ => ?_)
      rw [← F.add_time x t₁ τ]
    have hLim₂ : Tendsto (F.flow x) atBot (𝓝 (chart.geom.q p_t₁.2)) := by
      have hSub : Tendsto (fun s : ℝ => s - t₁) atBot atBot :=
        tendsto_id.atBot_add tendsto_const_nhds
      refine (hShift.comp hSub).congr' (Eventually.of_forall fun s => ?_)
      simp [Function.comp_apply, add_sub_cancel]
    have hLim_eq : chart.geom.q p_t₁.2 = chart.geom.q s_x :=
      (tendsto_nhds_unique hLim₂ hLim_flow).trans hp_lim_q
    exact hp_t₁_ne (chart.geom.q_inj (chart.hI_star_sub hp_t₁_2_S.2) (chart.hI_star_sub hs_x_star) hLim_eq)
  -- Step 3: Proof of `eq:fiber-source`.
  let I : Set ℝ := Ioo (-s₁) s₁
  let Q₁ : Set Plane := Ioo (-b₁) b₁ ×ˢ I
  let F_theta : ℝ → ℝ := fun s => angularMomentumSq U (chart.geom.q s)
  have hQ₁_open : IsOpen Q₁ := isOpen_Ioo.prod isOpen_Ioo
  have hTheta_X_cont : ContinuousOn (fun p => angularMomentumSq U (chart.X p)) Q₁ := by
    intro p hp
    have hXpD : chart.X p ∈ D := (chart.geom.hU_q_sub (chart.U_X_sub (chart.hU_X_eq ▸ ⟨p, hQ₁_sub hp, rfl⟩))).2
    have hΘc : ContinuousAt (angularMomentumSq U) (chart.X p) :=
      (angularMomentumSq_contDiffAt_off_axis hXpD.1 hU.1.contDiffAt).continuousAt
    have hXc : ContinuousAt chart.X p := chart.X_smooth.continuousOn.continuousAt (hQ_open.mem_nhds (hQ₁_sub hp))
    exact (hΘc.tendsto.comp hXc.tendsto).mono_left nhdsWithin_le_nhds
  have hOffS_const : ∀ s ∈ I \ chart.geom.S,
      ∃ r > 0, Ioo (s - r) (s + r) ⊆ I \ chart.geom.S ∧
        ∀ p ∈ Ioo (-b₁) b₁ ×ˢ Ioo (s - r) (s + r),
          angularMomentumSq U (chart.X p) = F_theta s := by
    intro s hs
    have hS_closed_in_I : closure chart.geom.S ∩ I = chart.geom.S ∩ I := by
      ext t
      refine ⟨fun ⟨ht_cl, ht_I⟩ => ⟨?_, ht_I⟩, fun ⟨ht_S, ht_I⟩ => ⟨subset_closure ht_S, ht_I⟩⟩
      have ht_I₀ : t ∈ chart.geom.I₀ := chart.hI_star_sub (hI_sub ht_I)
      have hMem : t ∈ closure chart.geom.S ∩ chart.geom.I₀ := ⟨ht_cl, ht_I₀⟩
      rwa [chart.geom.S_rel_closed] at hMem
    have hOpen_diff : IsOpen (I \ chart.geom.S) := by
      have hEq : I \ chart.geom.S = I ∩ (closure chart.geom.S)ᶜ := by
        ext t
        refine ⟨fun ⟨htI, hntS⟩ => ⟨htI, fun hcl => hntS ?_⟩, fun ⟨htI, hncl⟩ => ⟨htI, fun hS => hncl (subset_closure hS)⟩⟩
        have h1 : t ∈ closure chart.geom.S ∩ I := ⟨hcl, htI⟩
        rw [hS_closed_in_I] at h1
        exact h1.1
      rw [hEq]
      exact isOpen_Ioo.inter isClosed_closure.isOpen_compl
    rcases Metric.isOpen_iff.mp hOpen_diff s hs with ⟨r, hr_pos, hr_sub⟩
    have hr_Ioo : Ioo (s - r) (s + r) ⊆ I \ chart.geom.S := fun t ht =>
      hr_sub (by rw [mem_ball, Real.dist_eq, abs_lt]; exact ⟨by linarith [ht.1], by linarith [ht.2]⟩)
    let R_s : Set Plane := Ioo (-b₁) b₁ ×ˢ Ioo (s - r) (s + r)
    have hR_s_sub : R_s ⊆ Q₁ := fun p hp => ⟨hp.1, (hr_Ioo hp.2).1⟩
    have hR_s_preconn : IsPreconnected R_s := isPreconnected_Ioo.prod isPreconnected_Ioo
    have hF_preconn : IsPreconnected ((fun p => angularMomentumSq U (chart.X p)) '' R_s) :=
      hR_s_preconn.image _ (hTheta_X_cont.mono hR_s_sub)
    have hConst : ∀ p q : Plane, p ∈ R_s → q ∈ R_s →
        angularMomentumSq U (chart.X p) = angularMomentumSq U (chart.X q) := by
      intro p q hp hq
      by_contra hNe
      obtain ⟨p', hp', q', hq', hlt⟩ : ∃ p' ∈ R_s, ∃ q' ∈ R_s,
          angularMomentumSq U (chart.X p') < angularMomentumSq U (chart.X q') := by
        rcases lt_or_gt_of_ne hNe with h | h
        · exact ⟨p, hp, q, hq, h⟩
        · exact ⟨q, hq, p, hp, h⟩
      have hNonneg : 0 ≤ angularMomentumSq U (chart.X p') := by
        unfold angularMomentumSq; positivity
      have hOrd := hF_preconn.ordConnected
      have hIcc_img : Icc (angularMomentumSq U (chart.X p')) (angularMomentumSq U (chart.X q')) ⊆
          (fun p => angularMomentumSq U (chart.X p)) '' R_s :=
        hOrd.out ⟨p', hp', rfl⟩ ⟨q', hq', rfl⟩
      have hDense := (lemma8_part_i_dense_regular_values hL hU).2
      let W_val : Set (Ioi (0 : ℝ)) := {y : Ioi (0 : ℝ) | y.1 ∈ Ioo (angularMomentumSq U (chart.X p'))
        (angularMomentumSq U (chart.X q'))}
      have hW_open : IsOpen W_val := isOpen_Ioo.preimage continuous_subtypeVal
      let mid := (angularMomentumSq U (chart.X p') + angularMomentumSq U (chart.X q')) / 2
      have hMid_pos : 0 < mid := by dsimp [mid]; linarith
      have hW_ne : W_val.Nonempty := ⟨⟨mid, hMid_pos⟩, ⟨by dsimp [mid]; linarith, by dsimp [mid]; linarith⟩⟩
      obtain ⟨⟨c, hc_pos⟩, hcIoo, hcReg⟩ := hDense.inter_open_nonempty W_val hW_open hW_ne
      obtain ⟨z, hz, hz_eq⟩ := hIcc_img ⟨hcIoo.1.le, hcIoo.2.le⟩
      have hz_eq' : angularMomentumSq U (chart.X z) = c := hz_eq
      have hzS : z.2 ∈ chart.geom.S := hConf z (hR_s_sub hz) (hz_eq' ▸ hcReg)
      exact (hr_Ioo hz.2).2 hzS
    refine ⟨r, hr_pos, hr_Ioo, fun p hp => ?_⟩
    have h0s : ((0 : ℝ), s) ∈ R_s := ⟨⟨neg_lt_zero.mpr hb₁_pos, hb₁_pos⟩, ⟨by linarith, by linarith⟩⟩
    rw [hConst p ((0 : ℝ), s) hp h0s, chart.X_init s (hI_sub hs.1)]
  have hTheta_eq_F : ∀ p ∈ Q₁, angularMomentumSq U (chart.X p) = F_theta p.2 := by
    intro p hp
    by_cases hsS : p.2 ∈ chart.geom.S
    · have hs_star : p.2 ∈ chart.geom.S ∩ chart.I_star := ⟨hsS, hI_sub hp.2⟩
      have hb_star : p.1 ∈ Ioo (-chart.b_star) chart.b_star := ⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩
      have hFib := (backward_fiber_flow F chart hs_star hb_star).2
      have hxD : chart.X p ∈ D := (chart.geom.hU_q_sub (chart.U_X_sub (chart.hU_X_eq ▸ ⟨p, hQ₁_sub hp, rfl⟩))).2
      have hCons : ∀ t ≥ (0 : ℝ), angularMomentumSq U (F.flow (chart.X p) (-t)) =
          angularMomentumSq U (chart.X p) :=
        fun t ht => F.angularMomentum_conserved hL hU hΨ hEq hxD t ht
      have hqD : chart.geom.q p.2 ∈ D := (chart.geom.hU_q_sub (chart.geom.q_mem p.2 (chart.hI_star_sub hs_star.2))).2
      have hΘq : ContinuousAt (angularMomentumSq U) (chart.geom.q p.2) :=
        (angularMomentumSq_contDiffAt_off_axis hqD.1 hU.1.contDiffAt).continuousAt
      have hLim_fib : Tendsto (fun t : ℝ => F.flow (chart.X p) (-t)) atTop (𝓝 (chart.geom.q p.2)) :=
        hFib.comp tendsto_neg_atTop_atBot
      have hLim_Θ : Tendsto (fun t : ℝ => angularMomentumSq U (F.flow (chart.X p) (-t)))
          atTop (𝓝 (F_theta p.2)) := hΘq.tendsto.comp hLim_fib
      have hLim_const : Tendsto (fun t : ℝ => angularMomentumSq U (F.flow (chart.X p) (-t)))
          atTop (𝓝 (angularMomentumSq U (chart.X p))) :=
        tendsto_const_nhds.congr' (eventually_ge_atTop (0 : ℝ) |>.mono fun t ht => (hCons t ht).symm)
      exact tendsto_nhds_unique hLim_const hLim_Θ
    · obtain ⟨r, hr_pos, _, hConst_r⟩ := hOffS_const p.2 ⟨hp.2, hsS⟩
      exact hConst_r p ⟨hp.1, ⟨by linarith, by linarith⟩⟩
  have hF_deriv_zero : ∀ s ∈ I \ chart.geom.S, deriv F_theta s = 0 := by
    intro s hs
    obtain ⟨r, hr_pos, hr_sub, hConst_r⟩ := hOffS_const s hs
    have hEq_const : F_theta =ᶠ[𝓝 s] fun _ => F_theta s := by
      filter_upwards [(isOpen_Ioo.mem_nhds (⟨by linarith, by linarith⟩ : s ∈ Ioo (s - r) (s + r)))] with s' hs'
      have h0s' : ((0 : ℝ), s') ∈ Ioo (-b₁) b₁ ×ˢ Ioo (s - r) (s + r) :=
        ⟨⟨neg_lt_zero.mpr hb₁_pos, hb₁_pos⟩, hs'⟩
      have hs'_I : s' ∈ I := (hr_sub hs').1
      rw [← hConst_r ((0 : ℝ), s') h0s', chart.X_init s' (hI_sub hs'_I)]
    rw [hEq_const.deriv_eq, deriv_const]
  exact ⟨⟨chart, b₁, s₁, hb₁_pos, hs₁_pos, hb₁_lt, hs₁_lt, I, Q₁, rfl, rfl, hI_sub, hQ₁_sub,
    F_theta, rfl, hConf, hTheta_eq_F, hF_deriv_zero⟩⟩

end

end CurrentEuler.Section3
