import ActualCapTransport
import CapGeometry
import EscapingCrosscut

/-! From a stationary interval's area chart to the actual escaping crosscut of the cap. -/

open Set Filter Topology MeasureTheory
open scoped ENNReal ContDiff

namespace CriticalEuler.ActualCapCrosscut

open ActualCapTransport HalfDiskFlux CapLevels PlanarActualFlow EscapingCrosscut

noncomputable section

private theorem reparametrized_orbit_is_regular {B : Plane → Plane} {A : Set Plane}
    (F : SmoothCapFlow B A) {x : Plane} {γ : ℝ → Plane} {τ : ℝ → ℝ} {u : ℝ}
    (hGerm : γ =ᶠ[𝓝 u] fun v => F.flow x (τ v))
    (hτ : ContDiffAt ℝ 1 τ u) (hτ' : deriv τ u ≠ 0)
    (hNonzero : F.field (F.flow x (τ u)) ≠ 0) :
    ContDiffAt ℝ 1 γ u ∧ deriv γ u ≠ 0 := by
  have hFlow : ContDiff ℝ 1 (F.flow x) := by
    apply contDiff_one_iff_deriv.mpr
    have hD (t : ℝ) : deriv (F.flow x) t = F.field (F.flow x t) := (F.ode x t).deriv
    refine ⟨fun t => (F.ode x t).differentiableAt,?_⟩
    rw [show deriv (F.flow x) = F.field ∘ F.flow x from funext hD]
    exact F.smooth.continuous.comp (continuous_iff_continuousAt.mpr fun t => (F.ode x t).continuousAt)
  have hDer : HasDerivAt γ (deriv τ u • F.field (F.flow x (τ u))) u :=
    ((F.ode x (τ u)).scomp u (hτ.differentiableAt_one.hasDerivAt)).congr_of_eventuallyEq hGerm
  exact ⟨(hFlow.contDiffAt.comp u hτ).congr_of_eventuallyEq hGerm,
    hDer.deriv.symm ▸ smul_ne_zero hτ' hNonzero⟩

private theorem reparametrized_log_orbit_is_regular {B : Plane → Plane} {A : Set Plane}
    (F : SmoothCapFlow B A) {x : Plane} {γ : ℝ → Plane} {T a b u : ℝ}
    (hGerm : γ =ᶠ[𝓝 u] fun v => F.flow x (T + Real.log ((v - a) / b) / (3 / 2)))
    (hb : b ≠ 0) (hp : (u - a) / b ≠ 0)
    (hNonzero : F.field (F.flow x (T + Real.log ((u - a) / b) / (3 / 2))) ≠ 0) :
    ContDiffAt ℝ 1 γ u ∧ deriv γ u ≠ 0 := by
  let τ := fun v : ℝ => T + Real.log ((v - a) / b) / (3 / 2)
  have hA : ContDiffAt ℝ 1 (fun v : ℝ => (v - a) / b) u := by fun_prop
  have hC : ContDiffAt ℝ 1 τ u :=
    contDiffAt_const.add (((Real.contDiffAt_log.mpr hp).comp u hA).div_const _)
  have hD : HasDerivAt (fun v : ℝ => (v - a) / b) (1 / b) u :=
    ((hasDerivAt_id u).sub_const a).div_const b
  have hτ : HasDerivAt τ ((1 / b) * ((u - a) / b)⁻¹ / (3 / 2)) u :=
    ((((Real.hasDerivAt_log hp).comp u hD).div_const (3 / 2)).const_add T).congr_deriv (by ring)
  have hnτ : deriv τ u ≠ 0 := by
    rw [hτ.deriv]
    exact div_ne_zero (mul_ne_zero (div_ne_zero one_ne_zero hb) (inv_ne_zero hp)) (by norm_num)
  exact reparametrized_orbit_is_regular F hGerm hC hnτ hNonzero

/-- A first exit from the cap cannot hit its invariant regular-level boundary. Momentum is
constant up to the exit, and connectedness would put the entire orbit segment in that same
regular-level component, contrary to the initial point lying off its trace. -/
theorem first_exit_misses_invariant_level
    {U : Scalar} {B : Plane → Plane} {A : Set Plane} {L c τ : ℝ} {p₀ x : Plane}
    (F : SmoothCapFlow B A) (hA : A ⊆ (connectedComponentIn (diskLevel U L c) p₀)ᶜ)
    (hClosure : closure A ⊆ areaHalfDisk L)
    (hq : ∀ p ∈ closure A, DifferentiableAt ℝ (angularMomentumSq U) p)
    (hT : ∀ p ∈ A, fderiv ℝ (angularMomentumSq U) p (B p) = 0)
    (hx : x ∈ A) (hτ : 0 < τ) (hFront : F.flow x τ ∈ frontier A)
    (hBefore : ∀ t ∈ Ico 0 τ, F.flow x t ∈ A) :
    F.flow x τ ∉ connectedComponentIn (diskLevel U L c) p₀ := by
  let q := angularMomentumSq U
  let P := F.flow x
  let C := P '' Icc 0 τ
  have hC : Continuous P := continuous_iff_continuousAt.mpr fun t ↦ (F.ode x t).continuousAt
  have hPC (t : ℝ) (ht : t ∈ Icc 0 τ) : P t ∈ closure A := by
    rcases eq_or_lt_of_le ht.2 with he | he
    · exact he.symm ▸ frontier_subset_closure hFront
    · exact subset_closure (hBefore t ⟨ht.1, he⟩)
  have hDeriv (t : ℝ) (ht : t ∈ Ico 0 τ) : HasDerivAt (q ∘ P) 0 t := by
    have hp := hBefore t ht
    have he : F.field (P t) = B (P t) := (F.germ _ (subset_closure hp)).self_of_nhds
    have h := ((hq (P t) (subset_closure hp)).hasFDerivAt.comp_hasDerivAt t (F.ode x t))
    rw [he, hT _ hp] at h
    exact h
  have hConstBefore (t : ℝ) (ht : t ∈ Ico 0 τ) : q (P t) = q (P 0) := by
    have h := (convex_Icc (0 : ℝ) t).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := q ∘ P) (f' := fun _ ↦ 0) (C := 0) (s := Icc (0 : ℝ) t)
      (fun s hs ↦ (hDeriv s ⟨hs.1, hs.2.trans_lt ht.2⟩).hasDerivWithinAt)
      (fun _ _ ↦ by simp) ⟨le_rfl, ht.1⟩ ⟨ht.1, le_rfl⟩
    exact sub_eq_zero.mp (norm_le_zero_iff.mp (by simpa only [zero_mul, Function.comp_apply] using h))
  have hContOn : ContinuousOn (q ∘ P) (Icc 0 τ) := by
    intro t ht
    exact (((hq _ (hPC _ ht)).continuousAt).comp hC.continuousAt).continuousWithinAt
  let Z := Icc (0 : ℝ) τ ∩ (q ∘ P) ⁻¹' {q (P 0)}
  have hZ : IsClosed Z := hContOn.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton
  have hZSub : Ico (0 : ℝ) τ ⊆ Z := fun t ht ↦ ⟨⟨ht.1, ht.2.le⟩, hConstBefore t ht⟩
  have hZall := closure_minimal hZSub hZ
  rw [closure_Ico hτ.ne] at hZall
  intro hHit
  have hc : q (P τ) = c := (connectedComponentIn_subset _ _ hHit).2
  have hbase : q (P 0) = c := ((hZall ⟨hτ.le, le_rfl⟩).2 : q (P τ) = q (P 0)).symm.trans hc
  have hSub : C ⊆ diskLevel U L c := by
    rintro p ⟨t, ht, rfl⟩
    exact ⟨hClosure (hPC _ ht), ((hZall ht).2 : q (P t) = q (P 0)).trans hbase⟩
  have hConnected : IsPreconnected C := (convex_Icc _ _).isPreconnected.image _ hC.continuousOn
  have htIn : P τ ∈ C := mem_image_of_mem _ ⟨hτ.le, le_rfl⟩
  have hxIn : P 0 ∈ C := mem_image_of_mem _ ⟨le_rfl, hτ.le⟩
  have hIn := hConnected.subset_connectedComponentIn htIn hSub hxIn
  have hEq : connectedComponentIn (diskLevel U L c) p₀ = connectedComponentIn (diskLevel U L c) (P τ) :=
    connectedComponentIn_eq hHit
  have hBad : x ∈ connectedComponentIn (diskLevel U L c) p₀ := by
    rw [hEq, ← F.at_zero x]
    exact hIn
  exact hA hx hBad

/-- The actual normal form on the stationary collar, together with the cap flow's area
contraction, produces an embedded proper crosscut with both endpoints on the curved edge.
The two arms are selected by the checked collar/Fubini argument, and their first exits
cannot land on the invariant level arc. -/
theorem exists_actual_escaping_cap_crosscut
    {U : Scalar} {B : Plane → Plane} {A : Set Plane} {L c zₗ zᵣ l r ρ : ℝ} {p₀ : Plane}
    (F : SmoothCapFlow B A) (hOpen : IsOpen A) (hFinite : volume A ≠ ⊤)
    (hA : A ⊆ (connectedComponentIn (diskLevel U L c) p₀)ᶜ)
    (hClosure : closure A ⊆ areaHalfDisk L)
    (hFront : frontier A = connectedComponentIn (diskLevel U L c) p₀ ∪ curvedBoundary L '' uIcc zₗ zᵣ)
    (hDiv : ∀ x ∈ A, Flow.divergence (fderiv ℝ B x) = 3 / 2)
    (hq : ∀ p ∈ closure A, DifferentiableAt ℝ (angularMomentumSq U) p)
    (hTransport : ∀ p ∈ A, fderiv ℝ (angularMomentumSq U) p (B p) = 0)
    (hlr : l < r) (hρ : 0 < ρ)
    {Y : Plane → Plane} {DY : Plane → Flow.End} (hYm : Measurable Y)
    (hMap : MapsTo Y (Ioo (-ρ) ρ ×ˢ Ioo l r) A)
    (hInj : InjOn Y (Ioo (-ρ) ρ ×ˢ Ioo l r))
    (hYD : ∀ p ∈ Ioo (-ρ) ρ ×ˢ Ioo l r, HasFDerivAt Y (DY p) p)
    (hYdet : ∀ p ∈ Ioo (-ρ) ρ ×ˢ Ioo l r, (DY p).det = 1)
    (hNormal : ∀ p ∈ Ioo (-ρ) ρ ×ˢ Ioo l r,
      B (Y p) = ((3 / 2 : ℝ) * p.1) • DY p Flow.xBasis) :
    ∃ t ∈ Ioo l r, ∃ (γ : ℝ → Plane) (s k : ℝ), s ∈ Ioo 0 1 ∧ 0 < k ∧
      ContinuousOn γ (Icc 0 1) ∧ InjOn γ (Icc 0 1) ∧ γ s = Y (0, t) ∧
      γ 0 ∈ curvedBoundary L '' uIcc zₗ zᵣ ∧ γ 1 ∈ curvedBoundary L '' uIcc zₗ zᵣ ∧
      MapsTo γ (Ioo 0 1) A ∧ (γ =ᶠ[𝓝 s] fun u ↦ Y (k * (u - s), t)) ∧
      (∀ u ∈ Icc 0 1, Tendsto (F.flow (γ u)) atBot (𝓝 (Y (0, t)))) ∧
      ∀ u ∈ Icc 0 1, u ≠ s → ContDiffAt ℝ 1 γ u ∧ deriv γ u ≠ 0 := by
  let forward := fun (n : ℕ) x ↦ F.flow x (n : ℝ)
  let backward := fun (n : ℕ) x ↦ F.flow x (-(n : ℝ))
  let rate := ENNReal.ofReal (Real.exp (-(3 / 2 : ℝ)))
  have hRate : rate < 1 := ENNReal.ofReal_lt_one.mpr (Real.exp_lt_one_iff.mpr (by norm_num))
  have hMeas (n : ℕ) : Measurable (forward n) :=
    (actual_spatial_time_map_contDiff F.smooth F.lipschitz F.at_zero F.ode (n : ℝ)).continuous.measurable
  have hInv (n : ℕ) : Function.LeftInverse (backward n) (forward n) := by
    intro x
    change F.flow (F.flow x (n : ℝ)) (-(n : ℝ)) = x
    rw [← F.add_time, add_neg_cancel, F.at_zero]
  have hScale (n : ℕ) : volume (backward n '' A) ≤ rate ^ n * volume A := by
    have he := F.backward_volume hDiv hOpen.measurableSet (G := A) Subset.rfl (Nat.cast_nonneg n)
    change volume (backward n '' A) = ENNReal.ofReal (Real.exp (-(3 / 2 : ℝ) * (n : ℝ))) * volume A at he
    rw [he, mul_comm (-(3 / 2 : ℝ)), Real.exp_natCast_mul, ENNReal.ofReal_pow (Real.exp_pos _).le]
  obtain ⟨t, ht, hFoot, ⟨bNeg, hbNeg, hNeg, nNeg, hnNeg⟩, ⟨bPos, hbPos, hPos, nPos, hnPos⟩⟩ :=
    CapGeometry.exists_stationary_foot_with_two_escaping_arms hOpen.measurableSet hFinite hlr hρ
      forward backward hRate hMeas hInv hScale Y DY hYm hMap hInj hYD hYdet
  let J := curvedBoundary L '' uIcc zₗ zᵣ
  let fiber := fun b : ℝ ↦ Y (b, t)
  let w := fun b : ℝ ↦ DY (b, t) Flow.xBasis
  have hFiber (b : ℝ) (hb : b ∈ Icc bNeg bPos) : (b, t) ∈ Ioo (-ρ) ρ ×ˢ Ioo l r :=
    ⟨⟨hbNeg.1.trans_le hb.1, hb.2.trans_lt hbPos.2⟩, ht⟩
  have hZeroB : 0 ∈ Icc bNeg bPos := ⟨hbNeg.2.le, hbPos.1.le⟩
  have hDer (b : ℝ) (hb : b ∈ Icc bNeg bPos) : HasDerivAt fiber (w b) b := by
    have h := (hYD (b, t) (hFiber b hb)).comp_hasDerivAt b
      ((hasDerivAt_id b).prodMk (hasDerivAt_const b t))
    exact h
  have hLift (b : ℝ) (hb : b ∈ Icc bNeg bPos) : F.field (fiber b) = ((3 / 2 : ℝ) * b) • w b := by
    have he := (F.germ (fiber b) (subset_closure (hMap (hFiber b hb)))).self_of_nhds
    exact he.trans (hNormal (b, t) (hFiber b hb))
  obtain ⟨hStat, hCollar⟩ := actual_flow_matches_stationary_normal_fiber F.lipschitz F.at_zero F.ode
    (by norm_num : (0 : ℝ) < 3 / 2) hZeroB hDer hLift
  have hφ (x : Plane) : Continuous (F.flow x) := continuous_iff_continuousAt.mpr fun u ↦ (F.ode x u).continuousAt
  have hArm (b : ℝ) (hb : b ∈ Icc bNeg bPos) (n : ℕ) (hn : forward n (fiber b) ∉ A) :
      ∃ exit : ℝ, (∀ u < exit, F.flow (fiber b) u ∈ A) ∧ F.flow (fiber b) exit ∈ J := by
    have hx : fiber b ∈ A := hMap (hFiber b hb)
    obtain ⟨τ, hτ, hOn, hEarlier⟩ := ConnectorSweep.exists_first_exit hOpen (hφ (fiber b))
      (by rwa [F.at_zero]) (Nat.cast_nonneg n) hn
    have hNo := first_exit_misses_invariant_level F hA hClosure hq hTransport hx hτ.1 hOn hEarlier
    refine ⟨τ, ?_, ?_⟩
    · intro u hu
      rcases le_or_gt 0 u with h | h
      · exact hEarlier u ⟨h, hu⟩
      · have hBack := F.backward _ hx (-u) (neg_nonneg.mpr h.le)
        simpa only [neg_neg] using hBack
    · rw [hFront] at hOn
      exact hOn.resolve_left hNo
  have hNb : bNeg ∈ Icc bNeg bPos := ⟨le_rfl, (hbNeg.2.trans hbPos.1).le⟩
  have hPb : bPos ∈ Icc bNeg bPos := ⟨(hbNeg.2.trans hbPos.1).le, le_rfl⟩
  obtain ⟨TNeg, hNinside, hNedge⟩ := hArm bNeg hNb nNeg hnNeg
  obtain ⟨TPos, hPinside, hPedge⟩ := hArm bPos hPb nPos hnPos
  let N₀ := F.flow (fiber bNeg)
  let P₀ := F.flow (fiber bPos)
  let X : Set Plane := {fiber 0} ∪ N₀ '' Iio TNeg ∪ P₀ '' Iio TPos
  let E : Set Plane := {N₀ TNeg, P₀ TPos}
  have hXA : X ⊆ A := by
    intro x hx
    rcases hx with h | ⟨u, hu, rfl⟩
    · rcases h with hz | ⟨u, hu, rfl⟩
      · have he : x = fiber 0 := hz
        exact he.symm ▸ hFoot
      · exact hNinside _ hu
    · exact hPinside _ hu
  have hEJ : E ⊆ J := by
    intro x hx
    rcases hx with h | h
    · have he : x = N₀ TNeg := h
      exact he.symm ▸ hNedge
    · have he : x = P₀ TPos := h
      exact he.symm ▸ hPedge
  let N : Arm F.flow fiber (3 / 2) X E := ⟨fiber bNeg, bNeg, TNeg, hCollar bNeg hNb,
    fun u hu ↦ Or.inl (Or.inr (mem_image_of_mem _ hu)), by simp [E, N₀]⟩
  let P : Arm F.flow fiber (3 / 2) X E := ⟨fiber bPos, bPos, TPos, hCollar bPos hPb,
    fun u hu ↦ Or.inr (mem_image_of_mem _ hu), by simp [E, P₀]⟩
  have hi : InjOn fiber (Icc bNeg bPos) := by
    intro b hb d hd he
    exact congrArg Prod.fst (hInj (hFiber b hb) (hFiber d hd) he)
  obtain ⟨γ, s, k, hs, hk, hc, hiγ, he, _, _, hγL, hγR, hγMap, hGerm,hLGerm,hRGerm⟩ :=
    escaping_arms_give_proper_crosscut P N (by norm_num) hbPos.1 hbNeg.2 F.add_time hφ hStat hi
      (hDer 0 hZeroB).continuousAt (Or.inl (Or.inl rfl))
  have hInitLimit (b : ℝ) (hb : b ∈ Icc bNeg bPos) :
      Tendsto (F.flow (fiber b)) atBot (𝓝 (fiber 0)) := by
    have hTime : Tendsto (fun u : ℝ ↦ (3 / 2 : ℝ) * u) atBot atBot :=
      (tendsto_const_mul_atBot_of_pos (by norm_num : (0 : ℝ) < 3 / 2)).mpr tendsto_id
    have hEx := Real.tendsto_exp_atBot.comp hTime
    have hMul : Tendsto (fun u : ℝ ↦ b * Real.exp ((3 / 2 : ℝ) * u)) atBot (𝓝 0) := by
      simpa only [mul_zero, Function.comp_apply] using (tendsto_const_nhds (x := b)).mul hEx
    have hBase : Tendsto (fun u : ℝ ↦ fiber (b * Real.exp ((3 / 2 : ℝ) * u))) atBot (𝓝 (fiber 0)) :=
      (hDer 0 hZeroB).continuousAt.tendsto.comp hMul
    exact hBase.congr' ((eventually_le_atBot (0 : ℝ)).mono fun u hu ↦ (hCollar b hb u hu).symm)
  have hLimitShift (b : ℝ) (hb : b ∈ Icc bNeg bPos) (u : ℝ) :
      Tendsto (F.flow (F.flow (fiber b) u)) atBot (𝓝 (fiber 0)) := by
    have hShift : Tendsto (fun v : ℝ ↦ u + v) atBot atBot := by
      refine Filter.tendsto_atBot.mpr (fun m ↦ ?_)
      filter_upwards [eventually_le_atBot (m - u)] with v hv
      linarith only [hv]
    have hLim := (hInitLimit b hb).comp hShift
    have hEq : (F.flow (fiber b)) ∘ (fun v : ℝ ↦ u + v) = F.flow (F.flow (fiber b) u) :=
      funext fun v ↦ F.add_time (fiber b) u v
    rwa [hEq] at hLim
  have hLimitX (y : Plane) (hy : y ∈ X ∪ E) : Tendsto (F.flow y) atBot (𝓝 (fiber 0)) := by
    rcases hy with hX | hE
    · rcases hX with hL | ⟨u, hu, rfl⟩
      · rcases hL with hF | ⟨u, hu, rfl⟩
        · have he : y = fiber 0 := hF
          have hConst : F.flow (fiber 0) = (fun _ : ℝ ↦ fiber 0) := funext hStat
          rw [he, hConst]
          exact tendsto_const_nhds
        · exact hLimitShift bNeg hNb u
      · exact hLimitShift bPos hPb u
    · rcases hE with hN | hP
      · have he : y = N₀ TNeg := hN
        rw [he]
        exact hLimitShift bNeg hNb TNeg
      · have he : y = P₀ TPos := hP
        rw [he]
        exact hLimitShift bPos hPb TPos
  have hNZ (b : ℝ) (hb : b ∈ Icc bNeg bPos) (hb0 : b ≠ 0) (u : ℝ) :
      F.field (F.flow (fiber b) u) ≠ 0 := by
    intro h0
    let x := F.flow (fiber b) u
    have heq : F.flow (fiber b) = (fun _ => x) :=
      EulerNonexistence.ScalarCenterFlow.global_autonomous_unique F.lipschitz (F.ode _)
        (fun v => by simpa only [x,h0] using hasDerivAt_const v x) (t := u) rfl
    have hxb : fiber b = x := (F.at_zero _).symm.trans (congrFun heq 0)
    have hLim := hInitLimit b hb
    rw [heq] at hLim
    exact hb0 (hi hb hZeroB (hxb.trans (tendsto_nhds_unique tendsto_const_nhds hLim)))
  refine ⟨t, ht, γ, s, k, hs, hk, hc, hiγ, he, hEJ hγL, hEJ hγR, (fun _ hu ↦ hXA (hγMap hu)), hGerm, ?_,?_⟩
  · intro u hu
    apply hLimitX
    rcases eq_or_lt_of_le hu.1 with h | h
    · exact Or.inr (h ▸ hγL)
    rcases eq_or_lt_of_le hu.2 with h₂ | h₂
    · exact Or.inr (h₂.symm ▸ hγR)
    exact Or.inl (hγMap ⟨h, h₂⟩)
  · intro u _ hu
    rcases lt_or_gt_of_ne hu with h | h
    · have hp : 0 < 1 - u / s := sub_pos.mpr ((div_lt_one hs.1).mpr h)
      have hs0 : s ≠ 0 := hs.1.ne'
      have hEq (v : ℝ) : 1 - v / s = (v - s) / (-s) := by field_simp; ring
      have hG : γ =ᶠ[𝓝 u] fun v => F.flow (fiber bNeg) (TNeg + Real.log ((v - s) / (-s)) / (3 / 2)) := by
        simpa only [N, hEq] using hLGerm u h
      have hp' : (u - s) / (-s) ≠ 0 := (hEq u ▸ hp).ne'
      exact reparametrized_log_orbit_is_regular F hG (neg_ne_zero.mpr hs0) hp'
        (hNZ bNeg hNb hbNeg.2.ne _)
    · have hb : 1 - s ≠ 0 := (sub_pos.mpr hs.2).ne'
      have hp : 0 < (u - s) / (1 - s) := div_pos (sub_pos.mpr h) (sub_pos.mpr hs.2)
      exact reparametrized_log_orbit_is_regular F (hRGerm u h) hb hp.ne'
        (hNZ bPos hPb hbPos.1.ne' _)

/-- Two actual cut traces are disjoint if their stationary feet are distinct. At every point
of each trace the backward flow converges to its own foot. -/
theorem disjoint_crosscuts_of_distinct_backward_feet
    {Φ : Plane → ℝ → Plane} {γ₁ γ₂ : ℝ → Plane} {p₁ p₂ : Plane} (hNe : p₁ ≠ p₂)
    (h₁ : ∀ u ∈ Icc 0 1, Tendsto (Φ (γ₁ u)) atBot (𝓝 p₁))
    (h₂ : ∀ u ∈ Icc 0 1, Tendsto (Φ (γ₂ u)) atBot (𝓝 p₂)) :
    Disjoint (γ₁ '' Icc 0 1) (γ₂ '' Icc 0 1) := by
  apply Set.disjoint_left.mpr
  rintro y ⟨s, hs, rfl⟩ ⟨t, ht, he⟩
  have h := h₂ t ht
  rw [he] at h
  exact hNe (tendsto_nhds_unique (h₁ s hs) h)

/-- The only stationary point on an escaping crosscut is its chosen foot. -/
theorem stationary_point_on_crosscut_is_foot
    {B : Plane → Plane} {A : Set Plane} (F : SmoothCapFlow B A)
    {γ : ℝ → Plane} {p y : Plane} (hy : y ∈ γ '' Icc 0 1) (hyA : y ∈ closure A)
    (hBy : B y = 0) (hLim : ∀ u ∈ Icc 0 1, Tendsto (F.flow (γ u)) atBot (𝓝 p)) :
    y = p := by
  have hzero : F.field y = 0 := ((F.germ y hyA).self_of_nhds).trans hBy
  have he : F.flow y = (fun _ : ℝ ↦ y) :=
    EulerNonexistence.ScalarCenterFlow.global_autonomous_unique F.lipschitz (F.ode y)
      (fun t ↦ by rw [hzero]; exact hasDerivAt_const t y) (t := 0) (F.at_zero y)
  obtain ⟨u, hu, rfl⟩ := hy
  have h := hLim u hu
  rw [he] at h
  exact tendsto_nhds_unique tendsto_const_nhds h

end
end CriticalEuler.ActualCapCrosscut

#print axioms CriticalEuler.ActualCapCrosscut.first_exit_misses_invariant_level
#print axioms CriticalEuler.ActualCapCrosscut.exists_actual_escaping_cap_crosscut
#print axioms CriticalEuler.ActualCapCrosscut.disjoint_crosscuts_of_distinct_backward_feet
#print axioms CriticalEuler.ActualCapCrosscut.stationary_point_on_crosscut_is_foot
