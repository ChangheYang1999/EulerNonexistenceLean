import CapCollars

/-! Local charts for a regular level joined to a transverse curved edge. -/

open Set Filter Topology

namespace CriticalEuler.CapTraceTopology

open HalfDiskFlux CapLevels ArcEndpoints CapCollars ComplementSides

noncomputable section

private theorem derivative_coordinate (f : Scalar) (p v : Plane) :
    fderiv ℝ f p v = first f p * v.1 + second f p * v.2 := by
  have hv : v = v.1 • ((1, 0) : Plane) + v.2 • ((0, 1) : Plane) := by
    apply Prod.ext <;> simp
  conv_lhs => rw [hv]
  rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  unfold first second
  ring

private theorem centered_pair_chart {f g : Scalar} {p : Plane}
    (hf : ContDiffAt ℝ 1 f p) (hg : ContDiffAt ℝ 1 g p)
    (hdet : first f p * second g p - second f p * first g p ≠ 0) :
    ∃ e : OpenPartialHomeomorph Plane Plane, p ∈ e.source ∧
      ∀ x, e x = (f x - f p, g x - g p) := by
  let F := fun x ↦ (f x - f p, g x - g p)
  have hF : ContDiffAt ℝ 1 F p := (hf.sub contDiffAt_const).prodMk (hg.sub contDiffAt_const)
  let A := (fderiv ℝ f p).prod (fderiv ℝ g p)
  have hA : HasFDerivAt F A p :=
    ((hf.differentiableAt one_ne_zero).hasFDerivAt.sub_const _).prodMk
      ((hg.differentiableAt one_ne_zero).hasFDerivAt.sub_const _)
  have hker : A.ker = ⊥ := by
    apply LinearMap.ker_eq_bot'.mpr
    intro v hv
    have hx : fderiv ℝ f p v = 0 := congrArg Prod.fst hv
    have hy : fderiv ℝ g p v = 0 := congrArg Prod.snd hv
    rw [derivative_coordinate] at hx hy
    have h1 : (first f p * second g p - second f p * first g p) * v.1 = 0 := by
      linear_combination second g p * hx - second f p * hy
    have h2 : (first f p * second g p - second f p * first g p) * v.2 = 0 := by
      linear_combination first f p * hy - first g p * hx
    exact Prod.ext ((mul_eq_zero.mp h1).resolve_left hdet) ((mul_eq_zero.mp h2).resolve_left hdet)
  have hrange : A.range = ⊤ :=
    LinearMap.range_eq_top.mpr (LinearMap.injective_iff_surjective.mp (LinearMap.ker_eq_bot.mp hker))
  let E := ContinuousLinearEquiv.ofBijective A hker hrange
  have hA' : HasFDerivAt F (E : Plane →L[ℝ] Plane) p := hA
  exact ⟨hF.toOpenPartialHomeomorph _ hA' one_ne_zero,
    hF.mem_toOpenPartialHomeomorph_source hA' one_ne_zero, fun _ ↦ rfl⟩

theorem restrict_chart_to_square (e : OpenPartialHomeomorph Plane Plane)
    {p : Plane} (hp : p ∈ e.source) (hp₀ : e p = 0) {N : Set Plane} (hN : N ∈ 𝓝 p) :
    ∃ (e' : OpenPartialHomeomorph Plane Plane) (ε : ℝ), 0 < ε ∧ p ∈ e'.source ∧
      e'.source ⊆ N ∧ e'.target = Ioo (-ε) ε ×ˢ Ioo (-ε) ε ∧ ∀ x, e' x = e x := by
  have h₀ : (0 : Plane) ∈ e.target := hp₀ ▸ e.map_source hp
  have hBack : e.symm 0 = p := by rw [← hp₀, e.left_inv hp]
  have hT : e.target ∈ 𝓝 (0 : Plane) := e.open_target.mem_nhds h₀
  have hCI : ContinuousAt e.symm (0 : Plane) := (e.continuousOn_symm _ h₀).continuousAt hT
  have hEN : ∀ᶠ y in 𝓝 (0 : Plane), e.symm y ∈ N :=
    hCI.eventually (by rwa [hBack])
  obtain ⟨ε, hε, hBall⟩ := Metric.mem_nhds_iff.mp (inter_mem hT hEN)
  let Q := Ioo (-ε) ε ×ˢ Ioo (-ε) ε
  have hQ : IsOpen Q := isOpen_Ioo.prod isOpen_Ioo
  have hQB : Q = Metric.ball (0 : Plane) ε := by
    have hI : Ioo (-ε) ε = Metric.ball (0 : ℝ) ε := by
      ext x
      rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_lt]
      rfl
    dsimp [Q]
    rw [hI, ball_prod_same]
    rfl
  have hQT : Q ⊆ e.target := fun y hy ↦ (hBall (hQB ▸ hy)).1
  let e' := (e.symm.restrOpen Q hQ).symm
  have hE'T : e'.target = Q := by
    change (e.symm.restrOpen Q hQ).source = Q
    rw [OpenPartialHomeomorph.restrOpen_source]
    exact inter_eq_right.mpr hQT
  have h₀' : (0 : Plane) ∈ e'.target := by rw [hE'T, hQB]; exact Metric.mem_ball_self hε
  have hP' : p ∈ e'.source := by
    have h := e'.map_target h₀'
    change e.symm 0 ∈ e'.source at h
    rwa [hBack] at h
  refine ⟨e', ε, hε, hP', ?_, hE'T, fun _ ↦ rfl⟩
  intro x hx
  have ht : e' x ∈ e'.target := e'.map_source hx
  have hIn : e' x ∈ Metric.ball (0 : Plane) ε := hQB ▸ (hE'T ▸ ht)
  have hN' := (hBall hIn).2
  have hId : e.symm (e' x) = x := e'.left_inv hx
  exact hId ▸ hN'

/-- The sign of a nonzero first derivative detects which side of the endpoint belongs to a
nearby closed subinterval. The signed scale incorporates the direction of the subinterval. -/
theorem local_interval_sign_of_derivative {f : ℝ → ℝ} {u v d : ℝ}
    (huv : u ≠ v) (hDer : HasDerivAt f d u) (hd : d ≠ 0) :
    ∀ᶠ w in 𝓝 u, 0 ≤ ((v - u) * d) * (f w - f u) ↔ w ∈ uIcc u v := by
  have hR : 0 < |v - u| := abs_pos.mpr (sub_ne_zero.mpr huv.symm)
  have hlim : Tendsto (fun w ↦ d * slope f u w) (𝓝[≠] u) (𝓝 (d * d)) :=
    hDer.tendsto_slope.const_mul d
  have hSlope : ∀ᶠ w in 𝓝 u, w ≠ u → 0 < d * slope f u w :=
    eventually_nhdsWithin_iff.mp (hlim.eventually (isOpen_Ioi.mem_nhds (mul_self_pos.mpr hd)))
  filter_upwards [Metric.ball_mem_nhds u hR, hSlope] with w hw hsign
  by_cases he : w = u
  · subst w
    simp
  have hP : 0 < d * slope f u w := hsign he
  have hMul : ((v - u) * d) * (f w - f u) = ((w - u) * (v - u)) * (d * slope f u w) := by
    have h : (w - u) * slope f u w = f w - f u := sub_smul_slope f u w
    rw [← h]
    ring
  rw [hMul, mul_nonneg_iff_of_pos_right hP]
  have hClose : |w - u| < |v - u| := Metric.mem_ball.mp hw
  rcases lt_or_gt_of_ne huv with h | h
  · rw [uIcc_of_le h.le, mul_nonneg_iff_of_pos_right (sub_pos.mpr h), sub_nonneg]
    rw [abs_of_pos (sub_pos.mpr h), abs_lt] at hClose
    exact ⟨fun hU ↦ ⟨hU, by linarith only [hClose.2]⟩, fun hW ↦ hW.1⟩
  · have hM : (0 ≤ (w - u) * (v - u)) ↔ w ≤ u := by
      constructor
      · intro hw
        by_contra! hWU
        exact (not_lt_of_ge hw) (mul_neg_of_pos_of_neg (sub_pos.mpr hWU) (sub_neg.mpr h))
      · intro hw
        exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hw) (sub_nonpos.mpr h.le)
    rw [uIcc_of_ge h.le, hM]
    rw [abs_of_neg (sub_neg.mpr h), abs_lt] at hClose
    exact ⟨fun hU ↦ ⟨by linarith only [hClose.1], hU⟩, fun hW ↦ hW.2⟩

theorem level_component_of_vertical_fiber
    {U : Scalar} {L c ε : ℝ} {p₀ p : Plane} {I : Set ℝ}
    (e : OpenPartialHomeomorph Plane Plane) (hp : p ∈ e.source) (hp0 : e p = 0)
    (hK : p ∈ connectedComponentIn (diskLevel U L c) p₀)
    (hTarget : e.target = Ioo (-ε) ε ×ˢ Ioo (-ε) ε) (hε : 0 < ε)
    (hI : Convex ℝ I) (hI₀ : 0 ∈ I) (hIε : I ⊆ Ioo (-ε) ε)
    (hS : ∀ x ∈ e.source, 0 < x.1)
    (hQ : ∀ x ∈ e.source, (e x).1 = 0 ↔ angularMomentumSq U x = c)
    (hR : ∀ x ∈ e.source, (e x).2 ∈ I ↔ diskRadiusSq x ≤ L ^ 2) :
    ∀ x ∈ e.source, x ∈ connectedComponentIn (diskLevel U L c) p₀ ↔
      (e x).1 = 0 ∧ (e x).2 ∈ I := by
  let γ := fun t : ℝ ↦ e.symm (0, t)
  have hT (t : ℝ) (ht : t ∈ I) : (0, t) ∈ e.target := by
    rw [hTarget]
    exact ⟨⟨neg_lt_zero.mpr hε, hε⟩, hIε ht⟩
  have hC : ContinuousOn γ I := e.continuousOn_symm.comp
    (by fun_prop : ContinuousOn (fun t : ℝ ↦ ((0 : ℝ), t)) I) hT
  have hSub : γ '' I ⊆ diskLevel U L c := by
    rintro x ⟨t, ht, rfl⟩
    have hXS : γ t ∈ e.source := e.map_target (hT t ht)
    have hXY : e (γ t) = (0,t) := e.right_inv (hT t ht)
    have hR' : (e (γ t)).2 ∈ I := by rw [hXY]; exact ht
    exact ⟨⟨(hS _ hXS).le, (hR _ hXS).mp hR'⟩, (hQ _ hXS).mp (congrArg Prod.fst hXY)⟩
  have h0 : γ 0 = p := by change e.symm (0 : Plane) = p; rw [← hp0, e.left_inv hp]
  have hP : p ∈ γ '' I := ⟨0, hI₀, h0⟩
  have hComp := (hI.isPreconnected.image _ hC).subset_connectedComponentIn hP hSub
  intro x hx
  constructor
  · intro hxK
    have hs := connectedComponentIn_subset _ _ hxK
    exact ⟨(hQ x hx).mpr hs.2, (hR x hx).mpr hs.1.2⟩
  · rintro ⟨hX, hxI⟩
    have hInv : γ (e x).2 = x := by
      change e.symm (0, (e x).2) = x
      have hPair : ((0 : ℝ), (e x).2) = e x := Prod.ext hX.symm rfl
      rw [hPair, e.left_inv hx]
    have hIn : x ∈ γ '' I := ⟨(e x).2, hxI, hInv⟩
    rw [connectedComponentIn_eq hK]
    exact hComp hIn

private theorem disk_radius_eq_iff_curved {x : Plane} {L : ℝ} :
    diskRadiusSq x = L ^ 2 ↔ x = curvedBoundary L x.2 := by
  constructor
  · intro h
    apply Prod.ext
    · unfold curvedBoundary halfWidth
      change x.1 = (L ^ 2 - x.2 ^ 2) / 2
      unfold diskRadiusSq at h
      linarith only [h]
    · rfl
  · intro h
    conv_lhs => rw [h]
    unfold diskRadiusSq curvedBoundary halfWidth
    ring

private theorem radius_partials (p : Plane) :
    first diskRadiusSq p = 2 ∧ second diskRadiusSq p = 2 * p.2 := by
  simp [first, second, (diskRadiusSq_hasFDerivAt p).fderiv]

set_option maxHeartbeats 750000 in
/-- A real level crossing a curved endpoint transversely has an actual local two-sided
collar. The chart is the signed level value and the radius, so the local trace is the
union of two coordinate half-axes. -/
theorem local_sides_at_curved_endpoint
    {U : Scalar} {L c z z' : ℝ} {p₀ : Plane}
    (hz : z ∈ Ioo (-L) L) (hzz : z ≠ z')
    (hpK : curvedBoundary L z ∈ connectedComponentIn (diskLevel U L c) p₀)
    (hq : ContDiffAt ℝ 1 (angularMomentumSq U) (curvedBoundary L z))
    (hTrace : deriv (angularMomentumSq U ∘ curvedBoundary L) z ≠ 0) :
    Nonempty (LocalSides
      (connectedComponentIn (diskLevel U L c) p₀ ∪ curvedBoundary L '' uIcc z z')
      (curvedBoundary L z)) := by
  let p := curvedBoundary L z
  let q := angularMomentumSq U
  let g := q ∘ curvedBoundary L
  let d := deriv g z
  let σ := (z' - z) * d
  let Q := fun x : Plane ↦ σ * q x
  have hc : q p = c := (connectedComponentIn_subset _ _ hpK).2
  have hAxis : 0 < p.1 := curvedBoundary_first_pos hz
  have hRad : diskRadiusSq p = L ^ 2 := disk_radius_eq_iff_curved.mpr rfl
  have hσ : σ ≠ 0 := mul_ne_zero (sub_ne_zero.mpr hzz.symm) hTrace
  have hqD : DifferentiableAt ℝ q p := hq.differentiableAt one_ne_zero
  have hgD : HasDerivAt g d z := (curvedBoundary_trace_hasDerivAt hqD).differentiableAt.hasDerivAt
  have hSideZ := local_interval_sign_of_derivative hzz hgD hTrace
  have hpZ : p.2 = z := rfl
  have hSide : ∀ᶠ x in 𝓝 p, 0 ≤ σ * (q (curvedBoundary L x.2) - c) ↔ x.2 ∈ uIcc z z' := by
    have hproj : Tendsto (fun x : Plane ↦ x.2) (𝓝 p) (𝓝 z) := by
      rw [← hpZ]
      exact continuous_snd.continuousAt
    have hSideZ' : ∀ᶠ t in 𝓝 z, 0 ≤ σ * (q (curvedBoundary L t) - c) ↔ t ∈ uIcc z z' := by
      have hc' : q (curvedBoundary L z) = c := hc
      simpa only [σ, g, Function.comp_apply, hc'] using hSideZ
    exact hproj.eventually hSideZ'
  have hQ : ContDiffAt ℝ 1 Q p := contDiffAt_const.mul hq
  have hρ : ContDiffAt ℝ 1 diskRadiusSq p := by unfold diskRadiusSq; fun_prop
  have hQD : HasFDerivAt Q (σ • fderiv ℝ q p) p := hqD.hasFDerivAt.const_smul σ
  have hD : first Q p * second diskRadiusSq p - second Q p * first diskRadiusSq p = -2 * σ * d := by
    have hs := level_tangent_boundary_derivative (q := q) (L := L) (z := z) hqD
    change fderiv ℝ diskRadiusSq p (-second q p, first q p) = -2 * d at hs
    rw [derivative_coordinate] at hs
    have hx : first Q p = σ * first q p := by simp [first, hQD.fderiv]
    have hy : second Q p = σ * second q p := by simp [second, hQD.fderiv]
    rw [hx, hy]
    linear_combination σ * hs
  have hdet : first Q p * second diskRadiusSq p - second Q p * first diskRadiusSq p ≠ 0 := by
    rw [hD]
    exact mul_ne_zero (mul_ne_zero (by norm_num : (-2 : ℝ) ≠ 0) hσ) hTrace
  obtain ⟨e, hpE, he⟩ := centered_pair_chart hQ hρ hdet
  have he0 : e p = 0 := by rw [he]; simp
  let N := {x : Plane | 0 < x.1 ∧ (0 ≤ σ * (q (curvedBoundary L x.2) - c) ↔ x.2 ∈ uIcc z z')}
  have hN : N ∈ 𝓝 p := by
    have hAxisN : {x : Plane | 0 < x.1} ∈ 𝓝 p :=
      (isOpen_lt continuous_const continuous_fst).mem_nhds hAxis
    exact inter_mem hAxisN hSide
  obtain ⟨e', ε, hε, hpE', hNE, hEB, hEE⟩ := restrict_chart_to_square e hpE he0 hN
  have he' (x : Plane) : e' x = (σ * (q x - c), diskRadiusSq x - L ^ 2) := by
    rw [hEE, he, hRad]
    apply Prod.ext
    · change σ * q x - σ * q p = σ * (q x - c)
      rw [hc]
      ring
    · rfl
  have hVert : ∀ x ∈ e'.source, x ∈ connectedComponentIn (diskLevel U L c) p₀ ↔
      (e' x).1 = 0 ∧ (e' x).2 ∈ Ioc (-ε) 0 := by
    apply level_component_of_vertical_fiber e' hpE' (by rw [hEE, he0]) hpK hEB hε
      (convex_Ioc _ _) ⟨neg_lt_zero.mpr hε, le_rfl⟩
      (fun _ hx ↦ ⟨hx.1, hx.2.trans_lt hε⟩) (fun x hx ↦ (hNE hx).1)
    · intro x hx
      rw [he']
      change σ * (q x - c) = 0 ↔ q x = c
      rw [mul_eq_zero, or_iff_right hσ, sub_eq_zero]
    · intro x hx
      have hMap := e'.map_source hx
      rw [hEB] at hMap
      have hlo : -ε < (e' x).2 := hMap.2.1
      change (-ε < (e' x).2 ∧ (e' x).2 ≤ 0) ↔ _
      rw [and_iff_right hlo, he']
      exact sub_nonpos
  refine ⟨sides_of_right_angle_trace e' hpE' hε hε hEB ?_⟩
  intro x hx
  have hMap := e'.map_source hx
  rw [hEB] at hMap
  have hlo : -ε < (e' x).2 := hMap.2.1
  have hVertEq : (e' x).2 ∈ Ioc (-ε) 0 ↔ (e' x).2 ≤ 0 := and_iff_right hlo
  have hCurve : x ∈ curvedBoundary L '' uIcc z z' ↔ (e' x).2 = 0 ∧ 0 ≤ (e' x).1 := by
    rw [he']
    change x ∈ curvedBoundary L '' uIcc z z' ↔ diskRadiusSq x - L ^ 2 = 0 ∧ 0 ≤ σ * (q x - c)
    rw [sub_eq_zero, disk_radius_eq_iff_curved]
    constructor
    · rintro ⟨t, ht, rfl⟩
      exact ⟨rfl, (hNE hx).2.mpr ht⟩
    · rintro ⟨he, hqsign⟩
      refine ⟨x.2, (hNE hx).2.mp ?_, he.symm⟩
      rw [← he]
      exact hqsign
  rw [mem_union, hVert x hx, hVertEq, hCurve]

private theorem projection_partials (p : Plane) :
    first Prod.fst p = 1 ∧ second Prod.fst p = 0 ∧
      first Prod.snd p = 0 ∧ second Prod.snd p = 1 := by
  have hF : fderiv ℝ (@Prod.fst ℝ ℝ) p = ContinuousLinearMap.fst ℝ ℝ ℝ :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.fderiv
  have hS : fderiv ℝ (@Prod.snd ℝ ℝ) p = ContinuousLinearMap.snd ℝ ℝ ℝ :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.fderiv
  simp only [first, second, hF, hS]
  exact ⟨rfl, rfl, rfl, rfl⟩

private theorem centered_regular_level_chart {q : Scalar} {p : Plane}
    (hq : ContDiffAt ℝ 1 q p) (hReg : fderiv ℝ q p ≠ 0) :
    ∃ e : OpenPartialHomeomorph Plane Plane, p ∈ e.source ∧ e p = 0 ∧
      ∀ x, (e x).1 = q x - q p := by
  have hPartial : first q p ≠ 0 ∨ second q p ≠ 0 := by
    by_contra! h
    apply hReg
    apply ContinuousLinearMap.ext
    intro x
    rw [derivative_coordinate, h.1, h.2]
    simp
  have ⟨hf, hf', hg, hg'⟩ := projection_partials p
  rcases hPartial with h | h
  · have hd : first q p * second Prod.snd p - second q p * first Prod.snd p ≠ 0 := by simpa only [hg, hg', mul_zero, mul_one, sub_zero] using h
    obtain ⟨e, hp, he⟩ := centered_pair_chart hq contDiffAt_snd hd
    exact ⟨e, hp, by rw [he]; simp, fun x ↦ congrArg Prod.fst (he x)⟩
  · have hd : first q p * second Prod.fst p - second q p * first Prod.fst p ≠ 0 := by
      simpa only [hf, hf', mul_zero, mul_one, zero_sub, neg_ne_zero] using h
    obtain ⟨e, hp, he⟩ := centered_pair_chart hq contDiffAt_fst hd
    exact ⟨e, hp, by rw [he]; simp, fun x ↦ congrArg Prod.fst (he x)⟩

def sides_of_vertical_trace {J : Set Plane} {p : Plane}
    (e : OpenPartialHomeomorph Plane Plane) (hp : p ∈ e.source) {ε : ℝ} (hε : 0 < ε)
    (hTarget : e.target = Ioo (-ε) ε ×ˢ Ioo (-ε) ε)
    (hTrace : ∀ x ∈ e.source, x ∈ J ↔ (e x).1 = 0) : LocalSides J p := by
  let f := e.transHomeomorph (Homeomorph.prodComm ℝ ℝ)
  have hFT : f.target = Ioo (-ε) ε ×ˢ Ioo (-ε) ε := by
    change (Homeomorph.prodComm ℝ ℝ).symm ⁻¹' e.target = _
    rw [hTarget]
    ext x
    change (x.2 ∈ Ioo (-ε) ε ∧ x.1 ∈ Ioo (-ε) ε) ↔
      (x.1 ∈ Ioo (-ε) ε ∧ x.2 ∈ Ioo (-ε) ε)
    exact and_comm
  exact LocalSides.of_flattened_trace f hp hε hε hFT hTrace

/-- A point of the level arc strictly inside the half-disk has an actual two-sided collar
of the level-plus-curved trace. -/
theorem local_sides_at_level_interior
    {U : Scalar} {L c zₗ zᵣ : ℝ} {p₀ p : Plane}
    (hpK : p ∈ connectedComponentIn (diskLevel U L c) p₀)
    (hpI : p ∈ areaHalfDiskInterior L)
    (hq : ContDiffAt ℝ 1 (angularMomentumSq U) p)
    (hReg : fderiv ℝ (angularMomentumSq U) p ≠ 0) :
    Nonempty (LocalSides
      (connectedComponentIn (diskLevel U L c) p₀ ∪ curvedBoundary L '' uIcc zₗ zᵣ) p) := by
  let q := angularMomentumSq U
  have hc : q p = c := (connectedComponentIn_subset _ _ hpK).2
  obtain ⟨e, hp, hp0, he⟩ := centered_regular_level_chart hq hReg
  have hI : IsOpen (areaHalfDiskInterior L) := by
    have hEq : areaHalfDiskInterior L =
        {p : Plane | (0 : ℝ) < p.1} ∩ {p : Plane | 2 * p.1 + p.2 ^ 2 < L ^ 2} := rfl
    rw [hEq]
    exact (isOpen_lt continuous_const continuous_fst).inter
      (isOpen_lt (by fun_prop : Continuous fun p : Plane ↦ 2 * p.1 + p.2 ^ 2) continuous_const)
  obtain ⟨e', ε, hε, hp', hN, hT, hE⟩ := restrict_chart_to_square e hp hp0 (hI.mem_nhds hpI)
  have hVert := level_component_of_vertical_fiber (I := Ioo (-ε) ε) e' hp' (by rw [hE, hp0]) hpK hT hε
    (convex_Ioo _ _) ⟨neg_lt_zero.mpr hε, hε⟩ subset_rfl (fun _ hx ↦ (hN hx).1)
    (fun x _ ↦ by
      rw [hE, he]
      change q x - q p = 0 ↔ q x = c
      rw [hc, sub_eq_zero]) (fun x hx ↦ by
      have hMap := e'.map_source hx
      rw [hT] at hMap
      exact iff_of_true hMap.2 (hN hx).2.le)
  refine ⟨sides_of_vertical_trace e' hp' hε hT ?_⟩
  intro x hx
  have hMap := e'.map_source hx
  rw [hT] at hMap
  have hNot : x ∉ curvedBoundary L '' uIcc zₗ zᵣ := by
    rintro ⟨z, hz, rfl⟩
    have hRad : diskRadiusSq (curvedBoundary L z) = L ^ 2 := disk_radius_eq_iff_curved.mpr rfl
    exact (lt_irrefl _ (hRad ▸ (hN hx).2)).elim
  rw [mem_union, or_iff_left hNot, hVert x hx, and_iff_left hMap.2]

/-- A point strictly between the two curved endpoints, off the level arc, has the actual
horizontal two-sided collar given by the boundary coordinate. -/
theorem local_sides_at_curved_interior
    {U : Scalar} {L c zₗ zᵣ z : ℝ} {p₀ : Plane}
    (hz : z ∈ Ioo (min zₗ zᵣ) (max zₗ zᵣ))
    (hNot : curvedBoundary L z ∉ connectedComponentIn (diskLevel U L c) p₀)
    (hClosed : IsClosed (connectedComponentIn (diskLevel U L c) p₀)) :
    Nonempty (LocalSides
      (connectedComponentIn (diskLevel U L c) p₀ ∪ curvedBoundary L '' uIcc zₗ zᵣ)
      (curvedBoundary L z)) := by
  let p := curvedBoundary L z
  let K := connectedComponentIn (diskLevel U L c) p₀
  have hρ : ContDiffAt ℝ 1 diskRadiusSq p := by unfold diskRadiusSq; fun_prop
  have hd : first Prod.snd p * second diskRadiusSq p - second Prod.snd p * first diskRadiusSq p ≠ 0 := by
    rw [(projection_partials p).2.2.1, (projection_partials p).2.2.2, (radius_partials p).1]
    norm_num
  obtain ⟨e, hp, he⟩ := centered_pair_chart contDiffAt_snd hρ hd
  have hp0 : e p = 0 := by rw [he]; simp
  have hRad : diskRadiusSq p = L ^ 2 := disk_radius_eq_iff_curved.mpr rfl
  let N := Kᶜ ∩ {x : Plane | x.2 ∈ Ioo (min zₗ zᵣ) (max zₗ zᵣ)}
  have hN : N ∈ 𝓝 p := inter_mem (hClosed.isOpen_compl.mem_nhds hNot)
    ((isOpen_Ioo.preimage continuous_snd).mem_nhds hz)
  obtain ⟨e', ε, hε, hp', hNE, hT, hE⟩ := restrict_chart_to_square e hp hp0 hN
  refine ⟨LocalSides.of_flattened_trace e' hp' hε hε hT ?_⟩
  intro x hx
  have hXN := hNE hx
  rw [mem_union, or_iff_right hXN.1, hE, he]
  change (x ∈ curvedBoundary L '' uIcc zₗ zᵣ) ↔ (diskRadiusSq x - diskRadiusSq p = 0)
  rw [hRad, sub_eq_zero, disk_radius_eq_iff_curved]
  constructor
  · rintro ⟨t, ht, rfl⟩
    rfl
  · intro he'
    exact ⟨x.2, Ioo_subset_Icc_self hXN.2, he'.symm⟩

/-- The actual level-plus-curved contour has two-sided collars at all its points, including
its two transverse corners. -/
theorem level_cap_has_local_sides
    {U a : Scalar} {L c zₗ zᵣ : ℝ} {p₀ : Plane} {n : WithTop ℕ∞}
    (A : SmoothLevelArc U a L c p₀ n)
    (hzₗ : zₗ ∈ Ioo (-L) L) (hzᵣ : zᵣ ∈ Ioo (-L) L)
    (hLeft : A.curve A.left = curvedBoundary L zₗ) (hRight : A.curve A.right = curvedBoundary L zᵣ)
    (hQ : ∀ p ∈ connectedComponentIn (diskLevel U L c) p₀, ContDiffAt ℝ 1 (angularMomentumSq U) p)
    (hReg : ∀ p ∈ connectedComponentIn (diskLevel U L c) p₀, fderiv ℝ (angularMomentumSq U) p ≠ 0)
    (hTraceL : deriv (angularMomentumSq U ∘ curvedBoundary L) zₗ ≠ 0)
    (hTraceR : deriv (angularMomentumSq U ∘ curvedBoundary L) zᵣ ≠ 0) :
    let J := connectedComponentIn (diskLevel U L c) p₀ ∪ curvedBoundary L '' uIcc zₗ zᵣ
    ∀ p ∈ J, Nonempty (LocalSides J p) := by
  let K := connectedComponentIn (diskLevel U L c) p₀
  let J := K ∪ curvedBoundary L '' uIcc zₗ zᵣ
  have hImg : A.curve '' Icc A.left A.right = K := A.image
  have hLi : A.left ∈ Icc A.left A.right := ⟨le_rfl, A.nondegenerate.le⟩
  have hRi : A.right ∈ Icc A.left A.right := ⟨A.nondegenerate.le, le_rfl⟩
  have hNe : zₗ ≠ zᵣ := by
    intro h
    exact A.nondegenerate.ne (A.injective hLi hRi (hLeft.trans (h ▸ hRight.symm)))
  have hKc : IsClosed K := (show IsCompact K from hImg ▸
    isCompact_Icc.image_of_continuousOn A.smooth.continuousOn).isClosed
  have hpL : curvedBoundary L zₗ ∈ K := hLeft ▸ hImg ▸ mem_image_of_mem _ hLi
  have hpR : curvedBoundary L zᵣ ∈ K := hRight ▸ hImg ▸ mem_image_of_mem _ hRi
  have hSideL : Nonempty (LocalSides J (curvedBoundary L zₗ)) :=
    local_sides_at_curved_endpoint hzₗ hNe hpL (hQ _ hpL) hTraceL
  have hSideR : Nonempty (LocalSides J (curvedBoundary L zᵣ)) := by
    have h := local_sides_at_curved_endpoint hzᵣ hNe.symm hpR (hQ _ hpR) hTraceR
    rw [uIcc_comm] at h
    exact h
  change ∀ p ∈ J, Nonempty (LocalSides J p)
  intro p hp
  rcases hp with hK | ⟨z, hz, rfl⟩
  · have hpImg : p ∈ A.curve '' Icc A.left A.right := by rwa [hImg]
    obtain ⟨t, ht, rfl⟩ := hpImg
    rcases eq_or_lt_of_le ht.1 with htL | htL
    · rw [← htL, hLeft]
      exact hSideL
    rcases eq_or_lt_of_le ht.2 with htR | htR
    · rw [htR, hRight]
      exact hSideR
    exact local_sides_at_level_interior hK (A.interior _ ⟨htL, htR⟩) (hQ _ hK) (hReg _ hK)
  · by_cases heL : z = zₗ
    · rw [heL]
      exact hSideL
    by_cases heR : z = zᵣ
    · rw [heR]
      exact hSideR
    have hOpen : z ∈ Ioo (-L) L := (convex_Ioo (-L) L).ordConnected.uIcc_subset hzₗ hzᵣ hz
    have hIn : z ∈ Ioo (min zₗ zᵣ) (max zₗ zᵣ) := by
      rcases le_total zₗ zᵣ with h | h
      · rw [min_eq_left h, max_eq_right h]
        rw [uIcc_of_le h] at hz
        exact ⟨lt_of_le_of_ne hz.1 (fun he ↦ heL he.symm), lt_of_le_of_ne hz.2 heR⟩
      · rw [min_eq_right h, max_eq_left h]
        rw [uIcc_of_ge h] at hz
        exact ⟨lt_of_le_of_ne hz.1 (fun he ↦ heR he.symm), lt_of_le_of_ne hz.2 heL⟩
    have hNot : curvedBoundary L z ∉ K := by
      intro he
      have hpImg : curvedBoundary L z ∈ A.curve '' Icc A.left A.right := by rwa [hImg]
      obtain ⟨t, ht, h⟩ := hpImg
      rcases (A.curved_boundary t ht).mp ⟨z, hOpen, h⟩ with he | he
      · rw [he, hLeft] at h
        exact heL (congrArg Prod.snd h.symm)
      · rw [he, hRight] at h
        exact heR (congrArg Prod.snd h.symm)
    exact local_sides_at_curved_interior hIn hNot hKc

/-- Every complementary component of the actual level cap contour has the full contour as
its frontier. This identifies the stationary level foot as an actual boundary point. -/
theorem level_cap_frontier_eq_trace
    {U a : Scalar} {L c zₗ zᵣ : ℝ} {p₀ x₀ : Plane} {n : WithTop ℕ∞}
    (A : SmoothLevelArc U a L c p₀ n)
    (hzₗ : zₗ ∈ Ioo (-L) L) (hzᵣ : zᵣ ∈ Ioo (-L) L)
    (hLeft : A.curve A.left = curvedBoundary L zₗ) (hRight : A.curve A.right = curvedBoundary L zᵣ)
    (hQ : ∀ p ∈ connectedComponentIn (diskLevel U L c) p₀, ContDiffAt ℝ 1 (angularMomentumSq U) p)
    (hReg : ∀ p ∈ connectedComponentIn (diskLevel U L c) p₀, fderiv ℝ (angularMomentumSq U) p ≠ 0)
    (hTraceL : deriv (angularMomentumSq U ∘ curvedBoundary L) zₗ ≠ 0)
    (hTraceR : deriv (angularMomentumSq U ∘ curvedBoundary L) zᵣ ≠ 0)
    (hx : x₀ ∉ connectedComponentIn (diskLevel U L c) p₀ ∪ curvedBoundary L '' uIcc zₗ zᵣ) :
    let J := connectedComponentIn (diskLevel U L c) p₀ ∪ curvedBoundary L '' uIcc zₗ zᵣ
    frontier (connectedComponentIn Jᶜ x₀) = J := by
  let K := connectedComponentIn (diskLevel U L c) p₀
  let C := curvedBoundary L '' uIcc zₗ zᵣ
  let J := K ∪ C
  have hC : Continuous (curvedBoundary L) := by unfold curvedBoundary halfWidth; fun_prop
  have hImg : A.curve '' Icc A.left A.right = K := A.image
  have hClosed : IsClosed J := ((hImg ▸ isCompact_Icc.image_of_continuousOn A.smooth.continuousOn).union
    (isCompact_uIcc.image hC)).isClosed
  have hPreK : IsPreconnected K := isPreconnected_connectedComponentIn
  have hPreC : IsPreconnected C := (convex_uIcc _ _).isPreconnected.image _ hC.continuousOn
  have hP : curvedBoundary L zₗ ∈ K ∩ C := by
    refine ⟨?_, mem_image_of_mem _ left_mem_uIcc⟩
    rw [← hLeft, ← hImg]
    exact mem_image_of_mem _ ⟨le_rfl, A.nondegenerate.le⟩
  have hCon : IsConnected J := ⟨⟨_, Or.inl hP.1⟩, IsPreconnected.union' ⟨_, hP⟩ hPreK hPreC⟩
  exact frontier_eq_trace_of_local_sides hClosed hCon
    (level_cap_has_local_sides A hzₗ hzᵣ hLeft hRight hQ hReg hTraceL hTraceR) hx

end

end CriticalEuler.CapTraceTopology

#print axioms CriticalEuler.CapTraceTopology.local_interval_sign_of_derivative
#print axioms CriticalEuler.CapTraceTopology.local_sides_at_curved_endpoint
#print axioms CriticalEuler.CapTraceTopology.local_sides_at_level_interior
#print axioms CriticalEuler.CapTraceTopology.local_sides_at_curved_interior
#print axioms CriticalEuler.CapTraceTopology.level_cap_has_local_sides
#print axioms CriticalEuler.CapTraceTopology.level_cap_frontier_eq_trace
