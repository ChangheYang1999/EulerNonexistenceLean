import ArcEndpoints

/-! The stationary foot and actual parametrized outgoing branches of a regular level. -/

open Set Filter
open scoped Topology

namespace CriticalEuler.LevelStationaryFoot

open ArcEndpoints CapLevels HalfDiskFlux

noncomputable section

private theorem derivative_coordinate (f : Scalar) (p v : Plane) :
    fderiv ℝ f p v = first f p * v.1 + second f p * v.2 := by
  have hv : v = v.1 • ((1, 0) : Plane) + v.2 • ((0, 1) : Plane) := by
    apply Prod.ext <;> simp
  conv_lhs => rw [hv]
  rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  unfold first second
  ring

private theorem gradient_square_ne_zero {q : Scalar} {p : Plane} (hq : fderiv ℝ q p ≠ 0) :
    first q p ^ 2 + second q p ^ 2 ≠ 0 := by
  intro he
  have h₁ : first q p = 0 := by nlinarith only [he, sq_nonneg (second q p)]
  have h₂ : second q p = 0 := by nlinarith only [he, sq_nonneg (first q p)]
  apply hq
  apply ContinuousLinearMap.ext
  intro v
  rw [derivative_coordinate, h₁, h₂, zero_mul, zero_mul, zero_add, ContinuousLinearMap.zero_apply]

/-- Along the actual level arc parametrized by the tangency factor `α`, a regular germ's
velocity is `(2/3) J∇q`. The physical vector field there is `(3/2)α` times that velocity. -/
theorem arc_germ_velocity_and_drift
    {U B₁ B₂ : Scalar} {L c : ℝ} {p₀ : Plane} {n : WithTop ℕ∞}
    (hn : 1 ≤ n) (A : SmoothLevelArc U (levelFactor B₁ B₂ (angularMomentumSq U)) L c p₀ n)
    {t : ℝ} (ht : t ∈ Icc A.left A.right) {g : ℝ → Plane}
    (hg : ContDiffAt ℝ n g t) (hp : g t = A.curve t)
    (hParam : ∀ᶠ s in 𝓝 t, angularMomentumSq U (g s) = c ∧
      levelFactor B₁ B₂ (angularMomentumSq U) (g s) = s)
    (hqD : DifferentiableAt ℝ (angularMomentumSq U) (A.curve t))
    (hαD : DifferentiableAt ℝ (levelFactor B₁ B₂ (angularMomentumSq U)) (A.curve t))
    (hTan : B₁ (A.curve t) * first (angularMomentumSq U) (A.curve t) +
      B₂ (A.curve t) * second (angularMomentumSq U) (A.curve t) = 0)
    (hReg : fderiv ℝ (angularMomentumSq U) (A.curve t) ≠ 0)
    (hId : fderiv ℝ (levelFactor B₁ B₂ (angularMomentumSq U)) (A.curve t)
      (-second (angularMomentumSq U) (A.curve t), first (angularMomentumSq U) (A.curve t)) = 3 / 2) :
    deriv g t = (2 / 3 : ℝ) • (-second (angularMomentumSq U) (A.curve t),
      first (angularMomentumSq U) (A.curve t)) ∧
    (B₁ (A.curve t), B₂ (A.curve t)) = ((3 / 2 : ℝ) * t) • deriv g t := by
  let p := A.curve t
  let q := angularMomentumSq U
  let α := levelFactor B₁ B₂ q
  let w : Plane := (-second q p, first q p)
  let v := deriv g t
  have hgD : DifferentiableAt ℝ g t := hg.differentiableAt ((one_pos.trans_le hn).ne')
  have hq' : DifferentiableAt ℝ q (g t) := by rwa [hp]
  have hα' : DifferentiableAt ℝ α (g t) := by rwa [hp]
  have hQ := (hq'.hasFDerivAt.comp_hasDerivAt t hgD.hasDerivAt).unique
    ((hasDerivAt_const t c).congr_of_eventuallyEq (hParam.mono fun _ hs ↦ hs.1))
  have hα := (hα'.hasFDerivAt.comp_hasDerivAt t hgD.hasDerivAt).unique
    ((hasDerivAt_id t).congr_of_eventuallyEq (hParam.mono fun _ hs ↦ hs.2))
  rw [hp] at hQ hα
  have hW : fderiv ℝ q p w = 0 := by rw [derivative_coordinate]; dsimp [w]; ring
  have hWa : fderiv ℝ α p w = 3 / 2 := hId
  let d := v - (2 / 3 : ℝ) • w
  have hd₁ : fderiv ℝ q p d = 0 := by
    rw [show d = _ from rfl, map_sub, map_smul, hW, smul_zero, sub_zero]
    exact hQ
  have hd₂ : fderiv ℝ α p d = 0 := by
    rw [show d = _ from rfl, map_sub, map_smul, hWa, smul_eq_mul]
    change fderiv ℝ α p v - (2 / 3 : ℝ) * (3 / 2) = 0
    rw [show fderiv ℝ α p v = 1 from hα]
    norm_num
  have hDet : first q p * second α p - second q p * first α p = 3 / 2 := by
    rw [derivative_coordinate] at hWa
    dsimp [w] at hWa
    linarith only [hWa]
  rw [derivative_coordinate] at hd₁ hd₂
  have hdX : (first q p * second α p - second q p * first α p) * d.1 = 0 := by
    linear_combination second α p * hd₁ - second q p * hd₂
  have hdY : (first q p * second α p - second q p * first α p) * d.2 = 0 := by
    linear_combination first q p * hd₂ - first α p * hd₁
  rw [hDet] at hdX hdY
  have hd : d = 0 := Prod.ext ((mul_eq_zero.mp hdX).resolve_left (by norm_num))
    ((mul_eq_zero.mp hdY).resolve_left (by norm_num))
  have hv : v = (2 / 3 : ℝ) • w := sub_eq_zero.mp hd
  refine ⟨hv, ?_⟩
  have hfac : α p = t := A.coordinate t ht
  have ⟨h₁, h₂⟩ := tangent_factor_entries (q := q) (gradient_square_ne_zero hReg) hTan
  change B₁ p = -second q p * α p at h₁
  change B₂ p = first q p * α p at h₂
  change (B₁ p, B₂ p) = ((3 / 2 : ℝ) * t) • v
  rw [hv]
  apply Prod.ext
  · change B₁ p = ((3 / 2 : ℝ) * t) * ((2 / 3 : ℝ) * (-second q p))
    rw [h₁, hfac]
    ring
  · change B₂ p = ((3 / 2 : ℝ) * t) * ((2 / 3 : ℝ) * first q p)
    rw [h₂, hfac]
    ring

/-- The actual smooth regular level arc has exactly one stationary point, in its interior.
At its curved endpoints the signed outward condition forces the left parameter negative
and the right parameter positive. -/
theorem unique_stationary_foot_of_arc
    {U B₁ B₂ : Scalar} {L c : ℝ} {p₀ : Plane} {n : WithTop ℕ∞}
    (hn : 1 ≤ n) (A : SmoothLevelArc U (levelFactor B₁ B₂ (angularMomentumSq U)) L c p₀ n)
    (hqD : ∀ p ∈ connectedComponentIn (diskLevel U L c) p₀,
      DifferentiableAt ℝ (angularMomentumSq U) p)
    (hαD : ∀ p ∈ connectedComponentIn (diskLevel U L c) p₀,
      DifferentiableAt ℝ (levelFactor B₁ B₂ (angularMomentumSq U)) p)
    (hTan : ∀ p ∈ connectedComponentIn (diskLevel U L c) p₀,
      B₁ p * first (angularMomentumSq U) p + B₂ p * second (angularMomentumSq U) p = 0)
    (hReg : ∀ p ∈ connectedComponentIn (diskLevel U L c) p₀,
      fderiv ℝ (angularMomentumSq U) p ≠ 0)
    (hId : ∀ p ∈ connectedComponentIn (diskLevel U L c) p₀,
      fderiv ℝ (levelFactor B₁ B₂ (angularMomentumSq U)) p
        (-second (angularMomentumSq U) p, first (angularMomentumSq U) p) = 3 / 2)
    (hOut : ∀ z ∈ Ioo (-L) L, let p := curvedBoundary L z
      0 < fderiv ℝ diskRadiusSq p (B₁ p, B₂ p)) :
    A.left < 0 ∧ 0 < A.right ∧ A.curve 0 ∈ areaHalfDiskInterior L ∧
      ∃! p, p ∈ connectedComponentIn (diskLevel U L c) p₀ ∧ (B₁ p, B₂ p) = 0 := by
  let K := connectedComponentIn (diskLevel U L c) p₀
  let q := angularMomentumSq U
  let α := levelFactor B₁ B₂ q
  have hImg : A.curve '' Icc A.left A.right = K := A.image
  have hK (t : ℝ) (ht : t ∈ Icc A.left A.right) : A.curve t ∈ K := by
    rw [← hImg]
    exact mem_image_of_mem _ ht
  have hProduct (t : ℝ) (ht : t ∈ Icc A.left A.right)
      (hEnd : t = A.left ∨ t = A.right) : ∃ r : ℝ, 0 < ((3 / 2 : ℝ) * t) * r ∧
        (t = A.left → r < 0) ∧ (t = A.right → 0 < r) := by
    obtain ⟨g, hg, hp, heq, _, hParam, hRad⟩ := A.regular_germ t ht
    have hD := arc_germ_velocity_and_drift hn A ht hg hp hParam
      (hqD _ (hK _ ht)) (hαD _ (hK _ ht)) (hTan _ (hK _ ht)) (hReg _ (hK _ ht)) (hId _ (hK _ ht))
    have hgD : DifferentiableAt ℝ g t := hg.differentiableAt ((one_pos.trans_le hn).ne')
    have hSign := A.endpoint_germ_radial_sign hEnd hgD hp heq (hRad hEnd)
    obtain ⟨z, hz, he⟩ := (A.curved_boundary t ht).mpr hEnd
    have hOut' : 0 < fderiv ℝ diskRadiusSq (A.curve t) (B₁ (A.curve t), B₂ (A.curve t)) := by
      rw [he]
      exact hOut _ hz
    have hR := (diskRadiusSq_hasFDerivAt (g t)).comp_hasDerivAt t hgD.hasDerivAt
    have hR' : deriv (diskRadiusSq ∘ g) t = fderiv ℝ diskRadiusSq (A.curve t) (deriv g t) := by
      rw [← hp, (diskRadiusSq_hasFDerivAt (g t)).fderiv]
      exact hR.deriv
    rw [hD.2, map_smul, smul_eq_mul, ← hR'] at hOut'
    exact ⟨_, hOut', hSign⟩
  have hli : A.left ∈ Icc A.left A.right := ⟨le_rfl, A.nondegenerate.le⟩
  have hri : A.right ∈ Icc A.left A.right := ⟨A.nondegenerate.le, le_rfl⟩
  obtain ⟨l, hl, hlS, _⟩ := hProduct A.left hli (Or.inl rfl)
  obtain ⟨r, hr, _, hrS⟩ := hProduct A.right hri (Or.inr rfl)
  have hLeft : A.left < 0 := by
    by_contra! h
    exact (not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos (by positivity) (hlS rfl).le)) hl
  have hRight : 0 < A.right := by
    by_contra! h
    have hProd : (3 / 2 : ℝ) * A.right ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by norm_num) h
    exact (not_lt_of_ge (mul_nonpos_of_nonpos_of_nonneg hProd (hrS rfl).le)) hr
  have h0 : (0 : ℝ) ∈ Icc A.left A.right := ⟨hLeft.le, hRight.le⟩
  have hZero : α (A.curve 0) = 0 := A.coordinate _ h0
  have hStat (p : Plane) (hp : p ∈ K) : α p = 0 ↔ (B₁ p, B₂ p) = 0 := by
    rw [factor_zero_iff_stationary (gradient_square_ne_zero (hReg _ hp)) (hTan _ hp)]
    exact ⟨fun h ↦ Prod.ext h.1 h.2, fun e ↦ ⟨congrArg Prod.fst e, congrArg Prod.snd e⟩⟩
  refine ⟨hLeft, hRight, A.interior 0 ⟨hLeft, hRight⟩, A.curve 0,
    ⟨hK _ h0, (hStat _ (hK _ h0)).mp hZero⟩, ?_⟩
  rintro p ⟨hp, hStatP⟩
  have hp' : p ∈ A.curve '' Icc A.left A.right := by rwa [hImg]
  obtain ⟨t, ht, rfl⟩ := hp'
  have ht₀ := (A.coordinate t ht).symm.trans ((hStat _ hp).mpr hStatP)
  rw [ht₀]

/-- A branch through an interior label has the exact trajectory
`γ(t₀ exp(3s/2))` up to its boundary contact. -/
theorem regular_arc_branch_derivative
    {U B₁ B₂ : Scalar} {L c : ℝ} {p₀ : Plane} {n : WithTop ℕ∞}
    (hn : 1 ≤ n) (A : SmoothLevelArc U (levelFactor B₁ B₂ (angularMomentumSq U)) L c p₀ n)
    {t₀ s : ℝ} (hInt : t₀ * Real.exp ((3 / 2 : ℝ) * s) ∈ Ioo A.left A.right)
    (hqD : DifferentiableAt ℝ (angularMomentumSq U) (A.curve (t₀ * Real.exp ((3 / 2 : ℝ) * s))))
    (hαD : DifferentiableAt ℝ (levelFactor B₁ B₂ (angularMomentumSq U))
      (A.curve (t₀ * Real.exp ((3 / 2 : ℝ) * s))))
    (hTan : let p := A.curve (t₀ * Real.exp ((3 / 2 : ℝ) * s))
      B₁ p * first (angularMomentumSq U) p + B₂ p * second (angularMomentumSq U) p = 0)
    (hReg : fderiv ℝ (angularMomentumSq U) (A.curve (t₀ * Real.exp ((3 / 2 : ℝ) * s))) ≠ 0)
    (hId : let p := A.curve (t₀ * Real.exp ((3 / 2 : ℝ) * s))
      fderiv ℝ (levelFactor B₁ B₂ (angularMomentumSq U)) p
        (-second (angularMomentumSq U) p, first (angularMomentumSq U) p) = 3 / 2) :
    let Φ := fun s : ℝ ↦ A.curve (t₀ * Real.exp ((3 / 2 : ℝ) * s))
    HasDerivAt Φ (B₁ (Φ s), B₂ (Φ s)) s := by
  let t := t₀ * Real.exp ((3 / 2 : ℝ) * s)
  have ht : t ∈ Icc A.left A.right := Ioo_subset_Icc_self hInt
  obtain ⟨g, hg, hp, heq, _, hParam, _⟩ := A.regular_germ t ht
  have hd := arc_germ_velocity_and_drift hn A ht hg hp hParam hqD hαD hTan hReg hId
  have hgD := (hg.differentiableAt ((one_pos.trans_le hn).ne')).hasDerivAt
  have hEq : A.curve =ᶠ[𝓝 t] g := by
    have hE : 𝓝[Icc A.left A.right] t = 𝓝 t :=
      nhdsWithin_eq_nhds.mpr (Icc_mem_nhds hInt.1 hInt.2)
    rwa [hE] at heq
  have hArc := hgD.congr_of_eventuallyEq hEq
  have hExp : HasDerivAt (fun u : ℝ ↦ t₀ * Real.exp ((3 / 2 : ℝ) * u)) ((3 / 2 : ℝ) * t) s := by
    convert (((hasDerivAt_id s).const_mul (3 / 2 : ℝ)).exp.const_mul t₀) using 1
    · dsimp [t]
      ring
  change HasDerivAt (fun u : ℝ ↦ A.curve (t₀ * Real.exp ((3 / 2 : ℝ) * u)))
    (B₁ (A.curve t), B₂ (A.curve t)) s
  rw [hd.2]
  exact hArc.scomp s hExp

/-- In backward time the explicit branch converges to the actual stationary foot. -/
theorem regular_arc_branch_tends_to_foot
    {U a : Scalar} {L c : ℝ} {p₀ : Plane} {n : WithTop ℕ∞}
    (A : SmoothLevelArc U a L c p₀ n) (hl : A.left < 0) (hr : 0 < A.right) (t₀ : ℝ) :
    Tendsto (fun s : ℝ ↦ A.curve (t₀ * Real.exp ((3 / 2 : ℝ) * s))) atBot (𝓝 (A.curve 0)) := by
  have hPhase : Tendsto (fun s : ℝ ↦ (3 / 2 : ℝ) * s) atBot atBot :=
    (tendsto_const_mul_atBot_of_pos (by norm_num : (0 : ℝ) < 3 / 2)).mpr tendsto_id
  have hExp := Real.tendsto_exp_atBot.comp hPhase
  have hMul : Tendsto (fun s : ℝ ↦ t₀ * Real.exp ((3 / 2 : ℝ) * s)) atBot (𝓝 0) := by
    simpa only [mul_zero, Function.comp_apply] using (tendsto_const_nhds (x := t₀)).mul hExp
  have hC := (A.smooth.continuousOn 0 ⟨hl.le, hr.le⟩).continuousAt (Icc_mem_nhds hl hr)
  exact hC.tendsto.comp hMul

end

end CriticalEuler.LevelStationaryFoot

#print axioms CriticalEuler.LevelStationaryFoot.arc_germ_velocity_and_drift
#print axioms CriticalEuler.LevelStationaryFoot.unique_stationary_foot_of_arc
#print axioms CriticalEuler.LevelStationaryFoot.regular_arc_branch_derivative
#print axioms CriticalEuler.LevelStationaryFoot.regular_arc_branch_tends_to_foot
