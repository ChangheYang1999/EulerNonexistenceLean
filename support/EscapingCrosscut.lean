import PhysicalArea
import ScalarCenterFlow

/-! The two actual escaping arms at a stationary foot make a single proper embedded arc.
The exponential form in the stationary collar supplies the smooth compactification. -/

open Set Filter Topology
open scoped NNReal

namespace CriticalEuler.EscapingCrosscut

noncomputable section

/-- A trajectory has an exact negative-time normal label, remains in the cap up till its
first exit, and hits the prescribed boundary trace there. The exit is at a finite time. -/
structure Arm (Φ : Plane → ℝ → Plane) (Y : ℝ → Plane) (rate : ℝ)
    (A J : Set Plane) where
  initial : Plane
  label : ℝ
  exit : ℝ
  collar : ∀ t ≤ 0, Φ initial t = Y (label * Real.exp (rate * t))
  inside : ∀ t < exit, Φ initial t ∈ A
  on_edge : Φ initial exit ∈ J

private theorem shift_coincidence {Φ : Plane → ℝ → Plane}
    (hAdd : ∀ x t u, Φ x (t + u) = Φ (Φ x t) u)
    {x y : Plane} {s t : ℝ} (he : Φ x s = Φ y t) (u : ℝ) :
    Φ x (s + u) = Φ y (t + u) := by rw [hAdd, hAdd, he]

private theorem label_stays_on_fiber {l r rate b : ℝ} (hRate : 0 < rate)
    (h0 : (0 : ℝ) ∈ Icc l r) (hb : b ∈ Icc l r) {t : ℝ} (ht : t ≤ 0) :
    b * Real.exp (rate * t) ∈ Icc l r := by
  have he : Real.exp (rate * t) ∈ Icc (0 : ℝ) 1 :=
    ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos hRate.le ht)⟩
  have h := (convex_Icc l r).lineMap_mem h0 hb he
  simpa only [AffineMap.lineMap_apply, smul_eq_mul, vsub_eq_sub, vadd_eq_add,
    sub_zero, add_zero, mul_comm b (Real.exp (rate * t))] using h

private theorem Arm.injective {Φ : Plane → ℝ → Plane} {Y : ℝ → Plane} {rate l r : ℝ}
    {A J : Set Plane} (P : Arm Φ Y rate A J) (hRate : 0 < rate)
    (hAdd : ∀ x t u, Φ x (t + u) = Φ (Φ x t) u)
    (hY : InjOn Y (Icc l r)) (h0 : (0 : ℝ) ∈ Icc l r)
    (hP : P.label ∈ Icc l r) (hNe : P.label ≠ 0) : Function.Injective (Φ P.initial) := by
  intro s t he
  let u := -(|s| + |t| + 1)
  have hs : s + u ≤ 0 := by dsimp [u]; linarith only [le_abs_self s, abs_nonneg t]
  have ht : t + u ≤ 0 := by dsimp [u]; linarith only [le_abs_self t, abs_nonneg s]
  have h := shift_coincidence hAdd he u
  rw [P.collar _ hs, P.collar _ ht] at h
  have hLabel := hY (label_stays_on_fiber hRate h0 hP hs) (label_stays_on_fiber hRate h0 hP ht) h
  have heExp := Real.exp_injective (mul_left_cancel₀ hNe hLabel)
  exact add_right_cancel (mul_left_cancel₀ hRate.ne' heExp)

private theorem Arm.avoids_foot {Φ : Plane → ℝ → Plane} {Y : ℝ → Plane} {rate l r : ℝ}
    {A J : Set Plane} (P : Arm Φ Y rate A J) (hRate : 0 < rate)
    (hAdd : ∀ x t u, Φ x (t + u) = Φ (Φ x t) u)
    (hStat : ∀ t, Φ (Y 0) t = Y 0)
    (hY : InjOn Y (Icc l r)) (h0 : (0 : ℝ) ∈ Icc l r)
    (hP : P.label ∈ Icc l r) (hNe : P.label ≠ 0) (t : ℝ) : Φ P.initial t ≠ Y 0 := by
  intro he
  have hZero : Φ P.initial (t + (-t)) = Y 0 := by rw [hAdd, he, hStat]
  rw [add_neg_cancel, P.collar 0 le_rfl] at hZero
  have hEq := hY (label_stays_on_fiber hRate h0 hP le_rfl) h0 hZero
  exact (mul_ne_zero hNe (Real.exp_ne_zero _)) hEq

private theorem arms_disjoint {Φ : Plane → ℝ → Plane} {Y : ℝ → Plane} {rate : ℝ}
    {A J : Set Plane} (P N : Arm Φ Y rate A J) (hRate : 0 < rate)
    (hP : 0 < P.label) (hN : N.label < 0)
    (hAdd : ∀ x t u, Φ x (t + u) = Φ (Φ x t) u)
    (hY : InjOn Y (Icc N.label P.label)) (s t : ℝ) :
    Φ P.initial s ≠ Φ N.initial t := by
  intro he
  let u := -(|s| + |t| + 1)
  have hs : s + u ≤ 0 := by dsimp [u]; linarith only [le_abs_self s, abs_nonneg t]
  have ht : t + u ≤ 0 := by dsimp [u]; linarith only [le_abs_self t, abs_nonneg s]
  have h0 : (0 : ℝ) ∈ Icc N.label P.label := ⟨hN.le, hP.le⟩
  have h := shift_coincidence hAdd he u
  rw [P.collar _ hs, N.collar _ ht] at h
  have he' := hY (label_stays_on_fiber hRate h0 ⟨(hN.trans hP).le, le_rfl⟩ hs)
    (label_stays_on_fiber hRate h0 ⟨le_rfl, (hN.trans hP).le⟩ ht) h
  have hL := mul_pos hP (Real.exp_pos (rate * (s + u)))
  have hR := mul_neg_of_neg_of_pos hN (Real.exp_pos (rate * (t + u)))
  linarith only [he', hL, hR]

private def Arm.path {Φ : Plane → ℝ → Plane} {Y : ℝ → Plane} {rate : ℝ}
    {A J : Set Plane} (P : Arm Φ Y rate A J) (s : ℝ) : Plane :=
  if 0 < s then Φ P.initial (P.exit + Real.log s / rate)
  else Y ((P.label * Real.exp (rate * P.exit)) * s)

private theorem Arm.path_at_zero {Φ : Plane → ℝ → Plane} {Y : ℝ → Plane} {rate : ℝ}
    {A J : Set Plane} (P : Arm Φ Y rate A J) : P.path 0 = Y 0 := by simp [Arm.path]

private theorem Arm.path_at_one {Φ : Plane → ℝ → Plane} {Y : ℝ → Plane} {rate : ℝ}
    {A J : Set Plane} (P : Arm Φ Y rate A J) : P.path 1 = Φ P.initial P.exit := by simp [Arm.path]

private theorem Arm.path_near_foot {Φ : Plane → ℝ → Plane} {Y : ℝ → Plane} {rate : ℝ}
    {A J : Set Plane} (P : Arm Φ Y rate A J) (hRate : 0 < rate) :
    P.path =ᶠ[𝓝 0] fun s ↦ Y ((P.label * Real.exp (rate * P.exit)) * s) := by
  have hBall : ∀ᶠ s : ℝ in 𝓝 0, s < Real.exp (-(rate * P.exit)) :=
    isOpen_Iio.mem_nhds (Real.exp_pos _)
  filter_upwards [hBall] with s hs
  by_cases h : 0 < s
  · rw [Arm.path, ite_eq_left h]
    have hLog := Real.log_lt_log h hs
    rw [Real.log_exp] at hLog
    have hTime : P.exit + Real.log s / rate ≤ 0 := by
      have hD : Real.log s / rate < - P.exit := (div_lt_iff₀ hRate).mpr (by linarith only [hLog])
      linarith only [hD]
    rw [P.collar _ hTime]
    have hEx : rate * (P.exit + Real.log s / rate) = rate * P.exit + Real.log s := by field_simp
    rw [hEx, Real.exp_add, Real.exp_log h, mul_assoc]
  · simp only [Arm.path, ite_eq_right h]

private theorem Arm.path_continuousOn {Φ : Plane → ℝ → Plane} {Y : ℝ → Plane} {rate : ℝ}
    {A J : Set Plane} (P : Arm Φ Y rate A J) (hRate : 0 < rate) (hY : ContinuousAt Y 0)
    (hC : Continuous (Φ P.initial)) : ContinuousOn P.path (Icc 0 1) := by
  intro s hs
  apply ContinuousAt.continuousWithinAt
  rcases eq_or_lt_of_le hs.1 with he | he
  · rw [← he]
    have hLin : ContinuousAt (fun u : ℝ ↦ (P.label * Real.exp (rate * P.exit)) * u) 0 := by fun_prop
    have hY' : ContinuousAt Y ((P.label * Real.exp (rate * P.exit)) * 0) := by simpa only [mul_zero]
    exact (hY'.comp hLin).congr (P.path_near_foot hRate).symm
  · have hT : ContinuousAt (fun u : ℝ ↦ P.exit + Real.log u / rate) s :=
      continuousAt_const.add ((Real.continuousAt_log he.ne').div_const _)
    have h' := hC.continuousAt.comp hT
    apply h'.congr
    filter_upwards [Ioi_mem_nhds he] with t ht
    change Φ P.initial (P.exit + Real.log t / rate) = P.path t
    have ht' : 0 < t := ht
    rw [Arm.path, ite_eq_left ht']

private theorem Arm.path_mem_at_interior {Φ : Plane → ℝ → Plane} {Y : ℝ → Plane} {rate : ℝ}
    {A J : Set Plane} (P : Arm Φ Y rate A J) (hRate : 0 < rate) {s : ℝ} (hs : s ∈ Ioo 0 1) :
    P.path s ∈ A := by
  rw [Arm.path, ite_eq_left hs.1]
  apply P.inside
  have h := div_neg_of_neg_of_pos (Real.log_neg hs.1 hs.2) hRate
  linarith only [h]

private theorem Arm.path_injectiveOn {Φ : Plane → ℝ → Plane} {Y : ℝ → Plane} {rate : ℝ}
    {A J : Set Plane} (P : Arm Φ Y rate A J) (hRate : 0 < rate)
    (hInj : Function.Injective (Φ P.initial)) (hAvoid : ∀ t, Φ P.initial t ≠ Y 0) :
    InjOn P.path (Icc 0 1) := by
  intro s hs t ht he
  rcases eq_or_lt_of_le hs.1 with hS | hS
  · rcases eq_or_lt_of_le ht.1 with hT | hT
    · exact hS.symm.trans hT
    · rw [← hS, P.path_at_zero, Arm.path, ite_eq_left hT] at he
      exact (hAvoid _ he.symm).elim
  · rcases eq_or_lt_of_le ht.1 with hT | hT
    · rw [← hT, P.path_at_zero, Arm.path, ite_eq_left hS] at he
      exact (hAvoid _ he).elim
    · simp only [Arm.path, ite_eq_left hS, ite_eq_left hT] at he
      have hTimes := hInj he
      have hLog : Real.log s = Real.log t := by
        have h := add_left_cancel hTimes
        rwa [div_left_inj₀ hRate.ne'] at h
      exact (Real.log_injOn_pos hS hT) hLog

/-- If both arms of an interior stationary foot escape, the actual trajectories and foot
form one proper embedded crosscut. At the join its germ is the original normal fiber with
one increasing affine parameter. -/
theorem escaping_arms_give_proper_crosscut
    {Φ : Plane → ℝ → Plane} {Y : ℝ → Plane} {rate : ℝ} {A J : Set Plane}
    (P N : Arm Φ Y rate A J) (hRate : 0 < rate) (hP : 0 < P.label) (hN : N.label < 0)
    (hAdd : ∀ x t u, Φ x (t + u) = Φ (Φ x t) u) (hC : ∀ x, Continuous (Φ x))
    (hStat : ∀ t, Φ (Y 0) t = Y 0) (hY : InjOn Y (Icc N.label P.label))
    (hCY : ContinuousAt Y 0) (hFoot : Y 0 ∈ A) :
    ∃ (γ : ℝ → Plane) (s k : ℝ), s ∈ Ioo 0 1 ∧ 0 < k ∧
      ContinuousOn γ (Icc 0 1) ∧ InjOn γ (Icc 0 1) ∧ γ s = Y 0 ∧
      γ 0 = Φ N.initial N.exit ∧ γ 1 = Φ P.initial P.exit ∧
      γ 0 ∈ J ∧ γ 1 ∈ J ∧ MapsTo γ (Ioo 0 1) A ∧
      (γ =ᶠ[𝓝 s] fun u ↦ Y (k * (u - s))) ∧
      (∀ u < s, γ =ᶠ[𝓝 u] fun v ↦ Φ N.initial (N.exit + Real.log (1-v/s)/rate)) ∧
      (∀ u > s, γ =ᶠ[𝓝 u] fun v ↦ Φ P.initial (P.exit + Real.log ((v-s)/(1-s))/rate)) := by
  let a := -(N.label * Real.exp (rate * N.exit))
  let b := P.label * Real.exp (rate * P.exit)
  let k := a + b
  let s := a / k
  have ha : 0 < a := neg_pos.mpr (mul_neg_of_neg_of_pos hN (Real.exp_pos _))
  have hb : 0 < b := mul_pos hP (Real.exp_pos _)
  have hk : 0 < k := add_pos ha hb
  have hs : s ∈ Ioo 0 1 := by
    refine ⟨div_pos ha hk, (div_lt_one hk).mpr ?_⟩
    change a < a + b
    linarith only [hb]
  have hak : k * s = a := by dsimp [s]; field_simp
  have hbk : k * (1 - s) = b := by rw [mul_sub, mul_one, hak]; dsimp [k]; ring
  let l := fun u : ℝ ↦ 1 - u / s
  let r := fun u : ℝ ↦ (u - s) / (1 - s)
  let L := N.path ∘ l
  let R := P.path ∘ r
  let γ := (Iic s).piecewise L R
  have hlm : MapsTo l (Icc 0 s) (Icc 0 1) := by
    intro u hu
    have h0 : 0 ≤ u / s := div_nonneg hu.1 hs.1.le
    have h1 : u / s ≤ 1 := (div_le_one hs.1).mpr hu.2
    exact ⟨sub_nonneg.mpr h1, sub_le_self 1 h0⟩
  have hrm : MapsTo r (Icc s 1) (Icc 0 1) := by
    intro u hu
    exact ⟨div_nonneg (sub_nonneg.mpr hu.1) (sub_nonneg.mpr hs.2.le),
      (div_le_one (sub_pos.mpr hs.2)).mpr (sub_le_sub_right hu.2 s)⟩
  have hl0 : l 0 = 1 := by simp [l]
  have hls : l s = 0 := by simp [l, hs.1.ne']
  have hrs : r s = 0 := by simp [r]
  have hr1 : r 1 = 1 := by simp [r, (sub_pos.mpr hs.2).ne']
  have hlf : EqOn γ L (Icc 0 s) := fun _ hu ↦ piecewise_eq_of_mem _ _ _ hu.2
  have hrf : EqOn γ R (Icc s 1) := by
    intro u hu
    rcases eq_or_lt_of_le hu.1 with he | he
    · rw [← he, hlf ⟨hs.1.le, le_rfl⟩]
      simp only [L, R, Function.comp_apply, hls, hrs, Arm.path_at_zero]
    · exact piecewise_eq_of_notMem _ _ _ (not_le.mpr he)
  have hγs : γ s = Y 0 := by rw [hlf ⟨hs.1.le, le_rfl⟩]; simp only [L, Function.comp_apply, hls, Arm.path_at_zero]
  have hγ0 : γ 0 = Φ N.initial N.exit := by rw [hlf ⟨le_rfl, hs.1.le⟩]; simp only [L, Function.comp_apply, hl0, Arm.path_at_one]
  have hγ1 : γ 1 = Φ P.initial P.exit := by rw [hrf ⟨hs.2.le, le_rfl⟩]; simp only [R, Function.comp_apply, hr1, Arm.path_at_one]
  have hsB : (0 : ℝ) ∈ Icc N.label P.label := ⟨hN.le, hP.le⟩
  have hNb : N.label ∈ Icc N.label P.label := ⟨le_rfl, (hN.trans hP).le⟩
  have hPb : P.label ∈ Icc N.label P.label := ⟨(hN.trans hP).le, le_rfl⟩
  have hNg := N.avoids_foot hRate hAdd hStat hY hsB hNb hN.ne
  have hPg := P.avoids_foot hRate hAdd hStat hY hsB hPb hP.ne'
  have hNI := N.path_injectiveOn hRate (N.injective hRate hAdd hY hsB hNb hN.ne) hNg
  have hPI := P.path_injectiveOn hRate (P.injective hRate hAdd hY hsB hPb hP.ne') hPg
  have hLi : Function.Injective l := by
    intro u v he
    dsimp [l] at he
    exact (div_left_inj₀ hs.1.ne').mp (sub_right_inj.mp he)
  have hRi : Function.Injective r := by
    intro u v he
    dsimp [r] at he
    exact sub_left_inj.mp ((div_left_inj₀ (sub_pos.mpr hs.2).ne').mp he)
  have hCross (u v : ℝ) (hu : u < s) (hv : s < v) : L u ≠ R v := by
    have hu' : 0 < l u := sub_pos.mpr ((div_lt_one hs.1).mpr hu)
    have hv' : 0 < r v := div_pos (sub_pos.mpr hv) (sub_pos.mpr hs.2)
    intro he
    have he' : N.path (l u) = P.path (r v) := he
    rw [Arm.path, ite_eq_left hu', Arm.path, ite_eq_left hv'] at he'
    exact arms_disjoint P N hRate hP hN hAdd hY _ _ he'.symm
  have hγI : InjOn γ (Icc 0 1) := by
    intro u hu v hv he
    rcases le_or_gt u s with hU | hU
    · rcases le_or_gt v s with hV | hV
      · rw [hlf ⟨hu.1, hU⟩, hlf ⟨hv.1, hV⟩] at he
        exact hLi (hNI (hlm ⟨hu.1, hU⟩) (hlm ⟨hv.1, hV⟩) he)
      · rcases eq_or_lt_of_le hU with hU | hU
        · rw [hU, hγs, hrf ⟨hV.le, hv.2⟩] at he
          have hv' : 0 < r v := div_pos (sub_pos.mpr hV) (sub_pos.mpr hs.2)
          have h : P.path (r v) = Y 0 := he.symm
          rw [Arm.path, ite_eq_left hv'] at h
          exact (hPg _ h).elim
        · rw [hlf ⟨hu.1, hU.le⟩, hrf ⟨hV.le, hv.2⟩] at he
          exact (hCross u v hU hV he).elim
    · rcases le_or_gt v s with hV | hV
      · rcases eq_or_lt_of_le hV with hV | hV
        · rw [hV, hγs, hrf ⟨hU.le, hu.2⟩] at he
          have hu' : 0 < r u := div_pos (sub_pos.mpr hU) (sub_pos.mpr hs.2)
          have h : P.path (r u) = Y 0 := he
          rw [Arm.path, ite_eq_left hu'] at h
          exact (hPg _ h).elim
        · rw [hrf ⟨hU.le, hu.2⟩, hlf ⟨hv.1, hV.le⟩] at he
          exact (hCross v u hV hU he.symm).elim
      · rw [hrf ⟨hU.le, hu.2⟩, hrf ⟨hV.le, hv.2⟩] at he
        exact hRi (hPI (hrm ⟨hU.le, hu.2⟩) (hrm ⟨hV.le, hv.2⟩) he)
  have hlC : Continuous l := by unfold l; fun_prop
  have hrC : Continuous r := by unfold r; fun_prop
  have hγC : ContinuousOn γ (Icc 0 1) := by
    rw [← Icc_union_Icc_eq_Icc hs.1.le hs.2.le]
    exact (((N.path_continuousOn hRate hCY (hC _)).comp hlC.continuousOn hlm).congr hlf).union_of_isClosed
      (((P.path_continuousOn hRate hCY (hC _)).comp hrC.continuousOn hrm).congr hrf) isClosed_Icc isClosed_Icc
  refine ⟨γ, s, k, hs, hk, hγC, hγI, hγs, hγ0, hγ1, hγ0.symm ▸ N.on_edge, hγ1.symm ▸ P.on_edge, ?_, ?_, ?_, ?_⟩
  · intro u hu
    rcases lt_trichotomy u s with huS | huS | huS
    · rw [hlf ⟨hu.1.le, huS.le⟩]
      apply N.path_mem_at_interior hRate
      exact ⟨sub_pos.mpr ((div_lt_one hs.1).mpr huS), sub_lt_self 1 (div_pos hu.1 hs.1)⟩
    · rw [huS, hγs]
      exact hFoot
    · rw [hrf ⟨huS.le, hu.2.le⟩]
      apply P.path_mem_at_interior hRate
      exact ⟨div_pos (sub_pos.mpr huS) (sub_pos.mpr hs.2),
        (div_lt_one (sub_pos.mpr hs.2)).mpr (sub_lt_sub_right hu.2 s)⟩
  · have hNl : Tendsto l (𝓝 s) (𝓝 0) := by
      rw [← hls]
      exact hlC.continuousAt
    have hPr : Tendsto r (𝓝 s) (𝓝 0) := by
      rw [← hrs]
      exact hrC.continuousAt
    filter_upwards [hNl.eventually (N.path_near_foot hRate), hPr.eventually (P.path_near_foot hRate)] with u hNu hPu
    by_cases hu : u ≤ s
    · have hPiece : γ u = N.path (l u) := piecewise_eq_of_mem _ _ _ hu
      rw [hPiece, hNu]
      congr 1
      have hE : N.label * Real.exp (rate * N.exit) = -a := by dsimp [a]; ring
      rw [hE]
      change -a * (1 - u / s) = k * (u - s)
      rw [← hak]
      field_simp [hs.1.ne']
      ring
    · have hPiece : γ u = P.path (r u) := piecewise_eq_of_notMem _ _ _ hu
      rw [hPiece, hPu]
      congr 1
      change b * ((u - s) / (1 - s)) = k * (u - s)
      rw [← hbk]
      field_simp [(sub_pos.mpr hs.2).ne']
  · intro u hu
    filter_upwards [Iio_mem_nhds hu] with v hv
    change v < s at hv
    have hc : γ v = L v := piecewise_eq_of_mem _ _ _ hv.le
    rw [hc]
    change N.path (1-v/s) = _
    rw [Arm.path,ite_eq_left (sub_pos.mpr ((div_lt_one hs.1).mpr hv))]
  · intro u hu
    filter_upwards [Ioi_mem_nhds hu] with v hv
    change s < v at hv
    have hc : γ v = R v := piecewise_eq_of_notMem _ _ _ hv.not_ge
    rw [hc]
    change P.path ((v-s)/(1-s)) = _
    rw [Arm.path,ite_eq_left (div_pos (sub_pos.mpr hv) (sub_pos.mpr hs.2))]

/-- The actual autonomous flow agrees with the exponential normal label on a stationary
fiber for all negative times. This follows from the physical derivative identity on the
fiber and uniqueness of the reversed equation. -/
theorem actual_flow_matches_stationary_normal_fiber
    {B : Plane → Plane} {K : ℝ≥0} (hLip : LipschitzWith K B)
    {Φ : Plane → ℝ → Plane} (hZero : ∀ x, Φ x 0 = x)
    (hODE : ∀ x t, HasDerivAt (Φ x) (B (Φ x t)) t)
    {Y w : ℝ → Plane} {rate l r : ℝ} (hRate : 0 < rate) (h0 : (0 : ℝ) ∈ Icc l r)
    (hY : ∀ b ∈ Icc l r, HasDerivAt Y (w b) b)
    (hB : ∀ b ∈ Icc l r, B (Y b) = (rate * b) • w b) :
    (∀ t, Φ (Y 0) t = Y 0) ∧
      ∀ b ∈ Icc l r, ∀ t ≤ 0, Φ (Y b) t = Y (b * Real.exp (rate * t)) := by
  have hB₀ : B (Y 0) = 0 := by simpa only [mul_zero, zero_smul] using hB 0 h0
  have hStat : ∀ t, Φ (Y 0) t = Y 0 := by
    have heq : Φ (Y 0) = fun _ : ℝ ↦ Y 0 :=
      EulerNonexistence.ScalarCenterFlow.global_autonomous_unique hLip (hODE (Y 0))
        (fun t ↦ by rw [hB₀]; exact hasDerivAt_const t (Y 0)) (t := 0) (hZero (Y 0))
    exact fun t ↦ congrFun heq t
  refine ⟨hStat, ?_⟩
  intro b hb t ht
  let T := -t
  have hT : 0 ≤ T := neg_nonneg.mpr ht
  let F := fun u : ℝ ↦ Φ (Y b) (-u)
  let q := fun u : ℝ ↦ b * Real.exp (rate * (-u))
  let G := Y ∘ q
  have hFD (u : ℝ) : HasDerivAt F (-B (F u)) u := by
    convert (hODE (Y b) (-u)).scomp u ((hasDerivAt_id u).neg) using 1
    · rfl
    · simp [F]
  have hGD (u : ℝ) (hu : u ∈ Icc 0 T) : HasDerivAt G (-B (G u)) u := by
    have hU : q u ∈ Icc l r := label_stays_on_fiber hRate h0 hb (neg_nonpos.mpr hu.1)
    have hq : HasDerivAt q (-(rate * q u)) u := by
      have h' := (((hasDerivAt_id u).neg.const_mul rate).exp.const_mul b)
      refine h'.congr_deriv ?_
      dsimp [q]
      ring
    have h := (hY _ hU).scomp u hq
    change HasDerivAt G (-B (Y (q u))) u
    rw [hB _ hU, ← neg_smul]
    exact h
  have hDist := dist_le_of_trajectories_ODE (a := 0) (b := T) (v := fun _ ↦ -B)
    (fun _ ↦ hLip.neg)
    (fun u _ ↦ (hFD u).continuousAt.continuousWithinAt) (fun u _ ↦ (hFD u).hasDerivWithinAt)
    (fun u hu ↦ (hGD u hu).continuousAt.continuousWithinAt) (fun u hu ↦ (hGD u (Ico_subset_Icc_self hu)).hasDerivWithinAt)
    (δ := 0) (by simp [F, G, q, hZero]) T ⟨hT, le_rfl⟩
  have hEq := dist_le_zero.mp (by simpa only [zero_mul] using hDist : dist (F T) (G T) ≤ 0)
  simpa [F, G, q, T] using hEq

end

end CriticalEuler.EscapingCrosscut

#print axioms CriticalEuler.EscapingCrosscut.escaping_arms_give_proper_crosscut
#print axioms CriticalEuler.EscapingCrosscut.actual_flow_matches_stationary_normal_fiber
