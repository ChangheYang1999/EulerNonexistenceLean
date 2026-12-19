import Mathlib

open Set Filter
open scoped Topology ContDiff

namespace EulerNonexistence.ParametricJetContinuity

variable {X Y Z : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]

/-- A time family with full spatial smoothness and continuous actual
spatial jets as a function of time at each spatial point. -/
structure TimeSpatialJets (P : Set X) (I : Set ℝ) (r : ℕ) (F : ℝ → X → Y) : Prop where
  spatial : ∀ u ∈ I, ContDiffOn ℝ (r : WithTop ENat) (F u) P
  time : ∀ i ≤ r, ∀ p ∈ P, ContinuousOn (fun u => iteratedFDeriv ℝ i (F u) p) I

theorem TimeSpatialJets.const {P : Set X} {I : Set ℝ} {r : ℕ} {g : X → Y}
    (hg : ContDiffOn ℝ (r : WithTop ENat) g P) :
    TimeSpatialJets P I r (fun _ => g) :=
  ⟨fun _ _ => hg, fun _ _ _ _ => continuousOn_const⟩

theorem TimeSpatialJets.value {P : Set X} {I : Set ℝ} {r : ℕ} {F : ℝ → X → Y}
    (hF : TimeSpatialJets P I r F) {p : X} (hp : p ∈ P) :
    ContinuousOn (fun u => F u p) I := by
  have h := (continuousMultilinearCurryFin0 ℝ X Y).continuous.comp_continuousOn
    (hF.time 0 (Nat.zero_le _) p hp)
  simpa [Function.comp_def, iteratedFDeriv_zero_eq_comp] using h

theorem TimeSpatialJets.prodMk
    {P : Set X} {I : Set ℝ} {r : ℕ} {F : ℝ → X → Y} {G : ℝ → X → Z}
    (hP : IsOpen P) (hF : TimeSpatialJets P I r F) (hG : TimeSpatialJets P I r G) :
    TimeSpatialJets P I r (fun u p => (F u p, G u p)) := by
  refine ⟨fun u hu => (hF.spatial u hu).prodMk (hG.spatial u hu), fun i hi p hp => ?_⟩
  let c := ContinuousMultilinearMap.prodL ℝ (fun _ : Fin i => X) Y Z
  have h := c.continuous.comp_continuousOn ((hF.time i hi p hp).prodMk (hG.time i hi p hp))
  refine h.congr (fun u hu => ?_)
  exact iteratedFDeriv_prodMk ((hF.spatial u hu).contDiffAt (hP.mem_nhds hp))
    ((hG.spatial u hu).contDiffAt (hP.mem_nhds hp)) (by exact_mod_cast hi)

theorem TimeSpatialJets.comp_fixed
    {P : Set X} {D : Set Y} {I : Set ℝ} {r : ℕ} {F : ℝ → X → Y} {G : Y → Z}
    (hP : IsOpen P) (hD : IsOpen D) (hF : TimeSpatialJets P I r F)
    (hG : ContDiffOn ℝ (r : WithTop ENat) G D) (hTrap : ∀ u ∈ I, MapsTo (F u) P D) :
    TimeSpatialJets P I r (fun u => G ∘ F u) := by
  refine ⟨fun u hu => hG.comp (hF.spatial u hu) (hTrap u hu), fun i hi p hp => ?_⟩
  let outer (u : ℝ) : FormalMultilinearSeries ℝ Y Z := fun m => iteratedFDeriv ℝ m G (F u p)
  let inner (u : ℝ) : FormalMultilinearSeries ℝ X Y := fun m => iteratedFDeriv ℝ m (F u) p
  have hOuter (m : ℕ) (hm : m ≤ r) : ContinuousOn (fun u => outer u m) I := by
    have hContD := hG.continuousOn_iteratedFDerivWithin
      (show (m : WithTop ENat) ≤ (r : WithTop ENat) by exact_mod_cast hm) hD.uniqueDiffOn
    have hCont : ContinuousOn (iteratedFDeriv ℝ m G) D :=
      hContD.congr (fun x hx => (iteratedFDerivWithin_of_isOpen m hD hx).symm)
    exact hCont.comp (hF.value hp) (fun u hu => hTrap u hu hp)
  have hEq (u : ℝ) (hu : u ∈ I) :
      iteratedFDeriv ℝ i (G ∘ F u) p = (outer u).taylorComp (inner u) i := by
    have hT := (hG.ftaylorSeriesWithin hD.uniqueDiffOn).comp
      ((hF.spatial u hu).ftaylorSeriesWithin hP.uniqueDiffOn) (hTrap u hu)
    have h := hT.eq_iteratedFDerivWithin_of_uniqueDiffOn
        (show (i : WithTop ENat) ≤ (r : WithTop ENat) by exact_mod_cast hi) hP.uniqueDiffOn hp
    have ho : ftaylorSeriesWithin ℝ G D (F u p) = outer u := by
      funext m
      exact iteratedFDerivWithin_of_isOpen m hD (hTrap u hu hp)
    have hι : ftaylorSeriesWithin ℝ (F u) P p = inner u := by
      funext m
      exact iteratedFDerivWithin_of_isOpen m hP hp
    simpa only [ho, hι, iteratedFDerivWithin_of_isOpen _ hP hp] using h.symm
  refine ContinuousOn.congr ?_ hEq
  unfold FormalMultilinearSeries.taylorComp
  apply continuousOn_finsetSum _ (fun c _ => ?_)
  let B := c.compAlongOrderedFinpartitionL ℝ X Y Z
  change ContinuousOn
    ((fun q => B q.1 q.2) ∘ (fun u => (outer u c.length, fun m => inner u (c.partSize m)))) I
  apply B.continuous_uncurry_of_multilinear.comp_continuousOn (ContinuousOn.prodMk ?_ ?_)
  · exact hOuter c.length (c.length_le.trans hi)
  · exact continuousOn_pi.2 (fun m => hF.time (c.partSize m) ((c.partSize_le m).trans hi) p hp)

theorem TimeSpatialJets.comp_fixed_global
    {P : Set X} {I : Set ℝ} {r : ℕ} {F : ℝ → X → Y} {G : Y → Z}
    (hP : IsOpen P) (hF : TimeSpatialJets P I r F) (hG : ContDiff ℝ (r : WithTop ENat) G) :
    TimeSpatialJets P I r (fun u => G ∘ F u) :=
  hF.comp_fixed hP isOpen_univ hG.contDiffOn (fun _ _ _ _ => mem_univ _)


theorem TimeSpatialJets.fderiv
    {P : Set X} {I : Set ℝ} {r : ℕ} {F : ℝ → X → Y}
    (hP : IsOpen P) (hF : TimeSpatialJets P I (r+1) F) :
    TimeSpatialJets P I r (fun u => _root_.fderiv ℝ (F u)) := by
  refine ⟨fun u hu => (hF.spatial u hu).fderiv_of_isOpen hP (by exact_mod_cast le_rfl), fun i hi p hp => ?_⟩
  let L := continuousMultilinearCurryRightEquiv' ℝ i X Y
  have h := L.continuous.comp_continuousOn (hF.time (i+1) (Nat.succ_le_succ hi) p hp)
  refine h.congr fun u _ => ?_
  change iteratedFDeriv ℝ i (_root_.fderiv ℝ (F u)) p = L (iteratedFDeriv ℝ (i+1) (F u) p)
  rw [iteratedFDeriv_succ_eq_comp_right, Function.comp_apply]
  exact (L.apply_symm_apply _).symm

theorem TimeSpatialJets.directional
    {P : Set X} {I : Set ℝ} {r : ℕ} {F : ℝ → X → Y}
    (hP : IsOpen P) (hF : TimeSpatialJets P I (r+1) F) (v : X) :
    TimeSpatialJets P I r (fun u p => _root_.fderiv ℝ (F u) p v) :=
  (hF.fderiv hP).comp_fixed_global hP (ContinuousLinearMap.apply ℝ Y v).contDiff

theorem TimeSpatialJets.clm_apply
    {P : Set X} {I : Set ℝ} {r : ℕ} {F : ℝ → X → Y →L[ℝ] Z} {G : ℝ → X → Y}
    (hP : IsOpen P) (hF : TimeSpatialJets P I r F) (hG : TimeSpatialJets P I r G) :
    TimeSpatialJets P I r (fun u p => F u p (G u p)) := by
  have h : ContDiff ℝ (r : WithTop ENat) (fun q : (Y →L[ℝ] Z) × Y => q.1 q.2) :=
    contDiff_fst.clm_apply contDiff_snd
  exact (hF.prodMk hP hG).comp_fixed_global hP h

theorem TimeSpatialJets.smul
    {P : Set X} {I : Set ℝ} {r : ℕ} {F : ℝ → X → ℝ} {G : ℝ → X → Y}
    (hP : IsOpen P) (hF : TimeSpatialJets P I r F) (hG : TimeSpatialJets P I r G) :
    TimeSpatialJets P I r (fun u p => F u p • G u p) :=
  (hF.prodMk hP hG).comp_fixed_global hP contDiff_smul

theorem TimeSpatialJets.mul
    {P : Set X} {I : Set ℝ} {r : ℕ} {F G : ℝ → X → ℝ}
    (hP : IsOpen P) (hF : TimeSpatialJets P I r F) (hG : TimeSpatialJets P I r G) :
    TimeSpatialJets P I r (fun u p => F u p * G u p) := by
  have h : ContDiff ℝ (r : WithTop ENat) (fun q : ℝ × ℝ => q.1*q.2) :=
    contDiff_fst.mul contDiff_snd
  exact (hF.prodMk hP hG).comp_fixed_global hP (G := fun q : ℝ × ℝ => q.1 * q.2) h

theorem TimeSpatialJets.pow
    {P : Set X} {I : Set ℝ} {r : ℕ} {F : ℝ → X → ℝ}
    (hP : IsOpen P) (hF : TimeSpatialJets P I r F) (n : ℕ) :
    TimeSpatialJets P I r (fun u p => (F u p)^n) :=
  hF.comp_fixed_global hP (contDiff_id.pow n)


private theorem multilinear_norm_le_unit
    {n : ℕ} {L : X [×n]→L[ℝ] Y} {C : ℝ} (hC : 0 ≤ C)
    (hL : ∀ v : Fin n → X, ‖v‖ ≤ 1 → ‖L v‖ ≤ C) : ‖L‖ ≤ C := by
  apply ContinuousMultilinearMap.opNorm_le_bound hC
  intro v
  by_cases hzero : ∃ i, v i = 0
  · obtain ⟨i, hi⟩ := hzero
    rw [show L v = 0 from L.toMultilinearMap.map_coord_zero i hi, norm_zero]
    positivity
  · push Not at hzero
    let w (i : Fin n) := ‖v i‖⁻¹ • v i
    have hn (i : Fin n) : 0 < ‖v i‖ := norm_pos_iff.mpr (hzero i)
    have hW : ‖w‖ ≤ 1 := (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i => by
      simp [w, norm_smul, inv_mul_cancel₀ (hn i).ne']
    have hw (i : Fin n) : ‖v i‖ • w i = v i := by
      rw [show w i = ‖v i‖⁻¹ • v i from rfl, smul_smul, mul_inv_cancel₀ (hn i).ne', one_smul]
    have hV : L v = (∏ i : Fin n, ‖v i‖) • L w := by
      conv_lhs => rw [show v = (fun i => ‖v i‖ • w i) from (funext hw).symm]
      exact L.toMultilinearMap.map_smul_univ _ _
    rw [hV, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    simpa only [mul_comm C] using
      mul_le_mul_of_nonneg_left (hL w hW) (show 0 ≤ ∏ i : Fin n, ‖v i‖ by positivity)

/-- A multilinear map from a proper spatial space to the space of
continuous time paths remains operator-norm continuous in time after
evaluation. Compactness of the unit tuple ball gives uniformity. -/
theorem continuous_time_eval_multilinear
    {T : Type*} [TopologicalSpace T] [CompactSpace T] [LocallyCompactSpace T]
    [ProperSpace X] {n : ℕ}
    (L : X [×n]→L[ℝ] C(T, Y)) :
    Continuous (fun t : T => (ContinuousMap.evalCLM (R := ℝ) (M := Y) t).compContinuousMultilinearMap L) := by
  let S := Metric.closedBall (0 : Fin n → X) 1
  letI : CompactSpace S := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  let g (t : T) : X [×n]→L[ℝ] Y :=
    (ContinuousMap.evalCLM (R := ℝ) (M := Y) t).compContinuousMultilinearMap L
  let a (t : T) : C(S,Y) :=
    ⟨fun w => L w.1 t,
      (ContinuousMap.evalCLM (R := ℝ) (M := Y) t).continuous.comp
        (L.cont.comp continuous_subtypeVal)⟩
  have ha : Continuous a := by
    apply ContinuousMap.continuous_of_continuous_uncurry
    have hL : Continuous (fun p : T × S => L p.2.1) :=
      L.cont.comp (continuous_subtypeVal.comp continuous_snd)
    change Continuous (fun p : T × S => L p.2.1 p.1)
    fun_prop
  have hD (t s : T) : ‖g t - g s‖ ≤ ‖a t - a s‖ := by
    apply multilinear_norm_le_unit (norm_nonneg _)
    intro v hv
    let w : S := ⟨v, by simpa [S, Metric.mem_closedBall, dist_zero_right] using hv⟩
    exact ContinuousMap.norm_coe_le_norm (a t-a s) w
  apply continuous_iff_continuousAt.mpr
  intro t
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have hlim : Tendsto (fun s => ‖a s - a t‖) (𝓝 t) (𝓝 0) := by
    have hcont : ContinuousAt (fun s : T => ‖a s - a t‖) t :=
      (ha.continuousAt.sub continuousAt_const).norm
    simpa using hcont.tendsto
  exact squeeze_zero (fun _ => norm_nonneg _) (fun s => hD s t) hlim

/-- Actual parameter derivatives of a smooth continuous-path-valued map
are jointly evaluable in time in the operator norm. -/
theorem continuous_time_iteratedFDeriv_of_path
    {T : Type*} [TopologicalSpace T] [CompactSpace T] [LocallyCompactSpace T]
    [ProperSpace X] {F : X → C(T,Y)} {p : X} {r i : ℕ}
    (hF : ContDiffAt ℝ (r : WithTop ENat) F p) (hi : i ≤ r) :
    Continuous (fun t : T => iteratedFDeriv ℝ i (fun q => F q t) p) := by
  have hEq (t : T) :
      iteratedFDeriv ℝ i (fun q => F q t) p =
      (ContinuousMap.evalCLM (R := ℝ) (M := Y) t).compContinuousMultilinearMap
        (iteratedFDeriv ℝ i F p) :=
    (ContinuousMap.evalCLM (R := ℝ) (M := Y) t).iteratedFDeriv_comp_left hF (by exact_mod_cast hi)
  simp only [hEq]
  exact continuous_time_eval_multilinear (iteratedFDeriv ℝ i F p)


/-- Smooth finite-window paths give continuous actual spatial jets
on the full closed time halfline. -/
theorem TimeSpatialJets.of_finite_paths [ProperSpace X]
    {P : Set X} {r : ℕ} {F : ℝ → X → Y} (hP : IsOpen P)
    (hPaths : ∀ U > 0, ∃ L : X → C(Icc (0 : ℝ) U,Y),
      ContDiffOn ℝ (r : WithTop ENat) L P ∧
        ∀ p ∈ P, ∀ t : Icc (0 : ℝ) U, L p t = F t p) :
    TimeSpatialJets P (Ici 0) r F := by
  constructor
  · intro u hu
    let U := u + 1
    have hU : 0 < U := by dsimp [U]; linarith [mem_Ici.mp hu]
    let t : Icc (0 : ℝ) U := ⟨u,hu,by dsimp [U]; linarith⟩
    obtain ⟨L, hL, hEq⟩ := hPaths U hU
    exact ((ContinuousMap.evalCLM (R := ℝ) (M := Y) t).contDiff.comp_contDiffOn hL).congr
      (fun p hp => (hEq p hp t).symm)
  · intro i hi p hp u hu
    let U := u + 1
    have huU : u < U := by dsimp [U]; linarith
    have hU : 0 < U := lt_of_le_of_lt hu huU
    obtain ⟨L, hL, hEq⟩ := hPaths U hU
    let P₀ (t : Icc (0 : ℝ) U) := iteratedFDeriv ℝ i (fun q => L q t) p
    have hC : Continuous P₀ := continuous_time_iteratedFDeriv_of_path
      (hL.contDiffAt (hP.mem_nhds hp)) hi
    have hEv (v : ℝ) (hv : v ∈ Icc 0 U) :
        iteratedFDeriv ℝ i (F v) p = P₀ (projIcc 0 U hU.le v) := by
      let t : Icc (0 : ℝ) U := ⟨v,hv⟩
      rw [projIcc_of_mem hU.le hv]
      change _ = iteratedFDeriv ℝ i (fun q => L q t) p
      have hGerm : F v =ᶠ[𝓝 p] (fun q => L q t) := by
        filter_upwards [hP.mem_nhds hp] with q hq
        exact (hEq q hq t).symm
      exact (hGerm.iteratedFDeriv ℝ i).eq_of_nhds
    have hC' : Continuous (fun v : ℝ => P₀ (projIcc 0 U hU.le v)) := hC.comp continuous_projIcc
    apply hC'.continuousWithinAt.congr_of_eventuallyEq_of_mem _ hu
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds huU)] with v hv0 hvU
    exact hEv v ⟨hv0,hvU.le⟩


theorem continuous_time_eval_multilinear_joint
    {T : Type*} [TopologicalSpace T] [CompactSpace T] [LocallyCompactSpace T]
    [ProperSpace X] {n : ℕ} :
    Continuous (fun q : (X [×n]→L[ℝ] C(T,Y)) × T =>
      (ContinuousMap.evalCLM (R := ℝ) (M := Y) q.2).compContinuousMultilinearMap q.1) := by
  let E (t : T) := ContinuousMap.evalCLM (R := ℝ) (M := Y) t
  let eval (q : (X [×n]→L[ℝ] C(T,Y)) × T) := (E q.2).compContinuousMultilinearMap q.1
  have hEval (t : T) : ‖E t‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro z
    exact ContinuousMap.norm_coe_le_norm z t |>.trans_eq (one_mul _).symm
  apply continuous_iff_continuousAt.mpr
  intro p
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have hNorm (q : (X [×n]→L[ℝ] C(T,Y)) × T) :
      ‖eval q - eval p‖ ≤ ‖q.1 - p.1‖ + ‖eval (p.1,q.2) - eval p‖ := by
    have he : eval q - eval p =
        (E q.2).compContinuousMultilinearMap (q.1-p.1) + (eval (p.1,q.2) - eval p) := by
      ext v
      simp only [eval, sub_apply, add_apply,
        ContinuousLinearMap.compContinuousMultilinearMap_coe, Function.comp_apply, map_sub]
      abel
    rw [he]
    exact norm_add_le_of_le
      (((E q.2).norm_compContinuousMultilinearMap_le (q.1-p.1)).trans (by
        simpa only [one_mul] using mul_le_mul_of_nonneg_right (hEval q.2) (norm_nonneg _)))
      le_rfl
  have h1 : ContinuousAt (fun q : (X [×n]→L[ℝ] C(T,Y)) × T => ‖q.1 - p.1‖) p :=
    (continuous_fst.continuousAt.sub continuousAt_const).norm
  have h2 : ContinuousAt (fun q : (X [×n]→L[ℝ] C(T,Y)) × T => ‖eval (p.1,q.2) - eval p‖) p :=
    (((continuous_time_eval_multilinear p.1).comp continuous_snd).continuousAt.sub
      continuousAt_const).norm
  have hlim : Tendsto (fun q : (X [×n]→L[ℝ] C(T,Y)) × T => ‖q.1-p.1‖ + ‖eval (p.1,q.2)-eval p‖)
      (𝓝 p) (𝓝 0) := by
    exact (h1.add h2).tendsto.trans (by
      have hp : (p.1,p.2) = p := rfl
      simp [hp])
  exact squeeze_zero (fun _ => norm_nonneg _) hNorm hlim

/-- A smooth path-valued map has jointly continuous actual spatial
jets in the initial parameter and the evaluation time. -/
theorem joint_continuousOn_time_iteratedFDeriv_of_path
    {T : Type*} [TopologicalSpace T] [CompactSpace T] [LocallyCompactSpace T]
    [ProperSpace X] {F : X → C(T,Y)} {P : Set X} {r i : ℕ}
    (hP : IsOpen P) (hF : ContDiffOn ℝ (r : WithTop ENat) F P) (hi : i ≤ r) :
    ContinuousOn (fun q : X × T => iteratedFDeriv ℝ i (fun p => F p q.2) q.1) (P ×ˢ univ) := by
  have hi' : (i : WithTop ENat) ≤ (r : WithTop ENat) := by exact_mod_cast hi
  have hD : ContinuousOn (iteratedFDeriv ℝ i F) P :=
    (hF.continuousOn_iteratedFDerivWithin hi' hP.uniqueDiffOn).congr
      (fun p hp => (iteratedFDerivWithin_of_isOpen i hP hp).symm)
  have hP₁ : ContinuousOn (fun q : X × T => iteratedFDeriv ℝ i F q.1) (P ×ˢ univ) :=
    hD.comp continuous_fst.continuousOn (fun q hq => hq.1)
  have hC := continuous_time_eval_multilinear_joint.comp_continuousOn
    (hP₁.prodMk continuous_snd.continuousOn)
  refine hC.congr fun q hq => ?_
  exact (ContinuousMap.evalCLM (R := ℝ) (M := Y) q.2).iteratedFDeriv_comp_left
    (hF.contDiffAt (hP.mem_nhds hq.1)) hi'

end EulerNonexistence.ParametricJetContinuity
