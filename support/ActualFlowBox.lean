import PlanarActualFlow
import CapGeometry

/-! Genuine joint C¹ autonomous flows and their regular physical flow boxes. -/

open Set Filter Function Topology
open scoped ContDiff NNReal

namespace CriticalEuler.ActualFlowBox

open Flow PlanarActualFlow
open EulerNonexistence.SmoothActualVectorFlow

noncomputable section

private def columnMap : Plane × Plane →L[ℝ] End :=
  ((ContinuousLinearMap.smulRightL ℝ Plane Plane (ContinuousLinearMap.fst ℝ ℝ ℝ)).comp
    (ContinuousLinearMap.fst ℝ Plane Plane)) +
  ((ContinuousLinearMap.smulRightL ℝ Plane Plane (ContinuousLinearMap.snd ℝ ℝ ℝ)).comp
    (ContinuousLinearMap.snd ℝ Plane Plane))

private theorem columnMap_read (A : End) : columnMap (A xBasis, A zBasis) = A := by
  apply ContinuousLinearMap.ext
  intro v
  change v.1 • A xBasis + v.2 • A zBasis = A v
  exact (column_decomposition A v).symm

private theorem spatial_continuous_on_positive_window
    {g : Plane → Plane} {Φ : Plane → ℝ → Plane} {K : ℝ≥0} {T : ℝ}
    (hT : 0 ≤ T) (hg : ContDiff ℝ 1 g) (hLip : LipschitzWith K g)
    (h0 : ∀ x, Φ x 0 = x) (hODE : ∀ x t, HasDerivAt (Φ x) (g (Φ x t)) t) :
    ContinuousOn (fun p : Plane × ℝ ↦ spatialDerivative Φ p.2 p.1) (univ ×ˢ Icc 0 T) := by
  obtain ⟨A, hA, hEval⟩ := actual_flow_path_contDiff (n := 1) hT le_rfl (by simpa using hg) hLip h0 hODE
  have hA' : ContDiff ℝ 1 A := by simpa using hA
  have hDA : Continuous (fderiv ℝ A) := hA'.continuous_fderiv one_ne_zero
  let G (v : Plane) (p : Plane × ℝ) := ((fderiv ℝ A p.1) v) (projIcc 0 T hT p.2)
  have hG (v : Plane) : Continuous (G v) := by
    have hDf : Continuous (fun p : Plane × ℝ ↦ (fderiv ℝ A p.1) v) :=
      (hDA.clm_apply continuous_const).comp continuous_fst
    have hTime : Continuous (fun p : Plane × ℝ ↦ projIcc 0 T hT p.2) :=
      continuous_projIcc.comp continuous_snd
    exact continuous_eval.comp (hDf.prodMk hTime)
  have hColumn (p : Plane × ℝ) (hp : p ∈ univ ×ˢ Icc 0 T) (v : Plane) :
      G v p = spatialDerivative Φ p.2 p.1 v := by
    let L := ContinuousMap.evalCLM (R := ℝ) (M := Plane) (projIcc 0 T hT p.2)
    have hFn : (fun y ↦ Φ y p.2) = L ∘ A := by
      funext y
      change Φ y p.2 = A y (projIcc 0 T hT p.2)
      rw [hEval, projIcc_of_mem hT hp.2]
    have hD := L.hasFDerivAt.comp p.1 ((hA'.differentiable one_ne_zero p.1).hasFDerivAt)
    unfold spatialDerivative
    rw [hFn, hD.fderiv]
    rfl
  have hC : Continuous (fun p : Plane × ℝ ↦ columnMap (G xBasis p, G zBasis p)) :=
    columnMap.continuous.comp ((hG xBasis).prodMk (hG zBasis))
  refine hC.continuousOn.congr (fun p hp ↦ ?_)
  rw [hColumn p hp, hColumn p hp, columnMap_read]

/-- The actual spatial flow derivative is continuous jointly in the initial point and time.
Positive and negative continuous-path windows agree at zero. -/
theorem actual_spatial_derivative_joint_continuous
    {g : Plane → Plane} {Φ : Plane → ℝ → Plane} {K : ℝ≥0}
    (hg : ContDiff ℝ 1 g) (hLip : LipschitzWith K g)
    (h0 : ∀ x, Φ x 0 = x) (hODE : ∀ x t, HasDerivAt (Φ x) (g (Φ x t)) t) :
    Continuous (fun p : Plane × ℝ ↦ spatialDerivative Φ p.2 p.1) := by
  apply continuous_iff_continuousAt.mpr
  intro p
  let T := |p.2| + 1
  have hT : 0 ≤ T := by dsimp [T]; positivity
  let SPos : Set (Plane × ℝ) := univ ×ˢ Icc 0 T
  let SNeg : Set (Plane × ℝ) := univ ×ˢ Icc (-T) 0
  have hPos : ContinuousOn (fun p : Plane × ℝ ↦ spatialDerivative Φ p.2 p.1) SPos :=
    spatial_continuous_on_positive_window hT hg hLip h0 hODE
  let Ψ := fun x u ↦ Φ x (-u)
  have hΨ0 (x : Plane) : Ψ x 0 = x := by simp [Ψ, h0]
  have hΨD (x : Plane) (t : ℝ) : HasDerivAt (Ψ x) ((-g) (Ψ x t)) t := by
    simpa only [Ψ, Pi.neg_apply, Function.comp_apply, id_eq, neg_smul, one_smul] using
      (hODE x (-t)).scomp t ((hasDerivAt_id t).neg)
  have hc := spatial_continuous_on_positive_window hT hg.neg hLip.neg hΨ0 hΨD
  let Q := fun p : Plane × ℝ ↦ (p.1, -p.2)
  have hQ : Continuous Q := continuous_fst.prodMk continuous_snd.neg
  have hMap : MapsTo Q SNeg SPos := fun p hp ↦
    ⟨mem_univ _, neg_nonneg.mpr hp.2.2, by linarith only [hp.2.1]⟩
  have hNeg : ContinuousOn (fun p : Plane × ℝ ↦ spatialDerivative Φ p.2 p.1) SNeg := by
    apply (hc.comp hQ.continuousOn hMap).congr
    intro p hp
    change spatialDerivative Φ p.2 p.1 = spatialDerivative Ψ (-p.2) p.1
    simp only [spatialDerivative, Ψ, neg_neg]
  have hWhole := hPos.union_of_isClosed hNeg (isClosed_univ.prod isClosed_Icc) (isClosed_univ.prod isClosed_Icc)
  apply hWhole.continuousAt
  have hIn : p.2 ∈ Ioo (-T) T := by
    constructor <;> dsimp [T] <;> linarith only [neg_abs_le p.2, le_abs_self p.2]
  have hNh := (isOpen_Ioo.preimage continuous_snd).mem_nhds hIn
  refine Filter.mem_of_superset hNh (fun q hq ↦ ?_)
  change q.2 ∈ Ioo (-T) T at hq
  rcases le_or_gt 0 q.2 with h | h
  · exact Or.inl ⟨mem_univ _, h, hq.2.le⟩
  · exact Or.inr ⟨mem_univ _, hq.1.le, h.le⟩

/-- A bounded smooth Lipschitz autonomous field gives a jointly C¹ actual flow. -/
theorem actual_joint_flow_contDiff
    {g : Plane → Plane} {Φ : Plane → ℝ → Plane} {K M : ℝ≥0}
    (hg : ContDiff ℝ 1 g) (hLip : LipschitzWith K g) (hM : ∀ x, ‖g x‖ ≤ M)
    (h0 : ∀ x, Φ x 0 = x) (hODE : ∀ x t, HasDerivAt (Φ x) (g (Φ x t)) t)
    (hAdd : ∀ x t s, Φ x (t + s) = Φ (Φ x t) s) :
    ContDiff ℝ 1 (fun p : Plane × ℝ ↦ Φ p.1 p.2) := by
  let H := fun p : Plane × ℝ ↦ Φ p.1 p.2
  have hD (p : Plane × ℝ) := actual_joint_flow_derivative hg hLip hM h0 hODE hAdd p.1 p.2
  have hDiff : Differentiable ℝ H := fun p ↦ (hD p).differentiableAt
  let L := ContinuousLinearMap.fst ℝ Plane ℝ
  let R := ContinuousLinearMap.snd ℝ Plane ℝ
  have hEq : fderiv ℝ H = fun p : Plane × ℝ ↦
      (spatialDerivative Φ p.2 p.1).comp L + R.smulRight (g (H p)) :=
    funext fun p ↦ (hD p).fderiv
  have hC₁ : Continuous (fun p : Plane × ℝ ↦ (spatialDerivative Φ p.2 p.1).comp L) :=
    ((ContinuousLinearMap.compL ℝ (Plane × ℝ) Plane Plane).flip L).continuous.comp
      (actual_spatial_derivative_joint_continuous hg hLip h0 hODE)
  have hC₂ : Continuous (fun p : Plane × ℝ ↦ R.smulRight (g (H p))) :=
    (ContinuousLinearMap.smulRightL ℝ (Plane × ℝ) Plane R).continuous.comp
      (hg.continuous.comp hDiff.continuous)
  exact contDiff_one_iff_fderiv.mpr ⟨hDiff, hEq ▸ hC₁.add hC₂⟩

/-- The actual autonomous flow through a transverse affine section gives a local flow box.
The section vector is chosen so that the oriented initial time/transverse determinant is
positive. The chart translates its time coordinate by the exact flow law. -/
theorem exists_actual_flow_box
    {g : Plane → Plane} {Φ : Plane → ℝ → Plane} {K M : ℝ≥0}
    (hg : ContDiff ℝ 1 g) (hLip : LipschitzWith K g) (hM : ∀ x, ‖g x‖ ≤ M)
    (h0 : ∀ x, Φ x 0 = x) (hODE : ∀ x t, HasDerivAt (Φ x) (g (Φ x t)) t)
    (hAdd : ∀ x t s, Φ x (t + s) = Φ (Φ x t) s) {p : Plane} (hp : g p ≠ 0) :
    ∃ (e : OpenPartialHomeomorph Plane Plane) (v : Plane) (a b : ℝ),
      0 < a ∧ 0 < b ∧ Icc (-a) a ×ˢ Icc (-b) b ⊆ e.source ∧ e 0 = p ∧ ContDiff ℝ 1 e ∧
      (∀ z : Plane, e z = Φ (p + z.2 • v) z.1) ∧
      0 < (fderiv ℝ e 0).det ∧ ∀ (t z u : ℝ), e (t + u, z) = Φ (e (t, z)) u := by
  let v : Plane := (-(g p).2, (g p).1)
  let X := ContinuousLinearMap.fst ℝ ℝ ℝ
  let Z := ContinuousLinearMap.snd ℝ ℝ ℝ
  let G := fun z : Plane ↦ (p + z.2 • v, z.1)
  let H := fun z : Plane ↦ Φ (p + z.2 • v) z.1
  let D : End := X.smulRight (g p) + Z.smulRight v
  have hG : ContDiff ℝ 1 G := by unfold G; fun_prop
  have hH : ContDiff ℝ 1 H := (actual_joint_flow_contDiff hg hLip hM h0 hODE hAdd).comp hG
  have hAtB : G 0 = (p, (0 : ℝ)) := by simp [G]
  have hBranch : HasFDerivAt G ((Z.smulRight v).prod X) 0 :=
    ((Z.smulRight v).hasFDerivAt.const_add p).prodMk X.hasFDerivAt
  have hJoint := actual_joint_flow_derivative_at_zero hLip hM h0 hODE p
  have hJoint' : HasFDerivAt (fun q : Plane × ℝ ↦ Φ q.1 q.2) _ (G 0) := hAtB.symm ▸ hJoint
  have hHD : HasFDerivAt H D 0 := by
    convert hJoint'.comp (0 : Plane) hBranch using 1
    apply ContinuousLinearMap.ext
    intro u
    change u.1 • g p + u.2 • v = u.2 • v + u.1 • g p
    exact add_comm _ _
  have hDX : D xBasis = g p := by
    change (1 : ℝ) • g p + (0 : ℝ) • v = g p
    simp
  have hDZ : D zBasis = v := by
    change (0 : ℝ) • g p + (1 : ℝ) • v = v
    simp
  have hPosDet : 0 < D.det := by
    rw [determinant_entries, hDX, hDZ]
    change 0 < (g p).1 * (g p).1 - (-(g p).2) * (g p).2
    by_contra! hn
    have h₁ : (g p).1 = 0 := by nlinarith only [hn, sq_nonneg (g p).2]
    have h₂ : (g p).2 = 0 := by nlinarith only [hn, sq_nonneg (g p).1]
    exact hp (Prod.ext h₁ h₂)
  let unitDet : IsUnit D.toLinearMap.det := isUnit_iff_ne_zero.mpr hPosDet.ne'
  let E := (LinearMap.equivOfIsUnitDet unitDet).toContinuousLinearEquiv
  have hE : (E : End) = D := by
    apply ContinuousLinearMap.ext
    intro u
    change (LinearMap.equivOfIsUnitDet unitDet) u = D.toLinearMap u
    exact LinearMap.equivOfIsUnitDet_apply unitDet u
  have hDer : HasFDerivAt H (E : End) 0 := hE.symm ▸ hHD
  let e := hH.contDiffAt.toOpenPartialHomeomorph H hDer one_ne_zero
  have hSrc : (0 : Plane) ∈ e.source := hH.contDiffAt.mem_toOpenPartialHomeomorph_source hDer one_ne_zero
  obtain ⟨δ, hδ, hBall⟩ := Metric.isOpen_iff.mp e.open_source 0 hSrc
  have hBox : Icc (-(δ / 2)) (δ / 2) ×ˢ Icc (-(δ / 2)) (δ / 2) ⊆ e.source := by
    intro q hq
    apply hBall
    rw [Metric.mem_ball, dist_zero_right, Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs, max_lt_iff]
    constructor <;> rw [abs_lt]
    · exact ⟨by linarith only [hq.1.1, hδ], by linarith only [hq.1.2, hδ]⟩
    · exact ⟨by linarith only [hq.2.1, hδ], by linarith only [hq.2.2, hδ]⟩
  have he (z : Plane) : e z = Φ (p + z.2 • v) z.1 := rfl
  refine ⟨e, v, δ / 2, δ / 2, half_pos hδ, half_pos hδ, hBox, ?_, hH, he, ?_, ?_⟩
  · rw [he]
    simp [h0]
  · change 0 < (fderiv ℝ H 0).det
    rwa [hHD.fderiv]
  · intro t z u
    simp only [he]
    exact hAdd (p + z • v) t u

/-- A small closed flow box can be chosen inside any prescribed neighborhood of the regular
point, with positive oriented Jacobian everywhere on the box. -/
theorem exists_actual_flow_box_in_neighborhood
    {g : Plane → Plane} {Φ : Plane → ℝ → Plane} {K M : ℝ≥0}
    (hg : ContDiff ℝ 1 g) (hLip : LipschitzWith K g) (hM : ∀ x, ‖g x‖ ≤ M)
    (h0 : ∀ x, Φ x 0 = x) (hODE : ∀ x t, HasDerivAt (Φ x) (g (Φ x t)) t)
    (hAdd : ∀ x t s, Φ x (t + s) = Φ (Φ x t) s) {p : Plane} (hp : g p ≠ 0)
    {V : Set Plane} (hV : V ∈ 𝓝 p) :
    ∃ (e : OpenPartialHomeomorph Plane Plane) (v : Plane) (a b : ℝ),
      0 < a ∧ 0 < b ∧ (Icc (-a) a ×ˢ Icc (-b) b) ⊆ e.source ∧
      (e '' (Icc (-a) a ×ˢ Icc (-b) b)) ⊆ V ∧
      (∀ z ∈ Icc (-a) a ×ˢ Icc (-b) b, 0 < (fderiv ℝ e z).det) ∧
      e 0 = p ∧ ContDiff ℝ 1 e ∧ (∀ z : Plane, e z = Φ (p + z.2 • v) z.1) ∧
      ∀ (t z u : ℝ), e (t + u, z) = Φ (e (t, z)) u := by
  obtain ⟨e, v, a, b, ha, hb, heBox, he0, hSmooth, he, hDet, hTime⟩ :=
    exists_actual_flow_box hg hLip hM h0 hODE hAdd hp
  have hSrc : e.source ∈ 𝓝 (0 : Plane) :=
    e.open_source.mem_nhds (heBox ⟨⟨(neg_lt_zero.mpr ha).le, ha.le⟩, ⟨(neg_lt_zero.mpr hb).le, hb.le⟩⟩)
  have hInside : e ⁻¹' V ∈ 𝓝 (0 : Plane) := by
    apply hSmooth.continuous.continuousAt.tendsto
    rwa [he0]
  have hD : Continuous (fun z : Plane ↦ (fderiv ℝ e z).det) :=
    ContinuousLinearMap.continuous_det.comp (hSmooth.continuous_fderiv one_ne_zero)
  have hJac : {z : Plane | 0 < (fderiv ℝ e z).det} ∈ 𝓝 (0 : Plane) :=
    (isOpen_Ioi.preimage hD).mem_nhds hDet
  obtain ⟨r, hr, hAll⟩ := Metric.mem_nhds_iff.mp (inter_mem (inter_mem hSrc hInside) hJac)
  have hBox : Icc (-(r / 2)) (r / 2) ×ˢ Icc (-(r / 2)) (r / 2) ⊆ Metric.ball (0 : Plane) r := by
    intro q hq
    rw [Metric.mem_ball, dist_zero_right, Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs, max_lt_iff]
    constructor <;> rw [abs_lt]
    · exact ⟨by linarith only [hq.1.1, hr], by linarith only [hq.1.2, hr]⟩
    · exact ⟨by linarith only [hq.2.1, hr], by linarith only [hq.2.2, hr]⟩
  refine ⟨e, v, r / 2, r / 2, half_pos hr, half_pos hr, fun _ hz ↦ (hAll (hBox hz)).1.1,
    ?_, (fun z hz ↦ (hAll (hBox hz)).2), he0, hSmooth, he, hTime⟩
  rintro _ ⟨z, hz, rfl⟩
  exact (hAll (hBox hz)).1.2

end
end CriticalEuler.ActualFlowBox

#print axioms CriticalEuler.ActualFlowBox.actual_spatial_derivative_joint_continuous
#print axioms CriticalEuler.ActualFlowBox.actual_joint_flow_contDiff
#print axioms CriticalEuler.ActualFlowBox.exists_actual_flow_box
#print axioms CriticalEuler.ActualFlowBox.exists_actual_flow_box_in_neighborhood
