import WindingDomain
import ActualCapTransport

/-! Area expansion for a trapped open set and the actual connector sweep on a winding domain. -/

open Set Filter Topology MeasureTheory Function
open scoped ENNReal NNReal

namespace CriticalEuler.WindingSweep

open CapWinding CapGeometry WindingDomain
open Flow PlanarActualFlow ActualCapTransport

/-- Actual forward-trapped labels in an open finite-area set are null if divergence is
3/2 there. No backward invariance of the open set is needed. -/
theorem forward_trapped_null_in_open_set {g : Plane → Plane} {Φ : Plane → ℝ → Plane}
    {K M : ℝ≥0} {G : Set Plane} (hg : ContDiff ℝ 1 g) (hLip : LipschitzWith K g)
    (hM : ∀ x, ‖g x‖ ≤ M) (h0 : ∀ x, Φ x 0 = x)
    (hODE : ∀ x t, HasDerivAt (Φ x) (g (Φ x t)) t)
    (hAdd : ∀ x t s, Φ x (t + s) = Φ (Φ x t) s)
    (hG : IsOpen G) (hFinite : volume G ≠ ⊤)
    (hDiv : ∀ x ∈ G, Flow.divergence (fderiv ℝ g x) = 3 / 2) :
    volume (G ∩ {x | ∀ t ≥ 0, Φ x t ∈ G}) = 0 := by
  let T := {x | ∀ t ≥ 0, Φ x t ∈ G}
  have hTG : T ⊆ G := fun x hx ↦ h0 x ▸ hx 0 le_rfl
  have hEq : G ∩ T = T := inter_eq_self_of_subset_right hTG
  rw [show {x | ∀ t ≥ 0, Φ x t ∈ G} = T from rfl, hEq]
  let U := fun n : ℕ ↦ {x | ∀ t ∈ Icc (0 : ℝ) (n : ℝ), Φ x t ∈ G}
  let f := fun p : Plane × ℝ ↦ Φ p.1 p.2
  have hC : Continuous f := continuous_iff_continuousAt.mpr
    (fun p ↦ (actual_joint_flow_derivative hg hLip hM h0 hODE hAdd p.1 p.2).continuousAt)
  have hOpen (n : ℕ) : IsOpen (U n) := by
    rw [isOpen_iff_mem_nhds]
    intro x hx
    have hP : {x} ×ˢ Icc (0 : ℝ) (n : ℝ) ⊆ f ⁻¹' G := by
      rintro ⟨y, t⟩ ⟨(rfl : y = x), ht⟩
      exact hx t ht
    obtain ⟨V, W, hV, _, hxV, hIW, hVW⟩ :=
      generalized_tube_lemma isCompact_singleton isCompact_Icc (hG.preimage hC) hP
    refine Filter.mem_of_superset (hV.mem_nhds (hxV rfl)) (fun y hy t ht ↦ ?_)
    exact hVW (show (y, t) ∈ V ×ˢ W from ⟨hy, hIW ht⟩)
  have hT : T = ⋂ n, U n := by
    ext x
    rw [mem_iInter]
    constructor
    · exact fun hx n t ht ↦ hx t ht.1
    · intro hx t ht
      obtain ⟨n, hn⟩ := exists_nat_ge t
      exact hx n t ⟨ht, hn⟩
  have hTM : MeasurableSet T := by rw [hT]; exact MeasurableSet.iInter (fun n ↦ (hOpen n).measurableSet)
  have hTFin : volume T ≠ ⊤ := ne_top_of_le_ne_top hFinite (measure_mono hTG)
  let P := fun x ↦ Φ x 1
  have hI : Injective P := by
    intro x y he
    have h := congrArg (fun z ↦ Φ z (-1)) he
    change Φ (Φ x 1) (-1) = Φ (Φ y 1) (-1) at h
    rwa [← hAdd, ← hAdd, add_neg_cancel, h0, h0] at h
  have hD (x : Plane) : HasFDerivAt P (spatialDerivative Φ 1 x) x :=
    ((actual_spatial_time_map_contDiff hg hLip h0 hODE 1).differentiable one_ne_zero x).hasFDerivAt
  have hS (x : Plane) (hx : x ∈ T) :
      (spatialDerivative Φ 1 x).det = Real.exp (3 * 1 / 2) := by
    rw [show (3 : ℝ) * 1 / 2 = (3 / 2) * 1 by ring]
    exact actual_spatial_determinant_of_constant_divergence hg hLip h0 hODE hAdd
      zero_le_one (fun t ht ↦ hDiv _ (hx t ht.1))
  have hImage : P '' T ⊆ T := by
    rintro x ⟨y, hy, rfl⟩
    intro t ht
    change Φ (Φ y 1) t ∈ G
    rw [← hAdd]
    exact hy _ (by linarith)
  have hScale := area_image hTM hI.injOn (fun x _ ↦ (hD x).hasFDerivWithinAt) hS
  by_contra hNonzero
  have hFactor : 1 < ENNReal.ofReal (Real.exp (3 * 1 / 2)) :=
    ENNReal.one_lt_ofReal.mpr (Real.one_lt_exp_iff.mpr (by norm_num))
  have hStrict := ENNReal.mul_lt_mul_right hNonzero hTFin hFactor
  rw [mul_one, mul_comm (volume T), ← hScale] at hStrict
  exact (not_lt_of_ge (measure_mono hImage)) hStrict

/-- The short connector bounds the winding domain for the actual smooth cap flow. Every
nonconnector point of the contour must have a short backward segment on the contour.
Divergence in the winding domain suffices for its forward-trapped-null step. -/
theorem windingRegion_area_le_of_short_connector
    {B : Plane → Plane} {A : Set Plane} (F : SmoothCapFlow B A) (J : ClosedPair)
    (hDivA : ∀ x ∈ A, Flow.divergence (fderiv ℝ B x) = 3 / 2)
    (hDivG : ∀ x ∈ windingRegion J, Flow.divergence (fderiv ℝ F.field x) = 3 / 2)
    (hFinite : volume (windingRegion J) ≠ ⊤)
    {σ σ' : ℝ → Plane} {speed length : ℝ}
    (hσA : MapsTo σ (Icc 0 1) A)
    (hOther : ∀ y, toComplex y ∈ J.trace → y ∉ σ '' Icc 0 1 →
      ∃ ε > 0, ∀ s ∈ Icc 0 ε, toComplex (F.flow y (-s)) ∈ J.trace)
    (hSpeed : 0 ≤ speed) (hLength : 0 ≤ length)
    (hσ : ∀ a ∈ Icc 0 1, HasDerivAt σ (σ' a) a)
    (hB : ∀ a ∈ Icc 0 1, ‖B (σ a)‖ ≤ speed)
    (hσ' : ∀ a ∈ Icc 0 1, ‖σ' a‖ ≤ length) :
    volume (windingRegion J) ≤ ENNReal.ofReal ((4 / 3 : ℝ) * length * speed) := by
  let D := fderiv ℝ (fun p : Plane ↦ F.flow (σ p.1) (-p.2))
  let P := fun p : Plane ↦ spatialDerivative F.flow (-p.2) (σ p.1)
  apply ConnectorSweep.area_le_of_escaping_through_short_connector (Φ := F.flow) (B := F.field)
    (D := D) (A := P) (windingRegion_isOpen J) F.at_zero F.add_time F.ode _
    (forward_trapped_null_in_open_set F.smooth F.lipschitz F.bounded F.at_zero F.ode F.add_time
      (windingRegion_isOpen J) hFinite hDivG) hSpeed hLength hσ _ hσ' _ _ _
  · intro y hy hσy
    obtain ⟨ε, hε, hBwd⟩ := hOther y (windingRegion_frontier_subset_trace J hy) hσy
    exact ⟨ε, hε, fun s hs hg ↦ hg.1 (hBwd s hs)⟩
  · intro a ha
    rw [(F.germ (σ a) (subset_closure (hσA ha))).self_of_nhds]
    exact hB a ha
  · intro p hp
    exact (F.connector_sweep_differentiableAt (hσ _ hp.1)).hasFDerivAt
  · intro p hp
    exact ((actual_spatial_time_map_contDiff F.smooth F.lipschitz F.at_zero F.ode (-p.2)).differentiable
      one_ne_zero (σ p.1)).hasFDerivAt
  · intro p hp
    exact F.backward_determinant hDivA (hσA hp.1) hp.2

/-- Stationary points and noninitial points on oriented autonomous segments have the
short backward trace property used in the connector bound. -/
theorem backward_trace_of_stationary_or_segment
    {g : Plane → Plane} {Φ : Plane → ℝ → Plane} {K : ℝ≥0}
    (hLip : LipschitzWith K g) (h0 : ∀ x, Φ x 0 = x)
    (hODE : ∀ x t, HasDerivAt (Φ x) (g (Φ x t)) t)
    (hAdd : ∀ x t s, Φ x (t + s) = Φ (Φ x t) s)
    {J : ClosedPair} {y : Plane} (hy : toComplex y ∈ J.trace)
    (h : g y = 0 ∨ ∃ (x : Plane) (lo t : ℝ), lo < t ∧ y = Φ x t ∧
      MapsTo (toComplex ∘ Φ x) (Icc lo t) J.trace) :
    ∃ ε > 0, ∀ s ∈ Icc 0 ε, toComplex (Φ y (-s)) ∈ J.trace := by
  rcases h with hStat | ⟨x, lo, t, hlt, rfl, hSeg⟩
  · have heq : Φ y = fun _ : ℝ ↦ y :=
      EulerNonexistence.ScalarCenterFlow.global_autonomous_unique hLip (hODE y)
        (fun t ↦ by rw [hStat]; exact hasDerivAt_const t y) (t := 0) (h0 y)
    exact ⟨1, zero_lt_one, fun s _ ↦ congrArg toComplex (congrFun heq (-s)).symm ▸ hy⟩
  · refine ⟨t - lo, sub_pos.mpr hlt, ?_⟩
    intro s hs
    rw [← hAdd]
    exact hSeg (show t + -s ∈ Icc lo t from ⟨by linarith only [hs.2], by linarith only [hs.1]⟩)

end CriticalEuler.WindingSweep

#print axioms CriticalEuler.WindingSweep.forward_trapped_null_in_open_set
#print axioms CriticalEuler.WindingSweep.windingRegion_area_le_of_short_connector
#print axioms CriticalEuler.WindingSweep.backward_trace_of_stationary_or_segment
