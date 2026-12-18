import PlanarActualFlow
import CapBackwardFlow
import CompactSmoothExtension
import ConnectorSweep
import Geometry
import OffAxisChartEquations

/-! Smooth autonomous extension of the physical cap flow and its exact area contraction.
The existing cap trajectories solve the smooth extension, so uniqueness identifies the paths. -/

open Set Filter Topology MeasureTheory
open scoped ContDiff NNReal ENNReal

namespace CriticalEuler.ActualCapTransport

open CapLevels HalfDiskFlux CapBoundaryCircle CapBackwardFlow Flow PlanarActualFlow

noncomputable section

/-- Extend the physical field on a compact set, retaining its entire germ. A bump function
makes the extension globally bounded and Lipschitz. -/
theorem exists_bounded_smooth_extension_on_compact
    {B : Plane → Plane} {V C : Set Plane} (hV : IsOpen V) (hC : IsCompact C)
    (hCn : C.Nonempty) (hCV : C ⊆ V) (hB : ContDiffOn ℝ ∞ B V) :
    ∃ (g : Plane → Plane) (K M : ℝ≥0), ContDiff ℝ 1 g ∧ LipschitzWith K g ∧
      (∀ x, ‖g x‖ ≤ M) ∧ (∀ x ∈ C, g =ᶠ[𝓝 x] B) := by
  obtain ⟨E, hE, hEq⟩ := CompactSmoothExtension.exists_smooth_extension_on_compact hV hC hCn hCV hB
  obtain ⟨R, hR, hRadius⟩ := hC.isBounded.exists_pos_norm_le
  let χ : ContDiffBump (0 : Plane) := ⟨R + 1, R + 2, by linarith, by linarith⟩
  let g : Plane → Plane := fun x ↦ χ x • E x
  have hSmooth : ContDiff ℝ 1 g := (χ.contDiff (n := 1)).smul (hE.of_le (by norm_num))
  have hSupp : HasCompactSupport g := χ.hasCompactSupport.smul_right
  obtain ⟨m, hm⟩ := hSmooth.continuous.bounded_above_of_compact_support hSupp
  obtain ⟨k, hk⟩ := (hSmooth.continuous_fderiv one_ne_zero).bounded_above_of_compact_support (hSupp.fderiv ℝ)
  let M : ℝ≥0 := ⟨max m 0, le_max_right _ _⟩
  let K : ℝ≥0 := ⟨max k 0, le_max_right _ _⟩
  have hLip : LipschitzWith K g := lipschitzWith_of_nnnorm_fderiv_le
    (hSmooth.differentiable one_ne_zero) (fun x ↦ NNReal.coe_le_coe.mp ((hk x).trans (le_max_left _ _)))
  refine ⟨g, K, M, hSmooth, hLip, fun x ↦ (hm x).trans (le_max_left _ _), ?_⟩
  intro x hx
  have hxBall : x ∈ Metric.ball (0 : Plane) χ.rIn := by
    rw [Metric.mem_ball, dist_zero_right]
    change ‖x‖ < R + 1
    exact (hRadius x hx).trans_lt (by linarith)
  filter_upwards [χ.eventuallyEq_one_of_mem_ball hxBall, hEq x hx] with y hyχ hyE
  change χ y • E y = B y
  rw [show χ y = 1 from hyχ, one_smul, hyE]

/-- A globally smooth bounded extension and its actual two-sided time maps. The backward
physical trajectories stay in the cap. -/
structure SmoothCapFlow (B : Plane → Plane) (A : Set Plane) where
  field : Plane → Plane
  flow : Plane → ℝ → Plane
  lip : ℝ≥0
  speed : ℝ≥0
  smooth : ContDiff ℝ 1 field
  lipschitz : LipschitzWith lip field
  bounded : ∀ x, ‖field x‖ ≤ speed
  germ : ∀ x ∈ closure A, field =ᶠ[𝓝 x] B
  at_zero : ∀ x, flow x 0 = x
  ode : ∀ x t, HasDerivAt (flow x) (field (flow x t)) t
  add_time : ∀ x t s, flow x (t + s) = flow (flow x t) s
  backward : ∀ x ∈ A, ∀ u ≥ 0, flow x (-u) ∈ A

/-- An all-time backward physical trajectory stays the same under a bounded
extension chosen to retain the field's germ on a larger compact set. -/
theorem exists_smooth_cap_flow_with_compact_germ
    {B : Plane → Plane} {V A C : Set Plane} (hV : IsOpen V) (hC : IsCompact C)
    (hAn : A.Nonempty) (hAC : closure A ⊆ C) (hCV : C ⊆ V) (hB : ContDiffOn ℝ ∞ B V)
    (hPaths : ∀ x ∈ A, ∃ η : ℝ → Plane, η 0 = x ∧
      ∀ t ≥ 0, η t ∈ A ∧ HasDerivAt η (-B (η t)) t) :
    ∃ F : SmoothCapFlow B A, ∀ x ∈ C, F.field =ᶠ[𝓝 x] B := by
  obtain ⟨g, K, M, hg, hLip, hBound, hExt⟩ :=
    exists_bounded_smooth_extension_on_compact hV hC (hAn.mono (subset_closure.trans hAC)) hCV hB
  have hGerm : ∀ x ∈ closure A, g =ᶠ[𝓝 x] B := fun x hx => hExt x (hAC hx)
  obtain ⟨Φ, hZero, hODE, hAdd⟩ := EulerNonexistence.ScalarCenterFlow.exists_global_autonomous_flow hLip hBound
  refine ⟨⟨g, Φ, K, M, hg, hLip, hBound, hGerm, hZero, hODE, hAdd, ?_⟩,hExt⟩
  intro x hx T hT
  obtain ⟨η, hη0, hη⟩ := hPaths x hx
  let Ψ := fun t : ℝ ↦ Φ x (-t)
  have hD (t : ℝ) : HasDerivAt Ψ (-g (Ψ t)) t := by
    simpa only [Ψ, Function.comp_apply, id_eq, neg_smul, one_smul] using
      (hODE x (-t)).scomp t ((hasDerivAt_id t).neg)
  have hηD (t : ℝ) (ht : 0 ≤ t) : HasDerivAt η (-g (η t)) t := by
    rw [(hGerm (η t) (subset_closure (hη t ht).1)).self_of_nhds]
    exact (hη t ht).2
  have hDist := dist_le_of_trajectories_ODE (a := 0) (b := T) (v := fun _ ↦ -g) (fun _ ↦ hLip.neg)
    (fun t _ ↦ (hD t).continuousAt.continuousWithinAt) (fun t _ ↦ (hD t).hasDerivWithinAt)
    (fun t ht ↦ (hηD t ht.1).continuousAt.continuousWithinAt) (fun t ht ↦ (hηD t ht.1).hasDerivWithinAt)
    (δ := 0) (by simp [Ψ, hZero, hη0]) T ⟨hT, le_rfl⟩
  have he : Ψ T = η T := dist_le_zero.mp (by simpa only [zero_mul] using hDist)
  rw [show Φ x (-T) = Ψ T from rfl, he]
  exact (hη T hT).1

/-- The extension retaining the physical germ on the closed cap is a
special case of the compact germ construction. -/
theorem exists_smooth_cap_flow_of_trapped_paths
    {B : Plane → Plane} {V A : Set Plane} (hV : IsOpen V) (hA : IsCompact (closure A))
    (hAn : A.Nonempty) (hAV : closure A ⊆ V) (hB : ContDiffOn ℝ ∞ B V)
    (hPaths : ∀ x ∈ A, ∃ η : ℝ → Plane, η 0 = x ∧
      ∀ t ≥ 0, η t ∈ A ∧ HasDerivAt η (-B (η t)) t) :
    Nonempty (SmoothCapFlow B A) := by
  obtain ⟨F,_⟩ := exists_smooth_cap_flow_with_compact_germ hV hA hAn Subset.rfl hAV hB hPaths
  exact ⟨F⟩

/-- The geometric cap has an actual smooth-label flow with the physical germ along the
closed cap. The previously constructed backward paths provide the trapping premise. -/
theorem exists_smooth_flow_of_bounded_level_cap
    {U : Scalar} {B : Plane → Plane} {L c zₗ zᵣ δ : ℝ} {p₀ x₀ : Plane}
    (hB : ContDiffOn ℝ ∞ B {p : Plane | 0 < p.1})
    (hOut : ∀ p : Plane, 0 < p.1 → diskRadiusSq p = L ^ 2 →
      0 < fderiv ℝ diskRadiusSq p (B p))
    (hq : ∀ p ∈ areaHalfDiskInterior L, DifferentiableAt ℝ (angularMomentumSq U) p)
    (hTransport : ∀ p ∈ areaHalfDiskInterior L,
      fderiv ℝ (angularMomentumSq U) p (B p) = 0)
    (hδ : 0 < δ)
    (hJclosed : IsClosed (connectedComponentIn (diskLevel U L c) p₀ ∪ curvedBoundary L '' uIcc zₗ zᵣ))
    (hJ : connectedComponentIn (diskLevel U L c) p₀ ∪ curvedBoundary L '' uIcc zₗ zᵣ ⊆
      areaHalfDisk L ∩ {p | δ ≤ p.1})
    (hx₀ : x₀ ∉ connectedComponentIn (diskLevel U L c) p₀ ∪ curvedBoundary L '' uIcc zₗ zᵣ)
    (hBound : Bornology.IsBounded (connectedComponentIn
      (connectedComponentIn (diskLevel U L c) p₀ ∪ curvedBoundary L '' uIcc zₗ zᵣ)ᶜ x₀)) :
    let J := connectedComponentIn (diskLevel U L c) p₀ ∪ curvedBoundary L '' uIcc zₗ zᵣ
    let A := connectedComponentIn Jᶜ x₀
    Nonempty (SmoothCapFlow B A) := by
  let J := connectedComponentIn (diskLevel U L c) p₀ ∪ curvedBoundary L '' uIcc zₗ zᵣ
  let A := connectedComponentIn Jᶜ x₀
  obtain ⟨_, hAn, _, hClosure, _⟩ := bounded_component_confined_by_trace hJclosed hδ hJ hx₀ hBound
  have hCompact : IsCompact (closure A) :=
    (halfDisk_isCompact L).of_isClosed_subset isClosed_closure (fun _ hx ↦ (hClosure hx).1)
  have hAxis : closure A ⊆ {p : Plane | 0 < p.1} := fun _ hx ↦ hδ.trans_le (hClosure hx).2
  obtain ⟨Ψ, hZero, _, hStay⟩ := exists_global_backward_flow_in_bounded_component
    (hB.of_le (by norm_num)) hOut hq hTransport hδ hJclosed hJ hx₀ hBound
  exact exists_smooth_cap_flow_of_trapped_paths (isOpen_lt continuous_const continuous_fst)
    hCompact hAn hAxis hB (fun x hx ↦ ⟨Ψ x, hZero x, hStay x hx⟩)

/-- The actual spatial Jacobian contracts by `exp(-3t/2)` on the backward-invariant cap. -/
theorem SmoothCapFlow.backward_determinant
    {B : Plane → Plane} {A : Set Plane} (F : SmoothCapFlow B A)
    (hDiv : ∀ x ∈ A, Flow.divergence (fderiv ℝ B x) = 3 / 2) {x : Plane} (hx : x ∈ A)
    {T : ℝ} (hT : 0 ≤ T) :
    (spatialDerivative F.flow (-T) x).det = Real.exp (-(3 / 2 : ℝ) * T) := by
  let Ψ := fun x t ↦ F.flow x (-t)
  let g := -F.field
  have h0 (x : Plane) : Ψ x 0 = x := by simp [Ψ, F.at_zero]
  have hODE (x : Plane) (t : ℝ) : HasDerivAt (Ψ x) (g (Ψ x t)) t := by
    simpa only [Ψ, g, Pi.neg_apply, Function.comp_apply, id_eq, neg_smul, one_smul] using
      (F.ode x (-t)).scomp t ((hasDerivAt_id t).neg)
  have hAdd (x : Plane) (t s : ℝ) : Ψ x (t + s) = Ψ (Ψ x t) s := by
    simpa only [Ψ, neg_add] using F.add_time x (-t) (-s)
  have hRev (t : ℝ) (ht : t ∈ Icc 0 T) : Flow.divergence (fderiv ℝ g (Ψ x t)) = -(3 / 2 : ℝ) := by
    have hs := F.backward x hx t ht.1
    have hEq : fderiv ℝ F.field (Ψ x t) = fderiv ℝ B (Ψ x t) :=
      (F.germ (Ψ x t) (subset_closure hs)).fderiv_eq
    change Flow.divergence (fderiv ℝ (-F.field) (Ψ x t)) = -(3 / 2 : ℝ)
    rw [fderiv_neg, hEq]
    rw [show Flow.divergence (-(fderiv ℝ B (Ψ x t))) = -Flow.divergence (fderiv ℝ B (Ψ x t)) by
      simp only [Flow.divergence, ContinuousLinearMap.neg_apply, Prod.fst_neg, Prod.snd_neg, neg_add]]
    rw [hDiv _ hs]
  exact actual_spatial_determinant_of_constant_divergence F.smooth.neg F.lipschitz.neg h0 hODE hAdd hT hRev

/-- Exact area contraction for every measurable set in the physical cap. -/
theorem SmoothCapFlow.backward_volume
    {B : Plane → Plane} {A G : Set Plane} (F : SmoothCapFlow B A)
    (hDiv : ∀ x ∈ A, Flow.divergence (fderiv ℝ B x) = 3 / 2)
    (hG : MeasurableSet G) (hGA : G ⊆ A) {T : ℝ} (hT : 0 ≤ T) :
    volume ((fun x ↦ F.flow x (-T)) '' G) = ENNReal.ofReal (Real.exp (-(3 / 2 : ℝ) * T)) * volume G := by
  have hI : Function.Injective (fun x ↦ F.flow x (-T)) := by
    intro x y he
    have hh := congrArg (fun z ↦ F.flow z T) he
    change F.flow (F.flow x (-T)) T = F.flow (F.flow y (-T)) T at hh
    rwa [← F.add_time, ← F.add_time, neg_add_cancel, F.at_zero, F.at_zero] at hh
  have hC := actual_spatial_time_map_contDiff F.smooth F.lipschitz F.at_zero F.ode (-T)
  have hJ (x : Plane) : HasFDerivAt (fun y ↦ F.flow y (-T)) (spatialDerivative F.flow (-T) x) x :=
    (hC.differentiable one_ne_zero x).hasFDerivAt
  have he : 3 * (-T) / 2 = -(3 / 2 : ℝ) * T := by ring
  rw [← he]
  exact area_image hG hI.injOn (fun x _ ↦ (hJ x).hasFDerivWithinAt) (fun x hx ↦ by
    rw [he]
    exact F.backward_determinant hDiv (hGA hx) hT)

/-- For the actual differentiable cap flow, almost every point of a finite-area measurable
subregion escapes it in forward time. No separate contraction premise is needed. -/
theorem SmoothCapFlow.forward_trapped_null
    {B : Plane → Plane} {A G : Set Plane} (F : SmoothCapFlow B A)
    (hDiv : ∀ x ∈ A, Flow.divergence (fderiv ℝ B x) = 3 / 2)
    (hG : MeasurableSet G) (hGA : G ⊆ A) (hFinite : volume G ≠ ⊤) :
    volume (G ∩ {x | ∀ t ≥ 0, F.flow x t ∈ G}) = 0 := by
  let r := ENNReal.ofReal (Real.exp (-(3 / 2 : ℝ)))
  have hR : r < 1 := ENNReal.ofReal_lt_one.mpr (Real.exp_lt_one_iff.mpr (by norm_num))
  let forward := fun (n : ℕ) x ↦ F.flow x (n : ℝ)
  let backward := fun (n : ℕ) x ↦ F.flow x (-(n : ℝ))
  have hInv (n : ℕ) : Function.LeftInverse (backward n) (forward n) := by
    intro x
    change F.flow (F.flow x (n : ℝ)) (-(n : ℝ)) = x
    rw [← F.add_time, add_neg_cancel, F.at_zero]
  have hScale (n : ℕ) : volume (backward n '' G) ≤ r ^ n * volume G := by
    have hh : volume (backward n '' G) = ENNReal.ofReal (Real.exp (-(3 / 2 : ℝ) * (n : ℝ))) * volume G :=
      F.backward_volume hDiv hG hGA (Nat.cast_nonneg n)
    rw [hh]
    have hPow : ENNReal.ofReal (Real.exp (-(3 / 2 : ℝ) * (n : ℝ))) = r ^ n := by
      rw [mul_comm, Real.exp_nat_mul, ENNReal.ofReal_pow (Real.exp_pos _).le]
    rw [hPow]
  apply measure_mono_null _ (Geometry.measure_forward_trapped_eq_zero volume G forward backward hR hFinite hInv hScale)
  intro x hx n
  exact hx.2 (n : ℝ) (Nat.cast_nonneg n)

/-- The actual backward sweep is differentiable jointly in connector and travel time. -/
theorem SmoothCapFlow.connector_sweep_differentiableAt
    {B : Plane → Plane} {A : Set Plane} (F : SmoothCapFlow B A)
    {σ : ℝ → Plane} {v : Plane} {p : Plane} (hσ : HasDerivAt σ v p.1) :
    DifferentiableAt ℝ (fun q : Plane ↦ F.flow (σ q.1) (-q.2)) p := by
  let q := fun q : Plane ↦ (σ q.1, -q.2)
  have hF := (actual_joint_flow_derivative F.smooth F.lipschitz F.bounded F.at_zero F.ode F.add_time
    (σ p.1) (-p.2)).differentiableAt
  have hfst : DifferentiableAt ℝ (fun z : Plane ↦ z.1) p := differentiableAt_fst
  have hsnd : DifferentiableAt ℝ (fun z : Plane ↦ z.2) p := differentiableAt_snd
  have hq : DifferentiableAt ℝ q p := (hσ.differentiableAt.comp p hfst).prodMk hsnd.neg
  exact hF.comp p hq

/-- The characteristic-sweep substitute for Green on the selected small region, using the
actual differentiable physical cap flow. The remaining premises concern its boundary and
its short connector. -/
theorem SmoothCapFlow.area_le_of_short_connector
    {B : Plane → Plane} {A G : Set Plane} (F : SmoothCapFlow B A)
    (hDiv : ∀ x ∈ A, Flow.divergence (fderiv ℝ B x) = 3 / 2)
    (hG : IsOpen G) (hGA : G ⊆ A) (hFinite : volume G ≠ ⊤)
    {σ σ' : ℝ → Plane} {speed length : ℝ}
    (hσA : MapsTo σ (Icc 0 1) A)
    (hOther : ∀ y ∈ frontier G, y ∉ σ '' Icc 0 1 →
      ∃ ε > 0, ∀ s ∈ Icc 0 ε, F.flow y (-s) ∉ G)
    (hSpeed : 0 ≤ speed) (hLength : 0 ≤ length)
    (hσ : ∀ a ∈ Icc 0 1, HasDerivAt σ (σ' a) a)
    (hB : ∀ a ∈ Icc 0 1, ‖B (σ a)‖ ≤ speed)
    (hσ' : ∀ a ∈ Icc 0 1, ‖σ' a‖ ≤ length) :
    volume G ≤ ENNReal.ofReal ((4 / 3 : ℝ) * length * speed) := by
  let D := fderiv ℝ (fun p : Plane ↦ F.flow (σ p.1) (-p.2))
  let P := fun p : Plane ↦ spatialDerivative F.flow (-p.2) (σ p.1)
  apply ConnectorSweep.area_le_of_escaping_through_short_connector (Φ := F.flow) (B := F.field)
    (D := D) (A := P) hG F.at_zero F.add_time F.ode hOther
    (F.forward_trapped_null hDiv hG.measurableSet hGA hFinite) hSpeed hLength hσ _ hσ' _ _ _
  · intro a ha
    rw [(F.germ (σ a) (subset_closure (hσA ha))).self_of_nhds]
    exact hB a ha
  · intro p hp
    exact (F.connector_sweep_differentiableAt (hσ _ hp.1)).hasFDerivAt
  · intro p hp
    exact ((actual_spatial_time_map_contDiff F.smooth F.lipschitz F.at_zero F.ode (-p.2)).differentiable
      one_ne_zero (σ p.1)).hasFDerivAt
  · intro p hp
    exact F.backward_determinant hDiv (hσA hp.1) hp.2

/-- The usual signed Liouville factor holds for a physical orbit segment in the cap. -/
theorem SmoothCapFlow.determinant_of_orbit_in_cap
    {B : Plane → Plane} {A : Set Plane} (F : SmoothCapFlow B A)
    (hDiv : ∀ x ∈ A, Flow.divergence (fderiv ℝ B x) = 3 / 2) {x : Plane} {T : ℝ}
    (hOrbit : ∀ t ∈ uIcc 0 T, F.flow x t ∈ A) :
    (spatialDerivative F.flow T x).det = Real.exp (3 * T / 2) := by
  rcases le_or_gt 0 T with hT | hT
  · have hRate (t : ℝ) (ht : t ∈ Icc 0 T) : Flow.divergence (fderiv ℝ F.field (F.flow x t)) = 3 / 2 := by
      have hx := hOrbit t (by rwa [uIcc_of_le hT])
      rw [(F.germ (F.flow x t) (subset_closure hx)).fderiv_eq (𝕜 := ℝ)]
      exact hDiv _ hx
    rw [show 3 * T / 2 = (3 / 2 : ℝ) * T by ring]
    exact actual_spatial_determinant_of_constant_divergence F.smooth F.lipschitz
      F.at_zero F.ode F.add_time hT hRate
  · have hx : x ∈ A := by simpa only [F.at_zero] using hOrbit 0 left_mem_uIcc
    have he := F.backward_determinant hDiv hx (T := -T) (neg_nonneg.mpr hT.le)
    rw [neg_neg, show -(3 / 2 : ℝ) * (-T) = 3 * T / 2 by ring] at he
    exact he

private theorem derivative_eval_in_coordinates (q : Scalar) (p v : Plane) :
    fderiv ℝ q p v = first q p * v.1 + second q p * v.2 := by
  have he : v = v.1 • ((1, 0) : Plane) + v.2 • ((0, 1) : Plane) := by
    apply Prod.ext <;> simp
  conv_lhs => rw [he]
  rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  unfold first second
  ring

/-- The actual off-axis Euler drift has the operator-trace divergence used in the spatial
Liouville equation. -/
theorem physical_area_drift_operator_divergence
    {ψ : Scalar} {p : Plane} (hp : 0 < p.1) (hψ : ContDiffAt ℝ ∞ ψ (physical p)) :
    Flow.divergence (fderiv ℝ (OffAxisChartEquations.physicalAreaDrift ψ) p) = 3 / 2 := by
  have hD := (OffAxisChartEquations.physicalAreaDrift_contDiffAt hp hψ).differentiableAt (by simp)
  have hFirst : DifferentiableAt ℝ (drift₁ ψ) p := hD.fst
  have hSecond : DifferentiableAt ℝ (drift₂ ψ) p := hD.snd
  have he : fderiv ℝ (OffAxisChartEquations.physicalAreaDrift ψ) p =
      (fderiv ℝ (drift₁ ψ) p).prod (fderiv ℝ (drift₂ ψ) p) :=
    (hFirst.hasFDerivAt.prodMk hSecond.hasFDerivAt).fderiv
  rw [he]
  exact area_divergence hp (hψ.of_le (by
    change ((2 : ℕ∞) : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞)
    exact WithTop.coe_le_coe.mpr le_top))

/-- The actual Euler drift and conserved momentum produce the smooth bounded cap flow and
its operator divergence. Only the geometric cap and physical swirl/outward conditions are
inputs. -/
theorem exists_smooth_physical_flow_of_bounded_level_cap
    {U ψ : Scalar} {L c zₗ zᵣ δ : ℝ} {p₀ x₀ : Plane}
    (hψ : ∀ p : Plane, 0 < p.1 → ContDiffAt ℝ ∞ ψ (physical p))
    (hU : ∀ p ∈ areaHalfDiskInterior L, ContDiffAt ℝ 1 U (physical p))
    (hSwirl : ∀ p ∈ areaHalfDiskInterior L, physicalTransport ψ U (physical p) +
      (1 - 2 * second ψ (physical p)) * U (physical p) = 0)
    (hOut : ∀ p : Plane, 0 < p.1 → diskRadiusSq p = L ^ 2 →
      0 < fderiv ℝ diskRadiusSq p (OffAxisChartEquations.physicalAreaDrift ψ p))
    (hδ : 0 < δ)
    (hJclosed : IsClosed (connectedComponentIn (diskLevel U L c) p₀ ∪ curvedBoundary L '' uIcc zₗ zᵣ))
    (hJ : connectedComponentIn (diskLevel U L c) p₀ ∪ curvedBoundary L '' uIcc zₗ zᵣ ⊆
      areaHalfDisk L ∩ {p | δ ≤ p.1})
    (hx₀ : x₀ ∉ connectedComponentIn (diskLevel U L c) p₀ ∪ curvedBoundary L '' uIcc zₗ zᵣ)
    (hBound : Bornology.IsBounded (connectedComponentIn
      (connectedComponentIn (diskLevel U L c) p₀ ∪ curvedBoundary L '' uIcc zₗ zᵣ)ᶜ x₀)) :
    let J := connectedComponentIn (diskLevel U L c) p₀ ∪ curvedBoundary L '' uIcc zₗ zᵣ
    let A := connectedComponentIn Jᶜ x₀
    Nonempty (SmoothCapFlow (OffAxisChartEquations.physicalAreaDrift ψ) A) ∧
      ∀ p ∈ A, Flow.divergence (fderiv ℝ (OffAxisChartEquations.physicalAreaDrift ψ) p) = 3 / 2 := by
  let B := OffAxisChartEquations.physicalAreaDrift ψ
  have hB : ContDiffOn ℝ ∞ B {p : Plane | 0 < p.1} := by
    intro p hp
    exact (OffAxisChartEquations.physicalAreaDrift_contDiffAt hp (hψ p hp)).contDiffWithinAt
  have hq (p : Plane) (hp : p ∈ areaHalfDiskInterior L) : DifferentiableAt ℝ (angularMomentumSq U) p :=
    (angularMomentumSq_contDiffAt_off_axis hp.1 (hU p hp)).differentiableAt one_ne_zero
  have hT (p : Plane) (hp : p ∈ areaHalfDiskInterior L) : fderiv ℝ (angularMomentumSq U) p (B p) = 0 := by
    have ht := angular_momentum_conserved hp.1 ((hU p hp).differentiableAt one_ne_zero)
      ((hψ p hp.1).differentiableAt (by simp)) (hSwirl p hp)
    rw [derivative_eval_in_coordinates]
    change first (angularMomentumSq U) p * drift₁ ψ p + second (angularMomentumSq U) p * drift₂ ψ p = 0
    simpa only [areaTransport, mul_comm] using ht
  have ⟨_, _, hInside, _, _⟩ := bounded_component_confined_by_trace hJclosed hδ hJ hx₀ hBound
  exact ⟨exists_smooth_flow_of_bounded_level_cap hB hOut hq hT hδ hJclosed hJ hx₀ hBound,
    fun p hp ↦ physical_area_drift_operator_divergence (hδ.trans (hInside hp).1) (hψ p (hδ.trans (hInside hp).1))⟩

end
end CriticalEuler.ActualCapTransport

#print axioms CriticalEuler.ActualCapTransport.exists_bounded_smooth_extension_on_compact
#print axioms CriticalEuler.ActualCapTransport.exists_smooth_cap_flow_of_trapped_paths
#print axioms CriticalEuler.ActualCapTransport.exists_smooth_flow_of_bounded_level_cap
#print axioms CriticalEuler.ActualCapTransport.SmoothCapFlow.backward_determinant
#print axioms CriticalEuler.ActualCapTransport.SmoothCapFlow.backward_volume
#print axioms CriticalEuler.ActualCapTransport.SmoothCapFlow.forward_trapped_null
#print axioms CriticalEuler.ActualCapTransport.SmoothCapFlow.connector_sweep_differentiableAt
#print axioms CriticalEuler.ActualCapTransport.SmoothCapFlow.area_le_of_short_connector
#print axioms CriticalEuler.ActualCapTransport.SmoothCapFlow.determinant_of_orbit_in_cap
#print axioms CriticalEuler.ActualCapTransport.physical_area_drift_operator_divergence
#print axioms CriticalEuler.ActualCapTransport.exists_smooth_physical_flow_of_bounded_level_cap
