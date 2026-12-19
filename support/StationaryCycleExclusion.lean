import RotatedWindingJump
import WindingCapExtension

/-! An actual closed stationary trace with one regular visit contradicts positive divergence. -/

open Set Filter Function MeasureTheory
open scoped Topology ENNReal

namespace CriticalEuler.StationaryCycleExclusion

open Flow CapWinding CapGeometry WindingDomain WindingConfinement
open WindingSweep WindingTransversality RotatedWindingJump ActualCapTransport

/-- A regular point visited once by a finite-piece contour supplies a
nonempty winding region in the original physical coordinates. -/
theorem winding_region_nonempty_of_unique_regular_visit
    (J : ClosedPair) {u : ℝ} (hu : u ∈ Ioo J.second.lo J.second.hi)
    (hAway : J.second.path u ∉ J.first.trace)
    (hOnce : ∀ t ∈ Icc J.second.lo J.second.hi, J.second.path t = J.second.path u → t = u)
    (hRegular : J.second.rate u ≠ 0) :
    (windingRegion J).Nonempty := by
  let v := Complex.equivRealProdCLM (J.second.rate u)
  let w : Plane := (-v.2,v.1)
  let D := (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight v +
    (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight w
  let p := Complex.equivRealProdCLM (J.second.path u)
  let e := fun q : Plane => D q + p
  have hD₁ : D xBasis = v := by simp [D,xBasis]
  have hD₂ : D zBasis = w := by simp [D,zBasis]
  have hv : v ≠ 0 := by
    intro hz
    apply hRegular
    apply Complex.equivRealProdCLM.injective
    rw [map_zero]
    exact hz
  have hDet : 0 < D.det := by
    rw [determinant_entries,hD₁,hD₂]
    change 0 < v.1*v.1-(-v.2)*v.2
    by_contra! h
    have h₁ : v.1 = 0 := by nlinarith [sq_nonneg v.1,sq_nonneg v.2]
    have h₂ : v.2 = 0 := by nlinarith [sq_nonneg v.1,sq_nonneg v.2]
    exact hv (Prod.ext h₁ h₂)
  have hDE : HasFDerivAt e D (0,0) := D.hasFDerivAt.add_const p
  have hHit : toComplex (e (0,0)) = J.second.path u := by
    change toComplex (D 0+p) = _
    rw [map_zero,zero_add]
    exact Complex.equivRealProdCLM.symm_apply_apply _
  obtain ⟨ε,hε,hJump⟩ := positive_jump_of_unique_second_visit J e (y := 0) hu hAway hOnce
    hDE hDet (speed := 1) zero_lt_one (by simpa [v] using hD₁) hHit
  let s := ε/2
  have hs : s ∈ Ioo 0 ε := ⟨half_pos hε,half_lt_self hε⟩
  obtain ⟨hL,hR,hJump⟩ := hJump s hs
  by_cases hZero : J.circulation (toComplex (e (0,0-s))) = 0
  · refine ⟨e (0,0+s),hR,?_⟩
    intro he
    rw [he,hZero] at hJump
    exact (lt_irrefl _) hJump
  · exact ⟨e (0,0-s),hL,hZero⟩

/-- If every point of a bounded closed trace is stationary, no genuine
trajectory from the winding region can hit its frontier. Positive
divergence makes that open region null, hence empty. -/
theorem no_stationary_cycle_of_regular_closed_pair
    {B : Plane → Plane} {A : Set Plane} (F : SmoothCapFlow B A)
    (J : ClosedPair) {c d u : ℝ}
    (hTrace : toComplex ⁻¹' J.trace ⊆ parabolicStrip c d)
    (hGerm : ∀ x ∈ parabolicStrip c d, F.field =ᶠ[𝓝 x] B)
    (hDiv : ∀ x ∈ parabolicStrip c d, Flow.divergence (fderiv ℝ B x) = 3 / 2)
    (hStat : ∀ x, toComplex x ∈ J.trace → B x = 0)
    (hu : u ∈ Ioo J.second.lo J.second.hi)
    (hAway : J.second.path u ∉ J.first.trace)
    (hOnce : ∀ t ∈ Icc J.second.lo J.second.hi, J.second.path t = J.second.path u → t = u)
    (hRegular : J.second.rate u ≠ 0) : False := by
  let G := windingRegion J
  have hG : IsOpen G := windingRegion_isOpen J
  have hSub : G ⊆ parabolicStrip c d := windingRegion_subset_parabolicStrip J hTrace
  have hGFinite : volume G ≠ ⊤ :=
    ne_top_of_le_ne_top (parabolicStrip_isCompact c d).measure_ne_top (measure_mono hSub)
  have hDivF (x : Plane) (hx : x ∈ G) : Flow.divergence (fderiv ℝ F.field x) = 3/2 :=
    by
      rw [(hGerm x (hSub hx)).fderiv_eq (𝕜 := ℝ)]
      exact hDiv x (hSub hx)
  have hStay (x : Plane) (hx : x ∈ G) (t : ℝ) (ht : 0 ≤ t) : F.flow x t ∈ G := by
    by_contra hout
    obtain ⟨τ,hτ,hFront,_⟩ := ConnectorSweep.exists_first_exit hG
      (continuous_iff_continuousAt.mpr fun s => (F.ode x s).continuousAt)
      (by rwa [F.at_zero]) ht hout
    let y := F.flow x τ
    have hyT : toComplex y ∈ J.trace := windingRegion_frontier_subset_trace J hFront
    have hY : F.field y = 0 := (hGerm y (hTrace hyT)).eq_of_nhds.trans (hStat y hyT)
    have hFix : F.flow y = fun _ : ℝ => y :=
      EulerNonexistence.ScalarCenterFlow.global_autonomous_unique F.lipschitz (F.ode y)
        (fun s => by rw [hY]; exact hasDerivAt_const s y) (t := 0) (F.at_zero y)
    have he : x = y := by
      calc
        x = F.flow x (τ + -τ) := by rw [add_neg_cancel,F.at_zero]
        _ = F.flow y (-τ) := F.add_time x τ (-τ)
        _ = y := congrFun hFix (-τ)
    exact hx.1 (he.symm ▸ hyT)
  have hNull := forward_trapped_null_in_open_set F.smooth F.lipschitz F.bounded F.at_zero F.ode F.add_time
    hG hGFinite hDivF
  have hEq : G ∩ {x | ∀ t ≥ 0, F.flow x t ∈ G} = G :=
    inter_eq_self_of_subset_left (fun x hx => hStay x hx)
  rw [hEq] at hNull
  exact (hG.measure_pos volume (winding_region_nonempty_of_unique_regular_visit J hu hAway hOnce hRegular)).ne' hNull

end CriticalEuler.StationaryCycleExclusion
