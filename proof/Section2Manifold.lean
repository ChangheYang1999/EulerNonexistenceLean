import Section2Global
import ActualCapRootPatch
import CompactIntervalPatches
import StationaryIntervalEndpoints
import StationaryIntervalFamily
import ActualHalfDiskVacuum

/-!
# Section 2 Manifold Contradiction (`prop5_from_prop11`)

Formal verification of Section 2.4–2.5 (`lem:disk` / Proposition 5 assuming Proposition 11 `prop:local-min`):
- `Prop11LocalMinStatement`: local smooth embedded open interval at every interior minimizer `e ∈ M ∩ A`
- `lyapunov_const_on_stationary_arc`: constancy of `H` along any `C¹` stationary arc in `D`
- `minimizing_set_ambient_charts`: construction of `AmbientIntervalChart M` at all points of `M` (two-sided in `A`, one-sided at `E.foot`)
- `prop5_from_prop11`: `Prop11LocalMinStatement → HalfDiskNonexistence`
-/

open Filter Set Function MeasureTheory Metric Topology
open scoped ContDiff NNReal Interval

namespace CurrentEuler.Section2

open CriticalEuler
open CriticalEuler.HalfDiskFlux
open CriticalEuler.CapLevels
open CriticalEuler.OffAxisChartEquations
open CriticalEuler.ActualEulerCap
open CriticalEuler.ActualCapTransport
open CriticalEuler.ActualCapRootPatch
open CriticalEuler.CompactIntervalPatches
open CriticalEuler.StationaryIntervalEndpoints
open CriticalEuler.ActualHalfDiskVacuum
open CriticalEuler.WindingConfinement (parabolicStrip)

noncomputable section

/-- Proposition 11 (`prop:local-min`) as a clean conditional hypothesis: for every minimizer
`e ∈ M ∩ E.domain`, `{G = 0}` near `e` is a `C¹` embedded open interval contained in `E.domain`. -/
def Prop11LocalMinStatement : Prop :=
  ∀ (U Ω Ψ : Scalar) (L : ℝ),
    0 < L → SmoothAxisRegular U → SmoothAxisRegular Ω → SmoothAxisRegular Ψ →
    CriticalEquationsOn U Ω Ψ {p | 0 < p.1 ∧ radiusSquared p < L ^ 2} →
    StrictlyOutward Ψ L →
    ∀ (_F : HalfDiskFlow Ψ L) (E : EulerCap U Ψ L) (H : Plane → ℝ),
      ContDiffOn ℝ 1 H (areaHalfDiskInterior L) →
      (∀ x ∈ areaHalfDiskInterior L,
        fderiv ℝ H x (physicalAreaDrift Ψ x) = sqNorm (physicalAreaDrift Ψ x)) →
      (∀ x ∈ areaHalfDiskInterior L,
        physicalAreaDrift Ψ x = 0 → fderiv ℝ H x = 0) →
      ∀ (m : ℝ), (∀ x ∈ nonisolatedSet Ψ L ∩ closure E.domain, m ≤ H x) →
      ∀ (e : Plane) (he : e ∈ {x ∈ nonisolatedSet Ψ L ∩ closure E.domain | H x = m} ∩ E.domain),
        ∃ (d : ℝ) (J : AmbientIntervalChart {p | physicalAreaDrift Ψ p = 0} ⟨e, he.1.1.1.2.1⟩),
          0 < d ∧ J.window ⊆ E.domain ∧ J.coord = Ioo (-d) d ∧ J.curve 0 = e

/-- Lemma (`Step 1` of Proposition 5): `H` is constant along any `C¹` stationary arc in
`D = areaHalfDiskInterior L`. -/
theorem lyapunov_const_on_stationary_arc {Ψ : Scalar} {L : ℝ} {H : Plane → ℝ}
    (hH : ContDiffOn ℝ 1 H (areaHalfDiskInterior L))
    (hStatZero : ∀ x ∈ areaHalfDiskInterior L, physicalAreaDrift Ψ x = 0 → fderiv ℝ H x = 0)
    {I : Set ℝ} (hIConv : Convex ℝ I) {γ : ℝ → Plane}
    (hγ : ∀ t ∈ I, γ t ∈ areaHalfDiskInterior L ∧ physicalAreaDrift Ψ (γ t) = 0 ∧ ContDiffAt ℝ 1 γ t) :
    ∀ s ∈ I, ∀ t ∈ I, H (γ s) = H (γ t) := by
  intro s hs t ht
  have hDOpen : IsOpen (areaHalfDiskInterior L) := ActualHalfDiskEnergy.interior_open L
  have hSub : uIcc s t ⊆ I := hIConv.ordConnected.uIcc_subset hs ht
  have hDeriv : ∀ u ∈ uIcc s t, HasDerivAt (H ∘ γ) 0 u := by
    intro u hu
    obtain ⟨huD, huG, huCD⟩ := hγ u (hSub hu)
    have hHD : HasFDerivAt H (fderiv ℝ H (γ u)) (γ u) :=
      ((hH.differentiableOn (by simp)).differentiableAt (hDOpen.mem_nhds huD)).hasFDerivAt
    have hγD : HasDerivAt γ (deriv γ u) u :=
      (huCD.differentiableAt (by simp)).hasDerivAt
    have hComp := hHD.comp_hasDerivAt u hγD
    rw [hStatZero (γ u) huD huG, ContinuousLinearMap.zero_apply] at hComp
    exact hComp
  have hIntEq := intervalIntegral.integral_eq_sub_of_hasDerivAt hDeriv
    (intervalIntegrable_const (μ := volume) (c := (0 : ℝ)))
  rw [intervalIntegral.integral_zero] at hIntEq
  exact (sub_eq_zero.mp hIntEq.symm).symm

private lemma connectedComponentIn_eq_image_connectedComponent {M : Set Plane} (r : ↥M) :
    Subtype.val '' connectedComponent r = connectedComponentIn M r.1 := by
  ext y
  constructor
  · rintro ⟨⟨y, hyM⟩, hyComp, rfl⟩
    have hImgPre : IsPreconnected (Subtype.val '' connectedComponent r) :=
      isPreconnected_connectedComponent.image Subtype.val continuous_subtype_val.continuousOn
    have hImgSub : Subtype.val '' connectedComponent r ⊆ M := by
      rintro _ ⟨⟨z, hzM⟩, _, rfl⟩
      exact hzM
    have hMem : r.1 ∈ Subtype.val '' connectedComponent r := ⟨r, mem_connectedComponent, rfl⟩
    exact hImgPre.subset_connectedComponentIn hMem hImgSub ⟨⟨y, hyM⟩, hyComp, rfl⟩
  · intro hy
    have hyM : y ∈ M := connectedComponentIn_subset M r.1 hy
    have hPre : IsPreconnected (Subtype.val ⁻¹' connectedComponentIn M r.1 : Set ↥M) :=
      (Topology.IsInducing.subtypeVal.isPreconnected_image.mp <| by
        rw [Set.image_preimage_eq_iff.mpr (by rintro z hz; exact ⟨⟨z, connectedComponentIn_subset M r.1 hz⟩, rfl⟩)]
        exact isPreconnected_connectedComponentIn)
    have hrMem : r ∈ (Subtype.val ⁻¹' connectedComponentIn M r.1 : Set ↥M) :=
      mem_connectedComponentIn r.2
    have hSub : (Subtype.val ⁻¹' connectedComponentIn M r.1 : Set ↥M) ⊆ connectedComponent r :=
      hPre.subset_connectedComponent hrMem
    exact ⟨⟨y, hyM⟩, hSub hy, rfl⟩

/-- Lemma (`Step 2` of Proposition 5): Every point of the minimizing set `M` admits an
`AmbientIntervalChart M`, with two-sided open interval `Ioo (-d) d` on `M ∩ E.domain` and a
one-sided half-interval chart at `E.foot` when `E.foot ∈ M`. -/
theorem minimizing_set_ambient_charts (hProp11 : Prop11LocalMinStatement)
    {U Ω Ψ : Scalar} {L : ℝ} (hL : 0 < L)
    (hU : SmoothAxisRegular U) (hΩ : SmoothAxisRegular Ω) (hΨ : SmoothAxisRegular Ψ)
    (hEq : CriticalEquationsOn U Ω Ψ {p | 0 < p.1 ∧ radiusSquared p < L ^ 2})
    (hOut : StrictlyOutward Ψ L) (F : HalfDiskFlow Ψ L) (E : EulerCap U Ψ L)
    {H : Plane → ℝ} (hH : ContDiffOn ℝ 1 H (areaHalfDiskInterior L))
    (hLyap : ∀ x ∈ areaHalfDiskInterior L,
      fderiv ℝ H x (physicalAreaDrift Ψ x) = sqNorm (physicalAreaDrift Ψ x))
    (hStatZero : ∀ x ∈ areaHalfDiskInterior L,
      physicalAreaDrift Ψ x = 0 → fderiv ℝ H x = 0)
    {m : ℝ} (hm : ∀ x ∈ nonisolatedSet Ψ L ∩ closure E.domain, m ≤ H x) :
    let K := nonisolatedSet Ψ L
    let M := {x ∈ K ∩ closure E.domain | H x = m}
    (∀ x : ↥M, x.1 ∈ E.domain →
      ∃ (d : ℝ) (J : AmbientIntervalChart M x), 0 < d ∧ J.coord = Ioo (-d) d ∧ J.curve 0 = x.1) ∧
    (∀ x : ↥M, Nonempty (AmbientIntervalChart M x)) := by
  intro K M
  let D := areaHalfDiskInterior L
  let G := physicalAreaDrift Ψ
  have hMinData := lemma10_lyapunov_min_set hΨ E hH.continuousOn
  have hKCSubD : K ∩ closure E.domain ⊆ D := hMinData.1
  have hInterFr : K ∩ frontier E.domain = {E.foot} := hMinData.2.2.2.1
  have hInterior : ∀ x : ↥M, x.1 ∈ E.domain →
      ∃ (d : ℝ) (J : AmbientIntervalChart M x), 0 < d ∧ J.coord = Ioo (-d) d ∧ J.curve 0 = x.1 := by
    intro x hxE
    obtain ⟨d, J, hd, hWinSub, hCoord, hCurve0⟩ :=
      hProp11 U Ω Ψ L hL hU hΩ hΨ hEq hOut F E H hH hLyap hStatZero m hm x.1 ⟨x.2, hxE⟩
    have hSub : J.curve '' J.coord ⊆ M ∩ J.window := by
      rintro y ⟨t, ht, rfl⟩
      have hyStat : G (J.curve t) = 0 ∧ J.curve t ∈ J.window := by
        have hMem : J.curve t ∈ J.curve '' J.coord := ⟨t, ht, rfl⟩
        rw [J.trace_eq] at hMem
        exact hMem
      have hyD : J.curve t ∈ D := E.domain_interior (hWinSub hyStat.2)
      have hyNoniso : NonisolatedStationary G (J.curve t) := by
        refine ⟨hyStat.1, Metric.mem_closure_iff.mpr fun r hr => ?_⟩
        rw [hCoord] at ht
        have hCont : ContinuousAt J.curve t := (J.smooth t (hCoord ▸ ht)).continuousAt
        obtain ⟨δ, hδPos, hδBall⟩ := Metric.continuousAt_iff.mp hCont r hr
        let δ' : ℝ := min (δ / 2) (min (t - (-d)) (d - t) / 2)
        have hδ'Pos : 0 < δ' := by
          have h1 : 0 < t - (-d) := by linarith [ht.1]
          have h2 : 0 < d - t := by linarith [ht.2]
          positivity
        let t' : ℝ := t + δ'
        have ht'Ioo : t' ∈ Ioo (-d) d := by
          have h1 : 0 < t - (-d) := by linarith [ht.1]
          have h2 : 0 < d - t := by linarith [ht.2]
          refine ⟨by linarith [ht.1, hδ'Pos], ?_⟩
          have hBound : δ' ≤ (d - t) / 2 :=
            (min_le_right _ _).trans (div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num))
          dsimp [t']
          linarith [ht.2]
        have ht'Coord : t' ∈ J.coord := hCoord ▸ ht'Ioo
        have hDistT : dist t' t < δ := by
          dsimp [t']
          rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos hδ'Pos]
          exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδPos)
        have hNe : J.curve t' ≠ J.curve t := by
          intro hEqC
          have hInj := J.embedded.injective
          have hSubEq : (⟨t', ht'Coord⟩ : ↥J.coord) = ⟨t, hCoord ▸ ht⟩ := hInj hEqC
          have : t' = t := congrArg Subtype.val hSubEq
          dsimp [t'] at this
          linarith
        have hy'Mem : J.curve t' ∈ {p | G p = 0} ∩ J.window := by
          rw [← J.trace_eq]
          exact ⟨t', ht'Coord, rfl⟩
        exact ⟨J.curve t', ⟨hy'Mem.1, hNe⟩, by simpa [dist_comm] using hδBall hDistT⟩
      have hyH : H (J.curve t) = m := by
        have h0Coord : (0 : ℝ) ∈ J.coord := hCoord ▸ ⟨neg_lt_zero.mpr hd, hd⟩
        have hConst := lyapunov_const_on_stationary_arc hH hStatZero J.coord_convex
          (fun u hu => by
            have huMem : J.curve u ∈ {p | G p = 0} ∩ J.window := J.trace_eq ▸ ⟨u, hu, rfl⟩
            exact ⟨E.domain_interior (hWinSub huMem.2), huMem.1, J.smooth u hu⟩)
          t ht 0 h0Coord
        rw [hConst, hCurve0]
        exact x.2.2
      exact ⟨⟨⟨⟨hyD, hyNoniso⟩, subset_closure (hWinSub hyStat.2)⟩, hyH⟩, hyStat.2⟩
    have hSup : M ∩ J.window ⊆ J.curve '' J.coord := by
      rw [J.trace_eq]
      exact fun y hy => ⟨hy.1.1.1.2.1, hy.2⟩
    exact ⟨d, ⟨J.coord, J.window, J.curve, J.window_open, J.center_in_window,
      J.coord_convex, J.coord_nontrivial, J.embedded, subset_antisymm hSub hSup,
      J.smooth, J.regular⟩, hd, hCoord, hCurve0⟩
  refine ⟨hInterior, fun x => ?_⟩
  by_cases hxE : x.1 ∈ E.domain
  · obtain ⟨_, J, _, _, _⟩ := hInterior x hxE
    exact ⟨J⟩
  · -- Boundary point `x.1 = E.foot`
    have hxFr : x.1 ∈ frontier E.domain := by
      have hxCl : x.1 ∈ closure E.domain := x.2.1.2
      rw [closure_eq_interior_union_frontier, E.open_domain.interior_eq] at hxCl
      exact hxCl.resolve_left hxE
    have hxFoot : x.1 = E.foot := by
      have hMem : x.1 ∈ K ∩ frontier E.domain := ⟨x.2.1.1, hxFr⟩
      rw [hInterFr] at hMem
      exact hMem
    obtain ⟨hFootBase, J_base, ε, hεPos, hCoordBase, hCurveBase0⟩ :=
      actual_euler_cap_root_stationary_patch hU.1 E
    let M_base : Set Plane := closure (E.domain ∩ {p | StationaryArcAt G p})
    -- Extract an open neighborhood `O'` of `E.foot` where `ContDiffAt ℝ 1 e.symm (e y)` holds
    obtain ⟨e, O, hOOpen, hFootO, hOSub, _, heFoot, heSymm, heStat⟩ := E.foot_chart
    have heSymm1 : ContDiffAt ℝ 1 (e.symm : Plane → Plane) (E.level, 0) :=
      heSymm.of_le (by decide)
    have hEvCD : ∀ᶠ z in 𝓝 (E.level, 0), ContDiffAt ℝ 1 (e.symm : Plane → Plane) z :=
      heSymm1.eventually (by norm_num)
    have heContO : ContinuousAt e E.foot := (e.continuousAt (hOSub hFootO).2)
    have hEvPre : ∀ᶠ y in 𝓝 E.foot, y ∈ O ∧ ContDiffAt ℝ 1 (e.symm : Plane → Plane) (e y) :=
      (show ∀ᶠ y in 𝓝 E.foot, y ∈ O from hOOpen.mem_nhds hFootO).and
        (heContO.eventually (by simpa [heFoot] using hEvCD))
    obtain ⟨O', hO'Spec, hO'Open, hO'Mem⟩ := _root_.eventually_nhds_iff.mp hEvPre
    -- Shrink `J_base` into `W' := J_base.window ∩ O'`
    let W' : Set Plane := J_base.window ∩ O'
    have hW'Open : IsOpen W' := J_base.window_open.inter hO'Open
    have hFootW' : E.foot ∈ W' := ⟨J_base.center_in_window, hO'Mem⟩
    have h0Coord : (0 : ℝ) ∈ J_base.coord := by rw [hCoordBase]; exact ⟨le_rfl, hεPos⟩
    have hCont0 : ContinuousAt J_base.curve 0 := (J_base.smooth 0 h0Coord).continuousAt
    obtain ⟨r, hrPos, hrW'⟩ := Metric.isOpen_iff.mp hW'Open E.foot hFootW'
    obtain ⟨δ, hδPos, hδW'⟩ := Metric.continuousAt_iff.mp hCont0 r hrPos
    -- Use `ε' := min ε (δ / 2)`
    let ε' : ℝ := min ε (δ / 2)
    have hε'Pos : 0 < ε' := lt_min hεPos (half_pos hδPos)
    have hSubIco : Ico (0 : ℝ) ε' ⊆ J_base.coord := by
      rw [hCoordBase]
      exact Ico_subset_Ico_right (min_le_left _ _)
    have hCurveInW' : ∀ t ∈ Ico (0 : ℝ) ε', J_base.curve t ∈ W' := by
      intro t ht
      apply hrW'
      rw [Metric.mem_ball]
      have hDistLt : dist (J_base.curve t) (J_base.curve 0) < r := by
        apply hδW'
        rw [Real.dist_eq, sub_zero, abs_of_nonneg ht.1]
        exact lt_of_lt_of_le ht.2 ((min_le_right _ _).trans (half_lt_self hδPos).le)
      rwa [hCurveBase0] at hDistLt
    -- Openness of `J_base.curve '' Ico 0 ε'` inside `M_base ∩ J_base.window`
    let S_sub : Set ↥J_base.coord := Subtype.val ⁻¹' Ico (0 : ℝ) ε'
    have hSOpen : IsOpen S_sub := by
      have hEqS : S_sub = Subtype.val ⁻¹' Iio ε' := by
        ext ⟨t, ht⟩
        rw [hCoordBase] at ht
        simp [S_sub, ht.1]
      rw [hEqS]
      exact isOpen_Iio.preimage continuous_subtype_val
    have hOpenRange : IsOpen (Subtype.val ⁻¹' (J_base.curve '' Ico (0 : ℝ) ε') :
        Set ↥(M_base ∩ J_base.window)) := by
      let hsRange : ∀ t : ↥J_base.coord, J_base.curve t.1 ∈ M_base ∩ J_base.window := fun t => by
        rw [← J_base.trace_eq]
        exact ⟨t.1, t.2, rfl⟩
      let eHomeo : ↥J_base.coord ≃ₜ ↥(M_base ∩ J_base.window) :=
        (J_base.embedded.codRestrict (M_base ∩ J_base.window) hsRange).toHomeomorphOfSurjective (by
          rintro ⟨y, hy⟩
          rw [← J_base.trace_eq] at hy
          obtain ⟨t, ht, rfl⟩ := hy
          exact ⟨⟨t, ht⟩, rfl⟩)
      have hImg : (Subtype.val ⁻¹' (J_base.curve '' Ico (0 : ℝ) ε') :
          Set ↥(M_base ∩ J_base.window)) = eHomeo '' S_sub := by
        ext ⟨y, hy⟩
        constructor
        · rintro ⟨t, ht, hEq⟩
          refine ⟨⟨t, hSubIco ht⟩, ht, ?_⟩
          apply Subtype.ext
          exact hEq
        · rintro ⟨⟨t, htC⟩, htS, hEqY⟩
          have hEqVal : J_base.curve t = y := congrArg Subtype.val hEqY
          exact ⟨t, htS, hEqVal⟩
      rw [hImg]
      exact eHomeo.isOpenMap S_sub hSOpen
    rw [isOpen_induced_iff] at hOpenRange
    obtain ⟨U_open, hUOpen, hUInter⟩ := hOpenRange
    let V : Set Plane := W' ∩ U_open
    have hVOpen : IsOpen V := hW'Open.inter hUOpen
    have hFootV : E.foot ∈ V := by
      have hInImg : E.foot ∈ J_base.curve '' Ico (0 : ℝ) ε' := ⟨0, ⟨le_rfl, hε'Pos⟩, hCurveBase0⟩
      have hInBase : E.foot ∈ M_base ∩ J_base.window := ⟨hFootBase, J_base.center_in_window⟩
      have hInPre : (⟨E.foot, hInBase⟩ : ↥(M_base ∩ J_base.window)) ∈
          Subtype.val ⁻¹' U_open := by
        rw [hUInter]
        exact hInImg
      exact ⟨hFootW', hInPre⟩
    have hBaseTraceV : M_base ∩ V = J_base.curve '' Ico (0 : ℝ) ε' := by
      ext y
      constructor
      · rintro ⟨hyBase, hyW', hyU⟩
        have hyWin : y ∈ M_base ∩ J_base.window := ⟨hyBase, hyW'.1⟩
        have hPre : (⟨y, hyWin⟩ : ↥(M_base ∩ J_base.window)) ∈ Subtype.val ⁻¹' U_open := hyU
        rw [hUInter] at hPre
        exact hPre
      · rintro ⟨t, ht, rfl⟩
        have hyWin : J_base.curve t ∈ M_base ∩ J_base.window := by
          rw [← J_base.trace_eq]
          exact ⟨t, hSubIco ht, rfl⟩
        have hPre : (⟨J_base.curve t, hyWin⟩ : ↥(M_base ∩ J_base.window)) ∈
            Subtype.val ⁻¹' (J_base.curve '' Ico (0 : ℝ) ε') := ⟨t, ht, rfl⟩
        rw [← hUInter] at hPre
        exact ⟨hyWin.1, hCurveInW' t ht, hPre⟩
    -- Prove `M ∩ V = J_base.curve '' Ico 0 ε'`
    have hMBaseSubKC : M_base ⊆ K ∩ closure E.domain := by
      have hSub : E.domain ∩ {p | StationaryArcAt G p} ⊆ K ∩ closure E.domain := by
        rintro y ⟨hyE, hyArc⟩
        have hyG0 : G y = 0 := by
          obtain ⟨e', O', _, hyO', _, hyZ, _, hStat'⟩ := hyArc
          exact (hStat' y hyO').mpr hyZ
        exact ⟨⟨E.domain_interior hyE, stationaryArcAt_nonisolated hyG0 hyArc⟩, subset_closure hyE⟩
      exact closure_minimal hSub hMinData.2.1.isClosed
    have hGZeroOnMBase : ∀ y ∈ M_base, G y = 0 := by
      intro y hy
      exact (hMBaseSubKC hy).1.2.1
    have hTraceM : J_base.curve '' Ico (0 : ℝ) ε' = M ∩ V := by
      ext y
      constructor
      · rintro ⟨t, ht, rfl⟩
        have hyBaseV : J_base.curve t ∈ M_base ∩ V := by rw [hBaseTraceV]; exact ⟨t, ht, rfl⟩
        have hyKC := hMBaseSubKC hyBaseV.1
        have hyH : H (J_base.curve t) = m := by
          have hConst := lyapunov_const_on_stationary_arc hH hStatZero (convex_Ico 0 ε')
            (fun u hu => by
              have huBase : J_base.curve u ∈ M_base := by
                have hMem : J_base.curve u ∈ J_base.curve '' J_base.coord := ⟨u, hSubIco hu, rfl⟩
                rw [J_base.trace_eq] at hMem
                exact hMem.1
              exact ⟨hKCSubD (hMBaseSubKC huBase), hGZeroOnMBase _ huBase, J_base.smooth u (hSubIco hu)⟩)
            t ht 0 ⟨le_rfl, hε'Pos⟩
          rw [hConst, hCurveBase0, ← hxFoot]
          exact x.2.2
        exact ⟨⟨hyKC, hyH⟩, hyBaseV.2⟩
      · rintro ⟨hyM, hyW', hyU⟩
        have hyO' : y ∈ O' := hyW'.2
        obtain ⟨hyO, hyCD1⟩ := hO'Spec y hyO'
        have hyBase : y ∈ M_base := by
          by_cases hyE : y ∈ E.domain
          · have hyStatAt : StationaryArcAt G y :=
              ⟨e, O, hOOpen, hyO, fun p hp => (hOSub hp).2, (heStat y hyO).mp hyM.1.1.2.1, hyCD1, heStat⟩
            exact subset_closure ⟨hyE, hyStatAt⟩
          · have hyFr : y ∈ frontier E.domain := by
              have hyCl := hyM.1.2
              rw [closure_eq_interior_union_frontier, E.open_domain.interior_eq] at hyCl
              exact hyCl.resolve_left hyE
            have hyEq : y = E.foot := by
              have hMem : y ∈ K ∩ frontier E.domain := ⟨hyM.1.1, hyFr⟩
              rw [hInterFr] at hMem
              exact hMem
            rw [hyEq]
            exact hFootBase
        rw [← hBaseTraceV]
        exact ⟨hyBase, hyW', hyU⟩
    -- Build `AmbientIntervalChart M x` on `Ico 0 ε'`
    have hEmb : Topology.IsEmbedding (fun t : ↥(Ico (0 : ℝ) ε') => J_base.curve t.1) :=
      J_base.embedded.comp (Topology.IsEmbedding.inclusion hSubIco)
    exact ⟨⟨Ico 0 ε', V, J_base.curve, hVOpen, hxFoot.symm ▸ hFootV, convex_Ico 0 ε',
      ⟨0, ⟨le_rfl, hε'Pos⟩, ε' / 2, ⟨(half_pos hε'Pos).le, half_lt_self hε'Pos⟩,
        (half_pos hε'Pos).ne⟩,
      hEmb, hTraceM, fun t ht => J_base.smooth t (hSubIco ht),
      fun t ht => J_base.regular t (hSubIco ht)⟩⟩

/-- Proposition 5 (`lem:disk`) assuming Proposition 11 (`prop:local-min`): critical axisymmetric
swirl vanishes on the entire half-disk `0 ≤ r, r² + z² < L²`. -/
theorem prop5_from_prop11 (hProp11 : Prop11LocalMinStatement) : HalfDiskNonexistence := by
  intro U Ω Ψ hU hΩ hΨ L hL hEq hOut
  have hZeroArea : ∀ q ∈ areaHalfDiskInterior L, U (physical q) = 0 := by
    by_contra hNot
    push Not at hNot
    obtain ⟨p₀, hp₀D, hp₀Ne⟩ := hNot
    have hSwirl : ∀ p ∈ areaHalfDiskInterior L, physicalTransport Ψ U (physical p) +
        (1 - 2 * second Ψ (physical p)) * U (physical p) = 0 :=
      fun p hp => (physical_equations_on_area_interior hEq hp).1
    obtain ⟨F⟩ := exists_halfDisk_backward_flow hL hΨ hOut
    obtain ⟨E⟩ := exists_actual_euler_cap hL hU.1 hΨ.1 hSwirl hOut hp₀D hp₀Ne
    obtain ⟨H, hHC1, hLyap, hStatZero⟩ := lemma9_lyapunov_function hL hΨ F
    obtain ⟨_, _, _, _, m, hm, ⟨xMin, hxMin, hxMinEq⟩, hMCompact⟩ :=
      lemma10_lyapunov_min_set hΨ E hHC1.continuousOn
    let K := nonisolatedSet Ψ L
    let M := {x ∈ K ∩ closure E.domain | H x = m}
    obtain ⟨hIntCharts, hAllCharts⟩ :=
      minimizing_set_ambient_charts hProp11 hL hU hΩ hΨ hEq hOut F E hHC1 hLyap hStatZero hm
    have hMStrip : M ⊆ parabolicStrip E.lower_radius (L ^ 2) :=
      fun _ hx => E.closure_strip hx.1.2
    have hDiv : ∀ y ∈ parabolicStrip E.lower_radius (L ^ 2),
        CriticalEuler.Flow.divergence (fderiv ℝ (physicalAreaDrift Ψ) y) = 3 / 2 :=
      fun y hy => physical_area_drift_operator_divergence (E.positive_lower_radius.trans_le hy.1) hΨ.1.contDiffAt
    have hMStat : ∀ y ∈ M, physicalAreaDrift Ψ y = 0 := fun _ hx => hx.1.1.2.1
    obtain ⟨_, ⟨fam⟩⟩ := exists_finite_embedded_stationary_family E.flow hMCompact hAllCharts
      hMStrip E.flow_germ_strip hDiv hMStat
    let x₀ : ↥M := ⟨xMin, hxMin, hxMinEq⟩
    let c : ConnectedComponents ↥M := ConnectedComponents.mk x₀
    let P := fam.param c
    let rep := fam.representative c
    let γ := P.curve
    let l : ℝ := 0
    let r : ℝ := (P.pieces : ℝ)
    have hlr : l < r := Nat.cast_pos.mpr P.positive
    have hTrace : γ '' Icc l r = connectedComponentIn M rep.1 := by
      dsimp [γ, l, r]
      rw [P.trace]
      exact connectedComponentIn_eq_image_connectedComponent rep
    have hInj : InjOn γ (Icc l r) := fam.embedded c
    have hC : ContinuousOn γ (Icc l r) := P.continuous
    have haMem : γ l ∈ connectedComponentIn M rep.1 := hTrace ▸ ⟨l, left_mem_Icc.mpr hlr.le, rfl⟩
    have hbMem : γ r ∈ connectedComponentIn M rep.1 := hTrace ▸ ⟨r, right_mem_Icc.mpr hlr.le, rfl⟩
    have haM : γ l ∈ M := connectedComponentIn_subset M rep.1 haMem
    have hbM : γ r ∈ M := connectedComponentIn_subset M rep.1 hbMem
    have haComp : connectedComponentIn M (γ l) = connectedComponentIn M rep.1 :=
      (connectedComponentIn_eq haMem).symm
    have hbComp : connectedComponentIn M (γ r) = connectedComponentIn M rep.1 :=
      (connectedComponentIn_eq hbMem).symm
    have haNotE : γ l ∉ E.domain := by
      intro haE
      obtain ⟨d, J, hd, hCoord, hCurve0⟩ := hIntCharts ⟨γ l, haM⟩ haE
      exact interval_endpoint_not_in_full_chart J hd hCoord hCurve0 hlr hC hInj
        (hTrace.trans haComp.symm) (Or.inl rfl)
    have hbNotE : γ r ∉ E.domain := by
      intro hbE
      obtain ⟨d, J, hd, hCoord, hCurve0⟩ := hIntCharts ⟨γ r, hbM⟩ hbE
      exact interval_endpoint_not_in_full_chart J hd hCoord hCurve0 hlr hC hInj
        (hTrace.trans hbComp.symm) (Or.inr rfl)
    have haFr : γ l ∈ frontier E.domain := by
      have hCl := haM.1.2
      rw [closure_eq_interior_union_frontier, E.open_domain.interior_eq] at hCl
      exact hCl.resolve_left haNotE
    have hbFr : γ r ∈ frontier E.domain := by
      have hCl := hbM.1.2
      rw [closure_eq_interior_union_frontier, E.open_domain.interior_eq] at hCl
      exact hCl.resolve_left hbNotE
    have hEqEnd : γ l = γ r := by
      have h1 := E.only_boundary_stationary (γ l) haFr haM.1.1.2.1
      have h2 := E.only_boundary_stationary (γ r) hbFr hbM.1.1.2.1
      exact h1.trans h2.symm
    exact hlr.ne (hInj (left_mem_Icc.mpr hlr.le) (right_mem_Icc.mpr hlr.le) hEqEnd)
  have hZeroPhys : ∀ p : Plane, 0 < p.1 → radiusSquared p < L ^ 2 → U p = 0 := by
    intro p hp1 hp2
    let q : Plane := (p.1 ^ 2 / 2, p.2)
    have hqD : q ∈ areaHalfDiskInterior L := by
      refine ⟨?_, ?_⟩
      · change 0 < p.1 ^ 2 / 2
        positivity
      · change 2 * (p.1 ^ 2 / 2) + p.2 ^ 2 < L ^ 2
        linarith [show radiusSquared p = p.1 ^ 2 + p.2 ^ 2 from rfl]
    have hPhys : physical q = p := by
      ext
      · change Real.sqrt (2 * (p.1 ^ 2 / 2)) = p.1
        rw [show 2 * (p.1 ^ 2 / 2) = p.1 ^ 2 by ring, Real.sqrt_sq hp1.le]
      · rfl
    rw [← hPhys]
    exact hZeroArea q hqD
  intro p hp1 hp2
  refine ⟨?_, actual_vorticity_zero_of_swirl_zero hL hU hΩ hΨ hEq hOut hZeroPhys p hp1 hp2.le⟩
  rcases hp1.eq_or_lt with hp0 | hpPos
  · -- Axis point `p.1 = 0`: pass to the limit along `((n + 1 : ℝ)⁻¹, p.2)`
    have hp2' : p.2 ^ 2 < L ^ 2 := by
      have hR : radiusSquared p = p.1 ^ 2 + p.2 ^ 2 := rfl
      rw [hR, ← hp0] at hp2
      linarith
    have hGap : 0 < L ^ 2 - p.2 ^ 2 := sub_pos.mpr hp2'
    let seq : ℕ → Plane := fun n => (((n : ℝ) + 1)⁻¹, p.2)
    have hSeqLim : Tendsto seq atTop (𝓝 p) := by
      have h1 : Tendsto (fun n : ℕ => ((n : ℝ) + 1)⁻¹) atTop (𝓝 (0 : ℝ)) :=
        tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      have hPair : Tendsto (fun n : ℕ => (((n : ℝ) + 1)⁻¹, p.2)) atTop (𝓝 ((0 : ℝ), p.2)) := by
        simpa only [nhds_prod_eq] using h1.prodMk tendsto_const_nhds
      have hpEq : p = ((0 : ℝ), p.2) := Prod.ext hp0.symm rfl
      rwa [hpEq]
    have hEvZero : ∀ᶠ n in atTop, U (seq n) = 0 := by
      have hInvSmall : ∀ᶠ n : ℕ in atTop, ((n : ℝ) + 1)⁻¹ ^ 2 < L ^ 2 - p.2 ^ 2 := by
        have hLimSq : Tendsto (fun n : ℕ => ((n : ℝ) + 1)⁻¹ ^ 2) atTop (𝓝 (0 : ℝ)) := by
          have h1 : Tendsto (fun n : ℕ => ((n : ℝ) + 1)⁻¹) atTop (𝓝 (0 : ℝ)) :=
            tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
          simpa using h1.pow 2
        exact hLimSq.eventually (gt_mem_nhds hGap)
      filter_upwards [hInvSmall] with n hn
      apply hZeroPhys (seq n)
      · change 0 < ((n : ℝ) + 1)⁻¹
        positivity
      · change ((n : ℝ) + 1)⁻¹ ^ 2 + p.2 ^ 2 < L ^ 2
        linarith
    exact tendsto_nhds_unique (hU.1.continuous.continuousAt.tendsto.comp hSeqLim)
      (tendsto_const_nhds.congr' (hEvZero.mono fun _ h => h.symm))
  · exact hZeroPhys p hpPos hp2

end

end CurrentEuler.Section2
