import HalfDiskFlux
import PlanarSard
import RegularLevel

/-! Compact positive regular levels and the curved boundary in the area half-disk. -/

open Set Filter MeasureTheory
open scoped Topology ContDiff

namespace CriticalEuler.CapLevels

open HalfDiskFlux

noncomputable section

def diskRadiusSq (p : Plane) : ℝ := 2 * p.1 + p.2 ^ 2

def curvedBoundary (L : ℝ) (z : ℝ) : Plane := (halfWidth L z, z)

def diskLevel (U : Scalar) (L c : ℝ) : Set Plane :=
  areaHalfDisk L ∩ {p | angularMomentumSq U p = c}

theorem halfDisk_isCompact (L : ℝ) : IsCompact (areaHalfDisk L) := by
  have hR : Continuous diskRadiusSq := by unfold diskRadiusSq; fun_prop
  have hclosed : IsClosed (areaHalfDisk L) :=
    (isClosed_le continuous_const continuous_fst).inter (isClosed_le hR continuous_const)
  have hbox := (isCompact_Icc (a := (0 : ℝ)) (b := L ^ 2 / 2)).prod
    (isCompact_Icc (a := -|L|) (b := |L|))
  refine hbox.of_isClosed_subset hclosed ?_
  intro p hp
  have hs : p.1 ≤ L ^ 2 / 2 := by nlinarith [hp.2, sq_nonneg p.2]
  have hz : p.2 ^ 2 ≤ |L| ^ 2 := by rw [sq_abs]; linarith [hp.2, hp.1]
  exact ⟨⟨hp.1, hs⟩, abs_le_of_sq_le_sq' hz (abs_nonneg _)⟩

theorem diskLevel_isCompact {U : Scalar} {L c : ℝ}
    (hq : ContinuousOn (angularMomentumSq U) (areaHalfDisk L)) :
    IsCompact (diskLevel U L c) := by
  have hc := halfDisk_isCompact L
  exact hc.of_isClosed_subset (hq.preimage_isClosed_of_isClosed hc.isClosed isClosed_singleton)
    inter_subset_left

theorem physical_continuous : Continuous physical := by
  unfold physical radius
  fun_prop

theorem angularMomentumSq_continuousOn {U : Scalar} {L : ℝ}
    (hU : ContinuousOn U (physical '' areaHalfDisk L)) :
    ContinuousOn (angularMomentumSq U) (areaHalfDisk L) := by
  have hA := hU.comp physical_continuous.continuousOn (mapsTo_image physical (areaHalfDisk L))
  unfold angularMomentumSq area
  have hw : Continuous (fun p : Plane ↦ (4 : ℝ) * p.1 ^ 2) :=
    continuous_const.mul (continuous_fst.pow 2)
  exact hw.continuousOn.mul (hA.pow 2)

theorem angularMomentumSq_contDiffAt_off_axis {U : Scalar} {p : Plane}
    {n : WithTop ℕ∞} (hp : 0 < p.1) (hU : ContDiffAt ℝ n U (physical p)) :
    ContDiffAt ℝ n (angularMomentumSq U) p := by
  have hlin : ContDiffAt ℝ n (fun q : Plane ↦ 2 * q.1) p := by fun_prop
  have hroot : ContDiffAt ℝ n Real.sqrt (2 * p.1) := Real.contDiffAt_sqrt (by positivity)
  have hp' : ContDiffAt ℝ n physical p := (hroot.comp p hlin).prodMk (by fun_prop)
  unfold angularMomentumSq area
  exact (by fun_prop : ContDiffAt ℝ n (fun p : Plane ↦ 4 * p.1 ^ 2) p).mul
    ((hU.comp p hp').pow 2)

theorem bounded_area_swirl {U : Scalar} {L : ℝ}
    (hU : ContinuousOn U (physical '' areaHalfDisk L)) :
    ∃ M > 0, ∀ p ∈ areaHalfDisk L, |area U p| ≤ M := by
  have hA := hU.comp physical_continuous.continuousOn (mapsTo_image physical (areaHalfDisk L))
  obtain ⟨k, hk⟩ := (halfDisk_isCompact L).bddAbove_image hA.abs
  exact ⟨max k 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _),
    fun p hp ↦ (hk (mem_image_of_mem _ hp)).trans (le_max_left _ _)⟩

theorem positive_diskLevel_uniformly_off_axis {U : Scalar} {L c : ℝ} (hc : 0 < c)
    (hU : ContinuousOn U (physical '' areaHalfDisk L)) :
    ∃ δ > 0, diskLevel U L c ⊆ {p | δ ≤ p.1} := by
  obtain ⟨M, hM, hbound⟩ := bounded_area_swirl hU
  refine ⟨Real.sqrt c / (2 * M), by positivity, fun p hp ↦ ?_⟩
  exact CapGeometry.positive_level_distance_from_axis hp.1.1 hM (hbound p hp.1) hp.2

theorem diskLevel_subset_curvedBoundary_or_interior {U : Scalar} {L c : ℝ}
    (hL : 0 ≤ L) (hc : 0 < c) {p : Plane} (hp : p ∈ diskLevel U L c) :
    p ∈ areaHalfDiskInterior L ∨ ∃ z ∈ Ioo (-L) L, p = curvedBoundary L z := by
  have hs : 0 < p.1 := by
    refine lt_of_le_of_ne hp.1.1 ?_
    intro he
    have h := hp.2
    change 4 * p.1 ^ 2 * area U p ^ 2 = c at h
    simp [← he] at h
    exact hc.ne' h.symm
  rcases lt_or_eq_of_le hp.1.2 with h | h
  · exact Or.inl ⟨hs, h⟩
  · have hz : p.2 ^ 2 < L ^ 2 := by linarith [h]
    refine Or.inr ⟨p.2, abs_lt_of_sq_lt_sq' hz hL, ?_⟩
    apply Prod.ext
    · change p.1 = (L ^ 2 - p.2 ^ 2) / 2
      linarith only [h]
    · rfl

theorem curvedBoundary_mem_halfDisk {L z : ℝ} (hz : z ∈ Icc (-L) L) :
    curvedBoundary L z ∈ areaHalfDisk L := by
  have hL : 0 ≤ L := by linarith only [hz.1, hz.2]
  have habs := abs_le.mpr hz
  have hz2 : z ^ 2 ≤ L ^ 2 := by
    rw [← sq_abs z]
    exact pow_le_pow_left₀ (abs_nonneg z) habs 2
  change 0 ≤ (L ^ 2 - z ^ 2) / 2 ∧ 2 * ((L ^ 2 - z ^ 2) / 2) + z ^ 2 ≤ L ^ 2
  constructor <;> linarith

theorem curvedBoundary_first_pos {L z : ℝ} (hz : z ∈ Ioo (-L) L) :
    0 < (curvedBoundary L z).1 := by
  have habs := abs_lt.mpr hz
  have hz2 : z ^ 2 < L ^ 2 := by
    rw [← sq_abs z]
    exact pow_lt_pow_left₀ habs (abs_nonneg z) (by norm_num)
  change 0 < (L ^ 2 - z ^ 2) / 2
  linarith

theorem curvedBoundary_hasDerivAt (L z : ℝ) :
    HasDerivAt (curvedBoundary L) (-z, 1) z := by
  have hw : HasDerivAt (halfWidth L) (-z) z :=
    (((hasDerivAt_const z (L ^ 2)).sub ((hasDerivAt_id z).pow 2)).div_const 2).congr_deriv
      (by simp; ring)
  exact hw.prodMk (hasDerivAt_id z)

private theorem apply_fderiv_xy (q : Scalar) (p v : Plane) :
    fderiv ℝ q p v = first q p * v.1 + second q p * v.2 := by
  have hv : v = v.1 • ((1, 0) : Plane) + v.2 • ((0, 1) : Plane) := by
    apply Prod.ext <;> simp
  conv_lhs => rw [hv]
  rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  unfold first second
  ring

theorem curvedBoundary_trace_hasDerivAt {q : Scalar} {L z : ℝ}
    (hq : DifferentiableAt ℝ q (curvedBoundary L z)) :
    HasDerivAt (q ∘ curvedBoundary L)
      (-z * first q (curvedBoundary L z) + second q (curvedBoundary L z)) z := by
  have hh := hq.hasFDerivAt.comp_hasDerivAt z (curvedBoundary_hasDerivAt L z)
  convert hh using 1
  rw [apply_fderiv_xy]
  simp
  ring

theorem diskRadiusSq_hasFDerivAt (p : Plane) :
    HasFDerivAt diskRadiusSq
      ((2 : ℝ) • ContinuousLinearMap.fst ℝ ℝ ℝ + (2 * p.2) • ContinuousLinearMap.snd ℝ ℝ ℝ) p := by
  have h₁ := (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.const_mul (2 : ℝ) (x := p)
  have h₂ := ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt (x := p)).pow 2
  change HasFDerivAt ((fun y : Plane ↦ 2 * y.1) + fun y ↦ y.2 ^ 2) _ p
  simpa using h₁.add h₂

/-- The oriented tangent to the level crosses the curved boundary exactly when the boundary
trace has nonzero derivative. The factor minus two agrees with the manuscript's orientation. -/
theorem level_tangent_boundary_derivative {q : Scalar} {L z : ℝ}
    (hq : DifferentiableAt ℝ q (curvedBoundary L z)) :
    let p := curvedBoundary L z
    fderiv ℝ diskRadiusSq p (-second q p, first q p) =
      -2 * deriv (q ∘ curvedBoundary L) z := by
  dsimp only
  rw [(diskRadiusSq_hasFDerivAt _).fderiv, (curvedBoundary_trace_hasDerivAt hq).deriv]
  simp [curvedBoundary]
  ring


/-- The actual angular-momentum profile has a nonempty compact positive regular level
strictly beyond a small axis chord. The level meets the curved boundary transversely. -/
theorem exists_positive_compact_regular_diskLevel
    {U : Scalar} {L : ℝ} (hL : 0 < L)
    (hUcont : ContinuousOn U (physical '' areaHalfDisk L))
    (hUsmooth : ∀ p ∈ areaHalfDisk L, 0 < p.1 → ContDiffAt ℝ 3 U (physical p))
    {p₀ : Plane} (hp₀ : p₀ ∈ areaHalfDiskInterior L) (hq₀ : 0 < angularMomentumSq U p₀) :
    ∃ δ c : ℝ, 0 < δ ∧ 0 < c ∧ IsCompact (diskLevel U L c) ∧
      (diskLevel U L c ∩ areaHalfDiskInterior L).Nonempty ∧
      (∀ p ∈ diskLevel U L c, δ < p.1 ∧ fderiv ℝ (angularMomentumSq U) p ≠ 0) ∧
      (∀ p ∈ diskLevel U L c,
        p ∈ areaHalfDiskInterior L ∨ ∃ z ∈ Ioo (-L) L, p = curvedBoundary L z) ∧
      (∀ z ∈ Ioo (-L) L, curvedBoundary L z ∈ diskLevel U L c →
        fderiv ℝ diskRadiusSq (curvedBoundary L z)
          (-second (angularMomentumSq U) (curvedBoundary L z),
            first (angularMomentumSq U) (curvedBoundary L z)) ≠ 0) := by
  let q := angularMomentumSq U
  let D := areaHalfDisk L
  let g := q ∘ curvedBoundary L
  let O := {p : Plane | ContDiffAt ℝ 3 q p}
  have hO : IsOpen O := by
    apply isOpen_iff_mem_nhds.mpr
    intro p hp
    exact (show ContDiffAt ℝ 3 q p from hp).eventually (by simp)
  have hqs : ContDiffOn ℝ 3 q O :=
    fun p hp ↦ (show ContDiffAt ℝ 3 q p from hp).contDiffWithinAt
  have hqC : ContinuousOn q D := angularMomentumSq_continuousOn hUcont
  have hdo (p : Plane) (hp : p ∈ D) (hpos : 0 < p.1) : ContDiffAt ℝ 3 q p :=
    angularMomentumSq_contDiffAt_off_axis hpos (hUsmooth p hp hpos)
  have hg (z : ℝ) (hz : z ∈ Ioo (-L) L) : DifferentiableAt ℝ g z :=
    ((hdo _ (curvedBoundary_mem_halfDisk (Ioo_subset_Icc_self hz))
      (curvedBoundary_first_pos hz)).differentiableAt (by norm_num)).comp z
        (curvedBoundary_hasDerivAt L z).differentiableAt
  have hq₀' : 0 < q p₀ := hq₀
  have hp₀x : 0 < p₀.1 := hp₀.1
  have hp₀r : 2 * p₀.1 + p₀.2 ^ 2 < L ^ 2 := hp₀.2
  obtain ⟨M, hM, hbM⟩ := bounded_area_swirl hUcont
  have he : {s : ℝ | 4 * s ^ 2 * M ^ 2 < q p₀ / 2} ∈ 𝓝 (0 : ℝ) :=
    (isOpen_lt (by fun_prop) continuous_const).mem_nhds (by simpa using half_pos hq₀')
  obtain ⟨r, hr, hrsub⟩ := Metric.mem_nhds_iff.mp he
  let δ := min r p₀.1 / 2
  have hδ : 0 < δ := div_pos (lt_min hr hp₀x) (by norm_num)
  have hδp : δ < p₀.1 := by dsimp [δ]; linarith only [min_le_right r p₀.1, hp₀x]
  have hδr : δ < r := by dsimp [δ]; linarith only [min_le_left r p₀.1, hr]
  have hδM : 4 * δ ^ 2 * M ^ 2 < q p₀ / 2 := hrsub (by
    show dist δ 0 < r
    simpa [Real.dist_eq, abs_of_nonneg hδ.le] using hδr)
  have hcut (p : Plane) (hp : p ∈ D) (hpδ : p.1 ≤ δ) : q p < q p₀ / 2 := by
    have hSq : (area U p) ^ 2 ≤ M ^ 2 := by
      rw [← sq_abs (area U p)]
      exact pow_le_pow_left₀ (abs_nonneg _) (hbM p hp) 2
    have hS : 0 ≤ p.1 := hp.1
    have hS2 : p.1 ^ 2 ≤ δ ^ 2 := pow_le_pow_left₀ hS hpδ 2
    calc
      q p = 4 * p.1 ^ 2 * (area U p) ^ 2 := rfl
      _ ≤ 4 * p.1 ^ 2 * M ^ 2 := mul_le_mul_of_nonneg_left hSq (by positivity)
      _ ≤ 4 * δ ^ 2 * M ^ 2 := by gcongr
      _ < q p₀ / 2 := hδM
  obtain ⟨c, hc, hpc, _, hreg, hregCurve⟩ :=
    PlanarSard.exists_positive_regular_transverse_value hO hqs hg id
      (l := q p₀ / 2) (r := 3 * q p₀ / 4)
      (by linarith only [hq₀']) continuous_id.continuousOn
      (by dsimp [id]; linarith only [hq₀'])
      (fun x hx ↦ (half_pos hq₀').le.trans hx.1) ∅
  have hcL : q p₀ / 2 ≤ c := hc.1
  have hcR : c < q p₀ := by linarith only [hc.2, hq₀']
  have hmap : MapsTo (fun s : ℝ ↦ (s, p₀.2)) (Icc δ p₀.1) D := by
    intro s hs
    refine ⟨hδ.le.trans hs.1, ?_⟩
    linarith only [hp₀r, hs.2]
  have hleft : q (δ, p₀.2) < c :=
    (hcut _ (hmap ⟨le_rfl, hδp.le⟩) le_rfl).trans_le hcL
  have hline : ContinuousOn (fun s : ℝ ↦ q (s, p₀.2)) (Icc δ p₀.1) :=
    hqC.comp (by fun_prop) hmap
  obtain ⟨s, hs, hsq⟩ := intermediate_value_Icc hδp.le hline
    (show c ∈ Icc (q (δ, p₀.2)) (q p₀) from ⟨hleft.le, hcR.le⟩)
  have hsp : (s, p₀.2) ∈ areaHalfDiskInterior L := by
    refine ⟨hδ.trans_le hs.1, ?_⟩
    linarith only [hp₀r, hs.2]
  refine ⟨δ, c, hδ, hpc, diskLevel_isCompact hqC, ⟨(s, p₀.2), ⟨hmap hs, hsq⟩, hsp⟩, ?_,
    fun _ hp ↦ diskLevel_subset_curvedBoundary_or_interior hL.le hpc hp, ?_⟩
  · intro p hp
    have hax : δ < p.1 := by
      by_contra! hh
      have h := (hcut p hp.1 hh).trans_le hcL
      exact (ne_of_lt h) hp.2
    exact ⟨hax, hreg p (hdo p hp.1 (hδ.trans hax)) hp.2⟩
  · intro z hz hp
    have hqdiff : DifferentiableAt ℝ q (curvedBoundary L z) :=
      (hdo _ hp.1 (curvedBoundary_first_pos hz)).differentiableAt (by norm_num)
    rw [level_tangent_boundary_derivative hqdiff]
    exact mul_ne_zero (by norm_num) (hregCurve z hz hp.2)

def boundaryCoordinates (p : Plane) : Plane := (diskRadiusSq p, p.2)

def fromBoundaryCoordinates (p : Plane) : Plane := ((p.1 - p.2 ^ 2) / 2, p.2)

@[simp] private theorem fromBoundaryCoordinates_boundaryCoordinates (p : Plane) :
    fromBoundaryCoordinates (boundaryCoordinates p) = p := by
  apply Prod.ext
  · dsimp [fromBoundaryCoordinates, boundaryCoordinates, diskRadiusSq]
    ring
  · rfl

@[simp] private theorem boundaryCoordinates_fromBoundaryCoordinates (p : Plane) :
    boundaryCoordinates (fromBoundaryCoordinates p) = p := by
  apply Prod.ext
  · dsimp [fromBoundaryCoordinates, boundaryCoordinates, diskRadiusSq]
    ring
  · rfl

private theorem vertical_isInvertible {g : Scalar} {p : Plane}
    (hd : second g p ≠ 0) :
    ((fderiv ℝ g p) ∘L ContinuousLinearMap.inr ℝ ℝ ℝ).IsInvertible := by
  let F := (fderiv ℝ g p) ∘L ContinuousLinearMap.inr ℝ ℝ ℝ
  have hF : F 1 ≠ 0 := hd
  let E := ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 (F 1) hF)
  have hEq : (E : ℝ →L[ℝ] ℝ) = F := by
    apply ContinuousLinearMap.ext_ring
    simp [E, ContinuousLinearEquiv.unitsEquivAut_apply]
  change F.IsInvertible
  rw [← hEq]
  exact ContinuousLinearMap.isInvertible_equiv

/-- Near a regular intersection with the curved boundary, the actual planar level admits
a local parametrization by the disk-radius coordinate. Its portion in the disk is the
one-sided parameter interval coming from the inequality on that coordinate. -/
theorem curvedBoundary_level_half_arc {q : Scalar} {L z : ℝ}
    (hz : z ∈ Ioo (-L) L) (hq : ContDiffAt ℝ 1 q (curvedBoundary L z))
    (hregular : deriv (q ∘ curvedBoundary L) z ≠ 0) :
    let p := curvedBoundary L z
    ∃ γ : ℝ → Plane, γ (L ^ 2) = p ∧ ContDiffAt ℝ 1 γ (L ^ 2) ∧
      Function.Injective γ ∧ (∀ r, diskRadiusSq (γ r) = r) ∧
      (∀ᶠ x in 𝓝 p, q x = q p ↔ x = γ (diskRadiusSq x)) ∧
      (∀ᶠ r in 𝓝 (L ^ 2), q (γ r) = q p ∧
        ((γ r ∈ areaHalfDisk L) ↔ r ≤ L ^ 2) ∧
        ((γ r ∈ areaHalfDiskInterior L) ↔ r < L ^ 2)) := by
  let p := curvedBoundary L z
  let p' : Plane := (L ^ 2, z)
  let G := q ∘ fromBoundaryCoordinates
  have hp : fromBoundaryCoordinates p' = p := rfl
  have hz₀ : boundaryCoordinates p = p' := by
    rw [← hp, boundaryCoordinates_fromBoundaryCoordinates]
  have hc : ContDiff ℝ 1 fromBoundaryCoordinates := by
    unfold fromBoundaryCoordinates
    fun_prop
  have hG : ContDiffAt ℝ 1 G p' := by
    exact (show ContDiffAt ℝ 1 q (fromBoundaryCoordinates p') by rwa [hp]).comp p' hc.contDiffAt
  have hGd := hG.differentiableAt one_ne_zero
  have hDer : deriv (q ∘ curvedBoundary L) z = second G p' :=
    (hasDerivAt_second hGd).deriv
  have hI := vertical_isInvertible (hDer ▸ hregular)
  let ζ := hG.implicitFunction one_ne_zero hI
  have hzeta : ζ (L ^ 2) = z := hG.implicitFunction_apply_self _ hI
  have hζ : ContDiffAt ℝ 1 ζ (L ^ 2) := hG.contDiffAt_implicitFunction _ hI
  let γ := fun r ↦ fromBoundaryCoordinates (r, ζ r)
  have hγ : γ (L ^ 2) = p := by dsimp [γ]; rw [hzeta]; exact hp
  have hγC : ContDiffAt ℝ 1 γ (L ^ 2) := hc.contDiffAt.comp _
    ((contDiffAt_id (𝕜 := ℝ) (n := 1)).prodMk hζ)
  have hγR (r : ℝ) : diskRadiusSq (γ r) = r :=
    congrArg Prod.fst (boundaryCoordinates_fromBoundaryCoordinates (r, ζ r))
  refine ⟨γ, hγ, hγC, fun _ _ h ↦ (hγR _).symm.trans ((congrArg diskRadiusSq h).trans (hγR _)),
    hγR, ?_, ?_⟩
  · have hcoords : Continuous boundaryCoordinates := by
      unfold boundaryCoordinates diskRadiusSq
      fun_prop
    have hf : ∀ᶠ v in 𝓝 (boundaryCoordinates p), G v = G p' ↔ ζ v.1 = v.2 := by
      rw [hz₀]
      exact hG.eventually_apply_eq_iff_implicitFunction _ hI
    filter_upwards [hcoords.continuousAt.eventually hf] with x hx
    have hqback : G (boundaryCoordinates x) = q x :=
      congrArg q (fromBoundaryCoordinates_boundaryCoordinates x)
    change G (boundaryCoordinates x) = G p' ↔ ζ (diskRadiusSq x) = x.2 at hx
    rw [hqback, show G p' = q p from congrArg q hp] at hx
    constructor
    · intro he
      change x = fromBoundaryCoordinates (diskRadiusSq x, ζ (diskRadiusSq x))
      rw [hx.mp he]
      exact (fromBoundaryCoordinates_boundaryCoordinates x).symm
    · intro he
      apply hx.mpr
      exact (congrArg Prod.snd he).symm
  · have htrace := hG.eventually_apply_implicitFunction one_ne_zero hI
    have h₀ : γ (L ^ 2) ∈ {x : Plane | 0 < x.1} := by
      rw [hγ]
      exact curvedBoundary_first_pos hz
    have hPos := hγC.continuousAt.eventually
      ((isOpen_lt continuous_const continuous_fst).mem_nhds h₀)
    filter_upwards [hPos, htrace] with r hr ht
    have ht' : q (γ r) = q p := ht
    have hrv : 0 < (γ r).1 := hr
    exact ⟨ht',
      ⟨fun hd ↦ (hγR r) ▸ hd.2, fun hd ↦ ⟨hrv.le, by
        change diskRadiusSq (γ r) ≤ L ^ 2
        rwa [hγR]⟩⟩,
      ⟨fun hd ↦ (hγR r) ▸ hd.2, fun hd ↦ ⟨hrv, by
        change diskRadiusSq (γ r) < L ^ 2
        rwa [hγR]⟩⟩⟩


private theorem finite_regular_fiber_on_compact
    {g : ℝ → ℝ} {K : Set ℝ} {c : ℝ} (hK : IsCompact K) (hg : ContinuousOn g K)
    (hreg : ∀ x ∈ K, g x = c → DifferentiableAt ℝ g x ∧ deriv g x ≠ 0) :
    (K ∩ g ⁻¹' {c}).Finite := by
  let F := K ∩ g ⁻¹' {c}
  have hF : IsCompact F := hK.of_isClosed_subset
    (hg.preimage_isClosed_of_isClosed hK.isClosed isClosed_singleton) inter_subset_left
  by_contra! hInf
  obtain ⟨x, hx, hne⟩ := exists_nhds_ne_inf_principal_neBot hF hInf
  have hxq : g x = c := hx.2
  obtain ⟨hd, hreg'⟩ := hreg x hx.1 hxq
  letI : ((𝓝[≠] x) ⊓ 𝓟 F).NeBot := hne
  have hne' : ∀ᶠ z in (𝓝[≠] x) ⊓ 𝓟 F, g z ≠ c := by
    apply Filter.Eventually.filter_mono inf_le_left
    exact hd.hasDerivAt.eventually_ne hreg'
  have heq : ∀ᶠ z in (𝓝[≠] x) ⊓ 𝓟 F, g z = c := by
    apply Filter.Eventually.filter_mono inf_le_right
    exact Filter.eventually_principal.mpr fun _ hz ↦ hz.2
  obtain ⟨y, hyne, hyes⟩ := (hne'.and heq).exists
  exact hyne hyes

/-- A compact positive regular level has finitely many curved-boundary intersections.
The endpoints on the axis are excluded by the angular-momentum profile itself. -/
theorem diskLevel_curved_points_finite {U : Scalar} {L c : ℝ} (hL : 0 ≤ L) (hc : 0 < c)
    (hUcont : ContinuousOn U (physical '' areaHalfDisk L))
    (hUsmooth : ∀ p ∈ areaHalfDisk L, 0 < p.1 → ContDiffAt ℝ 1 U (physical p))
    (hRegular : ∀ z ∈ Ioo (-L) L, angularMomentumSq U (curvedBoundary L z) = c →
      deriv (angularMomentumSq U ∘ curvedBoundary L) z ≠ 0) :
    {p ∈ diskLevel U L c | diskRadiusSq p = L ^ 2}.Finite := by
  let g := angularMomentumSq U ∘ curvedBoundary L
  have hcurve : Continuous (curvedBoundary L) := by unfold curvedBoundary halfWidth; fun_prop
  have hG : ContinuousOn g (Icc (-L) L) :=
    (angularMomentumSq_continuousOn hUcont).comp hcurve.continuousOn
      (fun _ hz ↦ curvedBoundary_mem_halfDisk hz)
  have hR (z : ℝ) : diskRadiusSq (curvedBoundary L z) = L ^ 2 := by
    unfold diskRadiusSq curvedBoundary halfWidth
    ring
  have hparam : Set.Finite (Icc (-L) L ∩ g ⁻¹' {c}) := by
    apply finite_regular_fiber_on_compact isCompact_Icc hG
    intro z hz hzq
    have hmem : curvedBoundary L z ∈ diskLevel U L c :=
      ⟨curvedBoundary_mem_halfDisk hz, hzq⟩
    have hzo : z ∈ Ioo (-L) L := by
      rcases diskLevel_subset_curvedBoundary_or_interior hL hc hmem with h | ⟨z', hz', hz'eq⟩
      · have hlt : diskRadiusSq (curvedBoundary L z) < L ^ 2 := h.2
        rw [hR] at hlt
        exact (lt_irrefl _ hlt).elim
      · have he : z = z' := congrArg Prod.snd hz'eq
        rwa [he]
    have hpos := curvedBoundary_first_pos hzo
    have hq := angularMomentumSq_contDiffAt_off_axis hpos
      (hUsmooth (curvedBoundary L z) hmem.1 hpos)
    exact ⟨(hq.differentiableAt one_ne_zero).comp z (curvedBoundary_hasDerivAt L z).differentiableAt,
      hRegular z hzo hzq⟩
  refine (hparam.image (curvedBoundary L)).subset ?_
  intro p hp
  rcases diskLevel_subset_curvedBoundary_or_interior hL hc hp.1 with h | ⟨z, hz, heq⟩
  · exact (ne_of_lt h.2 hp.2).elim
  · refine ⟨z, ⟨Ioo_subset_Icc_self hz, ?_⟩, heq.symm⟩
    change angularMomentumSq U (curvedBoundary L z) = c
    rw [← heq]
    exact hp.1.2


private theorem regular_pair_chart {f g : Scalar} {p : Plane}
    (hf : ContDiffAt ℝ 1 f p) (hg : ContDiffAt ℝ 1 g p)
    (hdet : first f p * second g p - second f p * first g p ≠ 0) :
    ∃ e : OpenPartialHomeomorph Plane Plane, p ∈ e.source ∧ ∀ x, e x = (f x, g x) := by
  let A := (fderiv ℝ f p).prod (fderiv ℝ g p)
  have hA : HasFDerivAt (fun x ↦ (f x, g x)) A p :=
    ((hf.differentiableAt one_ne_zero).hasFDerivAt).prodMk
      ((hg.differentiableAt one_ne_zero).hasFDerivAt)
  have hker : A.ker = ⊥ := by
    apply LinearMap.ker_eq_bot'.mpr
    intro v hv
    have h₁ : fderiv ℝ f p v = 0 := congrArg Prod.fst hv
    have h₂ : fderiv ℝ g p v = 0 := congrArg Prod.snd hv
    rw [apply_fderiv_xy] at h₁ h₂
    have hx : (first f p * second g p - second f p * first g p) * v.1 = 0 := by
      linear_combination second g p * h₁ - second f p * h₂
    have hy : (first f p * second g p - second f p * first g p) * v.2 = 0 := by
      linear_combination first f p * h₂ - first g p * h₁
    exact Prod.ext ((mul_eq_zero.mp hx).resolve_left hdet) ((mul_eq_zero.mp hy).resolve_left hdet)
  have hrange : A.range = ⊤ :=
    LinearMap.range_eq_top.mpr (LinearMap.injective_iff_surjective.mp (LinearMap.ker_eq_bot.mp hker))
  let E := ContinuousLinearEquiv.ofBijective A hker hrange
  have hA' : HasFDerivAt (fun x ↦ (f x, g x)) (E : Plane →L[ℝ] Plane) p := hA
  have hFG := hf.prodMk hg
  exact ⟨hFG.toOpenPartialHomeomorph _ hA' one_ne_zero,
    hFG.mem_toOpenPartialHomeomorph_source hA' one_ne_zero, fun _ ↦ rfl⟩

private theorem levelFactor_contDiffAt {B₁ B₂ q : Scalar} {p : Plane}
    (hB₁ : ContDiffAt ℝ 1 B₁ p) (hB₂ : ContDiffAt ℝ 1 B₂ p) (hq : ContDiffAt ℝ 2 q p)
    (hreg : first q p ^ 2 + second q p ^ 2 ≠ 0) :
    ContDiffAt ℝ 1 (levelFactor B₁ B₂ q) p := by
  have hf := first_smooth hq
  have hs := second_smooth hq
  exact ((hB₁.mul hs.neg).add (hB₂.mul hf)).div ((hf.pow 2).add (hs.pow 2)) hreg

private theorem grad_sq_ne_zero_of_fderiv_ne_zero {q : Scalar} {p : Plane}
    (h : fderiv ℝ q p ≠ 0) : first q p ^ 2 + second q p ^ 2 ≠ 0 := by
  intro hz
  have h₁sq : first q p ^ 2 = 0 := by nlinarith [sq_nonneg (first q p), sq_nonneg (second q p)]
  have h₂sq : second q p ^ 2 = 0 := by nlinarith [sq_nonneg (first q p), sq_nonneg (second q p)]
  rw [pow_two] at h₁sq h₂sq
  apply h
  apply ContinuousLinearMap.ext
  intro v
  rw [apply_fderiv_xy, mul_self_eq_zero.mp h₁sq, mul_self_eq_zero.mp h₂sq]
  simp

private theorem regular_level_local_rise
    {q α : Scalar} {V : Set Plane} {p : Plane} (hV : IsOpen V) (hpV : p ∈ V)
    (hq : ContDiffAt ℝ 1 q p) (hα : ContDiffAt ℝ 1 α p)
    (hdet : first q p * second α p - second q p * first α p ≠ 0) :
    ∃ P : Set Plane, p ∈ P ∧ IsPreconnected P ∧
      P ⊆ V ∩ {x | q x = q p} ∧ ∃ y ∈ P, α p < α y := by
  obtain ⟨e, hsource, he⟩ := regular_pair_chart hq hα hdet
  let C := fun t : ℝ ↦ (q p, α p + t)
  have hC : Continuous C := by unfold C; fun_prop
  have hC0 : C 0 = e p := by simp [C, he]
  have htm : e p ∈ e.target := e.map_source hsource
  have hI : ContinuousAt e.symm (e p) :=
    (e.continuousOn_symm _ htm).continuousAt (e.open_target.mem_nhds htm)
  have ht : ∀ᶠ t in 𝓝 (0 : ℝ), C t ∈ e.target := hC.continuousAt.eventually
    (e.open_target.mem_nhds (hC0.symm ▸ htm))
  have hVt : ∀ᶠ t in 𝓝 (0 : ℝ), e.symm (C t) ∈ V := by
    have hloc : ContinuousAt e.symm (C 0) := hC0.symm ▸ hI
    have hm : e.symm (C 0) ∈ V := by rwa [hC0, e.left_inv hsource]
    exact (hloc.comp hC.continuousAt).eventually (hV.mem_nhds hm)
  obtain ⟨r, hr, hbox⟩ := Metric.mem_nhds_iff.mp (ht.and hVt)
  let I := Icc (0 : ℝ) (r / 2)
  have hi (t : ℝ) (ht : t ∈ I) : C t ∈ e.target ∧ e.symm (C t) ∈ V := by
    apply hbox
    change dist t 0 < r
    rw [Real.dist_eq, sub_zero, abs_of_nonneg ht.1]
    linarith only [ht.2, hr]
  let P := e.symm '' (C '' I)
  have hP : p ∈ P := by
    refine ⟨C 0, ⟨0, ⟨le_rfl, by positivity⟩, rfl⟩, ?_⟩
    rw [hC0, e.left_inv hsource]
  have hpre : IsPreconnected P := ((convex_Icc _ _).isPreconnected.image _ hC.continuousOn).image _
    (e.continuousOn_symm.mono (by rintro _ ⟨t, ht, rfl⟩; exact (hi t ht).1))
  have hinclude (t : ℝ) (ht : t ∈ I) : e (e.symm (C t)) = C t := e.right_inv (hi t ht).1
  refine ⟨P, hP, hpre, ?_, e.symm (C (r / 2)), ?_, ?_⟩
  · rintro x ⟨_, ⟨t, ht, rfl⟩, rfl⟩
    have h := congrArg Prod.fst (hinclude t ht)
    rw [he] at h
    exact ⟨(hi t ht).2, h⟩
  · exact mem_image_of_mem _ (mem_image_of_mem _ ⟨by positivity, le_rfl⟩)
  · have h := congrArg Prod.snd (hinclude (r / 2) ⟨by positivity, le_rfl⟩)
    rw [he] at h
    change α (e.symm (C (r / 2))) = α p + r / 2 at h
    linarith only [h, hr]

/-- Every component of an actual compact regular positive level reaches the curved boundary.
The increasing factor supplies an actual local chart of the level at each interior point,
so its maximum on the component cannot occur there. -/
theorem diskLevel_component_meets_curved_boundary
    {U B₁ B₂ : Scalar} {L c : ℝ} (hL : 0 < L) (hc : 0 < c)
    (hUcont : ContinuousOn U (physical '' areaHalfDisk L))
    (hUsmooth : ∀ p ∈ areaHalfDiskInterior L, ContDiffAt ℝ 2 U (physical p))
    (hB₁ : ∀ p ∈ areaHalfDiskInterior L, ContDiffAt ℝ 1 B₁ p)
    (hB₂ : ∀ p ∈ areaHalfDiskInterior L, ContDiffAt ℝ 1 B₂ p)
    (htan : ∀ p ∈ areaHalfDiskInterior L,
      B₁ p * first (angularMomentumSq U) p + B₂ p * second (angularMomentumSq U) p = 0)
    (hdiv : ∀ p ∈ areaHalfDiskInterior L, first B₁ p + second B₂ p = 3 / 2)
    (hreg : ∀ p ∈ diskLevel U L c, fderiv ℝ (angularMomentumSq U) p ≠ 0)
    {p₀ : Plane} (hp₀ : p₀ ∈ diskLevel U L c) :
    ∃ z ∈ Ioo (-L) L, curvedBoundary L z ∈ connectedComponentIn (diskLevel U L c) p₀ := by
  let q := angularMomentumSq U
  let S := diskLevel U L c
  let V := areaHalfDiskInterior L
  let α := levelFactor B₁ B₂ q
  let K := connectedComponentIn S p₀
  have hV : IsOpen V := by
    change IsOpen ({p : Plane | 0 < p.1} ∩ {p : Plane | diskRadiusSq p < L ^ 2})
    exact (isOpen_lt continuous_const continuous_fst).inter
      (isOpen_lt (by unfold diskRadiusSq; fun_prop : Continuous diskRadiusSq) continuous_const)
  have hS := diskLevel_isCompact (angularMomentumSq_continuousOn hUcont) (c := c)
  have hK : IsCompact K := by
    letI : CompactSpace S := isCompact_iff_compactSpace.mp hS
    change IsCompact (connectedComponentIn S p₀)
    rw [connectedComponentIn_eq_image (show p₀ ∈ S from hp₀)]
    exact isClosed_connectedComponent.isCompact.image continuous_subtypeVal
  have hKS : K ⊆ S := connectedComponentIn_subset S p₀
  have hKin : K.Nonempty := ⟨p₀, mem_connectedComponentIn hp₀⟩
  by_contra! he
  have hKV : K ⊆ V := by
    intro p hp
    rcases diskLevel_subset_curvedBoundary_or_interior hL.le hc (hKS hp) with h | ⟨z, hz, rfl⟩
    · exact h
    · exact (he z hz hp).elim
  have hq₂ (p : Plane) (hp : p ∈ V) : ContDiffAt ℝ 2 q p :=
    angularMomentumSq_contDiffAt_off_axis hp.1 (hUsmooth p hp)
  have hα (p : Plane) (hp : p ∈ K) : ContDiffAt ℝ 1 α p :=
    levelFactor_contDiffAt (hB₁ p (hKV hp)) (hB₂ p (hKV hp)) (hq₂ p (hKV hp))
      (grad_sq_ne_zero_of_fderiv_ne_zero (hreg p (hKS hp)))
  obtain ⟨p, hp, hpMax⟩ := hK.exists_isMaxOn hKin
    (fun p hp ↦ (hα p hp).continuousAt.continuousWithinAt)
  have hgrad := grad_sq_ne_zero_of_fderiv_ne_zero (hreg p (hKS hp))
  have htanP : ∀ᶠ x in 𝓝 p, B₁ x * first q x + B₂ x * second q x = 0 :=
    Filter.mem_of_superset (hV.mem_nhds (hKV hp)) (fun x hx ↦ htan x hx)
  have hfac := regular_level_identity (hq₂ p (hKV hp))
    ((hB₁ p (hKV hp)).differentiableAt one_ne_zero)
    ((hB₂ p (hKV hp)).differentiableAt one_ne_zero) hgrad htanP (hdiv p (hKV hp))
  have hdet : first q p * second α p - second q p * first α p ≠ 0 := by
    change first q p * second (levelFactor B₁ B₂ q) p -
      second q p * first (levelFactor B₁ B₂ q) p ≠ 0
    linarith only [hfac]
  obtain ⟨P, hpP, hpre, hPV, y, hy, hless⟩ :=
    regular_level_local_rise hV (hKV hp) ((hq₂ p (hKV hp)).of_le (by norm_num)) (hα p hp) hdet
  have hPS : P ⊆ S := by
    intro x hx
    have hx' := hPV hx
    exact ⟨⟨hx'.1.1.le, hx'.1.2.le⟩, hx'.2.trans (hKS hp).2⟩
  have hyK : y ∈ K := by
    change y ∈ connectedComponentIn S p₀
    rw [connectedComponentIn_eq hp]
    exact hpre.subset_connectedComponentIn hpP hPS hy
  exact (not_lt_of_ge (hpMax hyK)) hless


/-- The physical regular level has finitely many components. Each has a point in the
finite curved-boundary intersection set. -/
theorem diskLevel_finite_components
    {U B₁ B₂ : Scalar} {L c : ℝ} (hL : 0 < L) (hc : 0 < c)
    (hUcont : ContinuousOn U (physical '' areaHalfDisk L))
    (hUsmooth : ∀ p ∈ areaHalfDisk L, 0 < p.1 → ContDiffAt ℝ 2 U (physical p))
    (hB₁ : ∀ p ∈ areaHalfDiskInterior L, ContDiffAt ℝ 1 B₁ p)
    (hB₂ : ∀ p ∈ areaHalfDiskInterior L, ContDiffAt ℝ 1 B₂ p)
    (htan : ∀ p ∈ areaHalfDiskInterior L,
      B₁ p * first (angularMomentumSq U) p + B₂ p * second (angularMomentumSq U) p = 0)
    (hdiv : ∀ p ∈ areaHalfDiskInterior L, first B₁ p + second B₂ p = 3 / 2)
    (hreg : ∀ p ∈ diskLevel U L c, fderiv ℝ (angularMomentumSq U) p ≠ 0)
    (hRegular : ∀ z ∈ Ioo (-L) L, angularMomentumSq U (curvedBoundary L z) = c →
      deriv (angularMomentumSq U ∘ curvedBoundary L) z ≠ 0) :
    Finite (ConnectedComponents (diskLevel U L c)) := by
  let S := diskLevel U L c
  let E := {p ∈ S | diskRadiusSq p = L ^ 2}
  have hE : E.Finite := diskLevel_curved_points_finite hL.le hc hUcont
    (fun p hp hpos ↦ (hUsmooth p hp hpos).of_le (by norm_num)) hRegular
  let F := (Subtype.val : S → Plane) ⁻¹' E
  have hF : F.Finite := hE.preimage (Subtype.val_injective.injOn)
  have hC : ∀ p : S, ∃ z ∈ Ioo (-L) L, curvedBoundary L z ∈ connectedComponentIn S p := by
    intro p
    apply diskLevel_component_meets_curved_boundary hL hc hUcont _ hB₁ hB₂ htan hdiv hreg p.2
    exact fun y hy ↦ hUsmooth y ⟨hy.1.le, hy.2.le⟩ hy.1
  apply Finite.of_finite_univ
  apply (hF.image (ConnectedComponents.mk : S → ConnectedComponents S)).subset
  intro y _
  obtain ⟨p, rfl⟩ := ConnectedComponents.surjective_coe y
  obtain ⟨z, hz, hzS⟩ := hC p
  have hzS' : curvedBoundary L z ∈ S := connectedComponentIn_subset S p hzS
  let v : S := ⟨curvedBoundary L z, hzS'⟩
  have hR : diskRadiusSq (curvedBoundary L z) = L ^ 2 := by
    unfold diskRadiusSq curvedBoundary halfWidth
    ring
  refine ⟨v, ⟨hzS', hR⟩, ConnectedComponents.coe_eq_coe'.mpr ?_⟩
  rw [connectedComponentIn_eq_image p.2] at hzS
  obtain ⟨u, hu, heq⟩ := hzS
  have huv : u = v := Subtype.ext heq
  exact huv ▸ hu


/-- The physical swirl equation provides the tangency and divergence used to select a compact
regular level whose components all meet the curved boundary. -/
theorem exists_regular_level_from_physical_swirl
    {U ψ : Scalar} {L : ℝ} (hL : 0 < L)
    (hUcont : ContinuousOn U (physical '' areaHalfDisk L))
    (hUsmooth : ∀ p ∈ areaHalfDisk L, 0 < p.1 → ContDiffAt ℝ 3 U (physical p))
    (hψ : ∀ p ∈ areaHalfDiskInterior L, ContDiffAt ℝ 2 ψ (physical p))
    (hSwirl : ∀ p ∈ areaHalfDiskInterior L, physicalTransport ψ U (physical p) +
      (1 - 2 * second ψ (physical p)) * U (physical p) = 0)
    {p₀ : Plane} (hp₀ : p₀ ∈ areaHalfDiskInterior L) (hU₀ : U (physical p₀) ≠ 0) :
    ∃ δ c : ℝ, 0 < δ ∧ 0 < c ∧ IsCompact (diskLevel U L c) ∧
      (diskLevel U L c ∩ areaHalfDiskInterior L).Nonempty ∧
      (∀ p ∈ diskLevel U L c, δ < p.1 ∧ fderiv ℝ (angularMomentumSq U) p ≠ 0) ∧
      (∀ z ∈ Ioo (-L) L, angularMomentumSq U (curvedBoundary L z) = c →
        deriv (angularMomentumSq U ∘ curvedBoundary L) z ≠ 0) ∧
      Finite (ConnectedComponents (diskLevel U L c)) ∧
      (∀ p ∈ diskLevel U L c, ∃ z ∈ Ioo (-L) L,
        curvedBoundary L z ∈ connectedComponentIn (diskLevel U L c) p) := by
  have hpos : 0 < angularMomentumSq U p₀ := by
    have hp : 0 < p₀.1 := hp₀.1
    have hu : area U p₀ ≠ 0 := hU₀
    unfold angularMomentumSq
    positivity
  obtain ⟨δ, c, hδ, hc, hK, hNonempty, hreg, _, hregCurve⟩ :=
    exists_positive_compact_regular_diskLevel hL hUcont hUsmooth hp₀ hpos
  have hB₁ (p : Plane) (hp : p ∈ areaHalfDiskInterior L) : ContDiffAt ℝ 1 (drift₁ ψ) p :=
    contDiffAt_fst.sub (second_smooth (stream_smooth hp.1 (hψ p hp)))
  have hB₂ (p : Plane) (hp : p ∈ areaHalfDiskInterior L) : ContDiffAt ℝ 1 (drift₂ ψ) p :=
    (by fun_prop : ContDiffAt ℝ 1 (fun x : Plane ↦ x.2 / 2) p).add
      (first_smooth (stream_smooth hp.1 (hψ p hp)))
  have htan (p : Plane) (hp : p ∈ areaHalfDiskInterior L) :
      areaTransport ψ (angularMomentumSq U) p = 0 := by
    have hU := hUsmooth p ⟨hp.1.le, hp.2.le⟩ hp.1
    exact angular_momentum_conserved hp.1 (hU.differentiableAt (by norm_num))
      ((hψ p hp).differentiableAt (by norm_num)) (hSwirl p hp)
  have hdiv (p : Plane) (hp : p ∈ areaHalfDiskInterior L) :
      first (drift₁ ψ) p + second (drift₂ ψ) p = 3 / 2 := area_divergence hp.1 (hψ p hp)
  have hCurved (z : ℝ) (hz : z ∈ Ioo (-L) L)
      (hlevel : angularMomentumSq U (curvedBoundary L z) = c) :
      deriv (angularMomentumSq U ∘ curvedBoundary L) z ≠ 0 := by
    have hd := curvedBoundary_mem_halfDisk (Ioo_subset_Icc_self hz)
    have hzpos := curvedBoundary_first_pos hz
    have hq := angularMomentumSq_contDiffAt_off_axis hzpos
      (hUsmooth _ hd hzpos)
    have ht := hregCurve z hz ⟨hd, hlevel⟩
    rw [level_tangent_boundary_derivative (hq.differentiableAt (by norm_num))] at ht
    exact (mul_ne_zero_iff.mp ht).2
  have hU₂ (p : Plane) (hp : p ∈ areaHalfDisk L) (hpo : 0 < p.1) :
      ContDiffAt ℝ 2 U (physical p) := (hUsmooth p hp hpo).of_le (by norm_num)
  refine ⟨δ, c, hδ, hc, hK, hNonempty, hreg, hCurved,
    diskLevel_finite_components hL hc hUcont hU₂ hB₁ hB₂ htan hdiv
      (fun p hp ↦ (hreg p hp).2) hCurved, ?_⟩
  intro p hp
  exact diskLevel_component_meets_curved_boundary hL hc hUcont
    (fun x hx ↦ hU₂ x ⟨hx.1.le, hx.2.le⟩ hx.1) hB₁ hB₂ htan hdiv
    (fun x hx ↦ (hreg x hx).2) hp

end

end CriticalEuler.CapLevels

#print axioms CriticalEuler.CapLevels.halfDisk_isCompact
#print axioms CriticalEuler.CapLevels.diskLevel_isCompact
#print axioms CriticalEuler.CapLevels.physical_continuous
#print axioms CriticalEuler.CapLevels.angularMomentumSq_continuousOn
#print axioms CriticalEuler.CapLevels.angularMomentumSq_contDiffAt_off_axis
#print axioms CriticalEuler.CapLevels.bounded_area_swirl
#print axioms CriticalEuler.CapLevels.positive_diskLevel_uniformly_off_axis
#print axioms CriticalEuler.CapLevels.diskLevel_subset_curvedBoundary_or_interior
#print axioms CriticalEuler.CapLevels.curvedBoundary_mem_halfDisk
#print axioms CriticalEuler.CapLevels.curvedBoundary_first_pos
#print axioms CriticalEuler.CapLevels.curvedBoundary_hasDerivAt
#print axioms CriticalEuler.CapLevels.curvedBoundary_trace_hasDerivAt
#print axioms CriticalEuler.CapLevels.diskRadiusSq_hasFDerivAt
#print axioms CriticalEuler.CapLevels.level_tangent_boundary_derivative
#print axioms CriticalEuler.CapLevels.exists_positive_compact_regular_diskLevel
#print axioms CriticalEuler.CapLevels.curvedBoundary_level_half_arc
#print axioms CriticalEuler.CapLevels.diskLevel_curved_points_finite
#print axioms CriticalEuler.CapLevels.diskLevel_component_meets_curved_boundary
#print axioms CriticalEuler.CapLevels.diskLevel_finite_components
#print axioms CriticalEuler.CapLevels.exists_regular_level_from_physical_swirl
