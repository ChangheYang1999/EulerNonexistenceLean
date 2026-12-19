import Mathlib
import Geometry

/-! Local flow-box geometry and selection of escaping arms for the off-axis cap. -/

open Set Filter MeasureTheory
open scoped Topology ENNReal

namespace CriticalEuler.CapGeometry

abbrev Plane := ℝ × ℝ

/-- A transversal hit entering the region on its positive-coordinate side. -/
def Enters (A : Set ℝ) (t : ℝ) : Prop :=
  ∃ ε > 0, Ioo (t - ε) t ⊆ Aᶜ ∧ Ioo t (t + ε) ⊆ A

/-- A transversal hit exiting the region on its positive-coordinate side. -/
def Exits (A : Set ℝ) (t : ℝ) : Prop :=
  ∃ ε > 0, Ioo (t - ε) t ⊆ A ∧ Ioo t (t + ε) ⊆ Aᶜ

private theorem first_exit {A : Set ℝ} (hA : IsOpen A) {u v : ℝ}
    (hu : u ∈ A) (hv : v ∉ A) (huv : u < v) :
    ∃ z ∈ Ioc u v, z ∈ frontier A ∧ Ioo u z ⊆ A := by
  let C := Aᶜ ∩ Icc u v
  have hC : IsClosed C := hA.isClosed_compl.inter isClosed_Icc
  have hCn : C.Nonempty := ⟨v, hv, huv.le, le_rfl⟩
  have hCb : BddBelow C := ⟨u, fun x hx ↦ hx.2.1⟩
  let z := sInf C
  have hzC : z ∈ C := hC.csInf_mem hCn hCb
  have hzu : u < z := lt_of_le_of_ne hzC.2.1 (fun h ↦ hzC.1 (h ▸ hu))
  have hsub : Ioo u z ⊆ A := by
    intro x hx
    by_contra hxA
    have hxC : x ∈ C := ⟨hxA, hx.1.le, hx.2.le.trans hzC.2.2⟩
    exact (not_lt_of_ge (csInf_le hCb hxC)) hx.2
  have hzsmall : z ∈ closure (Ioo u z) := by
    rw [closure_Ioo hzu.ne]
    exact ⟨hzu.le, le_rfl⟩
  have hzfront : z ∈ frontier A := by
    rw [hA.frontier_eq]
    exact ⟨closure_mono hsub hzsmall, hzC.1⟩
  exact ⟨z, ⟨hzu, hzC.2.2⟩, hzfront, hsub⟩

private theorem last_entry {A : Set ℝ} (hA : IsOpen A) {u v : ℝ}
    (hu : u ∉ A) (hv : v ∈ A) (huv : u < v) :
    ∃ z ∈ Ico u v, z ∈ frontier A ∧ Ioo z v ⊆ A := by
  let C := Aᶜ ∩ Icc u v
  have hC : IsClosed C := hA.isClosed_compl.inter isClosed_Icc
  have hCn : C.Nonempty := ⟨u, hu, le_rfl, huv.le⟩
  have hCb : BddAbove C := ⟨v, fun x hx ↦ hx.2.2⟩
  let z := sSup C
  have hzC : z ∈ C := hC.csSup_mem hCn hCb
  have hzv : z < v := lt_of_le_of_ne hzC.2.2 (fun h ↦ hzC.1 (h.symm ▸ hv))
  have hsub : Ioo z v ⊆ A := by
    intro x hx
    by_contra hxA
    have hxC : x ∈ C := ⟨hxA, hzC.2.1.trans hx.1.le, hx.2.le⟩
    exact (not_lt_of_ge (le_csSup hCb hxC)) hx.1
  have hzsmall : z ∈ closure (Ioo z v) := by
    rw [closure_Ioo hzv.ne]
    exact ⟨le_rfl, hzv.le⟩
  have hzfront : z ∈ frontier A := by
    rw [hA.frontier_eq]
    exact ⟨closure_mono hsub hzsmall, hzC.1⟩
  exact ⟨z, ⟨hzC.2.1, hzv⟩, hzfront, hsub⟩

private theorem two_inner_points {x y ε₁ ε₂ : ℝ}
    (hxy : x < y) (hε₁ : 0 < ε₁) (hε₂ : 0 < ε₂) :
    ∃ u ∈ Ioo x (x + ε₁), ∃ v ∈ Ioo (y - ε₂) y,
      x < u ∧ u < v ∧ v < y := by
  let m := (x + y) / 2
  have hxm : x < m := by dsimp [m]; linarith
  have hmy : m < y := by dsimp [m]; linarith
  obtain ⟨u, hxu, hum⟩ := exists_between (lt_min (lt_add_of_pos_right x hε₁) hxm)
  obtain ⟨v, hmv, hvy⟩ := exists_between (max_lt (sub_lt_self y hε₂) hmy)
  exact ⟨u, ⟨hxu, hum.trans_le (min_le_left _ _)⟩,
    v, ⟨(le_max_left _ _).trans_lt hmv, hvy⟩, hxu,
    (hum.trans_le (min_le_right _ _)).trans ((le_max_right _ _).trans_lt hmv), hvy⟩

/-- Along an ordered transversal, all genuine hits of a fixed orientation imply at most one
hit. Any first exit between two putative entries would itself be another hit. -/
theorem transversal_hits_subsingleton {A K : Set ℝ} {l r : ℝ} (hA : IsOpen A)
    (hfront : frontier A ∩ Ioo l r ⊆ K)
    (horient : (∀ t ∈ K ∩ Ioo l r, Enters A t) ∨
      (∀ t ∈ K ∩ Ioo l r, Exits A t)) :
    (K ∩ Ioo l r).Subsingleton := by
  have hlt {x y : ℝ} (hx : x ∈ K ∩ Ioo l r) (hy : y ∈ K ∩ Ioo l r)
      (hxy : x < y) : False := by
    rcases horient with h | h
    · obtain ⟨ε, hε, _, he⟩ := h x hx
      obtain ⟨η, hη, hf, _⟩ := h y hy
      obtain ⟨u, hu, v, hv, hxu, huv, hvy⟩ := two_inner_points hxy hε hη
      obtain ⟨z, hz, hzf, hleft⟩ := first_exit hA (he hu) (hf hv) huv
      have hzI : z ∈ Ioo l r := ⟨hx.2.1.trans (hxu.trans hz.1), hz.2.trans_lt (hvy.trans hy.2.2)⟩
      obtain ⟨δ, hδ, hout, _⟩ := h z ⟨hfront ⟨hzf, hzI⟩, hzI⟩
      obtain ⟨w, hw, hwz⟩ := exists_between (max_lt hz.1 (sub_lt_self z hδ))
      exact (hout ⟨(le_max_right _ _).trans_lt hw, hwz⟩)
        (hleft ⟨(le_max_left _ _).trans_lt hw, hwz⟩)
    · obtain ⟨ε, hε, _, he⟩ := h x hx
      obtain ⟨η, hη, hf, _⟩ := h y hy
      obtain ⟨u, hu, v, hv, hxu, huv, hvy⟩ := two_inner_points hxy hε hη
      obtain ⟨z, hz, hzf, hright⟩ := last_entry hA (he hu) (hf hv) huv
      have hzI : z ∈ Ioo l r :=
        ⟨(hx.2.1.trans hxu).trans_le hz.1, hz.2.trans (hvy.trans hy.2.2)⟩
      obtain ⟨δ, hδ, _, hout⟩ := h z ⟨hfront ⟨hzf, hzI⟩, hzI⟩
      obtain ⟨w, hzw, hw⟩ := exists_between (lt_min hz.2 (lt_add_of_pos_right z hδ))
      exact (hout ⟨hzw, hw.trans_le (min_le_right _ _)⟩)
        (hright ⟨hzw, hw.trans_le (min_le_left _ _)⟩)
  intro x hx y hy
  by_contra hne
  exact (lt_or_gt_of_ne hne).elim (hlt hx hy) (hlt hy hx)

def transverseInside (chart : OpenPartialHomeomorph Plane Plane) (region : Set Plane) : Set ℝ :=
  (fun t : ℝ ↦ ((0 : ℝ), t)) ⁻¹' (chart.source ∩ chart ⁻¹' region)

def transverseBoundaryHits
    (chart : OpenPartialHomeomorph Plane Plane) (region : Set Plane) : Set ℝ :=
  {t | chart (0, t) ∈ frontier region}

def flowBox (a b : ℝ) : Set Plane := Ioo (-a) a ×ˢ Ioo (-b) b

def upperHalfBox (a b : ℝ) : Set Plane := Ioo (-a) a ×ˢ Ioo 0 b

def lowerHalfBox (a b : ℝ) : Set Plane := Ioo (-a) a ×ˢ Ioo (-b) 0

private theorem affine_endpoints_of_horizontal_deriv
    {curve : ℝ → Plane} (hc : Continuous curve) {u v : ℝ} (huv : u < v)
    (hd : ∀ t ∈ Ioo u v, HasDerivAt curve (1, 0) t) :
    (curve v).1 = (curve u).1 + (v - u) ∧ (curve v).2 = (curve u).2 := by
  have hd₁ (t : ℝ) (ht : t ∈ Ioo u v) : HasDerivAt (fun r ↦ (curve r).1) 1 t :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t (hd t ht)
  have hd₂ (t : ℝ) (ht : t ∈ Ioo u v) : HasDerivAt (fun r ↦ (curve r).2) 0 t :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t (hd t ht)
  obtain ⟨t, _, ht⟩ := exists_hasDerivAt_eq_slope (fun t ↦ (curve t).1) (fun _ ↦ 1) huv
    (continuous_fst.comp hc).continuousOn hd₁
  obtain ⟨s, _, hs⟩ := exists_hasDerivAt_eq_slope (fun t ↦ (curve t).2) (fun _ ↦ 0) huv
    (continuous_snd.comp hc).continuousOn hd₂
  have h₁ := (eq_div_iff (sub_ne_zero.mpr huv.ne')).mp ht
  have h₂ := (eq_div_iff (sub_ne_zero.mpr huv.ne')).mp hs
  constructor <;> linarith

/-- A normalized orbit whose endpoints are outside a rectangular flow box passes through
its central transversal whenever it visits the box. Only the unit horizontal velocity
during the visit is required. -/
theorem normalized_orbit_crosses_transversal
    {curve : ℝ → Plane} (hc : Continuous curve) {lo hi τ a b : ℝ} (ha : 0 < a)
    (hlo : curve lo ∉ flowBox a b) (hhi : curve hi ∉ flowBox a b)
    (hτ : τ ∈ Ioo lo hi) (hvisit : curve τ ∈ flowBox a b)
    (hd : ∀ t ∈ Ioo lo hi, curve t ∈ flowBox a b → HasDerivAt curve (1, 0) t) :
    ∃ t ∈ Ioo lo hi, curve t = (0, (curve τ).2) := by
  let D := curve ⁻¹' flowBox a b
  have hD : IsOpen D := (isOpen_Ioo.prod isOpen_Ioo).preimage hc
  have hτD : τ ∈ D := hvisit
  rcases lt_trichotomy (curve τ).1 0 with hn | hz | hp
  · let w := min hi (τ - (curve τ).1)
    have hτw : τ < w := lt_min hτ.2 (by linarith)
    have hwH : w ≤ hi := min_le_left _ _
    have hwT : w ≤ τ - (curve τ).1 := min_le_right _ _
    have hsub : Icc τ w ⊆ D := by
      intro u hu
      by_contra huD
      have hτu : τ < u := lt_of_le_of_ne hu.1 (fun he ↦ huD (he ▸ hτD))
      obtain ⟨z, hz, hzF, hzI⟩ := first_exit hD hτD huD hτu
      have hv := affine_endpoints_of_horizontal_deriv hc hz.1
        (fun t ht ↦ hd t ⟨hτ.1.trans ht.1, ht.2.trans_le (hz.2.trans (hu.2.trans hwH))⟩ (hzI ht))
      have hzMem : curve z ∈ flowBox a b := by
        have hle : z ≤ τ - (curve τ).1 := hz.2.trans (hu.2.trans hwT)
        exact ⟨⟨by linarith [hvisit.1.1, hz.1, hv.1],
            by linarith [ha, hle, hv.1]⟩,
          by rw [hv.2]; exact hvisit.2⟩
      exact ((hD.frontier_eq ▸ hzF).2) hzMem
    have hwMem : w ∈ D := hsub ⟨hτw.le, le_rfl⟩
    have hwhi : w < hi := lt_of_le_of_ne hwH (fun he ↦ hhi (he ▸ hwMem))
    have hws : w = τ - (curve τ).1 := by
      rcases le_total hi (τ - (curve τ).1) with h | h
      · exact (hwhi.ne (min_eq_left h)).elim
      · exact min_eq_right h
    have hv := affine_endpoints_of_horizontal_deriv hc hτw
      (fun t ht ↦ hd t ⟨hτ.1.trans ht.1, ht.2.trans hwhi⟩ (hsub ⟨ht.1.le, ht.2.le⟩))
    refine ⟨w, ⟨hτ.1.trans hτw, hwhi⟩, Prod.ext ?_ hv.2⟩
    linarith [hv.1, hws]
  · exact ⟨τ, hτ, Prod.ext hz rfl⟩
  · let w := max lo (τ - (curve τ).1)
    have hwτ : w < τ := max_lt hτ.1 (by linarith)
    have hwL : lo ≤ w := le_max_left _ _
    have hwT : τ - (curve τ).1 ≤ w := le_max_right _ _
    have hsub : Icc w τ ⊆ D := by
      intro u hu
      by_contra huD
      have huτ : u < τ := lt_of_le_of_ne hu.2 (fun he ↦ huD (he.symm ▸ hτD))
      obtain ⟨z, hz, hzF, hzI⟩ := last_entry hD huD hτD huτ
      have hv := affine_endpoints_of_horizontal_deriv hc hz.2
        (fun t ht ↦ hd t
          ⟨(hwL.trans (hu.1.trans hz.1)).trans_lt ht.1, ht.2.trans hτ.2⟩ (hzI ht))
      have hzMem : curve z ∈ flowBox a b := by
        have hle : τ - (curve τ).1 ≤ z := hwT.trans (hu.1.trans hz.1)
        exact ⟨⟨by linarith [ha, hle, hv.1],
            by linarith [hvisit.1.2, hz.2, hv.1]⟩,
          by rw [← hv.2]; exact hvisit.2⟩
      exact ((hD.frontier_eq ▸ hzF).2) hzMem
    have hwMem : w ∈ D := hsub ⟨le_rfl, hwτ.le⟩
    have hlw : lo < w := lt_of_le_of_ne hwL (fun he ↦ hlo (he.symm ▸ hwMem))
    have hws : w = τ - (curve τ).1 := by
      rcases le_total lo (τ - (curve τ).1) with h | h
      · exact max_eq_right h
      · exact (hlw.ne (max_eq_left h).symm).elim
    have hv := affine_endpoints_of_horizontal_deriv hc hwτ
      (fun t ht ↦ hd t ⟨hlw.trans ht.1, ht.2.trans hτ.2⟩ (hsub ⟨ht.1.le, ht.2.le⟩))
    refine ⟨w, ⟨hlw, hwτ.trans hτ.2⟩, Prod.ext ?_ hv.2.symm⟩
    linarith [hv.1, hws]

private theorem transverseInside_frontier_mapsTo
    (chart : OpenPartialHomeomorph Plane Plane) {region : Set Plane} (hregion : IsOpen region)
    {t : ℝ} (hsource : ((0, t) : Plane) ∈ chart.source)
    (ht : t ∈ frontier (transverseInside chart region)) :
    t ∈ transverseBoundaryHits chart region := by
  let D := chart.source ∩ chart ⁻¹' region
  have hD : IsOpen D := chart.isOpen_inter_preimage hregion
  have hc : Continuous (fun t : ℝ ↦ ((0 : ℝ), t)) := continuous_const.prodMk continuous_id
  have htD : ((0, t) : Plane) ∈ frontier D := hc.frontier_preimage_subset D ht
  rw [hD.frontier_eq] at htD
  change chart (0, t) ∈ frontier region
  rw [hregion.frontier_eq]
  refine ⟨?_, fun h ↦ htD.2 ⟨hsource, h⟩⟩
  have hcl := mem_closure_iff_nhds.mp htD.1
  rw [mem_closure_iff_nhds]
  intro U hU
  obtain ⟨p, hpU, hpD⟩ := hcl (chart ⁻¹' U) ((chart.continuousAt hsource).preimage_mem_nhds hU)
  exact ⟨chart p, hpU, hpD.2⟩

private theorem half_box_subset
    {region side : Set Plane} (hregion : IsOpen region)
    (hside : IsPreconnected side) (hfront : ∀ p ∈ side, p ∉ frontier region)
    (hintersect : (side ∩ region).Nonempty) : side ⊆ region := by
  apply hside.subset_of_closure_inter_subset hregion hintersect
  intro p hp
  by_contra hpreg
  exact hfront p hp.2 (by rw [hregion.frontier_eq]; exact ⟨hp.1, hpreg⟩)

/-- A fixed flow box gives one whole half-box in the region. A moving boundary visit is assumed
to continue to the same horizontal trajectory's central transversal. The input orientations
are the local entrance/exit descriptions at the transversal hits. The conclusion uses actual
planar open sets and images under the flow-box chart. -/
theorem one_halfBox_inside_of_oriented_visits
    (chart : OpenPartialHomeomorph Plane Plane) {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hchart : flowBox a b ⊆ chart.source) {region : Set Plane} (hregion : IsOpen region)
    (hcenter : ∀ s ∈ Ioo (-a) a, chart (s, 0) ∈ frontier region)
    (hvisit : ∀ p ∈ flowBox a b, chart p ∈ frontier region →
      chart (0, p.2) ∈ frontier region)
    (horient : (∀ t ∈ transverseBoundaryHits chart region ∩ Ioo (-b) b,
        Enters (transverseInside chart region) t) ∨
      (∀ t ∈ transverseBoundaryHits chart region ∩ Ioo (-b) b,
        Exits (transverseInside chart region) t)) :
    chart '' upperHalfBox a b ⊆ region ∨ chart '' lowerHalfBox a b ⊆ region := by
  have ha0 : (0 : ℝ) ∈ Ioo (-a) a := ⟨by linarith, ha⟩
  have hb0 : (0 : ℝ) ∈ Ioo (-b) b := ⟨by linarith, hb⟩
  have hrect : IsOpen (flowBox a b) := isOpen_Ioo.prod isOpen_Ioo
  have htran : IsOpen (transverseInside chart region) :=
    (chart.isOpen_inter_preimage hregion).preimage (continuous_const.prodMk continuous_id)
  have hfront : frontier (transverseInside chart region) ∩ Ioo (-b) b ⊆
      transverseBoundaryHits chart region := fun _ ht ↦
    transverseInside_frontier_mapsTo chart hregion (hchart ⟨ha0, ht.2⟩) ht.1
  have hsingle := transversal_hits_subsingleton htran hfront horient
  have hcenter0 : chart (0, 0) ∈ frontier region := hcenter 0 ha0
  have hnoFront (p : Plane) (hp : p ∈ flowBox a b) (hne : p.2 ≠ 0) :
      chart p ∉ frontier region := by
    intro he
    have hpHit : p.2 ∈ transverseBoundaryHits chart region ∩ Ioo (-b) b := ⟨hvisit p hp he, hp.2⟩
    exact hne (hsingle hpHit ⟨hcenter0, hb0⟩)
  have hin : ((chart '' flowBox a b) ∩ region).Nonempty :=
    mem_closure_iff_nhds.mp (frontier_subset_closure hcenter0) _
      ((chart.isOpen_image_of_subset_source hrect hchart).mem_nhds
        (mem_image_of_mem _ (show ((0, 0) : Plane) ∈ flowBox a b from ⟨ha0, hb0⟩)))
  obtain ⟨y, ⟨⟨p, hp, rfl⟩, hpreg⟩⟩ := hin
  have hpne : p.2 ≠ 0 := by
    intro he
    have hpoint : p = (p.1, 0) := Prod.ext rfl he
    exact ((hregion.frontier_eq ▸ hcenter p.1 hp.1).2) (hpoint ▸ hpreg)
  have hsub_upper : upperHalfBox a b ⊆ flowBox a b :=
    fun _ hp' ↦ ⟨hp'.1, (by linarith [hp'.2.1] : -b < _), hp'.2.2⟩
  have hsub_lower : lowerHalfBox a b ⊆ flowBox a b :=
    fun _ hp' ↦ ⟨hp'.1, hp'.2.1, (by linarith [hp'.2.2] : _ < b)⟩
  rcases lt_or_gt_of_ne hpne with hpneg | hppos
  · right
    have hconn : IsPreconnected (chart '' lowerHalfBox a b) :=
      (isPreconnected_Ioo.prod isPreconnected_Ioo).image chart
        (chart.continuousOn.mono (hsub_lower.trans hchart))
    refine half_box_subset hregion hconn ?_ ⟨chart p, mem_image_of_mem _ ⟨hp.1, hp.2.1, hpneg⟩, hpreg⟩
    rintro _ ⟨x, hx, rfl⟩
    exact hnoFront x (hsub_lower hx) hx.2.2.ne
  · left
    have hconn : IsPreconnected (chart '' upperHalfBox a b) :=
      (isPreconnected_Ioo.prod isPreconnected_Ioo).image chart
        (chart.continuousOn.mono (hsub_upper.trans hchart))
    refine half_box_subset hregion hconn ?_ ⟨chart p, mem_image_of_mem _ ⟨hp.1, hppos, hp.2.2⟩, hpreg⟩
    rintro _ ⟨x, hx, rfl⟩
    exact hnoFront x (hsub_upper hx) hx.2.1.ne'

/-- A family of regions satisfying the flow-box crossing hypotheses has a positive common
Lebesgue area lower bound. The lower bound is the smaller area of the two fixed half-boxes. -/
theorem uniform_area_lower_bound_of_oriented_visits
    (chart : OpenPartialHomeomorph Plane Plane) {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hchart : Icc (-a) a ×ˢ Icc (-b) b ⊆ chart.source)
    (region : ℕ → Set Plane) (hregion : ∀ n, IsOpen (region n))
    (hfinite : ∀ n, (volume : Measure Plane) (region n) ≠ ∞)
    (hcenter : ∀ n, ∀ s ∈ Ioo (-a) a, chart (s, 0) ∈ frontier (region n))
    (hvisit : ∀ n, ∀ p ∈ flowBox a b, chart p ∈ frontier (region n) →
      chart (0, p.2) ∈ frontier (region n))
    (horient : ∀ n, (∀ t ∈ transverseBoundaryHits chart (region n) ∩ Ioo (-b) b,
        Enters (transverseInside chart (region n)) t) ∨
      (∀ t ∈ transverseBoundaryHits chart (region n) ∩ Ioo (-b) b,
        Exits (transverseInside chart (region n)) t)) :
    ∃ δ > 0, ∀ n, δ ≤ (volume : Measure Plane).real (region n) := by
  let C := Icc (-a) a ×ˢ Icc (-b) b
  have hc : IsCompact C := isCompact_Icc.prod isCompact_Icc
  have hcImage : IsCompact (chart '' C) :=
    hc.image_of_continuousOn (chart.continuousOn.mono hchart)
  have hpos (T : Set Plane) (hT : T ⊆ C) (hTo : IsOpen T) (hTn : T.Nonempty) :
      0 < (volume : Measure Plane).real (chart '' T) := by
    have hf : (volume : Measure Plane) (chart '' T) < ∞ :=
      (measure_mono (image_mono hT)).trans_lt hcImage.measure_lt_top
    have hz : (volume : Measure Plane) (chart '' T) ≠ 0 :=
      (chart.isOpen_image_of_subset_source hTo (hT.trans hchart)).measure_ne_zero volume
        (hTn.image chart)
    exact ENNReal.toReal_pos hz hf.ne
  have ha0 : (0 : ℝ) ∈ Ioo (-a) a := ⟨by linarith, ha⟩
  have hUpper : upperHalfBox a b ⊆ C := by
    intro p hp
    exact ⟨⟨hp.1.1.le, hp.1.2.le⟩, ⟨by linarith [hp.2.1], hp.2.2.le⟩⟩
  have hLower : lowerHalfBox a b ⊆ C := by
    intro p hp
    exact ⟨⟨hp.1.1.le, hp.1.2.le⟩, ⟨hp.2.1.le, by linarith [hp.2.2]⟩⟩
  have hint : flowBox a b ⊆ chart.source := by
    intro p hp
    exact hchart ⟨⟨hp.1.1.le, hp.1.2.le⟩, ⟨hp.2.1.le, hp.2.2.le⟩⟩
  let areaUpper := (volume : Measure Plane).real (chart '' upperHalfBox a b)
  let areaLower := (volume : Measure Plane).real (chart '' lowerHalfBox a b)
  have hUp : 0 < areaUpper :=
    hpos (upperHalfBox a b) hUpper (isOpen_Ioo.prod isOpen_Ioo)
      ⟨(0, b / 2), ha0, by linarith, by linarith⟩
  have hLo : 0 < areaLower :=
    hpos (lowerHalfBox a b) hLower (isOpen_Ioo.prod isOpen_Ioo)
      ⟨(0, -b / 2), ha0, by linarith, by linarith⟩
  refine ⟨min areaUpper areaLower, lt_min hUp hLo, ?_⟩
  intro n
  rcases one_halfBox_inside_of_oriented_visits chart ha hb hint (hregion n)
      (hcenter n) (hvisit n) (horient n) with hu | hl
  · exact (min_le_left _ _).trans (measureReal_mono hu (hfinite n))
  · exact (min_le_right _ _).trans (measureReal_mono hl (hfinite n))

/-- The flux-contradiction step including the geometric positive area bound. The Green flux
estimate for the Jordan interiors is supplied explicitly. -/
theorem cap_flux_contradiction_of_oriented_visits
    (chart : OpenPartialHomeomorph Plane Plane) {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hchart : Icc (-a) a ×ˢ Icc (-b) b ⊆ chart.source)
    (region : ℕ → Set Plane) (hregion : ∀ n, IsOpen (region n))
    (hfinite : ∀ n, (volume : Measure Plane) (region n) ≠ ∞)
    (hcenter : ∀ n, ∀ s ∈ Ioo (-a) a, chart (s, 0) ∈ frontier (region n))
    (hvisit : ∀ n, ∀ p ∈ flowBox a b, chart p ∈ frontier (region n) →
      chart (0, p.2) ∈ frontier (region n))
    (horient : ∀ n, (∀ t ∈ transverseBoundaryHits chart (region n) ∩ Ioo (-b) b,
        Enters (transverseInside chart (region n)) t) ∨
      (∀ t ∈ transverseBoundaryHits chart (region n) ∩ Ioo (-b) b,
        Exits (transverseInside chart (region n)) t))
    (length : ℕ → ℝ) (C : ℝ) (hlength : Tendsto length atTop (𝓝 0))
    (hflux : ∀ n, (3 / 2 : ℝ) * (volume : Measure Plane).real (region n) ≤ C * length n) :
    False := by
  obtain ⟨δ, hδ, hlower⟩ := uniform_area_lower_bound_of_oriented_visits chart ha hb hchart
    region hregion hfinite hcenter hvisit horient
  exact Geometry.flux_incompatible_with_positive_area_lower_bound
    (fun n ↦ (volume : Measure Plane).real (region n)) length C δ hδ hlength hlower hflux

/-- A unit-area Jacobian collar around an interval of stationary points contains a foot with
an escaping initial point on each transverse arm. The forward maps are sampled at integer times.
The identification of each arm as one orbit is a separate flow-chart fact. -/
theorem exists_stationary_foot_with_two_escaping_arms
    {A : Set Plane} (hA : MeasurableSet A) (hAfinite : (volume : Measure Plane) A ≠ ∞)
    {l r ρ : ℝ} (hlr : l < r) (hρ : 0 < ρ)
    (forward backward : ℕ → Plane → Plane) {rate : ℝ≥0∞} (hrate : rate < 1)
    (hfmeas : ∀ n, Measurable (forward n))
    (hinverse : ∀ n, Function.LeftInverse (backward n) (forward n))
    (hscale : ∀ n, volume (backward n '' A) ≤ rate ^ n * volume A)
    (chart : Plane → Plane) (dChart : Plane → Plane →L[ℝ] Plane)
    (hcmeas : Measurable chart)
    (hchart : MapsTo chart (Ioo (-ρ) ρ ×ˢ Ioo l r) A)
    (hcinj : InjOn chart (Ioo (-ρ) ρ ×ˢ Ioo l r))
    (hcderiv : ∀ p ∈ Ioo (-ρ) ρ ×ˢ Ioo l r, HasFDerivAt chart (dChart p) p)
    (hcdet : ∀ p ∈ Ioo (-ρ) ρ ×ˢ Ioo l r, (dChart p).toLinearMap.det = 1) :
    ∃ t ∈ Ioo l r, chart (0, t) ∈ A ∧
      (∃ b ∈ Ioo (-ρ) 0, chart (b, t) ∈ A ∧ ∃ n, forward n (chart (b, t)) ∉ A) ∧
      (∃ b ∈ Ioo 0 ρ, chart (b, t) ∈ A ∧ ∃ n, forward n (chart (b, t)) ∉ A) := by
  let rectangle := Ioo (-ρ) ρ ×ˢ Ioo l r
  let trapped := {p : Plane | ∀ n, forward n p ∈ A}
  let bad := rectangle ∩ chart ⁻¹' trapped
  have htrapped : (volume : Measure Plane) trapped = 0 :=
    Geometry.measure_forward_trapped_eq_zero volume A forward backward hrate hAfinite hinverse hscale
  have hTm : MeasurableSet trapped := by
    have heq : trapped = ⋂ n, forward n ⁻¹' A := by ext p; simp [trapped]
    rw [heq]
    exact .iInter (fun n ↦ (hfmeas n) hA)
  have hbadm : MeasurableSet bad :=
    (measurableSet_Ioo.prod measurableSet_Ioo).inter (hcmeas hTm)
  have hbadImage : (volume : Measure Plane) (chart '' bad) = 0 := by
    apply measure_mono_null _ htrapped
    rintro p ⟨x, hx, rfl⟩
    exact hx.2
  have hCoV := lintegral_abs_det_fderiv_eq_addHaar_image (volume : Measure Plane) hbadm
    (fun x (hx : x ∈ bad) ↦ (hcderiv x hx.1).hasFDerivWithinAt)
    (hcinj.mono (show bad ⊆ rectangle from inter_subset_left))
  have hbad : (volume : Measure Plane) bad = 0 := by
    have he : (∫⁻ x in bad, ENNReal.ofReal |(dChart x).toLinearMap.det|) =
        ∫⁻ _ in bad, (1 : ℝ≥0∞) := by
      apply setLIntegral_congr_fun hbadm
      intro x hx
      simp [hcdet x hx.1]
    rw [he, setLIntegral_const, one_mul, hbadImage] at hCoV
    exact hCoV
  have hAE : ∀ᵐ p ∂((volume : Measure ℝ).prod volume), p ∉ bad := by
    rw [ae_iff]
    simpa only [not_not, Set.ofPred_mem_eq, ← Measure.volume_eq_prod] using hbad
  have hslices : ∀ᵐ t ∂(volume : Measure ℝ), ∀ᵐ b ∂(volume : Measure ℝ), (b, t) ∉ bad :=
    (Measure.ae_ae_comm hbadm.compl).mp (Measure.ae_ae_of_ae_prod hAE)
  have hI : (volume : Measure ℝ) (Ioo l r) ≠ 0 :=
    isOpen_Ioo.measure_ne_zero volume (nonempty_Ioo.mpr hlr)
  obtain ⟨t, ht, htAE⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae hI (ae_restrict_of_ae hslices)
  have hb (J : Set ℝ) (hJopen : IsOpen J) (hJne : J.Nonempty) (hJ : J ⊆ Ioo (-ρ) ρ) :
      ∃ b ∈ J, chart (b, t) ∈ A ∧ ∃ n, forward n (chart (b, t)) ∉ A := by
    obtain ⟨b, hb, hnot⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae (hJopen.measure_ne_zero volume hJne)
      (ae_restrict_of_ae htAE)
    have hc : (b, t) ∈ rectangle := ⟨hJ hb, ht⟩
    refine ⟨b, hb, hchart hc, ?_⟩
    have hN : chart (b, t) ∉ trapped := fun hh ↦ hnot ⟨hc, hh⟩
    simpa [trapped, not_forall] using hN
  refine ⟨t, ht, hchart ⟨⟨by linarith, hρ⟩, ht⟩, ?_, ?_⟩
  · exact hb (Ioo (-ρ) 0) isOpen_Ioo (nonempty_Ioo.mpr (by linarith))
      (Ioo_subset_Ioo_right hρ.le)
  · exact hb (Ioo 0 ρ) isOpen_Ioo (nonempty_Ioo.mpr hρ)
      (Ioo_subset_Ioo_left (by linarith))

/-- A finite nontrivial chamber tree has a leaf distinct from its root chamber. The tree
hypothesis is provided by topological separation along the chosen crosscuts. -/
theorem exists_chamber_leaf_away_from_root {V : Type*} [Fintype V] [Nontrivial V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hG : G.IsTree) (root : V) :
    ∃ leaf : V, leaf ≠ root ∧ G.degree leaf = 1 := by
  classical
  by_contra! h
  have hdeg (v : V) : 1 ≤ G.degree v :=
    hG.preconnected.minDegree_pos_of_nontrivial.trans_le (G.minDegree_le_degree v)
  have hother (v : V) (hv : v ∈ Finset.univ.erase root) : 2 ≤ G.degree v := by
    have hvroot := (Finset.mem_erase.mp hv).1
    have hn := h v hvroot
    have hh := hdeg v
    omega
  have hsum : 2 * (Fintype.card V - 1) ≤
      ∑ v ∈ Finset.univ.erase root, G.degree v := by
    calc
      2 * (Fintype.card V - 1) = ∑ _v ∈ Finset.univ.erase root, (2 : ℕ) := by
        simp [Nat.mul_comm]
      _ ≤ _ := Finset.sum_le_sum hother
  have heq := G.sum_degrees_eq_twice_card_edges
  have hcard := hG.card_edgeFinset
  have hsplit := Finset.sum_erase_add
    (s := Finset.univ) (f := fun v ↦ G.degree v) (Finset.mem_univ root)
  change (∑ v ∈ Finset.univ.erase root, G.degree v) + G.degree root =
    ∑ v, G.degree v at hsplit
  rw [heq] at hsplit
  have hroot := hdeg root
  omega

/-- The critical values of a differentiable one-dimensional restriction have measure zero. -/
theorem measure_image_of_zero_derivative (q : ℝ → ℝ) (s : Set ℝ)
    (hderiv : ∀ x ∈ s, HasDerivAt q 0 x) :
    (volume : Measure ℝ) (q '' s) = 0 := by
  apply addHaar_image_eq_zero_of_det_fderivWithin_eq_zero (volume : Measure ℝ)
    (f' := fun _ ↦ (0 : ℝ →L[ℝ] ℝ))
  · intro x hx
    simpa using (hderiv x hx).hasFDerivAt.hasFDerivWithinAt (s := s)
  · intro _ _
    simp

/-- Nonconstant values along a nonnegative continuous transversal include a strictly positive
value outside a null exceptional set and any specified finite list of cut or previous-level
values. The role of Sard's theorem on the two-dimensional domain is the explicit null hypothesis. -/
theorem exists_positive_transverse_value_avoiding
    (q : ℝ → ℝ) {l r : ℝ} (hlr : l < r) (hcont : ContinuousOn q (Icc l r))
    (hvalue : q l ≠ q r) (hnonneg : ∀ x ∈ Icc l r, 0 ≤ q x)
    (bad : Set ℝ) (hbad : (volume : Measure ℝ) bad = 0) (forbidden : Finset ℝ) :
    ∃ x ∈ Icc l r, 0 < q x ∧ q x ∉ bad ∧ q x ∉ forbidden := by
  let special := bad ∪ (forbidden : Set ℝ)
  have hforbidden : (volume : Measure ℝ) (forbidden : Set ℝ) = 0 :=
    forbidden.finite_toSet.countable.measure_zero volume
  have hnull : (volume : Measure ℝ) special = 0 := by
    apply le_antisymm _ bot_le
    calc
      (volume : Measure ℝ) special ≤ (volume : Measure ℝ) bad + volume (forbidden : Set ℝ) :=
        measure_union_le _ _
      _ = 0 := by rw [hbad, hforbidden, add_zero]
  let J := Ioo (min (q l) (q r)) (max (q l) (q r))
  have hj : J.Nonempty := nonempty_Ioo.mpr (min_lt_max.mpr hvalue)
  have hjm : (volume : Measure ℝ) J ≠ 0 := isOpen_Ioo.measure_ne_zero volume hj
  have hae : ∀ᵐ y ∂(volume : Measure ℝ), y ∉ special := by
    rw [ae_iff]
    simpa only [not_not, Set.ofPred_mem_eq] using hnull
  obtain ⟨y, hy, hyn⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae hjm (ae_restrict_of_ae hae)
  have hqc : ContinuousOn q (uIcc l r) := by simpa [uIcc_of_le hlr.le] using hcont
  have hyspan : y ∈ uIcc (q l) (q r) := ⟨hy.1.le, hy.2.le⟩
  obtain ⟨x, hx, rfl⟩ := intermediate_value_uIcc hqc hyspan
  have hx' : x ∈ Icc l r := by simpa [uIcc_of_le hlr.le] using hx
  have hmin : 0 ≤ min (q l) (q r) :=
    le_min (hnonneg l ⟨le_rfl, hlr.le⟩) (hnonneg r ⟨hlr.le, le_rfl⟩)
  exact ⟨x, hx', hmin.trans_lt hy.1, fun h ↦ hyn (Or.inl h), fun h ↦ hyn (Or.inr h)⟩

/-- A connected regular level with a value different from every chamber barrier stays
in the chamber containing any one of its points. -/
theorem level_stays_in_chamber
    {X : Type*} [TopologicalSpace X] {cap barriers level : Set X} {q : X → ℝ} {c : ℝ} {x : X}
    (hpre : IsPreconnected level) (hx : x ∈ level) (hin : level ⊆ cap)
    (hlevel : ∀ y ∈ level, q y = c) (hbar : ∀ y ∈ barriers, q y ≠ c) :
    level ⊆ connectedComponentIn (cap \ barriers) x :=
  hpre.subset_connectedComponentIn hx
    (fun y hy ↦ ⟨hin hy, fun hyb ↦ hbar y hyb (hlevel y hy)⟩)

/-- A bounded swirl cannot put a positive angular-momentum level arbitrarily near the axis. -/
theorem positive_level_distance_from_axis {S U c M : ℝ}
    (hS : 0 ≤ S) (hM : 0 < M) (hU : |U| ≤ M)
    (hq : 4 * S ^ 2 * U ^ 2 = c) :
    Real.sqrt c / (2 * M) ≤ S := by
  apply (div_le_iff₀ (by positivity : 0 < 2 * M)).mpr
  have hs : (2 * S * |U|) ^ 2 = c := by
    rw [← hq, mul_pow, mul_pow, sq_abs]
    ring
  have hsqrt : Real.sqrt c = 2 * S * |U| := by
    rw [← hs, Real.sqrt_sq (by positivity)]
  rw [hsqrt]
  calc
    2 * S * |U| ≤ 2 * S * M := mul_le_mul_of_nonneg_left hU (by positivity)
    _ = S * (2 * M) := by ring

end CriticalEuler.CapGeometry

#print axioms CriticalEuler.CapGeometry.transversal_hits_subsingleton
#print axioms CriticalEuler.CapGeometry.exists_stationary_foot_with_two_escaping_arms
#print axioms CriticalEuler.CapGeometry.one_halfBox_inside_of_oriented_visits
#print axioms CriticalEuler.CapGeometry.uniform_area_lower_bound_of_oriented_visits
#print axioms CriticalEuler.CapGeometry.cap_flux_contradiction_of_oriented_visits
#print axioms CriticalEuler.CapGeometry.normalized_orbit_crosses_transversal
#print axioms CriticalEuler.CapGeometry.exists_chamber_leaf_away_from_root
#print axioms CriticalEuler.CapGeometry.measure_image_of_zero_derivative
#print axioms CriticalEuler.CapGeometry.exists_positive_transverse_value_avoiding
#print axioms CriticalEuler.CapGeometry.level_stays_in_chamber
#print axioms CriticalEuler.CapGeometry.positive_level_distance_from_axis
