import CapLevels

/-! Local interval coordinates give a global coordinate on a compact connected level. -/

open Set Filter
open scoped Topology

namespace CriticalEuler.GlobalRegularArc

variable {X : Type*} [TopologicalSpace X]

/-- A local coordinate whose image is an interval, including one-sided intervals. -/
def HasLocalIntervalCoordinates (a : X → ℝ) : Prop :=
  ∀ x, ∃ U : Set X, U ∈ 𝓝 x ∧ Convex ℝ (a '' U) ∧
    ∃ g : ℝ → X, ContinuousOn g (a '' U) ∧ LeftInvOn g a U

private def Joined (a : X → ℝ) (x y : X) : Prop :=
  ∃ g : ℝ → X, ContinuousOn g (uIcc (a x) (a y)) ∧
    LeftInvOn a g (uIcc (a x) (a y)) ∧ g (a x) = x ∧ g (a y) = y

private theorem joined_refl (a : X → ℝ) (x : X) : Joined a x x := by
  refine ⟨fun _ ↦ x, continuousOn_const, ?_, rfl, rfl⟩
  intro t ht
  have h : t = a x := by simpa [uIcc] using ht
  exact h.symm

private theorem Joined.symm {a : X → ℝ} {x y : X} (h : Joined a x y) : Joined a y x := by
  rw [Joined, uIcc_comm]
  obtain ⟨g, hg, hi, hx, hy⟩ := h
  exact ⟨g, hg, hi, hy, hx⟩

private theorem lifts_agree [T2Space X] {a : X → ℝ} (hLocal : HasLocalIntervalCoordinates a)
    {I : Set ℝ} (hI : IsConnected I) {f g : ℝ → X}
    (hf : ContinuousOn f I) (hg : ContinuousOn g I) (hf₀ : LeftInvOn a f I)
    (hg₀ : LeftInvOn a g I) {t : ℝ} (ht : t ∈ I) (heq : f t = g t) :
    EqOn f g I := by
  letI : ConnectedSpace I := isConnected_iff_connectedSpace.mp hI
  let E : Set I := {x | f x = g x}
  have hfc : Continuous (fun x : I ↦ f x) := continuousOn_iff_continuous_domRestrict.mp hf
  have hgc : Continuous (fun x : I ↦ g x) := continuousOn_iff_continuous_domRestrict.mp hg
  have hc : IsClosed E := isClosed_eq hfc hgc
  have ho : IsOpen E := by
    apply isOpen_iff_mem_nhds.mpr
    intro x hx
    obtain ⟨U, hU, _, k, _, hk⟩ := hLocal (f x)
    have hx' : f x = g x := hx
    have hU' : U ∈ 𝓝 (g x) := hx' ▸ hU
    filter_upwards [hfc.continuousAt.eventually hU, hgc.continuousAt.eventually hU'] with z hz hz'
    change f z ∈ U at hz
    change g z ∈ U at hz'
    exact hk.injOn hz hz' ((hf₀ z.2).trans (hg₀ z.2).symm)
  have hE : E = univ := (show IsClopen E from ⟨hc, ho⟩).eq_univ ⟨⟨t, ht⟩, heq⟩
  intro r hr
  have hh : (⟨r, hr⟩ : I) ∈ E := by rw [hE]; exact mem_univ _
  exact hh

private theorem Joined.trans [T2Space X] {a : X → ℝ} (hLocal : HasLocalIntervalCoordinates a)
    {x y z : X} (hxy : Joined a x y) (hyz : Joined a y z) : Joined a x z := by
  classical
  obtain ⟨f, hf, hf₀, hfx, hfy⟩ := hxy
  obtain ⟨g, hg, hg₀, hgy, hgz⟩ := hyz
  let I := uIcc (a x) (a y)
  let J := uIcc (a y) (a z)
  have hyI : a y ∈ I := right_mem_uIcc
  have hyJ : a y ∈ J := left_mem_uIcc
  have hc : IsConnected (I ∩ J) :=
    ⟨⟨a y, hyI, hyJ⟩, ((convex_uIcc _ _).inter (convex_uIcc _ _)).isPreconnected⟩
  have heq := lifts_agree hLocal hc (hf.mono inter_subset_left) (hg.mono inter_subset_right)
    (fun _ hu ↦ hf₀ hu.1) (fun _ hu ↦ hg₀ hu.2) ⟨hyI, hyJ⟩ (hfy.trans hgy.symm)
  let r := I.piecewise f g
  have hrI : EqOn r f I := fun _ ht ↦ piecewise_eq_of_mem _ _ _ ht
  have hrJ : EqOn r g J := by
    intro t ht
    by_cases h : t ∈ I
    · exact (hrI h).trans (heq ⟨h, ht⟩)
    · exact piecewise_eq_of_notMem _ _ _ h
  have hCont : ContinuousOn r (I ∪ J) :=
    (hf.congr hrI).union_of_isClosed (hg.congr hrJ) isClosed_Icc isClosed_Icc
  refine ⟨r, hCont.mono uIcc_subset_uIcc_union_uIcc, ?_,
    (hrI left_mem_uIcc).trans hfx, (hrJ right_mem_uIcc).trans hgz⟩
  intro t ht
  rcases (uIcc_subset_uIcc_union_uIcc ht : t ∈ I ∪ J) with hi | hj
  · rw [hrI hi]; exact hf₀ hi
  · rw [hrJ hj]; exact hg₀ hj

private theorem locally_joined {a : X → ℝ} (hLocal : HasLocalIntervalCoordinates a) (x : X) :
    ∀ᶠ y in 𝓝 x, Joined a x y := by
  obtain ⟨U, hU, hconv, g, hg, hInv⟩ := hLocal x
  have hx : x ∈ U := mem_of_mem_nhds hU
  filter_upwards [hU] with y hy
  refine ⟨g, hg.mono (hconv.ordConnected.uIcc_subset (mem_image_of_mem a hx) (mem_image_of_mem a hy)),
    ?_, hInv hx, hInv hy⟩
  intro t ht
  obtain ⟨p, hp, rfl⟩ := hconv.ordConnected.uIcc_subset
    (mem_image_of_mem a hx) (mem_image_of_mem a hy) ht
  simp [hInv hp]

/-- Connectedness makes a locally interval-valued coordinate globally injective. -/
theorem injective_of_local_interval_coordinates [T2Space X] [PreconnectedSpace X]
    {a : X → ℝ} (hLocal : HasLocalIntervalCoordinates a) : Function.Injective a := by
  intro x y hxy
  let E : Set X := {z | Joined a x z}
  have ho : IsOpen E := by
    apply isOpen_iff_mem_nhds.mpr
    intro z hz
    exact (locally_joined hLocal z).mono fun _ hw ↦ Joined.trans hLocal hz hw
  have hc : IsClosed E := by
    apply isOpen_compl_iff.mp
    apply isOpen_iff_mem_nhds.mpr
    intro z hz
    exact (locally_joined hLocal z).mono fun _ hw hwE ↦ hz (Joined.trans hLocal hwE hw.symm)
  have hn : E.Nonempty := ⟨x, joined_refl a x⟩
  have hE : E = univ := (show IsClopen E from ⟨hc, ho⟩).eq_univ hn
  have hy : y ∈ E := by rw [hE]; exact mem_univ _
  obtain ⟨g, _, _, hxg, hyg⟩ := hy
  exact hxg.symm.trans ((congrArg g hxy).trans hyg)

/-- A continuous local interval coordinate is the actual global coordinate on a compact
connected Hausdorff space. Its image is a closed real interval. -/
theorem homeomorph_Icc_of_local_interval_coordinates [T2Space X] [CompactSpace X] [ConnectedSpace X]
    {a : X → ℝ} (ha : Continuous a) (hLocal : HasLocalIntervalCoordinates a) :
    ∃ l r : ℝ, l ≤ r ∧ ∃ e : X ≃ₜ (Icc l r), ∀ x, (e x : ℝ) = a x := by
  let I := range a
  have hI : IsCompact I := isCompact_range ha
  have hC : IsConnected I := isConnected_range ha
  obtain ⟨l, hl, hmin⟩ := hI.exists_isMinOn hC.1 continuous_id.continuousOn
  obtain ⟨r, hr, hmax⟩ := hI.exists_isMaxOn hC.1 continuous_id.continuousOn
  have hlr : l ≤ r := hmin hr
  have heq : I = Icc l r :=
    Subset.antisymm (fun _ h ↦ ⟨hmin h, hmax h⟩) (hC.2.ordConnected.out hl hr)
  have hmap (x : X) : a x ∈ Icc l r := heq ▸ mem_range_self x
  let m : X → Icc l r := fun x ↦ ⟨a x, hmap x⟩
  have hi := injective_of_local_interval_coordinates hLocal
  have hm : Function.Bijective m := by
    refine ⟨fun x y h ↦ hi (congrArg Subtype.val h), ?_⟩
    intro t
    have ht : (t : ℝ) ∈ I := heq.symm ▸ t.2
    obtain ⟨x, hx⟩ := ht
    exact ⟨x, Subtype.ext hx⟩
  let E := Equiv.ofBijective m hm
  have hE : Continuous E := ha.subtype_mk hmap
  exact ⟨l, r, hlr, hE.homeoOfEquivCompactToT2, fun _ ↦ rfl⟩


private theorem local_interval_coordinates_of_compact_curve
    {a : X → ℝ} {x : X} {J : Set ℝ} (hJ : IsCompact J) (hconv : Convex ℝ J)
    {γ : ℝ → X} (hγ : ContinuousOn γ J) (haγ : ContinuousOn (a ∘ γ) J)
    (hinj : InjOn (a ∘ γ) J) (hnhd : γ '' J ∈ 𝓝 x) :
    ∃ U : Set X, U ∈ 𝓝 x ∧ Convex ℝ (a '' U) ∧
      ∃ g : ℝ → X, ContinuousOn g (a '' U) ∧ LeftInvOn g a U := by
  classical
  let U := γ '' J
  let V := a '' U
  have hV : V = (a ∘ γ) '' J := image_image a γ J
  have hVc : Convex ℝ V := by
    rw [hV]
    exact (hconv.isPreconnected.image _ haγ).ordConnected.convex
  let e : J → V := fun t ↦ ⟨a (γ t), mem_image_of_mem _ (mem_image_of_mem _ t.2)⟩
  have he : Function.Bijective e := by
    refine ⟨fun s t h ↦ Subtype.ext (hinj s.2 t.2 (congrArg Subtype.val h)), ?_⟩
    rintro ⟨v, hv⟩
    rw [hV] at hv
    obtain ⟨t, ht, heq⟩ := hv
    exact ⟨⟨t, ht⟩, Subtype.ext heq⟩
  let E := Equiv.ofBijective e he
  haveI : CompactSpace J := isCompact_iff_compactSpace.mp hJ
  have hE : Continuous E := (continuousOn_iff_continuous_domRestrict.mp haγ).subtype_mk _
  let H := hE.homeoOfEquivCompactToT2
  let g₀ := fun v : V ↦ γ (H.symm v)
  have hg₀ : Continuous g₀ :=
    (continuousOn_iff_continuous_domRestrict.mp hγ).comp H.symm.continuous
  let g := Function.extend (Subtype.val : V → ℝ) g₀ (fun _ ↦ x)
  have hg (v : V) : g v = g₀ v := Subtype.val_injective.extend_apply _ _ _
  refine ⟨U, hnhd, hVc, g, ?_, ?_⟩
  · exact continuousOn_iff_continuous_domRestrict.mpr (hg₀.congr fun v ↦ (hg v).symm)
  · rintro _ ⟨t, ht, rfl⟩
    change g (H ⟨t, ht⟩) = γ t
    rw [hg]
    change γ ↑(H.symm (H ⟨t, ht⟩)) = γ t
    rw [H.symm_apply_apply]


namespace Planar

open CapLevels HalfDiskFlux

private theorem apply_derivative_coordinate_form (q : Scalar) (p v : Plane) :
    fderiv ℝ q p v = first q p * v.1 + second q p * v.2 := by
  have heq : v = v.1 • ((1, 0) : Plane) + v.2 • ((0, 1) : Plane) := by
    apply Prod.ext <;> simp
  conv_lhs => rw [heq]
  rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  unfold first second
  ring

private theorem common_kernel_eq_zero {q a : Scalar} {p v : Plane}
    (hdet : first q p * second a p - second q p * first a p ≠ 0)
    (hq : fderiv ℝ q p v = 0) (ha : fderiv ℝ a p v = 0) : v = 0 := by
  rw [apply_derivative_coordinate_form] at hq ha
  have hx : (first q p * second a p - second q p * first a p) * v.1 = 0 := by
    linear_combination second a p * hq - second q p * ha
  have hy : (first q p * second a p - second q p * first a p) * v.2 = 0 := by
    linear_combination first q p * ha - first a p * hq
  exact Prod.ext ((mul_eq_zero.mp hx).resolve_left hdet) ((mul_eq_zero.mp hy).resolve_left hdet)

private theorem local_pair_coordinates {q a : Scalar} {p : Plane}
    (hq : ContDiffAt ℝ 1 q p) (ha : ContDiffAt ℝ 1 a p)
    (hdet : first q p * second a p - second q p * first a p ≠ 0) :
    ∃ e : OpenPartialHomeomorph Plane Plane, p ∈ e.source ∧ ∀ x, e x = (q x, a x) := by
  let A := (fderiv ℝ q p).prod (fderiv ℝ a p)
  have hA : HasFDerivAt (fun x ↦ (q x, a x)) A p :=
    (hq.differentiableAt one_ne_zero).hasFDerivAt.prodMk (ha.differentiableAt one_ne_zero).hasFDerivAt
  have hker : A.ker = ⊥ := by
    apply LinearMap.ker_eq_bot'.mpr
    intro v hv
    exact common_kernel_eq_zero hdet (congrArg Prod.fst hv) (congrArg Prod.snd hv)
  have hrange : A.range = ⊤ :=
    LinearMap.range_eq_top.mpr (LinearMap.injective_iff_surjective.mp (LinearMap.ker_eq_bot.mp hker))
  let E := ContinuousLinearEquiv.ofBijective A hker hrange
  have hA' : HasFDerivAt (fun x ↦ (q x, a x)) (E : Plane →L[ℝ] Plane) p := hA
  have h := hq.prodMk ha
  exact ⟨h.toOpenPartialHomeomorph _ hA' one_ne_zero,
    h.mem_toOpenPartialHomeomorph_source hA' one_ne_zero, fun _ ↦ rfl⟩

private structure LocalLevelCurve (D : Set Plane) (a : Scalar) (p : Plane) where
  interval : Set ℝ
  compact : IsCompact interval
  convex : Convex ℝ interval
  nontrivial : interval.Nontrivial
  curve : ℝ → Plane
  continuous : ContinuousOn curve interval
  continuous_coordinate : ContinuousOn (a ∘ curve) interval
  injective_coordinate : InjOn (a ∘ curve) interval
  into_level : MapsTo curve interval D
  through_point : p ∈ curve '' interval
  covers_level : ∀ᶠ x in 𝓝 p, x ∈ D → x ∈ curve '' interval

private theorem interior_local_level_curve {U a : Scalar} {L c : ℝ} {p : Plane}
    (hp : p ∈ diskLevel U L c) (hpI : p ∈ areaHalfDiskInterior L)
    (hq : ContDiffAt ℝ 1 (angularMomentumSq U) p) (ha : ContDiffAt ℝ 1 a p)
    (hdet : first (angularMomentumSq U) p * second a p -
      second (angularMomentumSq U) p * first a p ≠ 0) :
    Nonempty (LocalLevelCurve (diskLevel U L c) a p) := by
  let q := angularMomentumSq U
  let V := areaHalfDiskInterior L
  let S := diskLevel U L c
  have hV : IsOpen V := by
    change IsOpen ({b : Plane | 0 < b.1} ∩ {b : Plane | diskRadiusSq b < L ^ 2})
    exact (isOpen_lt continuous_const continuous_fst).inter
      (isOpen_lt (by unfold diskRadiusSq; fun_prop : Continuous diskRadiusSq) continuous_const)
  obtain ⟨e, hs, he⟩ := local_pair_coordinates hq ha hdet
  let l := fun t : ℝ ↦ (c, t)
  let b := a p
  have hlC : Continuous l := by unfold l; fun_prop
  have hl₀ : l b = e p := by rw [he]; exact Prod.ext hp.2.symm rfl
  have hlI : l b ∈ e.target := hl₀.symm ▸ e.map_source hs
  have hγ₀ : e.symm (l b) = p := by rw [hl₀, e.left_inv hs]
  have ht : ∀ᶠ t in 𝓝 b, l t ∈ e.target :=
    hlC.continuousAt.eventually (e.open_target.mem_nhds hlI)
  have hγC : ContinuousAt (e.symm ∘ l) b :=
    ((e.continuousOn_symm _ hlI).continuousAt (e.open_target.mem_nhds hlI)).comp hlC.continuousAt
  have hVb : (e.symm ∘ l) b ∈ V := by
    change e.symm (l b) ∈ V
    rwa [hγ₀]
  have hVt : ∀ᶠ t in 𝓝 b, e.symm (l t) ∈ V := hγC.eventually (hV.mem_nhds hVb)
  obtain ⟨r, hr, hrB⟩ := Metric.mem_nhds_iff.mp (ht.and hVt)
  let J := Icc (b - r / 2) (b + r / 2)
  let γ : ℝ → Plane := e.symm ∘ l
  have hball : J ⊆ Metric.ball b r := by
    intro x hx
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    change b - r / 2 ≤ x ∧ x ≤ b + r / 2 at hx
    constructor <;> linarith only [hx.1, hx.2, hr]
  have hj (t : ℝ) (htj : t ∈ J) : l t ∈ e.target ∧ γ t ∈ V := hrB (hball htj)
  have hj₀ : b ∈ J := ⟨by linarith, by linarith⟩
  have hγC' : ContinuousOn γ J := e.continuousOn_symm.comp hlC.continuousOn (fun _ ht ↦ (hj _ ht).1)
  have heγ (t : ℝ) (htj : t ∈ J) : (q (γ t), a (γ t)) = (c, t) := by
    have h := e.right_inv (hj t htj).1
    rw [he] at h
    exact h
  have hcoord : EqOn (a ∘ γ) id J := fun t ht ↦ congrArg Prod.snd (heγ t ht)
  have hJne : J.Nontrivial := by
    refine ⟨b - r / 2, ⟨le_rfl, by linarith⟩, b + r / 2, ⟨by linarith, le_rfl⟩, ?_⟩
    exact ne_of_lt (by linarith)
  refine ⟨⟨J, isCompact_Icc, convex_Icc _ _, hJne, γ, hγC',
    continuousOn_id.congr hcoord, fun x hx y hy h ↦ (hcoord hx).symm.trans (h.trans (hcoord hy)),
    ?_, ⟨b, hj₀, hγ₀⟩, ?_⟩⟩
  · intro t h
    have hinside := (hj t h).2
    exact ⟨⟨hinside.1.le, hinside.2.le⟩, congrArg Prod.fst (heγ t h)⟩
  · have hN : Ioo (b - r / 2) (b + r / 2) ∈ 𝓝 b :=
      isOpen_Ioo.mem_nhds ⟨by linarith, by linarith⟩
    filter_upwards [e.open_source.mem_nhds hs, ha.continuousAt.eventually hN] with x hx hx'
    intro hxl
    refine ⟨a x, Ioo_subset_Icc_self hx', ?_⟩
    change e.symm (c, a x) = x
    rw [← hxl.2, ← he]
    exact e.left_inv hx

private theorem boundary_local_level_curve {U a : Scalar} {L c z : ℝ}
    (hz : z ∈ Ioo (-L) L) (hp : curvedBoundary L z ∈ diskLevel U L c)
    (hq : ContDiffAt ℝ 1 (angularMomentumSq U) (curvedBoundary L z))
    (ha : ContDiffAt ℝ 1 a (curvedBoundary L z))
    (hdet : first (angularMomentumSq U) (curvedBoundary L z) * second a (curvedBoundary L z) -
      second (angularMomentumSq U) (curvedBoundary L z) * first a (curvedBoundary L z) ≠ 0)
    (hboundary : deriv (angularMomentumSq U ∘ curvedBoundary L) z ≠ 0) :
    Nonempty (LocalLevelCurve (diskLevel U L c) a (curvedBoundary L z)) := by
  let q := angularMomentumSq U
  let p := curvedBoundary L z
  let b := L ^ 2
  obtain ⟨γ, hγ₀, hγ, _, hργ, hgraph, hhalf⟩ := curvedBoundary_level_half_arc hz hq hboundary
  change γ b = p at hγ₀
  have hqd : DifferentiableAt ℝ q (γ b) := hγ₀.symm ▸ hq.differentiableAt one_ne_zero
  have had : ContDiffAt ℝ 1 a (γ b) := hγ₀.symm ▸ ha
  have hA : ContDiffAt ℝ 1 (a ∘ γ) b := had.comp b hγ
  have hγd := (hγ.differentiableAt one_ne_zero).hasDerivAt
  have hqChain := hqd.hasFDerivAt.comp_hasDerivAt b hγd
  have hAChain := (had.differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt b hγd
  have hρChain := (diskRadiusSq_hasFDerivAt (γ b)).comp_hasDerivAt b hγd
  have hq₀ : HasDerivAt (q ∘ γ) 0 b :=
    (hasDerivAt_const b (q p)).congr_of_eventuallyEq (hhalf.mono fun _ h ↦ h.1)
  have hρ₁ : HasDerivAt (diskRadiusSq ∘ γ) 1 b := by
    rw [show diskRadiusSq ∘ γ = id from funext hργ]
    exact hasDerivAt_id b
  have hne : deriv (a ∘ γ) b ≠ 0 := by
    intro he
    have hqV : fderiv ℝ q p (deriv γ b) = 0 := by
      rw [← hγ₀]; exact hqChain.unique hq₀
    have hAV : fderiv ℝ a p (deriv γ b) = 0 := by
      rw [← hγ₀, ← hAChain.deriv, he]
    have hV := common_kernel_eq_zero hdet hqV hAV
    have hρV := hρChain.unique hρ₁
    rw [hV, map_zero] at hρV
    norm_num at hρV
  have hAd : ContinuousAt (deriv (a ∘ γ)) b :=
    (hA.derivWithin (m := 0) (by norm_num)).continuousAt
  have hsign : (∀ᶠ t in 𝓝 b, 0 < deriv (a ∘ γ) t) ∨
      (∀ᶠ t in 𝓝 b, deriv (a ∘ γ) t < 0) := by
    rcases lt_or_gt_of_ne hne with hn | hp
    · exact Or.inr (hAd.eventually (isOpen_Iio.mem_nhds hn))
    · exact Or.inl (hAd.eventually (isOpen_Ioi.mem_nhds hp))
  have hcontγ : ∀ᶠ t in 𝓝 b, ContinuousAt γ t :=
    (hγ.eventually (by simp)).mono fun _ h ↦ h.continuousAt
  have hcontA : ∀ᶠ t in 𝓝 b, ContinuousAt (a ∘ γ) t :=
    (hA.eventually (by simp)).mono fun _ h ↦ h.continuousAt
  have hsmall : ∃ r > 0, (∀ t ∈ Metric.ball b r, q (γ t) = q p ∧
      ((γ t ∈ areaHalfDisk L) ↔ t ≤ b) ∧ ContinuousAt γ t ∧ ContinuousAt (a ∘ γ) t) ∧
      ((∀ t ∈ Metric.ball b r, 0 < deriv (a ∘ γ) t) ∨
        (∀ t ∈ Metric.ball b r, deriv (a ∘ γ) t < 0)) := by
    have hCommon : ∀ᶠ t in 𝓝 b, q (γ t) = q p ∧
        ((γ t ∈ areaHalfDisk L) ↔ t ≤ b) ∧ ContinuousAt γ t ∧ ContinuousAt (a ∘ γ) t := by
      filter_upwards [hhalf, hcontγ, hcontA] with t ht hct hact
      exact ⟨ht.1, ht.2.1, hct, hact⟩
    rcases hsign with h | h
    · obtain ⟨r, hr, hsub⟩ := Metric.mem_nhds_iff.mp (hCommon.and h)
      exact ⟨r, hr, fun _ ht ↦ (hsub ht).1, Or.inl (fun _ ht ↦ (hsub ht).2)⟩
    · obtain ⟨r, hr, hsub⟩ := Metric.mem_nhds_iff.mp (hCommon.and h)
      exact ⟨r, hr, fun _ ht ↦ (hsub ht).1, Or.inr (fun _ ht ↦ (hsub ht).2)⟩
  obtain ⟨r, hr, hJ, hsignJ⟩ := hsmall
  let J := Icc (b - r / 2) b
  have hbJ : b ∈ J := ⟨by linarith, le_rfl⟩
  have hsub : J ⊆ Metric.ball b r := by
    intro t ht
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    change b - r / 2 ≤ t ∧ t ≤ b at ht
    constructor <;> linarith only [ht.1, ht.2, hr]
  have hγC : ContinuousOn γ J := fun _ ht ↦ (hJ _ (hsub ht)).2.2.1.continuousWithinAt
  have hAC : ContinuousOn (a ∘ γ) J := fun _ ht ↦ (hJ _ (hsub ht)).2.2.2.continuousWithinAt
  have hai : InjOn (a ∘ γ) J := by
    rcases hsignJ with h | h
    · exact (strictMonoOn_of_deriv_pos (convex_Icc _ _) hAC
        (fun t ht ↦ h t (hsub (interior_subset ht)))).injOn
    · exact (strictAntiOn_of_deriv_neg (convex_Icc _ _) hAC
        (fun t ht ↦ h t (hsub (interior_subset ht)))).injOn
  have hJne : J.Nontrivial :=
    ⟨b - r / 2, ⟨le_rfl, by linarith⟩, b, hbJ, ne_of_lt (by linarith)⟩
  refine ⟨⟨J, isCompact_Icc, convex_Icc _ _, hJne, γ, hγC, hAC, hai, ?_, ⟨b, hbJ, hγ₀⟩, ?_⟩⟩
  · intro t ht
    have hm := hJ t (hsub ht)
    exact ⟨hm.2.1.mpr ht.2, hm.1.trans hp.2⟩
  · have hR : Continuous diskRadiusSq := by unfold diskRadiusSq; fun_prop
    have hRp : diskRadiusSq p = b := by rw [← hγ₀, hργ]
    have hN : diskRadiusSq p ∈ Ioi (b - r / 2) := by
      rw [hRp]
      change b - r / 2 < b
      linarith
    filter_upwards [hgraph, hR.continuousAt.eventually (isOpen_Ioi.mem_nhds hN)] with x hx hρ
    intro hxl
    have he : q x = q p := hxl.2.trans hp.2.symm
    exact ⟨diskRadiusSq x, ⟨hρ.le, hxl.1.2⟩, (hx.mp he).symm⟩


private theorem local_interval_coordinates_of_component
    {D : Set Plane} {a : Scalar} {p₀ : Plane}
    (hlocal : ∀ p ∈ D, Nonempty (LocalLevelCurve D a p)) :
    HasLocalIntervalCoordinates (fun x : connectedComponentIn D p₀ ↦ a x) := by
  classical
  let K := connectedComponentIn D p₀
  intro p
  have hpD := connectedComponentIn_subset D p₀ p.2
  obtain ⟨C⟩ := hlocal p hpD
  have hpre : IsPreconnected (C.curve '' C.interval) :=
    C.convex.isPreconnected.image _ C.continuous
  have hsub : C.curve '' C.interval ⊆ K := by
    have hs := hpre.subset_connectedComponentIn C.through_point (image_subset_iff.mpr C.into_level)
    exact hs.trans (le_of_eq (connectedComponentIn_eq p.2).symm)
  let g₀ : C.interval → K := fun t ↦ ⟨C.curve t, hsub (mem_image_of_mem _ t.2)⟩
  let g : ℝ → K := Function.extend (Subtype.val : C.interval → ℝ) g₀ (fun _ ↦ p)
  have hg (t : ℝ) (ht : t ∈ C.interval) : (g t : Plane) = C.curve t := by
    have h : g (⟨t, ht⟩ : C.interval) = g₀ ⟨t, ht⟩ :=
      Subtype.val_injective.extend_apply _ _ _
    exact congrArg Subtype.val h
  have hg₀ : Continuous g₀ := (continuousOn_iff_continuous_domRestrict.mp C.continuous).subtype_mk _
  have hgC : ContinuousOn g C.interval := continuousOn_iff_continuous_domRestrict.mpr <|
    hg₀.congr fun t ↦ Subtype.ext (hg t t.2).symm
  let aK : K → ℝ := fun x ↦ a x
  have heq : EqOn (aK ∘ g) (a ∘ C.curve) C.interval := by
    intro t ht
    change a (g t) = a (C.curve t)
    rw [hg t ht]
  have hnhd : g '' C.interval ∈ 𝓝 p := by
    filter_upwards [continuous_subtypeVal.continuousAt.eventually C.covers_level] with x hx
    obtain ⟨t, ht, hh⟩ := hx (connectedComponentIn_subset D p₀ x.2)
    exact ⟨t, ht, Subtype.ext ((hg t ht).trans hh)⟩
  have hinj : InjOn (aK ∘ g) C.interval := by
    intro x hx y hy h
    rw [heq hx, heq hy] at h
    exact C.injective_coordinate hx hy h
  exact local_interval_coordinates_of_compact_curve C.compact C.convex hgC
    (C.continuous_coordinate.congr heq) hinj hnhd

/-- A connected component of the actual positive physical level has the prescribed scalar
coordinate as a global arc parameter. The pair derivative determinant condition supplies
the regularity transverse to the level, and the curved trace gives the endpoint charts. -/
theorem diskLevel_component_homeomorph_Icc
    {U a : Scalar} {L c : ℝ} (hL : 0 < L) (hc : 0 < c)
    (hUcont : ContinuousOn U (physical '' areaHalfDisk L))
    (hq : ∀ p ∈ diskLevel U L c, ContDiffAt ℝ 1 (angularMomentumSq U) p)
    (ha : ∀ p ∈ diskLevel U L c, ContDiffAt ℝ 1 a p)
    (hdet : ∀ p ∈ diskLevel U L c, first (angularMomentumSq U) p * second a p -
      second (angularMomentumSq U) p * first a p ≠ 0)
    (hboundary : ∀ z ∈ Ioo (-L) L, curvedBoundary L z ∈ diskLevel U L c →
      deriv (angularMomentumSq U ∘ curvedBoundary L) z ≠ 0)
    {p₀ : Plane} (hp₀ : p₀ ∈ diskLevel U L c) :
    let K := connectedComponentIn (diskLevel U L c) p₀
    ∃ l r : ℝ, l < r ∧ ∃ e : K ≃ₜ (Icc l r), ∀ p, (e p : ℝ) = a p := by
  let D := diskLevel U L c
  let K := connectedComponentIn D p₀
  have hK : IsCompact K := by
    have hD := diskLevel_isCompact (angularMomentumSq_continuousOn hUcont) (c := c)
    letI : CompactSpace D := isCompact_iff_compactSpace.mp hD
    change IsCompact (connectedComponentIn D p₀)
    rw [connectedComponentIn_eq_image (show p₀ ∈ D from hp₀)]
    exact isClosed_connectedComponent.isCompact.image continuous_subtypeVal
  letI : CompactSpace K := isCompact_iff_compactSpace.mp hK
  letI : ConnectedSpace K := isConnected_iff_connectedSpace.mp (isConnected_connectedComponentIn_iff.mpr hp₀)
  let aK : K → ℝ := fun p ↦ a p
  have hC : Continuous aK := continuousOn_iff_continuous_domRestrict.mp
    (fun p hp ↦ ((ha p (connectedComponentIn_subset D p₀ hp)).continuousAt).continuousWithinAt)
  have hlocal (p : Plane) (hp : p ∈ D) : Nonempty (LocalLevelCurve D a p) := by
    rcases diskLevel_subset_curvedBoundary_or_interior hL.le hc hp with h | ⟨z, hz, rfl⟩
    · exact interior_local_level_curve hp h (hq p hp) (ha p hp) (hdet p hp)
    · exact boundary_local_level_curve hz hp (hq _ hp) (ha _ hp) (hdet _ hp) (hboundary z hz hp)
  obtain ⟨l, r, hlr, e, he⟩ := homeomorph_Icc_of_local_interval_coordinates hC
    (local_interval_coordinates_of_component hlocal)
  refine ⟨l, r, lt_of_le_of_ne hlr ?_, e, he⟩
  intro h
  obtain ⟨C⟩ := hlocal p₀ hp₀
  have hsub : C.curve '' C.interval ⊆ K :=
    (C.convex.isPreconnected.image _ C.continuous).subset_connectedComponentIn C.through_point
      (image_subset_iff.mpr C.into_level)
  obtain ⟨s, hs, t, ht, hne⟩ := C.nontrivial
  let x : K := ⟨C.curve s, hsub (mem_image_of_mem _ hs)⟩
  let y : K := ⟨C.curve t, hsub (mem_image_of_mem _ ht)⟩
  have hvalue (u : K) : (e u : ℝ) = l := by
    have hm := (e u).2
    exact le_antisymm (hm.2.trans_eq h.symm) hm.1
  have hxy : x = y := e.injective (Subtype.ext ((hvalue x).trans (hvalue y).symm))
  exact hne (C.injective_coordinate hs ht (congrArg a (congrArg Subtype.val hxy)))


private theorem disk_interior_open (L : ℝ) : IsOpen (areaHalfDiskInterior L) := by
  change IsOpen ({b : Plane | 0 < b.1} ∩ {b : Plane | diskRadiusSq b < L ^ 2})
  exact (isOpen_lt continuous_const continuous_fst).inter
    (isOpen_lt (by unfold diskRadiusSq; fun_prop : Continuous diskRadiusSq) continuous_const)

private theorem off_axis_mem_closure_disk_interior {L : ℝ} {p : Plane}
    (hp : p ∈ areaHalfDisk L) (hs : 0 < p.1) :
    p ∈ closure (areaHalfDiskInterior L) := by
  apply Metric.mem_closure_iff.mpr
  intro ε hε
  let d := min p.1 ε / 2
  have hd : 0 < d := by dsimp [d]; positivity
  have hdS : d < p.1 := by dsimp [d]; linarith only [min_le_left p.1 ε, hs]
  have hdε : d < ε := by dsimp [d]; linarith only [min_le_right p.1 ε, hε]
  refine ⟨(p.1 - d, p.2), ⟨by dsimp; linarith, ?_⟩, ?_⟩
  · change 2 * (p.1 - d) + p.2 ^ 2 < L ^ 2
    exact lt_of_lt_of_le (by linarith only [hd]) hp.2
  · rw [Prod.dist_eq, dist_self, max_eq_left (dist_nonneg)]
    rw [Real.dist_eq]
    have he : p.1 - (p.1 - d) = d := by ring
    rw [he, abs_of_nonneg hd.le]
    exact hdε

private theorem gradient_square_ne_zero {q : Scalar} {p : Plane} (h : fderiv ℝ q p ≠ 0) :
    first q p ^ 2 + second q p ^ 2 ≠ 0 := by
  intro hz
  have hx : first q p ^ 2 = 0 := by nlinarith [sq_nonneg (second q p)]
  have hy : second q p ^ 2 = 0 := by nlinarith [sq_nonneg (first q p)]
  rw [pow_two] at hx hy
  apply h
  apply ContinuousLinearMap.ext
  intro v
  rw [apply_derivative_coordinate_form, mul_self_eq_zero.mp hx, mul_self_eq_zero.mp hy]
  simp

private theorem factor_continuously_differentiable {q B₁ B₂ : Scalar} {p : Plane}
    (hq : ContDiffAt ℝ 2 q p) (hB₁ : ContDiffAt ℝ 1 B₁ p) (hB₂ : ContDiffAt ℝ 1 B₂ p)
    (hreg : first q p ^ 2 + second q p ^ 2 ≠ 0) :
    ContDiffAt ℝ 1 (levelFactor B₁ B₂ q) p := by
  have hf := first_smooth hq
  have hg := second_smooth hq
  exact ((hB₁.mul hg.neg).add (hB₂.mul hf)).div ((hf.pow 2).add (hg.pow 2)) hreg

private theorem factor_coordinate_determinant_on_closed_disk
    {q B₁ B₂ : Scalar} {L : ℝ} {p : Plane}
    (hp : p ∈ areaHalfDisk L) (hs : 0 < p.1)
    (hq : ∀ x ∈ areaHalfDisk L, 0 < x.1 → ContDiffAt ℝ 2 q x)
    (hB₁ : ∀ x ∈ areaHalfDisk L, 0 < x.1 → ContDiffAt ℝ 1 B₁ x)
    (hB₂ : ∀ x ∈ areaHalfDisk L, 0 < x.1 → ContDiffAt ℝ 1 B₂ x)
    (htan : ∀ x ∈ areaHalfDiskInterior L, B₁ x * first q x + B₂ x * second q x = 0)
    (hdiv : ∀ x ∈ areaHalfDiskInterior L, first B₁ x + second B₂ x = 3 / 2)
    (hreg : first q p ^ 2 + second q p ^ 2 ≠ 0) :
    let a := levelFactor B₁ B₂ q
    first q p * second a p - second q p * first a p = 3 / 2 := by
  let a := levelFactor B₁ B₂ q
  let D := areaHalfDiskInterior L
  let F := fun x ↦ first q x * second a x - second q x * first a x
  have hD : IsOpen D := disk_interior_open L
  have hq' := hq p hp hs
  have ha' : ContDiffAt ℝ 1 a p :=
    factor_continuously_differentiable hq' (hB₁ p hp hs) (hB₂ p hp hs) hreg
  have h₁ : ContinuousAt (first a) p :=
    (ha'.continuousAt_fderiv one_ne_zero).clm_apply continuousAt_const
  have h₂ : ContinuousAt (second a) p :=
    (ha'.continuousAt_fderiv one_ne_zero).clm_apply continuousAt_const
  have hF : ContinuousAt F p :=
    (((first_smooth hq').continuousAt).mul h₂).sub (((second_smooth hq').continuousAt).mul h₁)
  have hGc : ContinuousAt (fun x ↦ first q x ^ 2 + second q x ^ 2) p :=
    (((first_smooth hq').continuousAt).pow 2).add (((second_smooth hq').continuousAt).pow 2)
  have hregNear : ∀ᶠ x in 𝓝 p, first q x ^ 2 + second q x ^ 2 ≠ 0 :=
    hGc.eventually (isOpen_ne.mem_nhds hreg)
  have hEq : ∀ᶠ x in 𝓝[D] p, F x = 3 / 2 := by
    filter_upwards [self_mem_nhdsWithin, hregNear.filter_mono nhdsWithin_le_nhds] with x hx hxR
    have hx' : x ∈ areaHalfDisk L := ⟨hx.1.le, hx.2.le⟩
    have ht : ∀ᶠ y in 𝓝 x, B₁ y * first q y + B₂ y * second q y = 0 :=
      Filter.mem_of_superset (hD.mem_nhds hx) (fun y hy ↦ htan y hy)
    have hd := regular_level_identity (hq x hx' hx.1)
      ((hB₁ x hx' hx.1).differentiableAt one_ne_zero)
      ((hB₂ x hx' hx.1).differentiableAt one_ne_zero) hxR ht (hdiv x hx)
    dsimp [F, a]
    linarith only [hd]
  haveI : (𝓝[D] p).NeBot := mem_closure_iff_nhdsWithin_neBot.mp (off_axis_mem_closure_disk_interior hp hs)
  have hEq' : (fun _ : Plane ↦ (3 / 2 : ℝ)) =ᶠ[𝓝[D] p] F :=
    Filter.Eventually.mono hEq (fun _ hx ↦ hx.symm)
  have hFbound : Tendsto F (𝓝[D] p) (𝓝 (3 / 2)) := tendsto_const_nhds.congr' hEq'
  exact tendsto_nhds_unique hF.continuousWithinAt hFbound

/-- On a positive regular physical level with regular curved trace, the drift's tangency
factor is the actual global interval coordinate. Only the interior equations for tangency
and divergence are assumed. Continuity transfers the pair determinant to the boundary. -/
theorem diskLevel_component_homeomorph_by_levelFactor
    {U B₁ B₂ : Scalar} {L c : ℝ} (hL : 0 < L) (hc : 0 < c)
    (hUcont : ContinuousOn U (physical '' areaHalfDisk L))
    (hUsmooth : ∀ p ∈ areaHalfDisk L, 0 < p.1 → ContDiffAt ℝ 2 U (physical p))
    (hB₁ : ∀ p ∈ areaHalfDisk L, 0 < p.1 → ContDiffAt ℝ 1 B₁ p)
    (hB₂ : ∀ p ∈ areaHalfDisk L, 0 < p.1 → ContDiffAt ℝ 1 B₂ p)
    (htan : ∀ p ∈ areaHalfDiskInterior L,
      B₁ p * first (angularMomentumSq U) p + B₂ p * second (angularMomentumSq U) p = 0)
    (hdiv : ∀ p ∈ areaHalfDiskInterior L, first B₁ p + second B₂ p = 3 / 2)
    (hreg : ∀ p ∈ diskLevel U L c, fderiv ℝ (angularMomentumSq U) p ≠ 0)
    (hboundary : ∀ z ∈ Ioo (-L) L, curvedBoundary L z ∈ diskLevel U L c →
      deriv (angularMomentumSq U ∘ curvedBoundary L) z ≠ 0)
    {p₀ : Plane} (hp₀ : p₀ ∈ diskLevel U L c) :
    let K := connectedComponentIn (diskLevel U L c) p₀
    ∃ l r : ℝ, l < r ∧ ∃ e : K ≃ₜ (Icc l r),
      ∀ p, (e p : ℝ) = levelFactor B₁ B₂ (angularMomentumSq U) p := by
  let q := angularMomentumSq U
  have hq (p : Plane) (hp : p ∈ areaHalfDisk L) (hpos : 0 < p.1) : ContDiffAt ℝ 2 q p :=
    angularMomentumSq_contDiffAt_off_axis hpos (hUsmooth p hp hpos)
  obtain ⟨δ, hδ, hsmall⟩ := positive_diskLevel_uniformly_off_axis hc hUcont
  have hpos (p : Plane) (hp : p ∈ diskLevel U L c) : 0 < p.1 := hδ.trans_le (hsmall hp)
  refine diskLevel_component_homeomorph_Icc hL hc hUcont
    (fun p hp ↦ (hq p hp.1 (hpos p hp)).of_le (by norm_num)) ?_ ?_ hboundary hp₀
  · intro p hp
    have h := hpos p hp
    exact factor_continuously_differentiable (hq p hp.1 h) (hB₁ p hp.1 h) (hB₂ p hp.1 h)
      (gradient_square_ne_zero (hreg p hp))
  · intro p hp
    have h := factor_coordinate_determinant_on_closed_disk hp.1 (hpos p hp) hq hB₁ hB₂ htan hdiv
      (gradient_square_ne_zero (hreg p hp))
    change first q p * second (levelFactor B₁ B₂ q) p -
      second q p * first (levelFactor B₁ B₂ q) p ≠ 0
    rw [show first q p * second (levelFactor B₁ B₂ q) p -
      second q p * first (levelFactor B₁ B₂ q) p = 3 / 2 from h]
    norm_num

end Planar

end CriticalEuler.GlobalRegularArc

#print axioms CriticalEuler.GlobalRegularArc.injective_of_local_interval_coordinates
#print axioms CriticalEuler.GlobalRegularArc.homeomorph_Icc_of_local_interval_coordinates
#print axioms CriticalEuler.GlobalRegularArc.Planar.diskLevel_component_homeomorph_Icc
#print axioms CriticalEuler.GlobalRegularArc.Planar.diskLevel_component_homeomorph_by_levelFactor
