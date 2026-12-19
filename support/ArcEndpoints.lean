import GlobalRegularArc

/-! Smooth arc germs and geometric endpoints of a regular positive level component. -/

open Set Filter
open scoped Topology ContDiff

namespace CriticalEuler.ArcEndpoints

open CapLevels HalfDiskFlux

private theorem derivative_coordinate_formula (f : Scalar) (p v : Plane) :
    fderiv ℝ f p v = first f p * v.1 + second f p * v.2 := by
  have hv : v = v.1 • ((1, 0) : Plane) + v.2 • ((0, 1) : Plane) := by
    apply Prod.ext <;> simp
  conv_lhs => rw [hv]
  rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  unfold first second
  ring

private theorem derivative_pair_common_kernel {q g : Scalar} {p v : Plane}
    (hdet : first q p * second g p - second q p * first g p ≠ 0)
    (hq : fderiv ℝ q p v = 0) (hg : fderiv ℝ g p v = 0) : v = 0 := by
  rw [derivative_coordinate_formula] at hq hg
  have hx : (first q p * second g p - second q p * first g p) * v.1 = 0 := by
    linear_combination second g p * hq - second q p * hg
  have hy : (first q p * second g p - second q p * first g p) * v.2 = 0 := by
    linear_combination first q p * hg - first g p * hq
  exact Prod.ext ((mul_eq_zero.mp hx).resolve_left hdet) ((mul_eq_zero.mp hy).resolve_left hdet)

private theorem fiber_inverse_germ {q a : Scalar} {p : Plane} {c t : ℝ} {n : WithTop ℕ∞}
    (hn : 1 ≤ n) (hq : ContDiffAt ℝ n q p) (ha : ContDiffAt ℝ n a p)
    (hdet : first q p * second a p - second q p * first a p ≠ 0)
    (hc : q p = c) (ht : a p = t) :
    ∃ g : ℝ → Plane, ContDiffAt ℝ n g t ∧ g t = p ∧
      (∀ᶠ s in 𝓝 t, q (g s) = c ∧ a (g s) = s) ∧
      (∀ᶠ x in 𝓝 p, q x = c → x = g (a x)) := by
  let F := fun x ↦ (q x, a x)
  have hF : ContDiffAt ℝ n F p := hq.prodMk ha
  have hn' : n ≠ 0 := (one_pos.trans_le hn).ne'
  let A := (fderiv ℝ q p).prod (fderiv ℝ a p)
  have hA : HasFDerivAt F A p :=
    (hq.differentiableAt hn').hasFDerivAt.prodMk (ha.differentiableAt hn').hasFDerivAt
  have hker : A.ker = ⊥ := by
    apply LinearMap.ker_eq_bot'.mpr
    intro v hv
    exact derivative_pair_common_kernel hdet (congrArg Prod.fst hv) (congrArg Prod.snd hv)
  have hrange : A.range = ⊤ :=
    LinearMap.range_eq_top.mpr (LinearMap.injective_iff_surjective.mp (LinearMap.ker_eq_bot.mp hker))
  let E := ContinuousLinearEquiv.ofBijective A hker hrange
  have hA' : HasFDerivAt F (E : Plane →L[ℝ] Plane) p := hA
  let e := hF.toOpenPartialHomeomorph F hA' hn'
  have hps : p ∈ e.source := hF.mem_toOpenPartialHomeomorph_source hA' hn'
  have he (x : Plane) : e x = F x := rfl
  let line := fun s : ℝ ↦ (c, s)
  have hline : ContDiff ℝ n line := by unfold line; fun_prop
  have hbase : line t = F p := by
    change (c, t) = (q p, a p)
    rw [hc, ht]
  let g := e.symm ∘ line
  have hinv : ContDiffAt ℝ n e.symm (F p) := hF.to_localInverse hA' hn'
  have hing : ContDiffAt ℝ n e.symm (line t) := by rwa [hbase]
  refine ⟨g, hing.comp t hline.contDiffAt, ?_, ?_, ?_⟩
  · change e.symm (line t) = p
    rw [hbase, ← he]
    exact e.left_inv hps
  · have hs : line t ∈ e.target := by
      rw [hbase, ← he]
      exact e.map_source hps
    filter_upwards [hline.continuous.continuousAt.eventually (e.open_target.mem_nhds hs)] with s h
    have heq := e.right_inv h
    rw [he] at heq
    exact ⟨congrArg Prod.fst heq, congrArg Prod.snd heq⟩
  · filter_upwards [e.open_source.mem_nhds hps] with x hx
    intro hxc
    change x = e.symm (c, a x)
    rw [← hxc]
    exact (e.left_inv hx).symm

private theorem inverse_germ_derivative_ne_zero {a : Scalar} {g : ℝ → Plane} {t : ℝ}
    (ha : DifferentiableAt ℝ a (g t)) (hg : DifferentiableAt ℝ g t)
    (h : ∀ᶠ s in 𝓝 t, a (g s) = s) : deriv g t ≠ 0 := by
  have hc := ha.hasFDerivAt.comp_hasDerivAt t hg.hasDerivAt
  have hi : HasDerivAt (a ∘ g) 1 t := (hasDerivAt_id t).congr_of_eventuallyEq h
  have hchain := hc.unique hi
  intro hz
  rw [hz, map_zero] at hchain
  norm_num at hchain

/-- Nonzero boundary trace derivative forces the disk-radius derivative along an actual
regular level germ to be nonzero. -/
theorem boundary_radius_derivative_ne_zero {q : Scalar} {g : ℝ → Plane} {L z t : ℝ}
    (hp : g t = curvedBoundary L z)
    (hq : DifferentiableAt ℝ q (g t)) (hg : DifferentiableAt ℝ g t)
    (hconstant : ∀ᶠ s in 𝓝 t, q (g s) = q (g t))
    (htrace : deriv (q ∘ curvedBoundary L) z ≠ 0)
    (hv : deriv g t ≠ 0) :
    deriv (diskRadiusSq ∘ g) t ≠ 0 := by
  have hdq := hq.hasFDerivAt.comp_hasDerivAt t hg.hasDerivAt
  have hconst : HasDerivAt (q ∘ g) 0 t :=
    (hasDerivAt_const t (q (g t))).congr_of_eventuallyEq hconstant
  have hqv := hdq.unique hconst
  have hρ := (diskRadiusSq_hasFDerivAt (g t)).comp_hasDerivAt t hg.hasDerivAt
  have hρeq : fderiv ℝ diskRadiusSq (g t) (deriv g t) = deriv (diskRadiusSq ∘ g) t := by
    rw [(diskRadiusSq_hasFDerivAt (g t)).fderiv, hρ.deriv]
  have hdet : first q (g t) * second diskRadiusSq (g t) -
      second q (g t) * first diskRadiusSq (g t) ≠ 0 := by
    have htr := level_tangent_boundary_derivative (hp ▸ hq)
    change fderiv ℝ diskRadiusSq (curvedBoundary L z)
      (-second q (curvedBoundary L z), first q (curvedBoundary L z)) =
      -2 * deriv (q ∘ curvedBoundary L) z at htr
    rw [derivative_coordinate_formula] at htr
    rw [hp]
    have he : first q (curvedBoundary L z) * second diskRadiusSq (curvedBoundary L z) -
        second q (curvedBoundary L z) * first diskRadiusSq (curvedBoundary L z) =
        -2 * deriv (q ∘ curvedBoundary L) z := by
      nlinarith only [htr]
    rw [he]
    exact mul_ne_zero (by norm_num) htrace
  intro hzero
  exact hv (derivative_pair_common_kernel hdet hqv (hρeq.trans hzero))


private theorem disk_interior_isOpen (L : ℝ) : IsOpen (areaHalfDiskInterior L) := by
  have h : areaHalfDiskInterior L =
      {p : Plane | 0 < p.1} ∩ {p : Plane | 2 * p.1 + p.2 ^ 2 < L ^ 2} := rfl
  rw [h]
  exact (isOpen_lt continuous_const continuous_fst).inter
    (isOpen_lt (by fun_prop : Continuous fun p : Plane => 2 * p.1 + p.2 ^ 2) continuous_const)

private theorem endpoint_germ_not_interior {U a : Scalar} {L c l r t : ℝ} {p₀ : Plane}
    {g : ℝ → Plane}
    (ht : t = l ∨ t = r)
    (hK : g t ∈ connectedComponentIn (diskLevel U L c) p₀)
    (hrange : ∀ p ∈ connectedComponentIn (diskLevel U L c) p₀, a p ∈ Icc l r)
    (hg : ContDiffAt ℝ 1 g t)
    (hqc : ∀ᶠ s in 𝓝 t, angularMomentumSq U (g s) = c ∧ a (g s) = s) :
    g t ∉ areaHalfDiskInterior L := by
  intro hgt
  have hstay : ∀ᶠ s in 𝓝 t, g s ∈ areaHalfDiskInterior L :=
    hg.continuousAt.eventually ((disk_interior_isOpen L).mem_nhds hgt)
  have hcont : ∀ᶠ s in 𝓝 t, ContinuousAt g s :=
    (hg.eventually (by simp)).mono fun _ h ↦ h.continuousAt
  obtain ⟨ε, hε, he⟩ := Metric.mem_nhds_iff.mp (hqc.and (hstay.and hcont))
  obtain ⟨u, hu, huOut⟩ : ∃ u ∈ Metric.ball t ε, u ∉ Icc l r := by
    rcases ht with ht | ht
    · refine ⟨t - ε / 2, ?_, ?_⟩
      · rw [Metric.mem_ball, Real.dist_eq, abs_lt]
        constructor <;> linarith
      · intro hm
        linarith only [hm.1, ht, hε]
    · refine ⟨t + ε / 2, ?_, ?_⟩
      · rw [Metric.mem_ball, Real.dist_eq, abs_lt]
        constructor <;> linarith
      · intro hm
        linarith only [hm.2, ht, hε]
  let J := uIcc t u
  have hJB : J ⊆ Metric.ball t ε :=
    (convex_ball t ε).ordConnected.uIcc_subset (Metric.mem_ball_self hε) hu
  have hJC : ContinuousOn g J :=
    fun s hs ↦ (he (hJB hs)).2.2.continuousWithinAt
  have hpre : IsPreconnected (g '' J) := (convex_uIcc _ _).isPreconnected.image _ hJC
  have hIncl : g '' J ⊆ diskLevel U L c := by
    rintro _ ⟨s, hs, rfl⟩
    have h := he (hJB hs)
    exact ⟨⟨h.2.1.1.le, h.2.1.2.le⟩, h.1.1⟩
  have hgu : g u ∈ connectedComponentIn (diskLevel U L c) p₀ := by
    rw [connectedComponentIn_eq hK]
    exact hpre.subset_connectedComponentIn (mem_image_of_mem _ left_mem_uIcc) hIncl
      (mem_image_of_mem _ right_mem_uIcc)
  exact huOut ((he hu).1.2 ▸ hrange _ hgu)

/-- The global parameter curve and its smooth local extensions, including at the endpoints. -/
structure SmoothLevelArc (U a : Scalar) (L c : ℝ) (p₀ : Plane) (n : WithTop ℕ∞) where
  left : ℝ
  right : ℝ
  nondegenerate : left < right
  curve : ℝ → Plane
  image : curve '' Icc left right = connectedComponentIn (diskLevel U L c) p₀
  injective : InjOn curve (Icc left right)
  smooth : ContDiffOn ℝ n curve (Icc left right)
  coordinate : ∀ t ∈ Icc left right, a (curve t) = t
  interior : ∀ t ∈ Ioo left right, curve t ∈ areaHalfDiskInterior L
  curved_boundary : ∀ t ∈ Icc left right,
    (∃ z ∈ Ioo (-L) L, curve t = curvedBoundary L z) ↔ t = left ∨ t = right
  regular_germ : ∀ t ∈ Icc left right, ∃ g : ℝ → Plane, ContDiffAt ℝ n g t ∧
    g t = curve t ∧ curve =ᶠ[𝓝[Icc left right] t] g ∧ deriv g t ≠ 0 ∧
    (∀ᶠ s in 𝓝 t, angularMomentumSq U (g s) = c ∧ a (g s) = s) ∧
    ((t = left ∨ t = right) → deriv (diskRadiusSq ∘ g) t ≠ 0)

/-- The topological level coordinate is a smooth embedded arc, with exactly two curved
boundary crossings. At either endpoint its local extension is transverse to the parabola. -/
theorem smoothLevelArc_of_global_coordinate
    {U a : Scalar} {L c l r : ℝ} {n : WithTop ℕ∞} (hn : 1 ≤ n) (hL : 0 < L) (hc : 0 < c)
    (hlr : l < r) {p₀ : Plane}
    (hq : ∀ p ∈ diskLevel U L c, ContDiffAt ℝ n (angularMomentumSq U) p)
    (ha : ∀ p ∈ diskLevel U L c, ContDiffAt ℝ n a p)
    (hdet : ∀ p ∈ diskLevel U L c, first (angularMomentumSq U) p * second a p -
      second (angularMomentumSq U) p * first a p ≠ 0)
    (hboundary : ∀ z ∈ Ioo (-L) L, curvedBoundary L z ∈ diskLevel U L c →
      deriv (angularMomentumSq U ∘ curvedBoundary L) z ≠ 0)
    (e : connectedComponentIn (diskLevel U L c) p₀ ≃ₜ Icc l r) (he : ∀ p, (e p : ℝ) = a p) :
    Nonempty (SmoothLevelArc U a L c p₀ n) := by
  classical
  let q := angularMomentumSq U
  let D := diskLevel U L c
  let K := connectedComponentIn D p₀
  let J := Icc l r
  have hn' : n ≠ 0 := (one_pos.trans_le hn).ne'
  let Γ₀ : J → Plane := fun s ↦ (e.symm s : K)
  let Γ : ℝ → Plane := Function.extend (Subtype.val : J → ℝ) Γ₀ (fun _ ↦ p₀)
  have hΓ (s : J) : Γ s = Γ₀ s := Subtype.val_injective.extend_apply _ _ _
  have hΓC : ContinuousOn Γ J :=
    continuousOn_iff_continuous_domRestrict.mpr ((continuous_subtypeVal.comp e.symm.continuous).congr
      fun s ↦ (hΓ s).symm)
  have hΓK (s : ℝ) (hs : s ∈ J) : Γ s ∈ K := by
    rw [show Γ s = Γ₀ ⟨s, hs⟩ from hΓ ⟨s, hs⟩]
    exact (e.symm ⟨s, hs⟩).2
  have hΓD (s : ℝ) (hs : s ∈ J) : Γ s ∈ D := connectedComponentIn_subset D p₀ (hΓK s hs)
  have hA (s : ℝ) (hs : s ∈ J) : a (Γ s) = s := by
    rw [show Γ s = Γ₀ ⟨s, hs⟩ from hΓ ⟨s, hs⟩]
    change a (↑(e.symm ⟨s, hs⟩)) = s
    rw [← he, e.apply_symm_apply]
  have hImage : Γ '' J = K := by
    refine Subset.antisymm (fun _ ⟨s, hs, h⟩ ↦ h ▸ hΓK s hs) ?_
    intro x hx
    let t : J := e ⟨x, hx⟩
    refine ⟨t.1, t.2, ?_⟩
    rw [hΓ t]
    change (e.symm (e ⟨x, hx⟩) : Plane) = x
    rw [e.symm_apply_apply]
  have hI : InjOn Γ J := by
    intro s hs t ht h
    exact (hA s hs).symm.trans ((congrArg a h).trans (hA t ht))
  have hGerm (t : ℝ) (ht : t ∈ J) : ∃ g : ℝ → Plane, ContDiffAt ℝ n g t ∧
      g t = Γ t ∧ Γ =ᶠ[𝓝[J] t] g ∧ deriv g t ≠ 0 ∧
      (∀ᶠ s in 𝓝 t, q (g s) = c ∧ a (g s) = s) := by
    have h := hΓD t ht
    obtain ⟨g, hg, hgt, hval, hloc⟩ := fiber_inverse_germ hn (hq _ h) (ha _ h) (hdet _ h) h.2 (hA t ht)
    have hv : deriv g t ≠ 0 := inverse_germ_derivative_ne_zero
      (hgt.symm ▸ (ha _ h).differentiableAt hn') (hg.differentiableAt hn') (hval.mono fun _ hs ↦ hs.2)
    refine ⟨g, hg, hgt, ?_, hv, hval⟩
    filter_upwards [(hΓC t ht).eventually hloc, self_mem_nhdsWithin] with s hs hsJ
    simpa only [hA s hsJ] using hs (hΓD s hsJ).2
  have hTransverse {t z : ℝ} (ht : t ∈ J) (hz : z ∈ Ioo (-L) L) (htz : Γ t = curvedBoundary L z)
      {g : ℝ → Plane} (hg : ContDiffAt ℝ n g t) (hgt : g t = Γ t) (hv : deriv g t ≠ 0)
      (hval : ∀ᶠ s in 𝓝 t, q (g s) = c ∧ a (g s) = s) : deriv (diskRadiusSq ∘ g) t ≠ 0 := by
    have h := hΓD t ht
    have htrace := hboundary z hz (htz ▸ h)
    have hd : DifferentiableAt ℝ q (g t) := hgt.symm ▸ (hq _ h).differentiableAt hn'
    have hct : q (g t) = c := hgt.symm ▸ h.2
    exact boundary_radius_derivative_ne_zero (hgt.trans htz) hd (hg.differentiableAt hn')
      (hval.mono fun _ hs ↦ hs.1.trans hct.symm) htrace hv
  have hEnds (t : ℝ) (ht : t ∈ J) (htEnd : t = l ∨ t = r) :
      ∃ z ∈ Ioo (-L) L, Γ t = curvedBoundary L z := by
    obtain ⟨g, hg, hgt, _, _, hval⟩ := hGerm t ht
    have hh : g t ∉ areaHalfDiskInterior L :=
      endpoint_germ_not_interior htEnd (hgt.symm ▸ hΓK t ht)
        (fun x hx ↦ he (⟨x, hx⟩ : K) ▸ (e ⟨x, hx⟩).2) (hg.of_le hn) hval
    rcases diskLevel_subset_curvedBoundary_or_interior hL.le hc (hΓD t ht) with h | h
    · exact (hh (hgt.symm ▸ h)).elim
    · exact h
  have hInside (t : ℝ) (ht : t ∈ Ioo l r) : Γ t ∈ areaHalfDiskInterior L := by
    have htJ := Ioo_subset_Icc_self ht
    rcases diskLevel_subset_curvedBoundary_or_interior hL.le hc (hΓD t htJ) with h | ⟨z, hz, htz⟩
    · exact h
    · obtain ⟨g, hg, hgt, heq, hv, hval⟩ := hGerm t htJ
      have hre := hTransverse htJ hz htz hg hgt hv hval
      have hJ : J ∈ 𝓝 t := mem_of_superset (isOpen_Ioo.mem_nhds ht) Ioo_subset_Icc_self
      have heq' : Γ =ᶠ[𝓝 t] g := by rwa [← nhdsWithin_eq_nhds.mpr hJ]
      have hR : diskRadiusSq (g t) = L ^ 2 := by
        rw [hgt, htz]
        unfold diskRadiusSq curvedBoundary halfWidth
        ring
      have hm : IsLocalMax (diskRadiusSq ∘ g) t := by
        change ∀ᶠ s in 𝓝 t, diskRadiusSq (g s) ≤ diskRadiusSq (g t)
        filter_upwards [heq', hJ] with s hs hsJ
        rw [← hs, hR]
        exact (hΓD s hsJ).1.2
      exact (hre hm.deriv_eq_zero).elim
  have hSmooth : ContDiffOn ℝ n Γ J := by
    intro t ht
    obtain ⟨g, hg, _, heq, _, _⟩ := hGerm t ht
    exact hg.contDiffWithinAt.congr_of_eventuallyEq_of_mem heq ht
  refine ⟨⟨l, r, hlr, Γ, hImage, hI, hSmooth, hA, hInside, ?_, ?_⟩⟩
  · intro t ht
    refine ⟨fun ⟨z, hz, heq⟩ ↦ ?_, hEnds t ht⟩
    by_contra! h
    have ht' : t ∈ Ioo l r := ⟨lt_of_le_of_ne ht.1 h.1.symm, lt_of_le_of_ne ht.2 h.2⟩
    have hradius : diskRadiusSq (Γ t) < L ^ 2 := (hInside t ht').2
    rw [heq] at hradius
    have hEq : diskRadiusSq (curvedBoundary L z) = L ^ 2 := by
      unfold diskRadiusSq curvedBoundary halfWidth
      ring
    rw [hEq] at hradius
    exact (lt_irrefl _ hradius).elim
  · intro t ht
    obtain ⟨g, hg, hgt, heq, hv, hval⟩ := hGerm t ht
    refine ⟨g, hg, hgt, heq, hv, hval, fun h ↦ ?_⟩
    obtain ⟨z, hz, htz⟩ := hEnds t ht h
    exact hTransverse ht hz htz hg hgt hv hval


theorem off_axis_closure_disk_interior {L : ℝ} {p : Plane}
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
  · rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg, Real.dist_eq]
    have he : p.1 - (p.1 - d) = d := by ring
    rw [he, abs_of_nonneg hd.le]
    exact hdε

private theorem grad_square_nonzero {q : Scalar} {p : Plane} (h : fderiv ℝ q p ≠ 0) :
    first q p ^ 2 + second q p ^ 2 ≠ 0 := by
  intro hz
  have h₁ : first q p ^ 2 = 0 := by nlinarith [sq_nonneg (second q p)]
  have h₂ : second q p ^ 2 = 0 := by nlinarith [sq_nonneg (first q p)]
  rw [pow_two] at h₁ h₂
  apply h
  apply ContinuousLinearMap.ext
  intro v
  rw [derivative_coordinate_formula, mul_self_eq_zero.mp h₁, mul_self_eq_zero.mp h₂]
  simp

theorem smooth_factor {q B₁ B₂ : Scalar} {p : Plane}
    (hq : ContDiffAt ℝ ∞ q p) (hB₁ : ContDiffAt ℝ ∞ B₁ p) (hB₂ : ContDiffAt ℝ ∞ B₂ p)
    (hr : first q p ^ 2 + second q p ^ 2 ≠ 0) : ContDiffAt ℝ ∞ (levelFactor B₁ B₂ q) p := by
  have hd : ContDiffAt ℝ ∞ (fderiv ℝ q) p := hq.fderiv_right (by simp)
  have hf : ContDiffAt ℝ ∞ (first q) p := hd.clm_apply contDiffAt_const
  have hs : ContDiffAt ℝ ∞ (second q) p := hd.clm_apply contDiffAt_const
  exact ((hB₁.mul hs.neg).add (hB₂.mul hf)).div ((hf.pow 2).add (hs.pow 2)) hr

private theorem two_le_smooth_order : (2 : WithTop ℕ∞) ≤ ∞ := by
  change ((2 : ℕ∞) : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞)
  exact WithTop.coe_le_coe.mpr le_top

theorem factor_determinant_up_to_curved_boundary
    {q B₁ B₂ : Scalar} {L : ℝ} {p : Plane} (hp : p ∈ areaHalfDisk L) (hs : 0 < p.1)
    (hq : ∀ x ∈ areaHalfDisk L, 0 < x.1 → ContDiffAt ℝ ∞ q x)
    (hB₁ : ∀ x ∈ areaHalfDisk L, 0 < x.1 → ContDiffAt ℝ ∞ B₁ x)
    (hB₂ : ∀ x ∈ areaHalfDisk L, 0 < x.1 → ContDiffAt ℝ ∞ B₂ x)
    (htan : ∀ x ∈ areaHalfDiskInterior L, B₁ x * first q x + B₂ x * second q x = 0)
    (hdiv : ∀ x ∈ areaHalfDiskInterior L, first B₁ x + second B₂ x = 3 / 2)
    (hreg : first q p ^ 2 + second q p ^ 2 ≠ 0) :
    let a := levelFactor B₁ B₂ q
    first q p * second a p - second q p * first a p = 3 / 2 := by
  let a := levelFactor B₁ B₂ q
  let D := areaHalfDiskInterior L
  let F := fun x ↦ first q x * second a x - second q x * first a x
  have hq' : ContDiffAt ℝ 2 q p := (hq p hp hs).of_le two_le_smooth_order
  have ha' : ContDiffAt ℝ ∞ a p :=
    smooth_factor (hq p hp hs) (hB₁ p hp hs) (hB₂ p hp hs) hreg
  have h₁ : ContinuousAt (first a) p :=
    (ha'.continuousAt_fderiv (by simp)).clm_apply continuousAt_const
  have h₂ : ContinuousAt (second a) p :=
    (ha'.continuousAt_fderiv (by simp)).clm_apply continuousAt_const
  have hF : ContinuousAt F p :=
    ((first_smooth hq').continuousAt.mul h₂).sub ((second_smooth hq').continuousAt.mul h₁)
  have hG : ContinuousAt (fun x ↦ first q x ^ 2 + second q x ^ 2) p :=
    ((first_smooth hq').continuousAt.pow 2).add ((second_smooth hq').continuousAt.pow 2)
  have hR : ∀ᶠ x in 𝓝 p, first q x ^ 2 + second q x ^ 2 ≠ 0 :=
    hG.eventually (isOpen_ne.mem_nhds hreg)
  have hEq : ∀ᶠ x in 𝓝[D] p, F x = 3 / 2 := by
    filter_upwards [self_mem_nhdsWithin, hR.filter_mono nhdsWithin_le_nhds] with x hx hxr
    have hxd : x ∈ areaHalfDisk L := ⟨hx.1.le, hx.2.le⟩
    have ht : ∀ᶠ y in 𝓝 x, B₁ y * first q y + B₂ y * second q y = 0 :=
      Filter.mem_of_superset ((disk_interior_isOpen L).mem_nhds hx) (fun y hy ↦ htan y hy)
    have hd := regular_level_identity ((hq x hxd hx.1).of_le two_le_smooth_order)
      ((hB₁ x hxd hx.1).differentiableAt (by simp))
      ((hB₂ x hxd hx.1).differentiableAt (by simp)) hxr ht (hdiv x hx)
    dsimp [F, a]
    linarith only [hd]
  have : (𝓝[D] p).NeBot := mem_closure_iff_nhdsWithin_neBot.mp (off_axis_closure_disk_interior hp hs)
  have hEq' : (fun _ : Plane ↦ (3 / 2 : ℝ)) =ᶠ[𝓝[D] p] F :=
    Filter.Eventually.mono hEq (fun _ hx ↦ hx.symm)
  have hT : Tendsto F (𝓝[D] p) (𝓝 (3 / 2)) := tendsto_const_nhds.congr' hEq'
  exact tendsto_nhds_unique hF.continuousWithinAt hT

/-- The actual drift factor parametrizes a smooth embedded level arc. All equations for the
drift are imposed in the open disk. The curved endpoint transversality is part of the result. -/
theorem smoothLevelArc_by_levelFactor {U B₁ B₂ : Scalar} {L c : ℝ} (hL : 0 < L) (hc : 0 < c)
    (hUcont : ContinuousOn U (physical '' areaHalfDisk L))
    (hUsmooth : ∀ p ∈ areaHalfDisk L, 0 < p.1 → ContDiffAt ℝ ∞ U (physical p))
    (hB₁ : ∀ p ∈ areaHalfDisk L, 0 < p.1 → ContDiffAt ℝ ∞ B₁ p)
    (hB₂ : ∀ p ∈ areaHalfDisk L, 0 < p.1 → ContDiffAt ℝ ∞ B₂ p)
    (htan : ∀ p ∈ areaHalfDiskInterior L,
      B₁ p * first (angularMomentumSq U) p + B₂ p * second (angularMomentumSq U) p = 0)
    (hdiv : ∀ p ∈ areaHalfDiskInterior L, first B₁ p + second B₂ p = 3 / 2)
    (hreg : ∀ p ∈ diskLevel U L c, fderiv ℝ (angularMomentumSq U) p ≠ 0)
    (hboundary : ∀ z ∈ Ioo (-L) L, curvedBoundary L z ∈ diskLevel U L c →
      deriv (angularMomentumSq U ∘ curvedBoundary L) z ≠ 0)
    {p₀ : Plane} (hp₀ : p₀ ∈ diskLevel U L c) :
    Nonempty (SmoothLevelArc U (levelFactor B₁ B₂ (angularMomentumSq U)) L c p₀ ∞) := by
  let q := angularMomentumSq U
  let a := levelFactor B₁ B₂ q
  obtain ⟨δ, hδ, hsmall⟩ := positive_diskLevel_uniformly_off_axis hc hUcont
  have hpos (p : Plane) (hp : p ∈ diskLevel U L c) : 0 < p.1 := hδ.trans_le (hsmall hp)
  have hq (p : Plane) (hp : p ∈ areaHalfDisk L) (hps : 0 < p.1) : ContDiffAt ℝ ∞ q p :=
    angularMomentumSq_contDiffAt_off_axis hps (hUsmooth p hp hps)
  have ha (p : Plane) (hp : p ∈ diskLevel U L c) : ContDiffAt ℝ ∞ a p := by
    have hh := hpos p hp
    exact smooth_factor (hq p hp.1 hh) (hB₁ p hp.1 hh) (hB₂ p hp.1 hh)
      (grad_square_nonzero (hreg p hp))
  have hdet (p : Plane) (hp : p ∈ diskLevel U L c) :
      first q p * second a p - second q p * first a p ≠ 0 := by
    have hd : first q p * second a p - second q p * first a p = 3 / 2 :=
      factor_determinant_up_to_curved_boundary hp.1 (hpos p hp) hq hB₁ hB₂ htan hdiv
        (grad_square_nonzero (hreg p hp))
    rw [hd]
    norm_num
  obtain ⟨l, r, hlr, e, he⟩ :=
    GlobalRegularArc.Planar.diskLevel_component_homeomorph_by_levelFactor hL hc hUcont
      (fun p hp hs ↦ (hUsmooth p hp hs).of_le two_le_smooth_order)
      (fun p hp hs ↦ (hB₁ p hp hs).of_le (by norm_num))
      (fun p hp hs ↦ (hB₂ p hp hs).of_le (by norm_num)) htan hdiv hreg hboundary hp₀
  exact smoothLevelArc_of_global_coordinate (by norm_num) hL hc hlr
    (fun p hp ↦ hq p hp.1 (hpos p hp)) ha hdet hboundary e he


/-- In the increasing arc parameter, the left endpoint crosses into the disk and the right
endpoint crosses out of it. The sign holds for any smooth germ realizing the arc there. -/
theorem SmoothLevelArc.endpoint_germ_radial_sign
    {U a : Scalar} {L c : ℝ} {p₀ : Plane} {n : WithTop ℕ∞}
    (A : SmoothLevelArc U a L c p₀ n)
    {t : ℝ} (ht : t = A.left ∨ t = A.right) {g : ℝ → Plane}
    (hgd : DifferentiableAt ℝ g t) (hgt : g t = A.curve t)
    (heq : A.curve =ᶠ[𝓝[Icc A.left A.right] t] g)
    (hne : deriv (diskRadiusSq ∘ g) t ≠ 0) :
    (t = A.left → deriv (diskRadiusSq ∘ g) t < 0) ∧
    (t = A.right → 0 < deriv (diskRadiusSq ∘ g) t) := by
  have htI : t ∈ Icc A.left A.right := by
    rcases ht with h | h
    · rw [h]
      exact ⟨le_rfl, A.nondegenerate.le⟩
    · rw [h]
      exact ⟨A.nondegenerate.le, le_rfl⟩
  obtain ⟨z, hz, hcurved⟩ := (A.curved_boundary t htI).2 ht
  have hρt : diskRadiusSq (g t) = L ^ 2 := by
    rw [hgt, hcurved]
    unfold diskRadiusSq curvedBoundary halfWidth
    ring
  have hm : IsLocalMaxOn (diskRadiusSq ∘ g) (Icc A.left A.right) t := by
    change ∀ᶠ s in 𝓝[Icc A.left A.right] t, diskRadiusSq (g s) ≤ diskRadiusSq (g t)
    filter_upwards [heq, self_mem_nhdsWithin] with s hs hsI
    have hsK : A.curve s ∈ connectedComponentIn (diskLevel U L c) p₀ := by
      rw [← A.image]
      exact mem_image_of_mem _ hsI
    rw [← hs, hρt]
    exact (connectedComponentIn_subset (diskLevel U L c) p₀ hsK).1.2
  have hd : HasDerivAt (diskRadiusSq ∘ g) (deriv (diskRadiusSq ∘ g) t) t :=
    (((diskRadiusSq_hasFDerivAt (g t)).comp_hasDerivAt t hgd.hasDerivAt).differentiableAt).hasDerivAt
  constructor
  · intro hl
    have hy : A.right - A.left ∈ posTangentConeAt (Icc A.left A.right) t := by
      rw [hl]
      exact sub_mem_posTangentConeAt_of_segment_subset (segment_eq_Icc A.nondegenerate.le ▸ Subset.rfl)
    have hp := hm.hasFDerivWithinAt_nonpos hd.hasFDerivAt.hasFDerivWithinAt hy
    have hn : deriv (diskRadiusSq ∘ g) t ≤ 0 := by
      by_contra! hh
      exact (not_lt_of_ge hp) (by
        simpa [smul_eq_mul] using mul_pos (sub_pos.mpr A.nondegenerate) hh)
    exact lt_of_le_of_ne hn hne
  · intro hr
    have hy : A.left - A.right ∈ posTangentConeAt (Icc A.left A.right) t := by
      rw [hr]
      exact sub_mem_posTangentConeAt_of_segment_subset
        (by rw [segment_symm, segment_eq_Icc A.nondegenerate.le])
    have hp := hm.hasFDerivWithinAt_nonpos hd.hasFDerivAt.hasFDerivWithinAt hy
    have hn : 0 ≤ deriv (diskRadiusSq ∘ g) t := by
      by_contra! hh
      exact (not_lt_of_ge hp) (by
        simpa [smul_eq_mul] using mul_pos_of_neg_of_neg (sub_neg.mpr A.nondegenerate) hh)
    exact lt_of_le_of_ne hn hne.symm

end CriticalEuler.ArcEndpoints

#print axioms CriticalEuler.ArcEndpoints.boundary_radius_derivative_ne_zero
#print axioms CriticalEuler.ArcEndpoints.smoothLevelArc_of_global_coordinate
#print axioms CriticalEuler.ArcEndpoints.smoothLevelArc_by_levelFactor
#print axioms CriticalEuler.ArcEndpoints.SmoothLevelArc.endpoint_germ_radial_sign
