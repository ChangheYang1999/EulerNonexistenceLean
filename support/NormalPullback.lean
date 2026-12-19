import Mathlib
import FlowJacobian
import CenterOrbit

/-! Exact change of variables and rectangle insets for the backward chart transport. -/

open Set Filter MeasureTheory
open scoped ENNReal Topology

namespace EulerNonexistence.NormalPullback

abbrev Plane := ℝ × ℝ
abbrev End := Plane →L[ℝ] Plane

private theorem measure_image_eq_zero_of_constant_det
    {P : Plane → Plane} {J : Plane → End} {s M : Set Plane}
    (hMs : M ⊆ s) (hMm : MeasurableSet M) (hi : InjOn P s)
    (hJ : ∀ x ∈ s, HasFDerivWithinAt P (J x) s x)
    (hM0 : volume M = 0) :
    volume (P '' M) = 0 := by
  have hJM : ∀ x ∈ M, HasFDerivWithinAt P (J x) M x :=
    fun x hx => (hJ x (hMs hx)).mono hMs
  have hEq := lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hMm hJM (hi.mono hMs)
    (fun _ => 1)
  simpa only [setLIntegral_one] using
    hEq.trans (by rw [Measure.restrict_eq_zero.mpr hM0, lintegral_zero_measure])

private theorem measure_preimage_inter_eq_zero_of_constant_det
    {P : Plane → Plane} {J : Plane → End} {s N : Set Plane} {d : ℝ}
    (hs : MeasurableSet s) (hi : InjOn P s)
    (hJ : ∀ x ∈ s, HasFDerivWithinAt P (J x) s x)
    (hd : 0 < d) (hdet : ∀ x ∈ s, (J x).det = d) (hN0 : volume N = 0) :
    volume (s ∩ P ⁻¹' N) = 0 := by
  classical
  let N' : Set Plane := toMeasurable volume N
  have hN'm : MeasurableSet N' := measurableSet_toMeasurable volume N
  have hN'0 : volume N' = 0 := (measure_toMeasurable N).trans hN0
  have hEq := lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hs hJ hi
    (N'.indicator 1)
  have hTop : ∫⁻ x in P '' s, N'.indicator 1 x = 0 :=
    le_antisymm ((setLIntegral_le_lintegral _ _).trans
      (by rw [lintegral_indicator_one hN'm, hN'0])) zero_le
  rw [hTop] at hEq
  have hPcont : ContinuousOn P s := fun x hx => (hJ x hx).continuousWithinAt
  have hSm : MeasurableSet (s ∩ P ⁻¹' N') := by
    let P' : Plane → Plane := s.piecewise P (fun _ => 0)
    have hP'm : Measurable P' := hPcont.measurable_piecewise continuousOn_const hs
    have heq : s ∩ P ⁻¹' N' = s ∩ P' ⁻¹' N' := by
      ext x
      constructor
      · rintro ⟨hx, hPx⟩; exact ⟨hx, by simpa [P', Set.piecewise_eq_of_mem _ _ _ hx] using hPx⟩
      · rintro ⟨hx, hPx⟩; exact ⟨hx, by simpa [P', Set.piecewise_eq_of_mem _ _ _ hx] using hPx⟩
    rw [heq]
    exact hs.inter (hP'm hN'm)
  have hInt : ENNReal.ofReal d * volume (s ∩ P ⁻¹' N') = 0 := by
    have h1 : (∫⁻ x in s, ENNReal.ofReal d * N'.indicator 1 (P x)) = 0 := by
      rw [hEq]
      apply setLIntegral_congr_fun hs
      intro x hx
      dsimp only
      rw [hdet x hx, abs_of_pos hd]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top] at h1
    have h2 : (∫⁻ x in s, N'.indicator 1 (P x)) = volume (s ∩ P ⁻¹' N') := by
      rw [← lintegral_indicator hs, ← lintegral_indicator_one hSm]
      congr 1; funext x
      by_cases hx : x ∈ s
      · by_cases hPx : P x ∈ N' <;> simp [hx, hPx]
      · simp [hx]
    rwa [h2] at h1
  have h0 : volume (s ∩ P ⁻¹' N') = 0 :=
    (mul_eq_zero.mp hInt).resolve_left (ENNReal.ofReal_pos.mpr hd).ne'
  exact measure_mono_null (inter_subset_inter_right s (preimage_mono (subset_toMeasurable _ _))) h0

private theorem exists_compact_cover_ae {s : Set Plane} (hs : MeasurableSet s) :
    ∃ K : ℕ → Set Plane, (∀ n, IsCompact (K n)) ∧ (∀ n, K n ⊆ s) ∧
      volume (s \ ⋃ n, K n) = 0 := by
  have hBall (m : ℕ) : MeasurableSet (s ∩ Metric.closedBall (0 : Plane) (m : ℝ)) ∧
      volume (s ∩ Metric.closedBall (0 : Plane) (m : ℝ)) ≠ ∞ := by
    refine ⟨hs.inter measurableSet_closedBall, ?_⟩
    exact ne_top_of_le_ne_top (measure_closedBall_lt_top.ne) (measure_mono inter_subset_right)
  have hApp (p : ℕ × ℕ) : ∃ K : Set Plane, IsCompact K ∧
      K ⊆ s ∩ Metric.closedBall (0 : Plane) (p.1 : ℝ) ∧
      volume ((s ∩ Metric.closedBall (0 : Plane) (p.1 : ℝ)) \ K) < ((p.2 + 1 : ℕ) : ℝ≥0∞)⁻¹ := by
    have hp := hBall p.1
    obtain ⟨K, hKs, hKc, hKlt⟩ := hp.1.exists_isCompact_sdiff_lt hp.2
      (ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top (p.2 + 1)))
    exact ⟨K, hKc, hKs, hKlt⟩
  choose Kc hKc_comp hKc_sub hKc_lt using hApp
  let K : ℕ → Set Plane := fun n => Kc (Nat.unpair n)
  refine ⟨K, fun n => hKc_comp _, fun n => (hKc_sub _).trans inter_subset_left, ?_⟩
  have hCov : s = ⋃ m : ℕ, s ∩ Metric.closedBall (0 : Plane) (m : ℝ) := by
    ext x
    constructor
    · intro hx
      obtain ⟨m, hm⟩ := exists_nat_ge ‖x‖
      exact mem_iUnion.mpr ⟨m, hx, by simpa [Metric.mem_closedBall, dist_zero_right] using hm⟩
    · intro hx
      obtain ⟨m, hm⟩ := mem_iUnion.mp hx
      exact hm.1
  have hDiffSub : s \ ⋃ n, K n ⊆
      ⋃ m : ℕ, (s ∩ Metric.closedBall (0 : Plane) (m : ℝ)) \ ⋃ k : ℕ, Kc (m, k) := by
    intro x ⟨hxs, hxn⟩
    rw [hCov] at hxs
    obtain ⟨m, hm⟩ := mem_iUnion.mp hxs
    refine mem_iUnion.mpr ⟨m, hm, ?_⟩
    intro hxk
    obtain ⟨k, hk⟩ := mem_iUnion.mp hxk
    apply hxn
    refine mem_iUnion.mpr ⟨Nat.pair m k, ?_⟩
    simpa [K] using hk
  refine measure_mono_null hDiffSub (measure_iUnion_null fun m => ?_)
  refine le_antisymm ?_ zero_le
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
  rw [zero_add]
  obtain ⟨k, hk⟩ := ENNReal.exists_inv_nat_lt (ENNReal.coe_ne_zero.mpr hε.ne')
  calc
    volume ((s ∩ Metric.closedBall (0 : Plane) (m : ℝ)) \ ⋃ j : ℕ, Kc (m, j))
      ≤ volume ((s ∩ Metric.closedBall (0 : Plane) (m : ℝ)) \ Kc (m, k)) :=
        measure_mono (sdiff_subset_sdiff_right (subset_iUnion (fun j => Kc (m, j)) k))
    _ ≤ ((k + 1 : ℕ) : ℝ≥0∞)⁻¹ := (hKc_lt (m, k)).le
    _ ≤ (k : ℝ≥0∞)⁻¹ := by
        gcongr
        exact_mod_cast Nat.le_succ k
    _ ≤ ε := hk.le

private theorem aestronglyMeasurable_comp_iff_of_constant_det
    {E : Type*} [NormedAddCommGroup E]
    {P : Plane → Plane} {J : Plane → End} {s : Set Plane} {d : ℝ}
    (hs : MeasurableSet s) (hi : InjOn P s)
    (hJ : ∀ x ∈ s, HasFDerivWithinAt P (J x) s x)
    (hd : 0 < d) (hdet : ∀ x ∈ s, (J x).det = d) (w : Plane → E) :
    AEStronglyMeasurable (w ∘ P) (volume.restrict s) ↔
      AEStronglyMeasurable w (volume.restrict (P '' s)) := by
  classical
  have hPcont : ContinuousOn P s := fun x hx => (hJ x hx).continuousWithinAt
  constructor
  · intro hwp
    let g : Plane → E := hwp.mk (w ∘ P)
    have hg : StronglyMeasurable g := hwp.stronglyMeasurable_mk
    have hwg : w ∘ P =ᵐ[volume.restrict s] g := hwp.ae_eq_mk
    obtain ⟨K, hKc, hKs, hK0⟩ := exists_compact_cover_ae hs
    let A : ℕ → Set Plane := fun n => P '' K n
    have hAc (n : ℕ) : IsCompact (A n) := (hKc n).image_of_continuousOn (hPcont.mono (hKs n))
    have hAm (n : ℕ) : MeasurableSet (A n) := (hAc n).isClosed.measurableSet
    have hPiece (n : ℕ) : ∃ h : Plane → E, StronglyMeasurable h ∧
        ∀ x ∈ K n, h (P x) = g x := by
      have : CompactSpace (K n) := isCompact_iff_compactSpace.mp (hKc n)
      let f : K n → Plane := (K n).domRestrict P
      have hf_cont : Continuous f := (hPcont.mono (hKs n)).domRestrict
      have hf_inj : Function.Injective f := by
        intro x y hxy
        exact Subtype.ext (hi (hKs n x.2) (hKs n y.2) hxy)
      have hf_emb : Topology.IsClosedEmbedding f := hf_cont.isClosedEmbedding hf_inj
      let e : K n ≃ₜ Set.range f := hf_emb.isEmbedding.toHomeomorph
      have hRangeM : MeasurableSet (Set.range f) := hf_emb.isClosed_range.measurableSet
      let eExt : Plane → Plane := fun y =>
        if hy : y ∈ Set.range f then (e.symm ⟨y, hy⟩).1 else 0
      have heExt_m : Measurable eExt := by
        intro U hU
        have hPre : eExt ⁻¹' U =
            (Subtype.val '' ((fun y : Set.range f => (e.symm y).1) ⁻¹' U)) ∪
              ((Set.range f)ᶜ ∩ {y | (0 : Plane) ∈ U}) := by
          ext y
          by_cases hy : y ∈ Set.range f
          · have he : eExt y = (e.symm ⟨y, hy⟩).1 := dite_eq_left hy
            constructor
            · intro h; left; exact ⟨⟨y, hy⟩, by simpa only [Set.mem_preimage, he] using h, rfl⟩
            · rintro (⟨⟨z, hz⟩, hzm, rfl⟩ | ⟨hnot, _⟩)
              · simpa only [Set.mem_preimage, he] using hzm
              · exact (hnot hy).elim
          · have he : eExt y = 0 := dite_eq_right hy
            constructor
            · intro h; right; exact ⟨hy, by simpa only [Set.mem_preimage, Set.mem_ofPred_eq, he] using h⟩
            · rintro (⟨⟨z, hz⟩, _, rfl⟩ | ⟨_, h0⟩)
              · exact (hy hz).elim
              · simpa only [Set.mem_preimage, Set.mem_ofPred_eq, he] using h0
        rw [hPre]
        refine MeasurableSet.union ?_ (hRangeM.compl.inter ?_)
        · exact (MeasurableEmbedding.subtypeVal hRangeM).measurableSet_image.mpr
            ((continuous_subtypeVal.comp e.symm.continuous).measurable hU)
        · by_cases h0U : (0 : Plane) ∈ U <;> simp [h0U]
      let h : Plane → E := (Set.range f).indicator (g ∘ eExt)
      refine ⟨h, (hg.comp_measurable heExt_m).indicator hRangeM, ?_⟩
      intro x hx
      have hy : P x ∈ Set.range f := ⟨⟨x, hx⟩, rfl⟩
      simp only [h, Set.indicator_of_mem hy, Function.comp_apply, eExt, dite_eq_left hy]
      have heq : e.symm ⟨P x, hy⟩ = ⟨x, hx⟩ := e.symm_apply_eq.mpr rfl
      rw [heq]
    choose h hh_sm hh_eq using hPiece
    let S : ℕ → Plane → E := fun k y =>
      ∑ n ∈ Finset.range k, (disjointed A n).indicator (h n) y
    have hS_sm (k : ℕ) : StronglyMeasurable (S k) :=
      Finset.stronglyMeasurable_fun_sum _ fun n _ =>
        (hh_sm n).indicator (MeasurableSet.disjointed hAm n)
    let G : Plane → E := fun y =>
      open scoped Classical in
      if hy : ∃ n, y ∈ disjointed A n then h (Classical.choose hy) y else 0
    have hTend (y : Plane) : Tendsto (fun k => S k y) atTop (𝓝 (G y)) := by
      by_cases hy : ∃ n, y ∈ disjointed A n
      · let n₀ := Classical.choose hy
        have hn₀ : y ∈ disjointed A n₀ := Classical.choose_spec hy
        refine tendsto_atTop_of_eventually_const (i₀ := n₀ + 1) fun k hk => ?_
        have hmem : n₀ ∈ Finset.range k := Finset.mem_range.mpr hk
        simp only [S, G, dite_eq_left hy]
        rw [Finset.sum_eq_single n₀]
        · exact Set.indicator_of_mem hn₀ (h n₀)
        · intro n _ hne
          have hnot : y ∉ disjointed A n :=
            Set.disjoint_left.mp (disjoint_disjointed A hne.symm) hn₀
          exact Set.indicator_of_notMem hnot (h n)
        · intro hnot; exact (hnot hmem).elim
      · refine tendsto_atTop_of_eventually_const (i₀ := 0) fun k _ => ?_
        simp only [S, G, dite_eq_right hy]
        refine Finset.sum_eq_zero fun n _ => ?_
        have hnot : y ∉ disjointed A n := fun hn => hy ⟨n, hn⟩
        exact Set.indicator_of_notMem hnot (h n)
    have hG_sm : StronglyMeasurable G :=
      stronglyMeasurable_of_tendsto atTop hS_sm (tendsto_pi_nhds.mpr hTend)
    let M : Set Plane := (s \ ⋃ n, K n) ∪ (s ∩ {x | w (P x) ≠ g x})
    have hM0 : volume M = 0 := by
      refine measure_union_null hK0 ?_
      have hsub := (ae_restrict_iff' hs).mp hwg
      rw [ae_iff] at hsub
      exact measure_mono_null (fun x ⟨hxs, hxne⟩ => fun h => hxne (h hxs)) hsub
    let M' : Set Plane := s ∩ toMeasurable volume M
    have hM'0 : volume (P '' M') = 0 :=
      measure_image_eq_zero_of_constant_det inter_subset_left
        (hs.inter (measurableSet_toMeasurable volume M)) hi hJ
        (measure_mono_null inter_subset_right ((measure_toMeasurable M).trans hM0))
    refine ⟨G, hG_sm, ?_⟩
    rw [EventuallyEq, ae_iff]
    have hSub : {y | w y ≠ G y} ∩ P '' s ⊆ P '' M' := by
      rintro y ⟨hwy, x, hxs, rfl⟩
      by_contra hnot
      have hx_notM' : x ∉ M' := fun hx => hnot ⟨x, hx, rfl⟩
      have hx_notM : x ∉ M := fun hx => hx_notM' ⟨hxs, subset_toMeasurable volume M hx⟩
      have hxK : x ∈ ⋃ n, K n := by
        by_contra hnk; exact hx_notM (Or.inl ⟨hxs, hnk⟩)
      have hwgx : w (P x) = g x := by
        by_contra hne; exact hx_notM (Or.inr ⟨hxs, hne⟩)
      obtain ⟨n, hn⟩ := mem_iUnion.mp hxK
      have hU : P x ∈ ⋃ m, A m := mem_iUnion.mpr ⟨n, x, hn, rfl⟩
      have hDisj : ∃ m, P x ∈ disjointed A m := by
        rw [← iUnion_disjointed] at hU
        exact mem_iUnion.mp hU
      let m₀ := Classical.choose hDisj
      have hm₀ : P x ∈ disjointed A m₀ := Classical.choose_spec hDisj
      have hm₀A : P x ∈ A m₀ := disjointed_subset A m₀ hm₀
      obtain ⟨x₀, hx₀, hx₀eq⟩ := hm₀A
      have hxeq : x₀ = x := hi (hKs m₀ hx₀) hxs hx₀eq
      have hGeq : G (P x) = g x := by
        simp only [G, dite_eq_left hDisj]
        change h m₀ (P x) = g x
        calc
          h m₀ (P x) = h m₀ (P x₀) := congrArg (h m₀) hx₀eq.symm
          _ = g x₀ := hh_eq m₀ x₀ hx₀
          _ = g x := congrArg g hxeq
      exact hwy (hwgx.trans hGeq.symm)
    have hCov : (volume.restrict (P '' s)) {y | w y ≠ G y} = 0 := by
      have hSub' : ∀ y ∈ P '' s, w y ≠ G y → y ∈ P '' M' := fun y hy hne => hSub ⟨hne, hy⟩
      have hle : volume.restrict (P '' s) ≤
          volume.restrict (P '' M') + volume.restrict (⋃ n, A n) := by
        refine (Measure.restrict_mono (s := P '' s) (s' := P '' M' ∪ ⋃ n, A n) ?_ le_rfl).trans
          (Measure.restrict_union_le _ _)
        rintro y ⟨x, hxs, rfl⟩
        by_cases hxK : x ∈ ⋃ n, K n
        · obtain ⟨n, hn⟩ := mem_iUnion.mp hxK
          exact Or.inr (mem_iUnion.mpr ⟨n, x, hn, rfl⟩)
        · exact Or.inl ⟨x, ⟨hxs, subset_toMeasurable volume M (Or.inl ⟨hxs, hxK⟩)⟩, rfl⟩
      refine le_antisymm ?_ zero_le
      calc
        volume.restrict (P '' s) {y | w y ≠ G y}
          ≤ volume.restrict (P '' M') {y | w y ≠ G y} +
            volume.restrict (⋃ n, A n) {y | w y ≠ G y} := hle {y | w y ≠ G y}
        _ = 0 + volume ({y | w y ≠ G y} ∩ ⋃ n, A n) := by
            rw [Measure.restrict_apply' (MeasurableSet.iUnion hAm)]
            congr 1
            refine le_antisymm ?_ zero_le
            calc
              volume.restrict (P '' M') {y | w y ≠ G y}
                ≤ volume.restrict (P '' M') univ := measure_mono (subset_univ _)
              _ = volume (P '' M') := Measure.restrict_apply_univ _
              _ = 0 := hM'0
        _ = 0 := by
            rw [zero_add]
            refine measure_mono_null ?_ hM'0
            rintro y ⟨hne, hyA⟩
            obtain ⟨n, x, hx, rfl⟩ := mem_iUnion.mp hyA
            exact hSub' (P x) ⟨x, hKs n hx, rfl⟩ hne
    exact hCov
  · intro hw
    let g : Plane → E := hw.mk w
    have hg : StronglyMeasurable g := hw.stronglyMeasurable_mk
    have hwg : w =ᵐ[volume.restrict (P '' s)] g := hw.ae_eq_mk
    let P' : Plane → Plane := s.piecewise P (fun _ => 0)
    have hP'm : Measurable P' := hPcont.measurable_piecewise continuousOn_const hs
    have hgP' : StronglyMeasurable (g ∘ P') := hg.comp_measurable hP'm
    obtain ⟨K, hKc, hKs, hK0⟩ := exists_compact_cover_ae hs
    let A : ℕ → Set Plane := fun n => P '' K n
    have hAc (n : ℕ) : IsCompact (A n) := (hKc n).image_of_continuousOn (hPcont.mono (hKs n))
    have hAm (n : ℕ) : MeasurableSet (A n) := (hAc n).isClosed.measurableSet
    have hUA_sub : (⋃ n, A n) ⊆ P '' s := by
      rintro y hy
      obtain ⟨n, x, hx, rfl⟩ := mem_iUnion.mp hy
      exact ⟨x, hKs n hx, rfl⟩
    have hN0 : volume ((⋃ n, A n) ∩ {y | w y ≠ g y}) = 0 := by
      have h := ae_iff.mp hwg
      have hle : volume.restrict (⋃ n, A n) ≤ volume.restrict (P '' s) :=
        Measure.restrict_mono hUA_sub le_rfl
      have h0 : volume.restrict (⋃ n, A n) {y | w y ≠ g y} = 0 :=
        le_antisymm ((hle _).trans h.le) zero_le
      rwa [Measure.restrict_apply' (MeasurableSet.iUnion hAm), inter_comm] at h0
    refine ⟨g ∘ P', hgP', ?_⟩
    rw [EventuallyEq, ae_restrict_iff' hs, ae_iff]
    have hSub : {x | ¬(x ∈ s → w (P x) = g (P' x))} ⊆
        (s \ ⋃ n, K n) ∪ (s ∩ P ⁻¹' ((⋃ n, A n) ∩ {y | w y ≠ g y})) := by
      intro x hx
      push Not at hx
      by_cases hxK : x ∈ ⋃ n, K n
      · right
        obtain ⟨n, hn⟩ := mem_iUnion.mp hxK
        exact ⟨hx.1, mem_iUnion.mpr ⟨n, x, hn, rfl⟩, by
          simpa [P', Set.piecewise_eq_of_mem _ _ _ hx.1] using hx.2⟩
      · exact Or.inl ⟨hx.1, hxK⟩
    exact measure_mono_null hSub
      (measure_union_null hK0 (measure_preimage_inter_eq_zero_of_constant_det hs hi hJ hd hdet hN0))

/-- A positive constant Jacobian gives the exact extended `L²` pullback factor on the image.
The extended norm covers finite and infinite values. -/
theorem eLpNorm_two_pullback_of_constant_det
    {E : Type*} [NormedAddCommGroup E]
    {P : Plane → Plane} {J : Plane → End} {s : Set Plane} {d : ℝ}
    (hs : MeasurableSet s) (hi : InjOn P s)
    (hJ : ∀ x ∈ s, HasFDerivWithinAt P (J x) s x)
    (hd : 0 < d) (hdet : ∀ x ∈ s, (J x).det = d) (w : Plane → E) :
    eLpNorm (w ∘ P) 2 (volume.restrict s) =
      ENNReal.ofReal ((Real.sqrt d)⁻¹) * eLpNorm w 2 (volume.restrict (P '' s)) := by
  have hMeasIff := aestronglyMeasurable_comp_iff_of_constant_det hs hi hJ hd hdet w
  by_cases hw : AEStronglyMeasurable w (volume.restrict (P '' s))
  · have hwp : AEStronglyMeasurable (w ∘ P) (volume.restrict s) := hMeasIff.mpr hw
    have hpow : ∀ (f : Plane → E) (A : Set Plane), AEStronglyMeasurable f (volume.restrict A) →
        eLpNorm f 2 (volume.restrict A) =
          (∫⁻ x in A, ‖f x‖ₑ ^ (2 : ℝ)) ^ (1 / 2 : ℝ) := by
      intro f A hf
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num : (2 : ℝ≥0∞) ≠ 0)
        (by simp : (2 : ℝ≥0∞) ≠ ∞) hf]
      norm_num
    have hsub :
        (∫⁻ x in P '' s, ‖w x‖ₑ ^ (2 : ℝ)) =
          ENNReal.ofReal d * (∫⁻ x in s, ‖w (P x)‖ₑ ^ (2 : ℝ)) := by
      rw [lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hs hJ hi,
        ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      apply setLIntegral_congr_fun hs
      intro x hx
      dsimp only
      rw [hdet x hx, abs_of_pos hd]
    have hfactor : (ENNReal.ofReal d) ^ (1 / 2 : ℝ) = ENNReal.ofReal (Real.sqrt d) := by
      rw [Real.sqrt_eq_rpow, ENNReal.ofReal_rpow_of_nonneg hd.le (by norm_num)]
    have hsqrt : 0 < Real.sqrt d := Real.sqrt_pos.mpr hd
    rw [hpow _ _ hwp, hpow _ _ hw, hsub, ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), hfactor,
      ENNReal.ofReal_inv_of_pos hsqrt, ← mul_assoc,
      ENNReal.inv_mul_cancel ((ENNReal.ofReal_pos.mpr hsqrt).ne') ENNReal.ofReal_ne_top, one_mul]
    rfl
  · have hwp : ¬ AEStronglyMeasurable (w ∘ P) (volume.restrict s) := mt hMeasIff.mp hw
    rw [eLpNorm_of_not_aestronglyMeasurable hwp, eLpNorm_of_not_aestronglyMeasurable hw,
      ENNReal.mul_top (ENNReal.ofReal_pos.mpr (inv_pos.mpr (Real.sqrt_pos.mpr hd))).ne']

private theorem inverse_sqrt_backward_det (u : ℝ) :
    (Real.sqrt (Real.exp (-(3 * u / 2))))⁻¹ = Real.exp (3 * u / 4) := by
  rw [Real.sqrt_eq_rpow, ← Real.exp_mul, ← Real.exp_neg]
  congr 1
  ring

/-- The exact backward-flow loss `exp(3u/4)`, assuming the stated spatial variational equation. -/
theorem eLpNorm_two_backward_flow
    {E : Type*} [NormedAddCommGroup E]
    {P : Plane → Plane} {s : Set Plane} {u : ℝ}
    (hs : MeasurableSet s) (hi : InjOn P s)
    (Ju Au : Plane → ℝ → End) (hu : 0 ≤ u)
    (hJ : ∀ x ∈ s, HasFDerivWithinAt P (Ju x u) s x)
    (h0 : ∀ x ∈ s, Ju x 0 = ContinuousLinearMap.id ℝ Plane)
    (hvar : ∀ x ∈ s, ∀ t ∈ Icc 0 u,
      HasDerivAt (Ju x) ((Au x t).comp (Ju x t)) t)
    (hdiv : ∀ x ∈ s, ∀ t ∈ Icc 0 u,
      CriticalEuler.Flow.divergence (Au x t) = -(3 / 2))
    (w : Plane → E) :
    eLpNorm (w ∘ P) 2 (volume.restrict s) =
      ENNReal.ofReal (Real.exp (3 * u / 4)) * eLpNorm w 2 (volume.restrict (P '' s)) := by
  have hdet (x : Plane) (hx : x ∈ s) : (Ju x u).det = Real.exp (-(3 * u / 2)) := by
    let g := fun t : ℝ ↦ Real.exp ((3 / 2) * t) * (Ju x t).det
    have hg (t : ℝ) (ht : t ∈ Icc 0 u) : HasDerivAt g 0 t := by
      have h₁ : HasDerivAt (fun s : ℝ => Real.exp ((3 / 2) * s))
          ((3 / 2) * Real.exp ((3 / 2) * t)) t := by
        simpa only [id_eq, one_mul, mul_comm] using ((hasDerivAt_id t).const_mul (3 / 2 : ℝ)).exp
      have h₂ := CriticalEuler.Flow.determinant_derivative (hvar x hx t ht)
      rw [hdiv x hx t ht] at h₂
      have hmul := h₁.fun_mul h₂
      exact hmul.congr_deriv (by ring)
    have hdiff := (convex_Icc (0 : ℝ) u).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := g) (f' := fun _ ↦ 0) (C := 0) (fun t ht ↦ (hg t ht).hasDerivWithinAt)
      (fun _ _ ↦ by simp) ⟨le_rfl, hu⟩ ⟨hu, le_rfl⟩
    have he : g u = g 0 := sub_eq_zero.mp (norm_le_zero_iff.mp (by simpa using hdiff))
    change Real.exp ((3 / 2) * u) * (Ju x u).det =
      Real.exp ((3 / 2) * 0) * (Ju x 0).det at he
    simp [h0 x hx, ContinuousLinearMap.det] at he
    change Real.exp ((3 / 2) * u) * (Ju x u).det = 1 at he
    rw [mul_comm, ← eq_div_iff (Real.exp_pos ((3 / 2) * u)).ne',
      one_div, ← Real.exp_neg] at he
    convert he using 2
    ring
  simpa only [inverse_sqrt_backward_det] using
    eLpNorm_two_pullback_of_constant_det hs hi hJ (Real.exp_pos _) hdet w

/-- The scalar square root of the backward area contraction gives `exp(3u/4)`. -/
theorem eLpNorm_two_backward_of_det
    {E : Type*} [NormedAddCommGroup E]
    {P : Plane → Plane} {J : Plane → End} {s : Set Plane} {u : ℝ}
    (hs : MeasurableSet s) (hi : InjOn P s)
    (hJ : ∀ x ∈ s, HasFDerivWithinAt P (J x) s x)
    (hdet : ∀ x ∈ s, (J x).det = Real.exp (-(3 * u / 2))) (w : Plane → E) :
    eLpNorm (w ∘ P) 2 (volume.restrict s) =
      ENNReal.ofReal (Real.exp (3 * u / 4)) * eLpNorm w 2 (volume.restrict (P '' s)) := by
  simpa only [inverse_sqrt_backward_det] using
    eLpNorm_two_pullback_of_constant_det hs hi hJ (Real.exp_pos _) hdet w

/-- One-coordinate dilation with the exact `θ⁻¹/²` pullback factor. -/
theorem eLpNorm_two_normal_dilation
    {E : Type*} [NormedAddCommGroup E] {s : Set Plane} {θ : ℝ}
    (hs : MeasurableSet s) (hθ : 0 < θ) (w : Plane → E) :
    eLpNorm (fun p : Plane ↦ w (θ * p.1, p.2)) 2 (volume.restrict s) =
      ENNReal.ofReal ((Real.sqrt θ)⁻¹) *
        eLpNorm w 2 (volume.restrict ((fun p : Plane ↦ (θ * p.1, p.2)) '' s)) := by
  let D : End := (θ • ContinuousLinearMap.fst ℝ ℝ ℝ).prod (ContinuousLinearMap.snd ℝ ℝ ℝ)
  have hval (p : Plane) : D p = (θ * p.1, p.2) := rfl
  have hinj : Function.Injective D := by
    intro x y h
    rw [hval, hval] at h
    apply Prod.ext
    · exact mul_left_cancel₀ hθ.ne' (congrArg Prod.fst h)
    · have hs := congrArg (fun p : Plane ↦ p.2) h
      exact hs
  have hdet : D.det = θ := by
    rw [CriticalEuler.Flow.determinant_entries, hval, hval]
    simp [CriticalEuler.Flow.xBasis, CriticalEuler.Flow.zBasis]
  simpa only [Function.comp_def, hval] using
    eLpNorm_two_pullback_of_constant_det (P := D) (J := fun _ ↦ D) hs hinj.injOn
      (fun p _ ↦ D.hasFDerivAt.hasFDerivWithinAt) hθ (fun _ _ ↦ hdet) w

/-- The triangular chart map at a fixed backward time. -/
def triangular (β φ : ℝ → ℝ) (p : Plane) : Plane := (β p.2 * p.1, φ p.2)

noncomputable def triangularDerivative (β β' φ' : ℝ → ℝ) (p : Plane) : End :=
  ((β p.2 • ContinuousLinearMap.fst ℝ ℝ ℝ) +
    (β' p.2 * p.1) • ContinuousLinearMap.snd ℝ ℝ ℝ).prod
    (φ' p.2 • ContinuousLinearMap.snd ℝ ℝ ℝ)

/-- The spatial derivative of the backward chart map, in the `(b,t)` coordinates. -/
theorem triangular_hasFDerivAt {β β' φ φ' : ℝ → ℝ} (p : Plane)
    (hβ : HasDerivAt β (β' p.2) p.2) (hφ : HasDerivAt φ (φ' p.2) p.2) :
    HasFDerivAt (triangular β φ) (triangularDerivative β β' φ' p) p := by
  have hβc := hβ.hasFDerivAt.comp p (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt
  have hφc := hφ.hasFDerivAt.comp p (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt
  have hp := hβc.mul (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt
  convert hp.prodMk hφc using 1
  · funext x; rfl
  · apply ContinuousLinearMap.ext
    intro x
    apply Prod.ext
    · simp [triangularDerivative, smul_eq_mul]
      ring
    · simp [triangularDerivative, smul_eq_mul]
      ring

/-- The shear derivative in the upper-right entry does not change the determinant. -/
theorem triangularDerivative_det (β β' φ' : ℝ → ℝ) (p : Plane) :
    (triangularDerivative β β' φ' p).det = β p.2 * φ' p.2 := by
  rw [CriticalEuler.Flow.determinant_entries]
  simp [triangularDerivative, CriticalEuler.Flow.xBasis, CriticalEuler.Flow.zBasis, smul_eq_mul]

/-- The normal contraction and the derivative of the scalar backward flow have cancelling
center contributions. Their product is the backward area Jacobian. -/
theorem normalContraction_times_phaseContraction
    {a γ : ℝ → ℝ} (ha : Continuous (a ∘ γ)) (u : ℝ) :
    CenterOrbit.normalContraction (fun t ↦ 3 / 2 - a t) γ u *
      CenterOrbit.normalContraction a γ u = Real.exp (-(3 * u / 2)) := by
  unfold CenterOrbit.normalContraction
  rw [← Real.exp_add]
  congr 1
  have hsub := intervalIntegral.integral_sub (μ := volume)
    (intervalIntegrable_const (a := 0) (b := u) (c := (3 / 2 : ℝ)))
    (ha.intervalIntegrable 0 u)
  change (∫ v in 0..u, 3 / 2 - a (γ v)) =
    (∫ _ in 0..u, (3 / 2 : ℝ)) - ∫ v in 0..u, a (γ v) at hsub
  rw [hsub]
  simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
  ring

/-- A scalar variational equation started at one has the exponential formula used for the
spatial derivative of the center flow. -/
theorem phase_variational_eq_normalContraction
    {a γ v : ℝ → ℝ} {u : ℝ} (hu : 0 ≤ u) (ha : Continuous (a ∘ γ))
    (hv0 : v 0 = 1) (hv : ∀ t ∈ Icc 0 u, HasDerivAt v (-(a (γ t)) * v t) t) :
    v u = CenterOrbit.normalContraction a γ u := by
  let g := fun t ↦ CenterOrbit.normalContraction (fun x ↦ -a x) γ t * v t
  have hneg : Continuous ((fun x ↦ -a x) ∘ γ) := ha.neg
  have hzero (t : ℝ) (ht : t ∈ Icc 0 u) : HasDerivAt g 0 t := by
    convert (CenterOrbit.normalContraction_hasDerivAt hneg t).mul (hv t ht) using 1
    ring
  have hdiff := (convex_Icc (0 : ℝ) u).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := g) (f' := fun _ ↦ 0) (C := 0) (fun t ht ↦ (hzero t ht).hasDerivWithinAt)
    (fun _ _ ↦ by simp) ⟨le_rfl, hu⟩ ⟨hu, le_rfl⟩
  have he : g u = g 0 := sub_eq_zero.mp (norm_le_zero_iff.mp (by simpa using hdiff))
  dsimp [g, CenterOrbit.normalContraction] at he ⊢
  rw [intervalIntegral.integral_same, neg_zero, Real.exp_zero, hv0, mul_one] at he
  rw [intervalIntegral.integral_neg, neg_neg] at he
  rw [mul_comm, ← eq_div_iff (Real.exp_pos _).ne', one_div, ← Real.exp_neg] at he
  exact he

/-- An upper bound on the longitudinal rate gives the lower derivative bound needed at the
edges of the rectangle. -/
theorem phaseContraction_lower_bound
    {a γ : ℝ → ℝ} {ε u : ℝ} (hu : 0 ≤ u) (ha : Continuous (a ∘ γ))
    (hbound : ∀ t ∈ Icc 0 u, a (γ t) ≤ ε) :
    Real.exp (-ε * u) ≤ CenterOrbit.normalContraction a γ u := by
  have h := intervalIntegral.integral_mono_on (μ := volume) hu (ha.intervalIntegrable 0 u)
    (intervalIntegrable_const (c := ε)) (fun t ht ↦ hbound t ht)
  simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul, Function.comp_apply] at h
  apply Real.exp_le_exp.mpr
  linarith only [h, mul_comm u ε]

/-- Open rectangle with all four sides inset by `σ`. -/
def insetRectangle (b₀ left right σ : ℝ) : Set Plane :=
  Ioo (-b₀ + σ) (b₀ - σ) ×ˢ Ioo (left + σ) (right - σ)

private theorem phase_difference_lower
    {φ φ' : ℝ → ℝ} {left right k x y : ℝ}
    (hφ : ∀ t ∈ Icc left right, HasDerivAt φ (φ' t) t)
    (hlower : ∀ t ∈ Icc left right, k ≤ φ' t)
    (hx : x ∈ Icc left right) (hy : y ∈ Icc left right) (hxy : x < y) :
    k * (y - x) ≤ φ y - φ x := by
  have hI : Icc x y ⊆ Icc left right := Icc_subset_Icc hx.1 hy.2
  have hc : ContinuousOn φ (Icc x y) := fun t ht ↦
    (hφ t (hI ht)).continuousAt.continuousWithinAt
  obtain ⟨t, ht, hval⟩ := exists_hasDerivAt_eq_slope φ φ' hxy hc
    (fun t ht ↦ hφ t (hI ⟨ht.1.le, ht.2.le⟩))
  rw [← (eq_div_iff (sub_ne_zero.mpr hxy.ne')).mp hval]
  exact mul_le_mul_of_nonneg_right (hlower t (hI ⟨ht.1.le, ht.2.le⟩)) (sub_nonneg.mpr hxy.le)

private theorem triangular_injOn_intervals
    {β φ φ' : ℝ → ℝ} {b₀ left right σ k : ℝ} (hσ : 0 ≤ σ) (hk : 0 < k)
    (hφ : ∀ t ∈ Icc left right, HasDerivAt φ (φ' t) t)
    (hlower : ∀ t ∈ Icc left right, k ≤ φ' t)
    (hβ : ∀ t ∈ Icc left right, 0 < β t) :
    InjOn (triangular β φ) (insetRectangle b₀ left right σ) := by
  have hStrict : StrictMonoOn φ (Icc left right) := by
    intro x hx y hy hxy
    have h := phase_difference_lower hφ hlower hx hy hxy
    exact sub_pos.mp ((mul_pos hk (sub_pos.mpr hxy)).trans_le h)
  intro x hx y hy h
  have hx' : x.2 ∈ Icc left right := ⟨by linarith [hx.2.1], by linarith [hx.2.2]⟩
  have hy' : y.2 ∈ Icc left right := ⟨by linarith [hy.2.1], by linarith [hy.2.2]⟩
  have hx₂ : x.2 = y.2 := hStrict.injOn hx' hy' (congrArg (fun p : Plane ↦ p.2) h)
  have hx₁ : β x.2 * x.1 = β y.2 * y.1 := congrArg (fun p : Plane ↦ p.1) h
  rw [← hx₂] at hx₁
  exact Prod.ext (mul_left_cancel₀ (hβ x.2 hx').ne' hx₁) hx₂

/-- Positive phase derivative, inward endpoint motion and normal contraction give the exact
inset inclusion used for differentiating on nested subrectangles. -/
theorem triangular_mapsTo_inset
    {β φ φ' : ℝ → ℝ} {b₀ left right σ k : ℝ} (hσ : 0 ≤ σ) (hk : 0 < k) (hk1 : k ≤ 1)
    (hφ : ∀ t ∈ Icc left right, HasDerivAt φ (φ' t) t)
    (hlower : ∀ t ∈ Icc left right, k ≤ φ' t)
    (hleft : left ≤ φ left) (hright : φ right ≤ right)
    (hβ : ∀ t ∈ Icc left right, 0 ≤ β t ∧ β t ≤ 1) :
    MapsTo (triangular β φ) (insetRectangle b₀ left right σ)
      (insetRectangle b₀ left right (σ * k)) := by
  intro x hx
  have hxl : left < x.2 := by linarith [hx.2.1]
  have hxr : x.2 < right := by linarith [hx.2.2]
  have hxt : x.2 ∈ Icc left right := ⟨hxl.le, hxr.le⟩
  have hl := phase_difference_lower hφ hlower
    (show left ∈ Icc left right from ⟨le_rfl, (hxl.trans hxr).le⟩) hxt hxl
  have hr := phase_difference_lower hφ hlower hxt
    (show right ∈ Icc left right from ⟨(hxl.trans hxr).le, le_rfl⟩) hxr
  have hlstrict : k * σ < k * (x.2 - left) :=
    mul_lt_mul_of_pos_left (by linarith [hx.2.1]) hk
  have hrstrict : k * σ < k * (right - x.2) :=
    mul_lt_mul_of_pos_left (by linarith [hx.2.2]) hk
  have habs : |x.1| < b₀ - σ := abs_lt.mpr ⟨by linarith [hx.1.1], hx.1.2⟩
  have hcontract : |β x.2 * x.1| ≤ |x.1| := by
    rw [abs_mul, abs_of_nonneg (hβ _ hxt).1]
    exact mul_le_of_le_one_left (abs_nonneg _) (hβ _ hxt).2
  have hinset : σ * k ≤ σ := mul_le_of_le_one_right hσ hk1
  have hb : |β x.2 * x.1| < b₀ - σ * k :=
    (hcontract.trans_lt habs).trans_le (sub_le_sub_left hinset _)
  have hb' := abs_lt.mp hb
  change (β x.2 * x.1 ∈ Ioo _ _) ∧ (φ x.2 ∈ Ioo _ _)
  exact ⟨⟨by linarith [hb'.1], hb'.2⟩, ⟨by linarith [mul_comm k σ],
    by linarith [mul_comm k σ]⟩⟩

/-- Shrinking only the normal coordinate leaves the same inset rectangle invariant. -/
theorem normal_dilation_mapsTo_inset
    {θ b₀ left right σ : ℝ} (hθ : 0 ≤ θ) (hθ1 : θ ≤ 1) :
    MapsTo (fun p : Plane ↦ (θ * p.1, p.2)) (insetRectangle b₀ left right σ)
      (insetRectangle b₀ left right σ) := by
  intro p hp
  have habs : |p.1| < b₀ - σ := abs_lt.mpr ⟨by linarith [hp.1.1], hp.1.2⟩
  have hcontract : |θ * p.1| ≤ |p.1| := by
    rw [abs_mul, abs_of_nonneg hθ]
    exact mul_le_of_le_one_left (abs_nonneg _) hθ1
  have hb := abs_lt.mp (hcontract.trans_lt habs)
  exact ⟨⟨by linarith [hb.1], hb.2⟩, hp.2⟩

/-- The normal averaging argument uses this dilation estimate on each fixed inset rectangle. -/
theorem eLpNorm_two_normal_dilation_on_inset
    {E : Type*} [NormedAddCommGroup E] {θ b₀ left right σ : ℝ}
    (hθ : 0 < θ) (hθ1 : θ ≤ 1) (w : Plane → E) :
    eLpNorm (fun p : Plane ↦ w (θ * p.1, p.2)) 2
        (volume.restrict (insetRectangle b₀ left right σ)) ≤
      ENNReal.ofReal ((Real.sqrt θ)⁻¹) *
        eLpNorm w 2 (volume.restrict (insetRectangle b₀ left right σ)) := by
  have hR : MeasurableSet (insetRectangle b₀ left right σ) :=
    measurableSet_Ioo.prod measurableSet_Ioo
  rw [eLpNorm_two_normal_dilation hR hθ]
  gcongr
  exact (normal_dilation_mapsTo_inset hθ.le hθ1).image_subset

/-- The backward chart pullback from the inset `σ` costs at most `exp(3u/4)` in `L²`
on the larger inset `σ exp(-εu)`. The phase map's derivative and normal factor are those of
the scalar characteristic, with differentiability in the initial label supplied explicitly. -/
theorem eLpNorm_two_backward_chart_inset
    {E : Type*} [NormedAddCommGroup E]
    {a : ℝ → ℝ} (γ : ℝ → ℝ → ℝ) {b₀ left right σ ε u : ℝ}
    (hσ : 0 ≤ σ) (hε : 0 ≤ ε) (hε' : ε ≤ 3 / 2) (hu : 0 ≤ u)
    (ha : ∀ t ∈ Icc left right, Continuous (a ∘ γ t))
    (hbound : ∀ t ∈ Icc left right, ∀ v ≥ 0, a (γ t v) ≤ ε)
    (hleft : left ≤ γ left u) (hright : γ right u ≤ right)
    (hβ : ∀ t ∈ Icc left right,
      DifferentiableAt ℝ
        (fun x ↦ CenterOrbit.normalContraction (fun y ↦ 3 / 2 - a y) (γ x) u) t)
    (hφ : ∀ t ∈ Icc left right,
      HasDerivAt (fun x ↦ γ x u) (CenterOrbit.normalContraction a (γ t) u) t)
    (w : Plane → E) :
    let β := fun t ↦ CenterOrbit.normalContraction (fun y ↦ 3 / 2 - a y) (γ t) u
    let P := triangular β (fun t ↦ γ t u)
    eLpNorm (w ∘ P) 2 (volume.restrict (insetRectangle b₀ left right σ)) ≤
      ENNReal.ofReal (Real.exp (3 * u / 4)) *
        eLpNorm w 2 (volume.restrict (insetRectangle b₀ left right (σ * Real.exp (-ε * u)))) := by
  let β := fun t ↦ CenterOrbit.normalContraction (fun y ↦ 3 / 2 - a y) (γ t) u
  let φ := fun t ↦ γ t u
  let φ' := fun t ↦ CenterOrbit.normalContraction a (γ t) u
  let P := triangular β φ
  let R := insetRectangle b₀ left right σ
  let k := Real.exp (-ε * u)
  have hk : 0 < k := Real.exp_pos _
  have hk1 : k ≤ 1 := by
    rw [← Real.exp_zero]
    exact Real.exp_le_exp.mpr (by nlinarith [mul_nonneg hε hu])
  have hβbound (t : ℝ) (ht : t ∈ Icc left right) : 0 < β t ∧ β t ≤ 1 := by
    have hc : Continuous ((fun y ↦ 3 / 2 - a y) ∘ γ t) := continuous_const.sub (ha t ht)
    have hzero : ∀ v ≥ 0, (0 : ℝ) ≤ (fun y ↦ 3 / 2 - a y) (γ t v) := by
      intro v hv
      exact sub_nonneg.mpr ((hbound t ht v hv).trans hε')
    simpa [β] using CenterOrbit.normalContraction_bound hc hu hzero
  have hlow (t : ℝ) (ht : t ∈ Icc left right) : k ≤ φ' t :=
    phaseContraction_lower_bound hu (ha t ht) (fun v hv ↦ hbound t ht v hv.1)
  have hMap : MapsTo P R (insetRectangle b₀ left right (σ * k)) :=
    triangular_mapsTo_inset hσ hk hk1 hφ hlow hleft hright
      (fun t ht ↦ ⟨(hβbound t ht).1.le, (hβbound t ht).2⟩)
  have hInj : InjOn P R :=
    triangular_injOn_intervals hσ hk hφ hlow (fun t ht ↦ (hβbound t ht).1)
  have hR : MeasurableSet R := measurableSet_Ioo.prod measurableSet_Ioo
  have hVert (p : Plane) (hp : p ∈ R) : p.2 ∈ Icc left right :=
    ⟨by linarith [hp.2.1], by linarith [hp.2.2]⟩
  let J := triangularDerivative β (deriv β) φ'
  have hJ (p : Plane) (hp : p ∈ R) : HasFDerivWithinAt P (J p) R p :=
    (triangular_hasFDerivAt p (hβ p.2 (hVert p hp)).hasDerivAt (hφ p.2 (hVert p hp))).hasFDerivWithinAt
  have hDet (p : Plane) (hp : p ∈ R) : (J p).det = Real.exp (-(3 * u / 2)) := by
    rw [show J = triangularDerivative β (deriv β) φ' from rfl, triangularDerivative_det]
    exact normalContraction_times_phaseContraction (ha p.2 (hVert p hp)) u
  change eLpNorm (w ∘ P) 2 (volume.restrict R) ≤ _
  rw [eLpNorm_two_backward_of_det hR hInj hJ hDet]
  gcongr
  exact hMap.image_subset

end EulerNonexistence.NormalPullback

#print axioms EulerNonexistence.NormalPullback.eLpNorm_two_pullback_of_constant_det
#print axioms EulerNonexistence.NormalPullback.eLpNorm_two_backward_flow
#print axioms EulerNonexistence.NormalPullback.eLpNorm_two_backward_of_det
#print axioms EulerNonexistence.NormalPullback.eLpNorm_two_normal_dilation
#print axioms EulerNonexistence.NormalPullback.triangular_hasFDerivAt
#print axioms EulerNonexistence.NormalPullback.triangularDerivative_det
#print axioms EulerNonexistence.NormalPullback.normalContraction_times_phaseContraction
#print axioms EulerNonexistence.NormalPullback.phase_variational_eq_normalContraction
#print axioms EulerNonexistence.NormalPullback.phaseContraction_lower_bound
#print axioms EulerNonexistence.NormalPullback.triangular_mapsTo_inset
#print axioms EulerNonexistence.NormalPullback.normal_dilation_mapsTo_inset
#print axioms EulerNonexistence.NormalPullback.eLpNorm_two_normal_dilation_on_inset
#print axioms EulerNonexistence.NormalPullback.eLpNorm_two_backward_chart_inset
