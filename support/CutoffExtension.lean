import InteriorC3
import RectangleCutoff

/-! Physical zero extensions of cutoff jets, by the local inverse function theorem. -/

open Set Filter MeasureTheory
open scoped Topology ContDiff

namespace CriticalEuler.CutoffExtension

open EllipticEnergy ChartElliptic InteriorElliptic InteriorC3

noncomputable section

/-- Every C¹ chart test function supported in a compact subset of the open rectangle
has a C¹ physical zero extension. The identity of its pullback is local even on the edges. -/
theorem exists_physical_zero_extension {Y : Plane → Plane} {l r : Plane} {K : Set Plane}
    {f : Scalar} (chart : AreaChart Y l r) (hK : IsCompact K)
    (hKin : K ⊆ interior (Icc l r)) (hsupport : Function.support f ⊆ K)
    (hregular : ∀ p ∈ Icc l r, ContDiffAt ℝ 1 f p) :
    ∃ F : Scalar, ContDiff ℝ 1 F ∧ (∀ q ∉ Y '' Icc l r, F q = 0) ∧
      ∀ p ∈ Icc l r, F ∘ Y =ᶠ[𝓝 p] f := by
  classical
  let F : Scalar := fun q => if h : q ∈ Y '' Icc l r then f h.choose else 0
  have hAt (p : Plane) (hp : p ∈ Icc l r) : ContDiffAt ℝ 1 Y p :=
    (chart.smooth.contDiffAt (chart.open_domain.mem_nhds (chart.contains_rect hp))).of_le (by norm_num)
  have hFcomp (p : Plane) (hp : p ∈ Icc l r) : F (Y p) = f p := by
    let h : Y p ∈ Y '' Icc l r := ⟨p, hp, rfl⟩
    rw [show F (Y p) = f h.choose from dite_eq_left h]
    congr 1
    exact chart.injective_on h.choose_spec.1 hp h.choose_spec.2
  have hFzero (q : Plane) (hq : q ∉ Y '' K) : F q = 0 := by
    by_cases h : q ∈ Y '' Icc l r
    · rw [show F q = f h.choose from dite_eq_left h]
      by_contra hn
      exact hq ⟨h.choose, hsupport hn, h.choose_spec.2⟩
    · exact dite_eq_right h
  have hKY : IsClosed (Y '' K) :=
    (hK.image_of_continuousOn
      (fun p hp => (hAt p (interior_subset (hKin hp))).continuousAt.continuousWithinAt)).isClosed
  refine ⟨F, contDiff_iff_contDiffAt.mpr ?_, fun q hq => dite_eq_right hq, ?_⟩
  · intro q
    by_cases hq : q ∈ Y '' K
    · obtain ⟨p, hp, rfl⟩ := hq
      have hp' : p ∈ Icc l r := interior_subset (hKin hp)
      let L := fderiv ℝ Y p
      have hdet : L.toLinearMap.det ≠ 0 := by
        change (fderiv ℝ Y p).det ≠ 0
        rw [chart.determinant_one p hp']
        exact one_ne_zero
      let unitDet : IsUnit L.toLinearMap.det := isUnit_iff_ne_zero.mpr hdet
      let A := (LinearMap.equivOfIsUnitDet unitDet).toContinuousLinearEquiv
      have hA : (A : Plane →L[ℝ] Plane) = L := by
        apply ContinuousLinearMap.ext
        intro x
        change (LinearMap.equivOfIsUnitDet unitDet) x = L.toLinearMap x
        exact LinearMap.equivOfIsUnitDet_apply unitDet x
      have hd : HasFDerivAt Y (A : Plane →L[ℝ] Plane) p := by
        rw [hA]
        exact ((hAt p hp').differentiableAt (by norm_num)).hasFDerivAt
      let e := (hAt p hp').toOpenPartialHomeomorph Y hd (by norm_num)
      have hpT : Y p ∈ e.target := (hAt p hp').image_mem_toOpenPartialHomeomorph_target hd (by norm_num)
      have hpInv : e.symm (Y p) = p := (hAt p hp').localInverse_apply_image hd (by norm_num)
      have hInv : ContDiffAt ℝ 1 e.symm (Y p) := (hAt p hp').to_localInverse hd (by norm_num)
      have hPull : ContDiffAt ℝ 1 (f ∘ e.symm) (Y p) :=
        (hpInv ▸ hregular p hp').comp (Y p) hInv
      apply hPull.congr_of_eventuallyEq
      have hn : ∀ᶠ x in 𝓝 (Y p), e.symm x ∈ Icc l r := by
        apply hInv.continuousAt.tendsto
        rw [hpInv]
        exact mem_interior_iff_mem_nhds.mp (hKin hp)
      filter_upwards [e.open_target.mem_nhds hpT, hn] with x hx hxR
      have hY : Y (e.symm x) = x := e.right_inv hx
      calc
        F x = F (Y (e.symm x)) := congrArg F hY.symm
        _ = f (e.symm x) := hFcomp (e.symm x) hxR
    · have hf0 : ContDiffAt ℝ 1 (fun _ : Plane => (0 : ℝ)) q := contDiffAt_const
      exact hf0.congr_of_eventuallyEq
        (Filter.mem_of_superset (hKY.isOpen_compl.mem_nhds hq) fun z hz => hFzero z hz)
  · intro p hp
    by_cases hpI : p ∈ interior (Icc l r)
    · exact Filter.mem_of_superset (mem_interior_iff_mem_nhds.mp hpI) fun x hx => hFcomp x hx
    · have hpK : p ∉ K := fun h => hpI (hKin h)
      have hpYK : Y p ∉ Y '' K := by
        rintro ⟨z, hz, hzp⟩
        exact hpK (chart.injective_on (interior_subset (hKin hz)) hp hzp ▸ hz)
      have hY0 : ∀ᶠ x in 𝓝 p, Y x ∉ Y '' K :=
        (hAt p hp).continuousAt.tendsto (hKY.isOpen_compl.mem_nhds hpYK)
      have hf0 : ∀ᶠ x in 𝓝 p, x ∉ K := hK.isClosed.isOpen_compl.mem_nhds hpK
      filter_upwards [hY0, hf0] with x hxY hx
      change F (Y x) = f x
      rw [hFzero _ hxY]
      by_contra h
      exact hx (hsupport (Ne.symm h))

/-- Apply zero extension to both components of all cutoff jets appearing in the local
div–curl estimate. The only support premise is the compact buffer for the cutoff. -/
theorem cutoff_jet_extensions {Y : Plane → Plane} {l r : Plane} {K : Set Plane}
    {χ u v : Scalar} (chart : AreaChart Y l r) (hK : IsCompact K)
    (hKin : K ⊆ interior (Icc l r)) (hSupport : Function.support χ ⊆ K)
    (hχ : ∀ p ∈ Icc l r, ContDiffAt ℝ 1 χ p)
    (hu : ∀ p ∈ Icc l r, ContDiffAt ℝ 3 u p)
    (hv : ∀ p ∈ Icc l r, ContDiffAt ℝ 3 v p) :
    ∀ J : JetIndex, Nonempty (C1Extension Y l r (fun p => χ p * jet J u p)
      (fun p => χ p * jet J v p)) := by
  intro J
  have hjet {w : Scalar} {p : Plane} (hw : ContDiffAt ℝ 3 w p) :
      ContDiffAt ℝ 1 (jet J w) p := by
    have hD {n : ℕ} (i : Bool) {f : Scalar}
        (hf : ContDiffAt ℝ ((n : WithTop ℕ∞) + 1) f p) :
        ContDiffAt ℝ n (D i f) p := by
      cases i <;> exact (hf.fderiv_right le_rfl).clm_apply contDiffAt_const
    rcases J with _ | J
    · exact hw.of_le (by norm_num)
    · rcases J with i | ⟨i,j⟩
      · exact hD i (hw.of_le (by norm_num))
      · exact hD i (hD (n := 2) j hw)
  have hSupp (w : Scalar) : Function.support (fun p => χ p * jet J w p) ⊆ K := by
    intro p hp
    apply hSupport
    intro h
    exact hp (show χ p * jet J w p = 0 by rw [h, zero_mul])
  obtain ⟨U, hU, hUz, hUp⟩ := exists_physical_zero_extension chart hK hKin (hSupp u)
    (fun p hp => (hχ p hp).mul (hjet (hu p hp)))
  obtain ⟨V, hV, hVz, hVp⟩ := exists_physical_zero_extension chart hK hKin (hSupp v)
    (fun p hp => (hχ p hp).mul (hjet (hv p hp)))
  exact ⟨⟨U, V, hU, hV, hUz, hVz, hUp, hVp⟩⟩

/-- The classical local H³ estimate with a constructed cutoff and physical zero extensions.
Its inverse-square inset loss is the square of the single-derivative cutoff loss. -/
theorem interior_H3_squared_with_rectangle_cutoff :
    ∃ Cχ > 0, ∀ {Y : Plane → Plane} {l r a b : Plane}, AreaChart Y l r →
      a ≤ b → ∀ {δ : ℝ}, 0 < δ →
      Y '' Icc l r ⊆ Icc (a + (δ, δ)) (b - (δ, δ)) →
      ∀ {η : ℝ}, 0 < η → ∀ {u v : Scalar},
      (∀ p ∈ Icc l r, ContDiffAt ℝ 3 Y p) →
      (∀ p ∈ Icc l r, ContDiffAt ℝ 3 u p) →
      (∀ p ∈ Icc l r, ContDiffAt ℝ 3 v p) →
      ∀ {m K C : ℝ}, 0 < m → m ≤ a.1 →
      (∀ p ∈ Icc l r, ‖fderiv ℝ Y p‖ ≤ K) →
      (∀ p ∈ Icc l r, ∀ (k : Bool) ij,
        |D k (divRow Y ij) p| ≤ C ∧ |D k (curlRow Y ij) p| ≤ C) →
      (∀ p ∈ Icc l r, ∀ (k j : Bool) ij,
        |D k (D j (divRow Y ij)) p| ≤ C ∧ |D k (D j (curlRow Y ij)) p| ≤ C) →
      let c := min 1 (min (4 * m ^ 2) m)
      let A := max (2 * b.1) 1
      let E := 4 * K ^ 2 * (2 + 4 * b.1 ^ 2)
      c * (∫ p in Icc (l + (η, η)) (r - (η, η)), H3Squares u v p) ≤
        c * (∫ p in Icc l r, H2Squares u v p) +
        28 * K ^ 2 * (A * (16 * (∫ p in Icc l r, H2Squares (chartDivergence Y u v)
          (chartCurl Y u v) p) + (384 * C ^ 2 + 2 * E * (Cχ / η ^ 2)) *
          (∫ p in Icc l r, H2Squares u v p)) + (4 / m) * (∫ p in Icc l r, H2Squares u v p)) := by
  classical
  obtain ⟨Cχ, hCχ, hcutoff⟩ := RectangleCutoff.exists_rectangle_inset_cutoff
  refine ⟨Cχ, hCχ, ?_⟩
  intro Y l r a b chart hab δ hδ hpad η hη u v hY hu hv m K C hm hma hK hC₁ hC₂ c A E
  obtain ⟨χ, hχ, hVal, hSupp, hOne, hDerivative⟩ := hcutoff l r η hη
  let F := Icc (l + (η / 4, η / 4)) (r - (η / 4, η / 4))
  have hFin : F ⊆ interior (Icc l r) := by
    intro p hp
    have ha : l.1 + η / 4 ≤ p.1 := hp.1.1
    have hb : p.1 ≤ r.1 - η / 4 := hp.2.1
    have hc : l.2 + η / 4 ≤ p.2 := hp.1.2
    have hd : p.2 ≤ r.2 - η / 4 := hp.2.2
    apply mem_interior_iff_mem_nhds.mpr
    have hN : (Ioo l.1 r.1 ×ˢ Ioo l.2 r.2) ∈ 𝓝 p :=
      (isOpen_Ioo.prod isOpen_Ioo).mem_nhds
        ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
    exact Filter.mem_of_superset hN fun _ hp' =>
      ⟨⟨hp'.1.1.le, hp'.2.1.le⟩, ⟨hp'.1.2.le, hp'.2.2.le⟩⟩
  have hsub : Icc (l + (η, η)) (r - (η, η)) ⊆ Icc l r := by
    intro p hp
    have ha : l.1 + η ≤ p.1 := hp.1.1
    have hb : p.1 ≤ r.1 - η := hp.2.1
    have hc : l.2 + η ≤ p.2 := hp.1.2
    have hd : p.2 ≤ r.2 - η := hp.2.2
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  have hχ₁ : ∀ p ∈ Icc l r, ContDiffAt ℝ 1 χ p :=
    fun _ _ => (hχ.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ ∞)).contDiffAt
  have hExt J := Classical.choice (cutoff_jet_extensions chart (isCompact_Icc (a :=
    l + (η / 4, η / 4))) hFin hSupp hχ₁ hu hv J)
  have hSq : (Real.sqrt (Cχ / η ^ 2)) ^ 2 = Cχ / η ^ 2 :=
    Real.sq_sqrt (by positivity)
  have hEstimate := interior_H3_squared_C3 chart hab hδ hpad hsub hY hχ₁ hu hv hOne
    (fun p _ => (abs_of_nonneg (hVal p).1).symm ▸ (hVal p).2) hExt hm hma hK
    (fun p _ => show _ ≤ (Real.sqrt (Cχ / η ^ 2)) ^ 2 by rw [hSq]; exact hDerivative p) hC₁ hC₂
  dsimp only at hEstimate
  rw [hSq] at hEstimate
  exact hEstimate

end

end CriticalEuler.CutoffExtension

#print axioms CriticalEuler.CutoffExtension.exists_physical_zero_extension
#print axioms CriticalEuler.CutoffExtension.cutoff_jet_extensions

#print axioms CriticalEuler.CutoffExtension.interior_H3_squared_with_rectangle_cutoff
