import ActualCapCrosscut
import LevelStationaryFoot

/-! Momentum levels and the selected side of the actual cap. -/

open Set Filter
open scoped Topology

namespace CriticalEuler.SelectedCapLevels

open ActualCapTransport ArcEndpoints CapLevels HalfDiskFlux

/-- Along a captured arm, the actual conserved value equals that of the
limiting stationary foot. Continuity extends the identity to both exits. -/
theorem cut_has_constant_actual_momentum
    {A : Set Plane} {B : Plane → Plane} (F : SmoothCapFlow B A)
    {q : Scalar} (hQ : Continuous q) (hD : ∀ p ∈ A, DifferentiableAt ℝ q p)
    (hT : ∀ p ∈ A, fderiv ℝ q p (B p) = 0)
    {γ : ℝ → Plane} {p : Plane} (hγ : ContinuousOn γ (Icc 0 1))
    (hMap : MapsTo γ (Ioo 0 1) A)
    (hLimit : ∀ u ∈ Icc 0 1, Tendsto (F.flow (γ u)) atBot (𝓝 p)) :
    ∀ x ∈ γ '' Icc 0 1, q x = q p := by
  have hDτ (x : Plane) (hx : x ∈ A) (t : ℝ) (ht : t ≤ 0) :
      HasDerivAt (fun s => q (F.flow x s)) 0 t := by
    have hA : F.flow x t ∈ A := by
      simpa only [neg_neg] using F.backward x hx (-t) (neg_nonneg.mpr ht)
    have he : F.field (F.flow x t) = B (F.flow x t) :=
      (F.germ _ (subset_closure hA)).eq_of_nhds
    rw [← hT _ hA,← he]
    exact (hD _ hA).hasFDerivAt.comp_hasDerivAt t (F.ode x t)
  have hTrapConst (x : Plane) (hx : x ∈ A) (t : ℝ) (ht : t ≤ 0) :
      q (F.flow x t) = q x := by
    have h := (convex_Icc t (0 : ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := fun s => q (F.flow x s)) (f' := fun _ => 0) (C := 0)
      (fun s (hs : s ∈ Icc t (0 : ℝ)) => (hDτ x hx s hs.2).hasDerivWithinAt)
      (fun _ _ => norm_zero.le)
      ⟨le_rfl,ht⟩ ⟨ht,le_rfl⟩
    change ‖q (F.flow x 0)-q (F.flow x t)‖ ≤ 0*‖(0 : ℝ)-t‖ at h
    rw [F.at_zero,zero_mul] at h
    exact (sub_eq_zero.mp (norm_le_zero_iff.mp h)).symm
  have hInt (u : ℝ) (hu : u ∈ Ioo (0 : ℝ) 1) : q (γ u) = q p := by
    have hE : (fun s => q (F.flow (γ u) s)) =ᶠ[atBot] (fun _ => q (γ u)) :=
      (eventually_le_atBot (0 : ℝ)).mono fun t ht => hTrapConst (γ u) (hMap hu) t ht
    have hL := hQ.continuousAt.tendsto.comp (hLimit u (Ioo_subset_Icc_self hu))
    exact tendsto_nhds_unique (tendsto_const_nhds.congr' hE.symm) hL
  rintro x ⟨u,hu,rfl⟩
  have hCl : u ∈ closure (Ioo (0 : ℝ) 1) := by
    rwa [closure_Ioo (by norm_num : (0 : ℝ) ≠ 1)]
  haveI : (𝓝[Ioo (0 : ℝ) 1] u).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hCl
  have hU := (hQ.comp_continuousOn hγ) u hu
  have hLeft : Tendsto (q ∘ γ) (𝓝[Ioo (0 : ℝ) 1] u) (𝓝 (q (γ u))) := hU.mono Ioo_subset_Icc_self
  have hRight : Tendsto (q ∘ γ) (𝓝[Ioo (0 : ℝ) 1] u) (𝓝 (q p)) :=
    tendsto_const_nhds.congr' ((eventually_mem_nhdsWithin (s := Ioo (0 : ℝ) 1)).mono
      fun t ht => (hInt t ht).symm)
  exact tendsto_nhds_unique hLeft hRight

/-- A connected physical level arc with an interior point in the selected
side remains in that side whenever it misses the cap frontier and cut. -/
theorem connected_level_piece_stays_in_side
    {A K S R C : Set Plane} (hA : IsOpen A) (hS : IsOpen S) (hR : IsOpen R)
    (hPart : A \ K = S ∪ R) (hDis : Disjoint S R)
    (hC : IsPreconnected C) (hFront : Disjoint C (frontier A))
    (hCut : Disjoint C K) (hHit : (C ∩ S).Nonempty) : C ⊆ S := by
  have hSub : S ⊆ A := fun _ hx => (show _ ∈ A \ K from hPart.symm ▸ Or.inl hx).1
  obtain ⟨x,hxC,hxS⟩ := hHit
  have hCA : C ⊆ A := by
    apply hC.subset_left_of_subset_union hA isClosed_closure.isOpen_compl (Set.disjoint_left.mpr (fun _ hx h => h (subset_closure hx)))
    · intro y hy
      by_cases hyA : y ∈ A
      · exact Or.inl hyA
      · right
        intro hyC
        have hyF : y ∈ frontier A := by rw [frontier,hA.interior_eq]; exact ⟨hyC,hyA⟩
        exact Set.disjoint_left.mp hFront hy hyF
    · exact ⟨x,hxC,hSub hxS⟩
  exact hC.subset_left_of_subset_union hS hR hDis
    (fun y hy => hPart ▸ (show y ∈ A \ K from ⟨hCA hy,fun hk => Set.disjoint_left.mp hCut hy hk⟩))
    ⟨x,hxC,hxS⟩

/-- Excluding the original level value and the selected cut value keeps
the interior of every actual regular level arc started in the selected
side there, including its stationary foot. -/
theorem regular_arc_in_selected_side
    {U a : Scalar} {L c c' : ℝ} {p₀ p₁ : Plane} {n : WithTop ENat}
    (arc : SmoothLevelArc U a L c' p₁ n)
    {C K S R : Set Plane} (hC : IsOpen C) (hS : IsOpen S) (hR : IsOpen R)
    (hPart : C \ K = S ∪ R) (hDis : Disjoint S R)
    {zl zr ck : ℝ}
    (hFront : frontier C = connectedComponentIn (diskLevel U L c) p₀ ∪ curvedBoundary L '' uIcc zl zr)
    (hc : c' ≠ c) (hck : c' ≠ ck)
    (hK : ∀ p ∈ K, angularMomentumSq U p = ck)
    (hHit : (arc.curve '' Ioo arc.left arc.right ∩ S).Nonempty) :
    MapsTo arc.curve (Ioo arc.left arc.right) S := by
  let Γ := arc.curve '' Ioo arc.left arc.right
  have hSmooth : ContinuousOn arc.curve (Ioo arc.left arc.right) :=
    arc.smooth.continuousOn.mono Ioo_subset_Icc_self
  have hConn : IsPreconnected Γ := (convex_Ioo _ _).isPreconnected.image _ hSmooth
  have hQ (t : ℝ) (ht : t ∈ Ioo arc.left arc.right) : angularMomentumSq U (arc.curve t) = c' := by
    have hp : arc.curve t ∈ connectedComponentIn (diskLevel U L c') p₁ :=
      arc.image ▸ mem_image_of_mem _ (Ioo_subset_Icc_self ht)
    exact (connectedComponentIn_subset _ _ hp).2
  have hGFront : Disjoint Γ (frontier C) := by
    apply Set.disjoint_left.mpr
    rintro _ ⟨t,ht,rfl⟩ hF
    rw [hFront] at hF
    rcases hF with h | ⟨z,_,hz⟩
    · exact hc ((hQ t ht).symm.trans (connectedComponentIn_subset _ _ h).2)
    · have hR0 : diskRadiusSq (curvedBoundary L z) = L^2 := by
        simp only [diskRadiusSq,curvedBoundary,halfWidth]
        ring
      have hh := (arc.interior t ht).2
      change diskRadiusSq (arc.curve t) < L^2 at hh
      rw [← hz,hR0] at hh
      exact lt_irrefl _ hh
  have hGK : Disjoint Γ K := by
    apply Set.disjoint_left.mpr
    rintro _ ⟨t,ht,rfl⟩ h
    exact hck ((hQ t ht).symm.trans (hK _ h))
  exact fun t ht => connected_level_piece_stays_in_side hC hS hR hPart hDis hConn hGFront hGK hHit
    (mem_image_of_mem _ ht)

end CriticalEuler.SelectedCapLevels

