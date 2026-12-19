import CapBoundaryCircle
import ScalarCenterFlow

/-! Trapping of the actual global reverse flow in a bounded complementary component of a
positive regular level arc joined to a curved half-disk subarc. A coordinate clamp gives a
bounded globally Lipschitz extension, and a first exit argument removes the clamp along
these forward trajectories of the reversed field. -/

open Set Filter
open scoped Topology NNReal

namespace CriticalEuler.CapBackwardFlow

open CriticalEuler.HalfDiskFlux
open CriticalEuler.CapLevels CriticalEuler.CapBoundaryCircle

noncomputable section

/-- A bounded Lipschitz extension obtained by clamping both coordinates of a rectangle. -/
theorem exists_bounded_lipschitz_extension_on_rectangle
    {B : Plane → Plane} {l r d u : ℝ} (hLR : l ≤ r) (hDU : d ≤ u) (hl : 0 < l)
    (hB : ContDiffOn ℝ 1 B {p : Plane | 0 < p.1}) :
    ∃ E : Plane → Plane, ∃ K M : ℝ≥0, LipschitzWith K E ∧ (∀ p, ‖E p‖ ≤ M) ∧
      EqOn E B (Icc l r ×ˢ Icc d u) := by
  let Q := Icc l r ×ˢ Icc d u
  let R := {p : Plane | 0 < p.1}
  have hQR : Q ⊆ R := fun p hp ↦ hl.trans_le hp.1.1
  have hQ : IsCompact Q := isCompact_Icc.prod isCompact_Icc
  have hR : IsOpen R := isOpen_lt continuous_const continuous_fst
  have hD := (hB.continuousOn_fderiv_of_isOpen hR le_rfl).mono hQR
  obtain ⟨a, ha⟩ := hQ.bddAbove_image hD.norm
  let K : ℝ≥0 := ⟨max a 0, le_max_right _ _⟩
  have hCQ : Convex ℝ Q := (convex_Icc _ _).prod (convex_Icc _ _)
  have hLip : LipschitzOnWith K B Q := by
    apply hCQ.lipschitzOnWith_of_nnNorm_fderiv_le (𝕜 := ℝ)
    · intro p hp
      exact ((hB.differentiableOn (by decide)) p (hQR hp)).differentiableAt (hR.mem_nhds (hQR hp))
    · intro p hp
      apply NNReal.coe_le_coe.mp
      exact (ha (mem_image_of_mem _ hp)).trans (le_max_left _ _)
  obtain ⟨b, hb⟩ := hQ.bddAbove_image (hB.continuousOn.mono hQR).norm
  let M : ℝ≥0 := ⟨max b 0, le_max_right _ _⟩
  let clip : Plane → Plane := fun p ↦ ((projIcc l r hLR p.1 : ℝ), (projIcc d u hDU p.2 : ℝ))
  have hClip (p : Plane) : clip p ∈ Q := ⟨(projIcc l r hLR p.1).2, (projIcc d u hDU p.2).2⟩
  have hFirstLip : LipschitzWith 1 (fun p : Plane ↦ (projIcc l r hLR p.1 : ℝ)) := by
    simpa only [mul_one, Function.comp_def] using ((LipschitzWith.subtypeVal (Icc l r)).comp
      (LipschitzWith.projIcc hLR)).comp LipschitzWith.prod_fst
  have hSecondLip : LipschitzWith 1 (fun p : Plane ↦ (projIcc d u hDU p.2 : ℝ)) := by
    simpa only [mul_one, Function.comp_def] using ((LipschitzWith.subtypeVal (Icc d u)).comp
      (LipschitzWith.projIcc hDU)).comp LipschitzWith.prod_snd
  have hClipLip : LipschitzWith 1 clip := by simpa only [max_self] using hFirstLip.prodMk hSecondLip
  have hClipEq (p : Plane) (hp : p ∈ Q) : clip p = p := by
    apply Prod.ext
    · change (projIcc l r hLR p.1 : ℝ) = p.1
      rw [projIcc_of_mem hLR hp.1]
    · change (projIcc d u hDU p.2 : ℝ) = p.2
      rw [projIcc_of_mem hDU hp.2]
  refine ⟨B ∘ clip, K, M, ?_, ?_, fun p hp ↦ by simp only [Function.comp_apply, hClipEq p hp]⟩
  · simpa only [lipschitzOnWith_univ, mul_one] using
      hLip.comp hClipLip.lipschitzOnWith (fun p _ ↦ hClip p : MapsTo clip univ Q)
  · intro p
    exact (hb (mem_image_of_mem _ (hClip p))).trans (le_max_left _ _)

/-- A continuous path cannot first exit an open neighborhood of A if, for every prefix
lying in the closed neighborhood, its endpoint is in A. -/
theorem stays_of_prefix_trapping
    {γ : ℝ → Plane} {A Q : Set Plane}
    (hC : Continuous γ) (hQ : IsClosed Q) (hA : A ⊆ interior Q) (h₀ : γ 0 ∈ A)
    (hPrefix : ∀ t ≥ 0, MapsTo γ (Icc 0 t) Q → γ t ∈ A) :
    ∀ t ≥ 0, γ t ∈ A := by
  suffices hStay : ∀ t ≥ 0, γ t ∈ interior Q by
    exact fun t ht ↦ hPrefix t ht (fun u hu ↦ interior_subset (hStay u hu.1))
  intro t ht
  by_contra htQ
  let Z := Icc (0 : ℝ) t ∩ γ ⁻¹' (interior Q)ᶜ
  have hZ : IsCompact Z := isCompact_Icc.inter_right (isOpen_interior.isClosed_compl.preimage hC)
  obtain ⟨τ, hτ, hMin⟩ := hZ.exists_isMinOn ⟨t, ⟨ht, le_rfl⟩, htQ⟩ continuous_id.continuousOn
  have hτpos : 0 < τ := lt_of_le_of_ne hτ.1.1 (fun he ↦ hτ.2 (he.symm ▸ hA h₀))
  have hPre : Ico (0 : ℝ) τ ⊆ γ ⁻¹' Q := by
    intro u hu
    apply (interior_subset (s := Q) : interior Q ⊆ Q)
    by_contra huQ
    exact (not_lt_of_ge (hMin (show u ∈ Z from ⟨⟨hu.1, hu.2.le.trans hτ.1.2⟩, huQ⟩))) hu.2
  have hFull := closure_minimal hPre (hQ.preimage hC)
  rw [closure_Ico hτpos.ne] at hFull
  exact hτ.2 (hA (hPrefix τ hτpos.le hFull))

/-- When the bounded complementary component of the level circle exists, its actual reverse
trajectories exist for every nonnegative time, preserve the component, and solve the original
vector field. The common ambient extension gives the autonomous time-addition law. -/
theorem exists_global_backward_flow_in_bounded_component
    {U : Scalar} {B : Plane → Plane} {L c zₗ zᵣ δ : ℝ} {p₀ x₀ : Plane}
    (hB : ContDiffOn ℝ 1 B {p : Plane | 0 < p.1})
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
    ∃ Φ : Plane → ℝ → Plane, (∀ x, Φ x 0 = x) ∧
      (∀ x t s, Φ x (t + s) = Φ (Φ x t) s) ∧
      ∀ x ∈ A, ∀ t ≥ 0, Φ x t ∈ A ∧ HasDerivAt (Φ x) (-B (Φ x t)) t := by
  let J := connectedComponentIn (diskLevel U L c) p₀ ∪ curvedBoundary L '' uIcc zₗ zᵣ
  let A := connectedComponentIn Jᶜ x₀
  obtain ⟨_, _, hIn, _, _⟩ := bounded_component_confined_by_trace hJclosed hδ hJ hx₀ hBound
  let R : ℝ := L ^ 2 + δ + 1
  let l : ℝ := δ / 2
  have hl : 0 < l := by dsimp [l]; positivity
  have hR : 0 < R := by dsimp [R]; positivity
  have hLR : l ≤ R := by dsimp [l, R]; nlinarith only [sq_nonneg L, hδ]
  have hDU : -R ≤ R := by linarith only [hR]
  let Q : Set Plane := Icc l R ×ˢ Icc (-R) R
  have hQ : IsClosed Q := isClosed_Icc.prod isClosed_Icc
  have hAQ : A ⊆ interior Q := by
    intro p hp
    have h := hIn hp
    have hδp : δ < p.1 := h.1
    have hRadius : 2 * p.1 + p.2 ^ 2 < L ^ 2 := h.2
    rw [show Q = Icc l R ×ˢ Icc (-R) R by rfl, interior_prod_eq, interior_Icc, interior_Icc]
    have hFirstUpper : p.1 < R := by dsimp [R]; nlinarith only [hRadius, hδp, hδ, sq_nonneg p.2]
    have hSecondSq : p.2 ^ 2 < R ^ 2 := by
      have hL : L ^ 2 < R ^ 2 := by
        dsimp [R]
        nlinarith only [sq_nonneg (L^2 + δ), sq_nonneg L, hδ]
      exact (show p.2 ^ 2 < L ^ 2 by linarith only [hRadius, hδp, hδ]).trans hL
    have hSecondAbs : |p.2| < R := (sq_lt_sq.mp hSecondSq).trans_le (abs_of_pos hR).le
    exact ⟨⟨by dsimp [l]; linarith only [hδp, hδ], hFirstUpper⟩, abs_lt.mp hSecondAbs⟩
  obtain ⟨E, K, M, hLip, hBoundE, hAgree⟩ := exists_bounded_lipschitz_extension_on_rectangle hLR hDU hl hB
  let g : Plane → Plane := -E
  have hg : LipschitzWith K g := hLip.neg
  have hgBound (p : Plane) : ‖g p‖ ≤ M := by simpa only [g, Pi.neg_apply, norm_neg] using hBoundE p
  obtain ⟨Φ, hZero, hODE, hAdd⟩ := EulerNonexistence.ScalarCenterFlow.exists_global_autonomous_flow hg hgBound
  refine ⟨Φ, hZero, hAdd, ?_⟩
  intro x hx t ht
  have h₀A : Φ x 0 ∈ A := by rwa [hZero]
  have hC : Continuous (Φ x) := continuous_iff_continuousAt.mpr fun u ↦ (hODE x u).continuousAt
  have hQA (p : Plane) (hp : p ∈ Q) : 0 < p.1 := hl.trans_le hp.1.1
  have hTrue (s : ℝ) (hs : Φ x s ∈ Q) : HasDerivAt (Φ x) (-B (Φ x s)) s := by
    have he := hAgree hs
    simpa only [g, Pi.neg_apply, he] using hODE x s
  have hPrefix (T : ℝ) (hT : 0 ≤ T) (hMapQ : MapsTo (Φ x) (Icc 0 T) Q) : Φ x T ∈ A := by
    let k := fun p : Plane ↦ (E p).1 / max l p.1
    have hk : Continuous k := (continuous_fst.comp hLip.continuous).div
      (continuous_const.max continuous_fst) (fun _ ↦ (hl.trans_le (le_max_left _ _)).ne')
    have hRadial (s : ℝ) (hs : s ∈ Icc 0 T) :
        (B (Φ x s)).1 = k (Φ x s) * (Φ x s).1 := by
      have hp := hMapQ hs
      have hsl : l ≤ (Φ x s).1 := hp.1.1
      change _ = ((E (Φ x s)).1 / max l (Φ x s).1) * (Φ x s).1
      rw [max_eq_right hsl, hAgree hp, div_mul_cancel₀ _ (hQA _ hp).ne']
    have hInit : Φ x 0 ∈ areaHalfDiskInterior L := by
      have h := hIn h₀A
      exact ⟨hδ.trans h.1, h.2⟩
    have hStart : Φ x 0 ∉ J := connectedComponentIn_subset _ _ h₀A
    have hNow := reversed_trajectory_stays_in_level_circle_component (k := k) hT hInit
      (fun s hs ↦ hTrue s (hMapQ hs)) hk hRadial hOut hq hTransport hStart
    have hEq : A = connectedComponentIn Jᶜ (Φ x 0) := connectedComponentIn_eq h₀A
    rw [hEq]
    exact hNow ⟨hT, le_rfl⟩
  have hAt := stays_of_prefix_trapping hC hQ hAQ h₀A hPrefix t ht
  exact ⟨hAt, hTrue t (interior_subset (hAQ hAt))⟩

end

end CriticalEuler.CapBackwardFlow

#print axioms CriticalEuler.CapBackwardFlow.exists_bounded_lipschitz_extension_on_rectangle
#print axioms CriticalEuler.CapBackwardFlow.stays_of_prefix_trapping
#print axioms CriticalEuler.CapBackwardFlow.exists_global_backward_flow_in_bounded_component
