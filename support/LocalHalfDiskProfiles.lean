import Global

/-! Global smooth data in the half-disk theorem can be obtained from local profiles
by a radial cutoff that preserves the physical germs through the closed disk. -/

open Set Filter Function Topology
open scoped ContDiff

namespace CriticalEuler.LocalHalfDiskProfiles

/-- A physical profile is smooth and even in the radial coordinate on the open
centered disk containing the entire closed half-disk of interest. -/
def SmoothAxisRegularOnDisk (u : Scalar) (R : ℝ) : Prop :=
  ContDiffOn ℝ ∞ u {p | radiusSquared p < R ^ 2} ∧
    ∀ r z : ℝ, radiusSquared (r, z) < R ^ 2 → u (-r, z) = u (r, z)

private theorem radiusSquared_contDiff : ContDiff ℝ ∞ radiusSquared := by
  unfold radiusSquared
  fun_prop

private theorem radiusSquared_nonneg (p : Plane) : 0 ≤ radiusSquared p :=
  add_nonneg (sq_nonneg p.1) (sq_nonneg p.2)

/-- Extend a locally smooth even profile to a globally smooth even profile by a
radial bump. The image represents the same germ throughout the closed disk of
radius (L), and the cutoff vanishes in a neighborhood of the larger disk boundary. -/
theorem exists_even_smooth_profile_extension
    {u : Scalar} {L R : ℝ} (hL : 0 ≤ L) (hLR : L < R)
    (hu : SmoothAxisRegularOnDisk u R) :
    ∃ v : Scalar, SmoothAxisRegular v ∧
      (∀ p, radiusSquared p ≤ L ^ 2 → v =ᶠ[𝓝 p] u) ∧
      ∀ p, R ^ 2 ≤ radiusSquared p → v =ᶠ[𝓝 p] 0 := by
  have hSq : L ^ 2 < R ^ 2 := by
    have hR : 0 < R := hL.trans_lt hLR
    nlinarith only [mul_pos (sub_pos.mpr hLR) (add_pos_of_pos_of_nonneg hR hL)]
  let rIn := (2 * L ^ 2 + R ^ 2) / 3
  let rOut := (L ^ 2 + 2 * R ^ 2) / 3
  have hIn : L ^ 2 < rIn := by dsimp [rIn]; linarith only [hSq]
  have hInner : 0 < rIn := (sq_nonneg L).trans_lt hIn
  have hGap : rIn < rOut := by dsimp [rIn, rOut]; linarith only [hSq]
  have hOut : rOut < R ^ 2 := by dsimp [rOut]; linarith only [hSq]
  let χ : ContDiffBump (0 : ℝ) := ⟨rIn, rOut, hInner, hGap⟩
  let cutoff : Scalar := χ ∘ radiusSquared
  let v : Scalar := fun p ↦ cutoff p * u p
  have hCutSmooth : ContDiff ℝ ∞ cutoff := χ.contDiff.comp radiusSquared_contDiff
  have hCutZero (p : Plane) (hp : rOut ≤ radiusSquared p) : cutoff p = 0 := by
    apply χ.zero_of_le_dist
    rwa [dist_zero_right, Real.norm_eq_abs, abs_of_nonneg (radiusSquared_nonneg p)]
  have hCutOne (p : Plane) (hp : radiusSquared p < rIn) : cutoff p = 1 := by
    apply χ.one_of_mem_closedBall
    rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs, abs_of_nonneg (radiusSquared_nonneg p)]
    exact hp.le
  have hCutEven (r z : ℝ) : cutoff (-r,z) = cutoff (r,z) := by
    simp [cutoff, radiusSquared]
  have hVoutside (p : Plane) (hp : R ^ 2 ≤ radiusSquared p) : v =ᶠ[𝓝 p] 0 := by
    have hOpen : IsOpen {p | rOut < radiusSquared p} :=
      isOpen_lt continuous_const radiusSquared_contDiff.continuous
    have hNear := hOpen.mem_nhds (show p ∈ {p | rOut < radiusSquared p} from hOut.trans_le hp)
    filter_upwards [hNear] with q hq
    change rOut < radiusSquared q at hq
    change cutoff q * u q = 0
    rw [hCutZero q hq.le, zero_mul]
  refine ⟨v, ⟨?_, ?_⟩, ?_, hVoutside⟩
  · rw [contDiff_iff_contDiffAt]
    intro p
    by_cases hp : radiusSquared p < R ^ 2
    · have hOpen : IsOpen {x | radiusSquared x < R ^ 2} :=
        isOpen_lt radiusSquared_contDiff.continuous continuous_const
      exact hCutSmooth.contDiffAt.mul (hu.1.contDiffAt (hOpen.mem_nhds hp))
    · exact contDiffAt_const.congr_of_eventuallyEq (hVoutside p (le_of_not_gt hp))
  · intro r z
    change cutoff (-r,z) * u (-r,z) = cutoff (r,z) * u (r,z)
    rw [hCutEven]
    by_cases hp : radiusSquared (r,z) < R ^ 2
    · rw [hu.2 r z hp]
    · rw [hCutZero _ (hOut.le.trans (le_of_not_gt hp)), zero_mul, zero_mul]
  · intro p hp
    have hOpen : IsOpen {p | radiusSquared p < rIn} :=
      isOpen_lt radiusSquared_contDiff.continuous continuous_const
    have hNear := hOpen.mem_nhds (show p ∈ {p | radiusSquared p < rIn} from hp.trans_lt hIn)
    filter_upwards [hNear] with q hq
    change cutoff q * u q = u q
    rw [hCutOne q hq, one_mul]

private theorem first_eventuallyEq {u v : Scalar} {p : Plane} (h : u =ᶠ[𝓝 p] v) :
    first u =ᶠ[𝓝 p] first v :=
  (h.fderiv (𝕜 := ℝ)).mono fun _ hEq ↦ congrArg (fun A : Plane →L[ℝ] ℝ ↦ A (1,0)) hEq

private theorem second_eventuallyEq {u v : Scalar} {p : Plane} (h : u =ᶠ[𝓝 p] v) :
    second u =ᶠ[𝓝 p] second v :=
  (h.fderiv (𝕜 := ℝ)).mono fun _ hEq ↦ congrArg (fun A : Plane →L[ℝ] ℝ ↦ A (0,1)) hEq

private theorem transport_congr_germ {ψ ψ' u u' : Scalar} {p : Plane}
    (hψ : ψ' =ᶠ[𝓝 p] ψ) (hu : u' =ᶠ[𝓝 p] u) :
    physicalTransport ψ' u' p = physicalTransport ψ u p := by
  unfold physicalTransport physicalDrift₁ physicalDrift₂
  rw [(first_eventuallyEq hψ).eq_of_nhds, (second_eventuallyEq hψ).eq_of_nhds,
    hψ.eq_of_nhds, (first_eventuallyEq hu).eq_of_nhds, (second_eventuallyEq hu).eq_of_nhds]

private theorem laplacian_congr_germ {ψ ψ' : Scalar} {p : Plane} (hψ : ψ' =ᶠ[𝓝 p] ψ) :
    axisymmetricLaplacian ψ' p = axisymmetricLaplacian ψ p := by
  unfold axisymmetricLaplacian
  rw [(first_eventuallyEq (first_eventuallyEq hψ)).eq_of_nhds,
    (first_eventuallyEq hψ).eq_of_nhds,
    (second_eventuallyEq (second_eventuallyEq hψ)).eq_of_nhds]

/-- The physical half-disk equations depend only on the three local profile germs. -/
theorem critical_equations_congr_germs
    {U omega ψ U' omega' ψ' : Scalar} {D : Set Plane}
    (hU : ∀ p ∈ D, U' =ᶠ[𝓝 p] U) (hOmega : ∀ p ∈ D, omega' =ᶠ[𝓝 p] omega)
    (hψ : ∀ p ∈ D, ψ' =ᶠ[𝓝 p] ψ)
    (h : CriticalEquationsOn U omega ψ D) : CriticalEquationsOn U' omega' ψ' D := by
  intro p hp
  have hU' := hU p hp
  have hOmega' := hOmega p hp
  have hψ' := hψ p hp
  have hPow : U' ^ 2 =ᶠ[𝓝 p] U ^ 2 := hU'.mono fun x hx ↦ congrArg (fun y : ℝ ↦ y ^ 2) hx
  obtain ⟨h₁, h₂, h₃⟩ := h p hp
  refine ⟨?_, ?_, ?_⟩
  · rw [transport_congr_germ hψ' hU', (second_eventuallyEq hψ').eq_of_nhds, hU'.eq_of_nhds]
    exact h₁
  · rw [transport_congr_germ hψ' hOmega', hOmega'.eq_of_nhds, (second_eventuallyEq hPow).eq_of_nhds]
    exact h₂
  · rw [laplacian_congr_germ hψ', hOmega'.eq_of_nhds]
    exact h₃

/-- The cutoff preserves the specified strict outward condition on the original circle. -/
theorem strictly_outward_congr_germs {ψ ψ' : Scalar} {L : ℝ}
    (hψ : ∀ p, radiusSquared p = L ^ 2 → ψ' =ᶠ[𝓝 p] ψ)
    (h : StrictlyOutward ψ L) : StrictlyOutward ψ' L := by
  intro p hp hR
  have hψ' := hψ p hR
  unfold outwardComponent physicalDrift₁ physicalDrift₂
  rw [(first_eventuallyEq hψ').eq_of_nhds, (second_eventuallyEq hψ').eq_of_nhds, hψ'.eq_of_nhds]
  exact h p hp hR

/-- The closed physical half-disk is the limit of its strictly smaller radial shells,
with the nonnegative radial coordinate preserved throughout. -/
theorem closed_half_disk_subset_closure {L : ℝ} (hL : 0 < L) :
    {p : Plane | 0 ≤ p.1 ∧ radiusSquared p ≤ L ^ 2} ⊆
      closure {p : Plane | 0 ≤ p.1 ∧ radiusSquared p < L ^ 2} := by
  intro p hp
  let γ := fun t : ℝ ↦ (t * p.1, t * p.2)
  have hC : Continuous γ := by unfold γ; fun_prop
  have hOne : γ 1 = p := by
    apply Prod.ext <;> simp [γ]
  have hT : (1 : ℝ) ∈ closure (Ioo (0 : ℝ) 1) := by
    rw [closure_Ioo (show (0 : ℝ) ≠ 1 by norm_num)]
    exact ⟨zero_le_one, le_rfl⟩
  have hImage : γ '' Ioo (0 : ℝ) 1 ⊆ {p : Plane | 0 ≤ p.1 ∧ radiusSquared p < L ^ 2} := by
    rintro _ ⟨t, ht, rfl⟩
    have hScaled : radiusSquared (γ t) = t ^ 2 * radiusSquared p := by
      unfold γ radiusSquared
      ring
    have h₁ : t ^ 2 < 1 := by nlinarith only [mul_pos (sub_pos.mpr ht.2) (add_pos ht.1 zero_lt_one)]
    have h₂ : t ^ 2 * radiusSquared p ≤ t ^ 2 * L ^ 2 :=
      mul_le_mul_of_nonneg_left hp.2 (sq_nonneg _)
    have h₃ : t ^ 2 * L ^ 2 < L ^ 2 := by
      simpa only [one_mul] using mul_lt_mul_of_pos_right h₁ (sq_pos_of_pos hL)
    exact ⟨mul_nonneg ht.1.le hp.1, hScaled ▸ h₂.trans_lt h₃⟩
  have hCl := closure_mono hImage (mem_closure_image hC.continuousAt hT)
  rwa [hOne] at hCl

/-- The manuscript's bounded-domain conclusion for profiles given only on a larger
physical disk: swirl and vorticity vanish through the axis and curved boundary. -/
def LocalHalfDiskNonexistence : Prop :=
  ∀ (U omega ψ : Scalar) (L R : ℝ), 0 < L → L < R →
    SmoothAxisRegularOnDisk U R → SmoothAxisRegularOnDisk omega R → SmoothAxisRegularOnDisk ψ R →
    CriticalEquationsOn U omega ψ {p | 0 < p.1 ∧ radiusSquared p < L ^ 2} →
    StrictlyOutward ψ L →
    ∀ p : Plane, 0 ≤ p.1 → radiusSquared p ≤ L ^ 2 → U p = 0 ∧ omega p = 0

/-- The globally smooth half-disk theorem gives the closed-disk conclusion for
local data by extending exactly the profile germs used in its equations. -/
theorem local_half_disk_nonexistence_from_half_disk
    (hDisk : HalfDiskNonexistence) : LocalHalfDiskNonexistence := by
  intro U omega ψ L R hL hLR hU hOmega hψ hEq hOut
  obtain ⟨U', hU', hUg, _⟩ := exists_even_smooth_profile_extension hL.le hLR hU
  obtain ⟨omega', hOmega', hOmegag, _⟩ := exists_even_smooth_profile_extension hL.le hLR hOmega
  obtain ⟨ψ', hψ', hψg, _⟩ := exists_even_smooth_profile_extension hL.le hLR hψ
  have hEq' := critical_equations_congr_germs (D := {p | 0 < p.1 ∧ radiusSquared p < L ^ 2})
    (fun p hp ↦ hUg p hp.2.le) (fun p hp ↦ hOmegag p hp.2.le) (fun p hp ↦ hψg p hp.2.le) hEq
  have hOut' := strictly_outward_congr_germs (fun p h ↦ hψg p h.le) hOut
  have hInterior := hDisk U' omega' ψ' hU' hOmega' hψ' L hL hEq' hOut'
  let Z := {p | U' p = 0} ∩ {p | omega' p = 0}
  have hClosed : IsClosed Z :=
    (isClosed_eq hU'.1.continuous continuous_const).inter
      (isClosed_eq hOmega'.1.continuous continuous_const)
  have hZeroClosure : closure {p : Plane | 0 ≤ p.1 ∧ radiusSquared p < L ^ 2} ⊆ Z :=
    closure_minimal (fun p hp ↦ hInterior p hp.1 hp.2) hClosed
  intro p hpr hp
  have hZero := hZeroClosure (closed_half_disk_subset_closure hL ⟨hpr, hp⟩)
  exact ⟨(hUg p hp).eq_of_nhds.symm.trans hZero.1, (hOmegag p hp).eq_of_nhds.symm.trans hZero.2⟩

end CriticalEuler.LocalHalfDiskProfiles

#print axioms CriticalEuler.LocalHalfDiskProfiles.exists_even_smooth_profile_extension
#print axioms CriticalEuler.LocalHalfDiskProfiles.critical_equations_congr_germs
#print axioms CriticalEuler.LocalHalfDiskProfiles.strictly_outward_congr_germs
#print axioms CriticalEuler.LocalHalfDiskProfiles.closed_half_disk_subset_closure
#print axioms CriticalEuler.LocalHalfDiskProfiles.local_half_disk_nonexistence_from_half_disk
