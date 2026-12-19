import CenterOrbit
import Mathlib.Analysis.ODE.PicardLindelof
import Mathlib

/-! Global existence and trapping of the actual scalar backward center flow. -/

open Set Filter Metric
open scoped Topology NNReal

namespace EulerNonexistence.ScalarCenterFlow

private theorem exists_bounded_ode_on_symmetric_interval
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {g : E → E} {K M : ℝ≥0} (hLip : LipschitzWith K g) (hBound : ∀ x, ‖g x‖ ≤ M)
    (x : E) {T : ℝ} (hT : 0 < T) :
    ∃ γ : ℝ → E, γ 0 = x ∧ ∀ u ∈ Ioo (-T) T, HasDerivAt γ (g (γ u)) u := by
  let t₀ : Icc (-T) T := ⟨0, ⟨by linarith, hT.le⟩⟩
  let R : ℝ≥0 := M * ⟨T, hT.le⟩
  have H : IsPicardLindelof (fun _ ↦ g) t₀ x R 0 M K := by
    refine ⟨fun _ _ ↦ hLip.lipschitzOnWith, fun _ _ ↦ continuousOn_const,
      fun _ _ y _ ↦ hBound y, ?_⟩
    simp [t₀, R]
    exact (Nonneg.coe_mul M ⟨T, hT.le⟩).ge
  obtain ⟨γ, hγ₀, hD⟩ := H.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
  exact ⟨γ, hγ₀, fun u hu ↦
    (hD u (Ioo_subset_Icc_self hu)).hasDerivAt (Icc_mem_nhds hu.1 hu.2)⟩

/-- A bounded globally Lipschitz autonomous vector field has a global integral curve. We
apply Picard on every bounded time interval and identify overlaps by uniqueness. -/
theorem exists_global_integral_curve_of_bounded_lipschitz
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {g : E → E} {K M : ℝ≥0} (hLip : LipschitzWith K g) (hBound : ∀ x, ‖g x‖ ≤ M)
    (x : E) :
    ∃ γ : ℝ → E, γ 0 = x ∧ ∀ u, HasDerivAt γ (g (γ u)) u := by
  classical
  choose γ hzero hD using fun T : Ioi (0 : ℝ) ↦ exists_bounded_ode_on_symmetric_interval hLip hBound x T.2
  let R := fun u : ℝ ↦ (⟨|u| + 1, by change 0 < |u| + 1; positivity⟩ : Ioi (0 : ℝ))
  have hR (u : ℝ) : u ∈ Ioo (-(R u : ℝ)) (R u) := by
    constructor
    · change -(|u| + 1) < u
      linarith only [neg_abs_le u]
    · change u < |u| + 1
      linarith only [le_abs_self u]
  have hOverlap (T T' : Ioi (0 : ℝ)) :
      EqOn (γ T) (γ T') (Ioo (-(T : ℝ)) T ∩ Ioo (-(T' : ℝ)) T') := by
    let S := min (T : ℝ) T'
    have hS : 0 < S := lt_min T.2 T'.2
    have hEq : Ioo (-(T : ℝ)) T ∩ Ioo (-(T' : ℝ)) T' = Ioo (-S) S := by
      rcases le_total (T : ℝ) (T' : ℝ) with h | h
      · rw [show S = (T : ℝ) from min_eq_left h,
          inter_eq_left.mpr (Ioo_subset_Ioo (neg_le_neg h) h)]
      · rw [show S = (T' : ℝ) from min_eq_right h,
          inter_eq_right.mpr (Ioo_subset_Ioo (neg_le_neg h) h)]
    have hInc : Ioo (-S) S ⊆ Ioo (-(T : ℝ)) T :=
      Ioo_subset_Ioo (neg_le_neg (min_le_left _ _)) (min_le_left _ _)
    have hInc' : Ioo (-S) S ⊆ Ioo (-(T' : ℝ)) T' :=
      Ioo_subset_Ioo (neg_le_neg (min_le_right _ _)) (min_le_right _ _)
    rw [hEq]
    apply ODE_solution_unique_of_mem_Ioo (K := K) (v := fun _ ↦ g) (s := fun _ ↦ univ)
      (t₀ := 0)
    · exact fun _ _ ↦ hLip.lipschitzOnWith
    · exact ⟨by linarith, hS⟩
    · exact fun u hu ↦ ⟨hD T u (hInc hu), mem_univ _⟩
    · exact fun u hu ↦ ⟨hD T' u (hInc' hu), mem_univ _⟩
    · exact (hzero T).trans (hzero T').symm
  let Γ := fun u ↦ γ (R u) u
  refine ⟨Γ, hzero (R 0), fun u ↦ ?_⟩
  have heq : Γ =ᶠ[𝓝 u] γ (R u) := by
    filter_upwards [isOpen_Ioo.mem_nhds (hR u)] with v hv
    exact hOverlap (R v) (R u) ⟨hR v, hv⟩
  rw [heq.self_of_nhds]
  exact (hD (R u) u (hR u)).congr_of_eventuallyEq heq

/-- Uniqueness of a global autonomous solution from its value at any time. -/
theorem global_autonomous_unique
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : E → E} {K : ℝ≥0} (hLip : LipschitzWith K g) {γ η : ℝ → E}
    (hγ : ∀ u, HasDerivAt γ (g (γ u)) u) (hη : ∀ u, HasDerivAt η (g (η u)) u)
    {t : ℝ} (ht : γ t = η t) : γ = η := by
  apply ODE_solution_unique_univ (v := fun _ ↦ g) (s := fun _ ↦ univ) (t₀ := t)
  · exact fun _ ↦ hLip.lipschitzOnWith
  · exact fun u ↦ ⟨hγ u, mem_univ _⟩
  · exact fun u ↦ ⟨hη u, mem_univ _⟩
  · exact ht

/-- A bounded globally Lipschitz autonomous field gives a flow with the exact time-addition
law, valid for positive and negative times. -/
theorem exists_global_autonomous_flow
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {g : E → E} {K M : ℝ≥0} (hLip : LipschitzWith K g) (hBound : ∀ x, ‖g x‖ ≤ M) :
    ∃ Φ : E → ℝ → E, (∀ x, Φ x 0 = x) ∧
      (∀ x u, HasDerivAt (Φ x) (g (Φ x u)) u) ∧
      (∀ x u v, Φ x (u + v) = Φ (Φ x u) v) := by
  classical
  choose Φ h₀ hD using exists_global_integral_curve_of_bounded_lipschitz hLip hBound
  refine ⟨Φ, h₀, hD, fun x u v ↦ ?_⟩
  have hShift (t : ℝ) :
      HasDerivAt (fun t ↦ Φ x (u + t)) (g (Φ x (u + t))) t := by
    have he : HasDerivAt (fun v : ℝ ↦ u + v) 1 t := (hasDerivAt_id t).const_add u
    simpa only [Function.comp_def, one_smul] using (hD x (u + t)).scomp t he
  have heq : (fun t ↦ Φ x (u + t)) = Φ (Φ x u) :=
    global_autonomous_unique hLip hShift (hD _) (t := 0) (by simp only [add_zero, h₀])
  exact congrFun heq v

/-- Clip the argument to the interval before evaluating the backward drift. -/
noncomputable def clampedBackward (f : ℝ → ℝ) {left right : ℝ} (h : left ≤ right) (x : ℝ) : ℝ :=
  -f (projIcc left right h x)

theorem clampedBackward_eq {f : ℝ → ℝ} {left right x : ℝ} (h : left ≤ right)
    (hx : x ∈ Icc left right) : clampedBackward f h x = -f x := by
  rw [clampedBackward, projIcc_of_mem h hx]

theorem clampedBackward_lipschitz {f : ℝ → ℝ} {left right : ℝ} {K : ℝ≥0}
    (h : left ≤ right) (hf : LipschitzOnWith K f (Icc left right)) :
    LipschitzWith K (clampedBackward f h) := by
  intro x y
  calc
    edist (clampedBackward f h x) (clampedBackward f h y)
      = edist (f (projIcc left right h x)) (f (projIcc left right h y)) := edist_neg_neg _ _
    _ ≤ K * edist (projIcc left right h x : ℝ) (projIcc left right h y : ℝ) :=
      hf (projIcc left right h x).2 (projIcc left right h y).2
    _ ≤ K * edist x y := by
      gcongr
      simpa only [one_mul, ENNReal.coe_one, Subtype.edist_eq] using LipschitzWith.projIcc h x y

theorem clampedBackward_bounded {f : ℝ → ℝ} {left right : ℝ} (h : left ≤ right)
    (hf : ContinuousOn f (Icc left right)) :
    ∃ M : ℝ≥0, ∀ x, ‖clampedBackward f h x‖ ≤ M := by
  obtain ⟨m, hm⟩ := isCompact_Icc.bddAbove_image hf.norm
  let M : ℝ≥0 := ⟨max m 0, le_max_right _ _⟩
  refine ⟨M, fun x ↦ ?_⟩
  rw [clampedBackward, norm_neg]
  exact (hm (mem_image_of_mem _ (projIcc left right h x).2)).trans (le_max_left _ _)

/-- A uniform derivative bound supplies the exact initial Lipschitz bound on the center interval. -/
theorem interval_lipschitz_of_derivative_bound
    {f df : ℝ → ℝ} {left right : ℝ} {K : ℝ≥0}
    (hD : ∀ t ∈ Icc left right, HasDerivAt f (df t) t)
    (hBound : ∀ t ∈ Icc left right, ‖df t‖ ≤ K) :
    LipschitzOnWith K f (Icc left right) := by
  apply (convex_Icc left right).lipschitzOnWith_of_nnNorm_fderiv_le (𝕜 := ℝ)
  · exact fun t ht ↦ (hD t ht).differentiableAt
  · intro t ht
    apply NNReal.coe_le_coe.mp
    change ‖fderiv ℝ f t‖ ≤ K
    rw [(hD t ht).hasFDerivAt.fderiv]
    simpa using hBound t ht

/-- The actual globally defined backward scalar flow agrees with the original center ODE at
every nonnegative time, stays in the closed interval, and converges to a root of the center drift. -/
theorem exists_trapped_backward_center_flow
    {f df : ℝ → ℝ} {left right : ℝ} {K : ℝ≥0} (h : left ≤ right)
    (hD : ∀ x ∈ Icc left right, HasDerivAt f (df x) x)
    (hBound : ∀ x ∈ Icc left right, ‖df x‖ ≤ K)
    (hLeft : f left ≤ 0) (hRight : 0 ≤ f right) :
    ∃ Φ : ℝ → ℝ → ℝ, (∀ x, Φ x 0 = x) ∧
      (∀ x u, HasDerivAt (Φ x) (clampedBackward f h (Φ x u)) u) ∧
      (∀ x u v, Φ x (u + v) = Φ (Φ x u) v) ∧
      ∀ x ∈ Icc left right,
        (∀ u ≥ 0, Φ x u ∈ Icc left right ∧ HasDerivAt (Φ x) (-f (Φ x u)) u) ∧
        ∃ p ∈ Icc left right, f p = 0 ∧ Tendsto (Φ x) atTop (𝓝 p) := by
  let g := clampedBackward f h
  have hLip : LipschitzWith K g :=
    clampedBackward_lipschitz h (interval_lipschitz_of_derivative_bound hD hBound)
  have hC : ContinuousOn f (Icc left right) :=
    fun x hx ↦ (hD x hx).continuousAt.continuousWithinAt
  obtain ⟨M, hM⟩ := clampedBackward_bounded h hC
  obtain ⟨Φ, h₀, hDer, hAdd⟩ := exists_global_autonomous_flow hLip hM
  have hl : 0 ≤ g left := by
    change 0 ≤ clampedBackward f h left
    rwa [clampedBackward_eq h ⟨le_rfl, h⟩, neg_nonneg]
  have hr : g right ≤ 0 := by
    change clampedBackward f h right ≤ 0
    rwa [clampedBackward_eq h ⟨h, le_rfl⟩, neg_nonpos]
  refine ⟨Φ, h₀, hDer, hAdd, fun x hx ↦ ?_⟩
  have hx₀ : Φ x 0 ∈ Icc left right := (h₀ x).symm ▸ hx
  obtain ⟨hStay, p, hp, hp0, hlim⟩ := CenterOrbit.trapped_center_trajectory hLip (hDer x) hx₀ hl hr
  refine ⟨?_, p, hp, ?_, hlim⟩
  · intro u hu
    have hu' := hStay u hu
    exact ⟨hu', clampedBackward_eq h hu' ▸ hDer x u⟩
  · change clampedBackward f h p = 0 at hp0
    rwa [clampedBackward_eq h hp, neg_eq_zero] at hp0


/-- Grönwall's estimate for the actual autonomous flow at a nonnegative time. -/
theorem autonomous_flow_distance_upper
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : E → E} {K : ℝ≥0} (hLip : LipschitzWith K g) {Φ : E → ℝ → E}
    (h₀ : ∀ x, Φ x 0 = x) (hD : ∀ x u, HasDerivAt (Φ x) (g (Φ x u)) u)
    (x y : E) {u : ℝ} (hu : 0 ≤ u) :
    dist (Φ x u) (Φ y u) ≤ dist x y * Real.exp ((K : ℝ) * u) := by
  have hc (z : E) : Continuous (Φ z) :=
    continuous_iff_continuousAt.mpr fun t ↦ (hD z t).continuousAt
  have h :=
    dist_le_of_trajectories_ODE (a := 0) (b := u) (v := fun _ ↦ g) (fun _ ↦ hLip)
      (hc x).continuousOn (fun t _ ↦ (hD x t).hasDerivWithinAt)
      (hc y).continuousOn (fun t _ ↦ (hD y t).hasDerivWithinAt)
      (δ := dist x y) (by rw [h₀, h₀]) u ⟨hu, le_rfl⟩
  simpa only [sub_zero] using h

/-- Exact forward and reverse distance control. Applying the upper estimate to the inverse
flow gives the factor needed to preserve the interior inset. -/
theorem autonomous_flow_distance_lower
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : E → E} {K : ℝ≥0} (hLip : LipschitzWith K g) {Φ : E → ℝ → E}
    (h₀ : ∀ x, Φ x 0 = x) (hD : ∀ x u, HasDerivAt (Φ x) (g (Φ x u)) u)
    (hAdd : ∀ x u v, Φ x (u + v) = Φ (Φ x u) v)
    (x y : E) {u : ℝ} (hu : 0 ≤ u) :
    dist x y * Real.exp (-(K : ℝ) * u) ≤ dist (Φ x u) (Φ y u) := by
  let Ψ := fun (x : E) (t : ℝ) ↦ Φ x (-t)
  have hΨ₀ (x : E) : Ψ x 0 = x := by simp [Ψ, h₀]
  have hΨD (x : E) (t : ℝ) : HasDerivAt (Ψ x) ((fun z ↦ -g z) (Ψ x t)) t := by
    have h := (hD x (-t)).scomp t ((hasDerivAt_id t).neg)
    simpa only [Ψ, Function.comp_def, id_eq, neg_smul, one_smul] using h
  have hInv (x : E) : Ψ (Φ x u) u = x := by
    change Φ (Φ x u) (-u) = x
    rw [← hAdd, add_neg_cancel, h₀]
  have h := autonomous_flow_distance_upper hLip.neg hΨ₀ hΨD (Φ x u) (Φ y u) hu
  rw [hInv, hInv] at h
  rw [neg_mul, Real.exp_neg, ← div_eq_mul_inv]
  exact (div_le_iff₀ (Real.exp_pos _)).mpr h

/-- Time maps of a globally unique scalar flow preserve strict order. -/
theorem real_autonomous_flow_strictMono {g : ℝ → ℝ} {Φ : ℝ → ℝ → ℝ}
    (h₀ : ∀ x, Φ x 0 = x) (hD : ∀ x u, HasDerivAt (Φ x) (g (Φ x u)) u)
    (hAdd : ∀ x u v, Φ x (u + v) = Φ (Φ x u) v) (u : ℝ) :
    StrictMono (fun x ↦ Φ x u) := by
  intro x y hxy
  by_contra! hu
  let δ := fun t ↦ Φ y t - Φ x t
  have hC (x : ℝ) : Continuous (Φ x) := continuous_iff_continuousAt.mpr (fun t ↦ (hD x t).continuousAt)
  have hδ : Continuous δ := (hC y).sub (hC x)
  have h₀' : 0 ≤ δ 0 := by dsimp [δ]; rw [h₀, h₀]; exact sub_nonneg.mpr hxy.le
  have hu' : δ u ≤ 0 := sub_nonpos.mpr hu
  have hzero : 0 ∈ uIcc (δ 0) (δ u) := by
    rw [uIcc_of_ge (hu'.trans h₀')]
    exact ⟨hu', h₀'⟩
  obtain ⟨t, _, ht⟩ := intermediate_value_uIcc hδ.continuousOn hzero
  have hyt : Φ y t = Φ x t := sub_eq_zero.mp ht
  have hRev (x : ℝ) : Φ (Φ x t) (-t) = x := by rw [← hAdd, add_neg_cancel, h₀]
  rw [← hRev y, hyt, hRev x] at hxy
  exact lt_irrefl _ hxy

/-- actual inward endpoint motion and the two-sided scalar Grönwall bound preserve the center
inset by the factor exp(-K u). This uses only the Lipschitz extension and its global flow. -/
theorem trapped_center_flow_maps_inset
    {f : ℝ → ℝ} {left right : ℝ} {K : ℝ≥0} (h : left ≤ right)
    (hLip : LipschitzOnWith K f (Icc left right)) (hl : f left ≤ 0) (hr : 0 ≤ f right)
    {Φ : ℝ → ℝ → ℝ} (h₀ : ∀ x, Φ x 0 = x)
    (hD : ∀ x u, HasDerivAt (Φ x) (clampedBackward f h (Φ x u)) u)
    (hAdd : ∀ x u v, Φ x (u + v) = Φ (Φ x u) v) {σ u : ℝ}
    (hσ : 0 ≤ σ) (hu : 0 ≤ u) :
    MapsTo (fun x ↦ Φ x u) (Ioo (left + σ) (right - σ))
      (Ioo (left + σ * Real.exp (-(K : ℝ) * u)) (right - σ * Real.exp (-(K : ℝ) * u))) := by
  let g := clampedBackward f h
  have hg : LipschitzWith K g := clampedBackward_lipschitz h hLip
  have hgl : 0 ≤ g left := by
    change 0 ≤ clampedBackward f h left
    rwa [clampedBackward_eq h ⟨le_rfl, h⟩, neg_nonneg]
  have hgr : g right ≤ 0 := by
    change clampedBackward f h right ≤ 0
    rwa [clampedBackward_eq h ⟨h, le_rfl⟩, neg_nonpos]
  have hStay (x : ℝ) (hx : x ∈ Icc left right) : Φ x u ∈ Icc left right := by
    have hinit : Φ x 0 ∈ Icc left right := (h₀ x).symm ▸ hx
    exact (CenterOrbit.trapped_center_trajectory hg (hD x) hinit hgl hgr).1 u hu
  have hmono := real_autonomous_flow_strictMono h₀ hD hAdd u
  intro x hx
  have hxL : left < x := by linarith only [hσ, hx.1]
  have hxR : x < right := by linarith only [hσ, hx.2]
  have hL := autonomous_flow_distance_lower hg h₀ hD hAdd x left hu
  have hR := autonomous_flow_distance_lower hg h₀ hD hAdd right x hu
  simp only [Real.dist_eq] at hL hR
  rw [abs_of_pos (sub_pos.mpr hxL), abs_of_pos (sub_pos.mpr (hmono hxL))] at hL
  rw [abs_of_pos (sub_pos.mpr hxR), abs_of_pos (sub_pos.mpr (hmono hxR))] at hR
  have hFl := (hStay left ⟨le_rfl, h⟩).1
  have hFr := (hStay right ⟨h, le_rfl⟩).2
  have hα := Real.exp_pos (-(K : ℝ) * u)
  have hlt := mul_lt_mul_of_pos_right (show σ < x - left by linarith only [hx.1]) hα
  have hrt := mul_lt_mul_of_pos_right (show σ < right - x by linarith only [hx.2]) hα
  exact ⟨by linarith only [hL, hFl, hlt], by linarith only [hR, hFr, hrt]⟩

/-- The center inset theorem holds for an actual flow constructed from the differentiable drift. -/
theorem exists_trapped_backward_center_flow_with_insets
    {f df : ℝ → ℝ} {left right : ℝ} {K : ℝ≥0} (h : left ≤ right)
    (hD : ∀ x ∈ Icc left right, HasDerivAt f (df x) x)
    (hBound : ∀ x ∈ Icc left right, ‖df x‖ ≤ K)
    (hLeft : f left ≤ 0) (hRight : 0 ≤ f right) :
    ∃ Φ : ℝ → ℝ → ℝ, (∀ x, Φ x 0 = x) ∧
      (∀ x u v, Φ x (u + v) = Φ (Φ x u) v) ∧
      (∀ x ∈ Icc left right, ∀ u ≥ 0,
        Φ x u ∈ Icc left right ∧ HasDerivAt (Φ x) (-f (Φ x u)) u) ∧
      ∀ σ ≥ 0, ∀ u ≥ 0, MapsTo (fun x ↦ Φ x u) (Ioo (left + σ) (right - σ))
        (Ioo (left + σ * Real.exp (-(K : ℝ) * u)) (right - σ * Real.exp (-(K : ℝ) * u))) := by
  obtain ⟨Φ, h₀, hDer, hAdd, hTrap⟩ := exists_trapped_backward_center_flow h hD hBound hLeft hRight
  refine ⟨Φ, h₀, hAdd, fun x hx ↦ (hTrap x hx).1, fun σ hσ u hu ↦ ?_⟩
  exact trapped_center_flow_maps_inset h (interval_lipschitz_of_derivative_bound hD hBound)
    hLeft hRight h₀ hDer hAdd hσ hu

end EulerNonexistence.ScalarCenterFlow

#print axioms EulerNonexistence.ScalarCenterFlow.exists_global_integral_curve_of_bounded_lipschitz
#print axioms EulerNonexistence.ScalarCenterFlow.global_autonomous_unique
#print axioms EulerNonexistence.ScalarCenterFlow.exists_global_autonomous_flow
#print axioms EulerNonexistence.ScalarCenterFlow.clampedBackward_eq
#print axioms EulerNonexistence.ScalarCenterFlow.clampedBackward_lipschitz
#print axioms EulerNonexistence.ScalarCenterFlow.clampedBackward_bounded
#print axioms EulerNonexistence.ScalarCenterFlow.interval_lipschitz_of_derivative_bound
#print axioms EulerNonexistence.ScalarCenterFlow.exists_trapped_backward_center_flow
#print axioms EulerNonexistence.ScalarCenterFlow.autonomous_flow_distance_upper
#print axioms EulerNonexistence.ScalarCenterFlow.autonomous_flow_distance_lower
#print axioms EulerNonexistence.ScalarCenterFlow.real_autonomous_flow_strictMono
#print axioms EulerNonexistence.ScalarCenterFlow.trapped_center_flow_maps_inset
#print axioms EulerNonexistence.ScalarCenterFlow.exists_trapped_backward_center_flow_with_insets
