import Section2Global
import AppendixADilation
import StationaryLinearization
import StationarySpectralDirections

/-!
# Sections 3.1–3.2: Local Geometry Near a Nonisolated Stationary Point and Transverse Fibers (`lem:fibers`)

Formalizes:
- Section 3.1 (`section31_local_geometry`): local zero-component curve `q(s)`, parameter set `S`,
  moving eigenbasis `(v(s), q'(s))` with `det(v(s), q'(s)) = 1` and `DG(q(s)) v(s) = (3/2) v(s)` on `S`.
- Section 3.2 (`lemma12_transverse_fibers` / `lem:fibers`, `backward_fiber_flow`):
  construction of the smooth coordinate chart `X(b, s)` (`J > 0`, `J(0, s) = 1`),
  prepared dilation transport equation `eq:prepared-transport`,
  differentiated dilation equation `eq:diff-dilation`,
  invariant fiber equation `eq:stationary-fiber` on `S ∩ I_*`,
  and backward flow convergence `Φ_t^G(X(b, s)) = X(b e^{3t/2}, s) → q(s)` as `t → -∞`.
-/

open Filter Set Function MeasureTheory Metric Topology
open scoped ContDiff NNReal Interval

namespace CurrentEuler.Section3

open CriticalEuler
open CriticalEuler.HalfDiskFlux
open CriticalEuler.OffAxisChartEquations
open CriticalEuler.ActualCapTransport
open CriticalEuler.StationaryLinearization
open CurrentEuler.Section2
open CurrentEuler.AppendixA

noncomputable section

/-- Standard 2D determinant `a₁ b₂ - a₂ b₁`. -/
def det2 (a b : Plane) : ℝ := a.1 * b.2 - a.2 * b.1

@[simp] lemma det2_smul_left (c : ℝ) (a b : Plane) : det2 (c • a) b = c * det2 a b := by
  simp [det2]; ring

@[simp] lemma det2_smul_right (c : ℝ) (a b : Plane) : det2 a (c • b) = c * det2 a b := by
  simp [det2]; ring

lemma det2_linear_indep_of_eigenvectors {L : Plane →L[ℝ] Plane} {κ : ℝ} (hκ : κ ≠ 0)
    {c v : Plane} (hc0 : c ≠ 0) (hv0 : v ≠ 0) (hc : L c = 0) (hv : L v = κ • v) :
    det2 v c ≠ 0 := by
  intro hdet
  have hCol : ∃ t : ℝ, c = t • v := by
    by_cases hv1 : v.1 = 0
    · have hv2 : v.2 ≠ 0 := fun h2 => hv0 (by ext <;> assumption)
      have hc1 : c.1 = 0 := by
        have h : v.1 * c.2 - v.2 * c.1 = 0 := hdet
        rw [hv1, zero_mul, zero_sub, neg_eq_zero, mul_eq_zero] at h
        exact h.resolve_left hv2
      refine ⟨c.2 / v.2, by ext <;> simp [hv1, hc1, div_mul_cancel₀ _ hv2]⟩
    · refine ⟨c.1 / v.1, ?_⟩
      ext
      · simp [div_mul_cancel₀ _ hv1]
      · simp only [Prod.smul_snd, smul_eq_mul]
        have h : v.1 * c.2 - v.2 * c.1 = 0 := hdet
        field_simp [hv1]
        linarith
  rcases hCol with ⟨t, rfl⟩
  have ht0 : t ≠ 0 := fun h => hc0 (by simp [h])
  have hL : (t * κ) • v = 0 := by
    calc
      (t * κ) • v = t • (κ • v) := mul_smul t κ v
      _ = t • (L v) := by rw [hv]
      _ = L (t • v) := (map_smul L t v).symm
      _ = 0 := hc
  have htk : t * κ = 0 := (smul_eq_zero.mp hL).resolve_right hv0
  exact (mul_ne_zero ht0 hκ) htk

/-- Explicit 2×2 bounded linear equivalence from a continuous linear map with nonzero determinant. -/
def planeLinearEquivOfDet {L : Plane →L[ℝ] Plane}
    (hdet : det2 (L (1, 0)) (L (0, 1)) ≠ 0) : Plane ≃L[ℝ] Plane :=
  let v₁ := L (1, 0)
  let v₂ := L (0, 1)
  let D := det2 v₁ v₂
  { toFun := L
    invFun := fun y => ((y.1 * v₂.2 - y.2 * v₂.1) / D, (v₁.1 * y.2 - v₁.2 * y.1) / D)
    map_add' := L.map_add
    map_smul' := fun c x => by simp [L.map_smul]
    left_inv := fun x => by
      have hx : x = x.1 • (1, 0) + x.2 • (0, 1) := by ext <;> simp
      have hLx : L x = x.1 • v₁ + x.2 • v₂ := by
        calc
          L x = L (x.1 • (1, 0) + x.2 • (0, 1)) := congrArg L hx
          _ = x.1 • v₁ + x.2 • v₂ := by rw [L.map_add, L.map_smul, L.map_smul]
      have hD : D ≠ 0 := hdet
      rw [hLx]
      ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;>
        field_simp [hD] <;> dsimp [D, det2] <;> ring
    right_inv := fun y => by
      let a := (y.1 * v₂.2 - y.2 * v₂.1) / D
      let b := (v₁.1 * y.2 - v₁.2 * y.1) / D
      have hab : (a, b) = a • (1, 0) + b • (0, 1) := by ext <;> simp
      have hLab : L (a, b) = a • v₁ + b • v₂ := by
        calc
          L (a, b) = L (a • (1, 0) + b • (0, 1)) := congrArg L hab
          _ = a • v₁ + b • v₂ := by rw [L.map_add, L.map_smul, L.map_smul]
      have hD : D ≠ 0 := hdet
      rw [hLab]
      ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;>
        dsimp [a, b] <;> field_simp [hD] <;> dsimp [D, det2] <;> ring
    continuous_toFun := L.continuous
    continuous_invFun :=
      (((continuous_fst.mul continuous_const).sub
        (continuous_snd.mul continuous_const)).div_const D).prodMk
        (((continuous_const.mul continuous_snd).sub
          (continuous_const.mul continuous_fst)).div_const D) }

@[simp] lemma planeLinearEquivOfDet_coe {L : Plane →L[ℝ] Plane}
    (hdet : det2 (L (1, 0)) (L (0, 1)) ≠ 0) :
    (planeLinearEquivOfDet hdet : Plane →L[ℝ] Plane) = L := rfl

/-- Reusable 2D local-inverse `C^∞` upgrade on open sets in `Plane`. -/
lemma plane_localInverse_contDiffOn {F : Plane → Plane} {U : Set Plane} {x₀ : Plane}
    (hU : IsOpen U) (hx₀ : x₀ ∈ U) (hF : ContDiffOn ℝ ∞ F U)
    (hdet : det2 (fderiv ℝ F x₀ (1, 0)) (fderiv ℝ F x₀ (0, 1)) ≠ 0) :
    ∃ (r_s r_t : ℝ) (F_inv : Plane → Plane),
      0 < r_s ∧ 0 < r_t ∧
      ball x₀ r_s ⊆ U ∧
      (∀ x ∈ ball x₀ r_s, F_inv (F x) = x) ∧
      (∀ y ∈ ball (F x₀) r_t, F (F_inv y) = y) ∧
      (∀ y ∈ ball (F x₀) r_t, F_inv y ∈ ball x₀ r_s) ∧
      ContDiffOn ℝ ∞ F_inv (ball (F x₀) r_t) ∧
      F_inv (F x₀) = x₀ := by
  obtain ⟨r₀, Ftilde, hr₀, hFtilde, hFtilde_eq⟩ := smooth_cutoff_near (hU.mem_nhds hx₀) hF
  have hFx₀ : Ftilde x₀ = F x₀ := hFtilde_eq (mem_ball_self hr₀)
  have hDF_eq : fderiv ℝ Ftilde x₀ = fderiv ℝ F x₀ :=
    Filter.EventuallyEq.fderiv_eq (by
      filter_upwards [isOpen_ball.mem_nhds (mem_ball_self hr₀)] with y hy
      exact hFtilde_eq hy)
  have hdet' : det2 (fderiv ℝ Ftilde x₀ (1, 0)) (fderiv ℝ Ftilde x₀ (0, 1)) ≠ 0 := by
    rw [hDF_eq]; exact hdet
  let Φ' := planeLinearEquivOfDet hdet'
  have hFtilde_fd : HasFDerivAt Ftilde (Φ' : Plane →L[ℝ] Plane) x₀ :=
    (hFtilde.differentiable (by decide) x₀).hasFDerivAt
  obtain ⟨δL, δS, Ψ, hδL_pos, hδS_pos, hΨ_left, hΨ_right, hΨ_cd, hΨ0⟩ :=
    localInverse_contDiffOn_of_contDiff hFtilde hFtilde_fd
  rcases Metric.mem_nhds_iff.mp (hU.mem_nhds hx₀) with ⟨r_U, hr_U_pos, hr_U_sub⟩
  let r_s := min δL (min r₀ r_U)
  have hr_s_pos : 0 < r_s := lt_min hδL_pos (lt_min hr₀ hr_U_pos)
  have hrs_U : ball x₀ r_s ⊆ U :=
    (ball_subset_ball ((min_le_right _ _).trans (min_le_right _ _))).trans hr_U_sub
  have hrs_r₀ : ball x₀ r_s ⊆ ball x₀ r₀ :=
    ball_subset_ball ((min_le_right _ _).trans (min_le_left _ _))
  have hrs_L : ball x₀ r_s ⊆ ball x₀ δL := ball_subset_ball (min_le_left _ _)
  have hΨ_cont : ContinuousAt Ψ (F x₀) := by
    rw [← hFx₀]
    exact (hΨ_cd (Ftilde x₀) (mem_ball_self hδS_pos)).continuousWithinAt.continuousAt
      (isOpen_ball.mem_nhds (mem_ball_self hδS_pos))
  have hΨ_pre : Ψ ⁻¹' ball x₀ r_s ∈ 𝓝 (F x₀) := by
    apply hΨ_cont.preimage_mem_nhds
    rw [← hFx₀, hΨ0]
    exact ball_mem_nhds x₀ hr_s_pos
  have hB_S : ball (Ftilde x₀) δS ∈ 𝓝 (F x₀) := by
    rw [← hFx₀]
    exact ball_mem_nhds (Ftilde x₀) hδS_pos
  rcases Metric.mem_nhds_iff.mp (Filter.inter_mem hΨ_pre hB_S) with
    ⟨r_t, hr_t_pos, hr_t_sub⟩
  refine ⟨r_s, r_t, Ψ, hr_s_pos, hr_t_pos, hrs_U, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx
    rw [← hFtilde_eq (hrs_r₀ hx)]
    exact hΨ_left x (hrs_L hx)
  · intro y hy
    have hMem := hr_t_sub hy
    rw [← hFtilde_eq (hrs_r₀ hMem.1)]
    exact hΨ_right y hMem.2
  · exact fun y hy => (hr_t_sub hy).1
  · exact hΨ_cd.mono fun y hy => (hr_t_sub hy).2
  · rw [← hFx₀]; exact hΨ0

/-- Linearization data and 2×2 Cayley–Hamilton identity at any nonisolated stationary point `x ∈ D`
of `G = physicalAreaDrift Ψ`. -/
lemma nonisolated_linearization {Ψ : Scalar} {L : ℝ} (hΨ : SmoothAxisRegular Ψ)
    {x : Plane} (hxD : x ∈ areaHalfDiskInterior L)
    (hxK : NonisolatedStationary (physicalAreaDrift Ψ) x) :
    let G := physicalAreaDrift Ψ
    Flow.divergence (fderiv ℝ G x) = 3 / 2 ∧
    det2 (fderiv ℝ G x (1, 0)) (fderiv ℝ G x (0, 1)) = 0 ∧
    (∀ w : Plane, fderiv ℝ G x (fderiv ℝ G x w) = (3 / 2 : ℝ) • fderiv ℝ G x w) ∧
    (∃ c₀ v₀ : Plane, c₀ ≠ 0 ∧ v₀ ≠ 0 ∧ det2 v₀ c₀ ≠ 0 ∧
      fderiv ℝ G x c₀ = 0 ∧ fderiv ℝ G x v₀ = (3 / 2 : ℝ) • v₀) := by
  intro G
  have hG_at : ContDiffAt ℝ ∞ G x := physicalAreaDrift_contDiffAt hxD.1 hΨ.1.contDiffAt
  have hG1 : ContDiffAt ℝ 1 G x := hG_at.of_le (by decide)
  have hDiv : Flow.divergence (fderiv ℝ G x) = 3 / 2 :=
    physical_area_drift_operator_divergence hxD.1 hΨ.1.contDiffAt
  have hAcc : AccPt x (𝓟 (G ⁻¹' {0})) := by
    rw [accPt_iff_frequently_nhdsNE]
    have hMem := mem_closure_iff_nhds.mp hxK.2
    rw [Filter.frequently_iff]
    intro U hU
    rw [mem_nhdsWithin] at hU
    rcases hU with ⟨V, hV_open, hxV, hVU⟩
    obtain ⟨y, hyV, hyS⟩ := hMem V (hV_open.mem_nhds hxV)
    exact ⟨y, hVU ⟨hyV, hyS.2⟩, hyS.1⟩
  have hDet : det2 (fderiv ℝ G x (1, 0)) (fderiv ℝ G x (0, 1)) = 0 := by
    have hAcc' : ∃ᶠ y in 𝓝[≠] x, G y = 0 := by simpa using accPt_iff_frequently_nhdsNE.mp hAcc
    have hLD : (fderiv ℝ G x).det = 0 :=
      det_zero_of_accumulating_zeros (hG1.differentiableAt (by decide)).hasFDerivAt hAcc'
    rw [planar_det_entries] at hLD
    dsimp [det2]
    linarith
  have hCH : ∀ w : Plane, fderiv ℝ G x (fderiv ℝ G x w) = (3 / 2 : ℝ) • fderiv ℝ G x w := by
    intro w
    let M := fderiv ℝ G x
    let e₁ : Plane := (1, 0)
    let e₂ : Plane := (0, 1)
    have ha1 : (M e₁).1 + (M e₂).2 = 3 / 2 := by
      simpa [M, e₁, e₂, Flow.divergence, Flow.xBasis, Flow.zBasis] using hDiv
    have ha2 : (M e₁).1 * (M e₂).2 - (M e₁).2 * (M e₂).1 = 0 := hDet
    have hMe₁ : ∀ u : Plane, M u = u.1 • M e₁ + u.2 • M e₂ := fun u => by
      have hu : u = u.1 • e₁ + u.2 • e₂ := by ext <;> simp [e₁, e₂]
      conv_lhs => rw [hu]
      simp [map_add, map_smul]
    rw [hMe₁ (M w), hMe₁ w]
    ext
    · simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      linear_combination (w.1 * (M e₁).1 + w.2 * (M e₂).1) * ha1 - w.1 * ha2
    · simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      linear_combination (w.1 * (M e₁).2 + w.2 * (M e₂).2) * ha1 - w.2 * ha2
  have hDiv_sum : (fderiv ℝ G x (1, 0)).1 + (fderiv ℝ G x (0, 1)).2 = 3 / 2 := by
    simpa [Flow.divergence, Flow.xBasis, Flow.zBasis] using hDiv
  obtain ⟨c₀, v₀, hc₀_ne, hv₀_ne, hc₀, hv₀, _⟩ :=
    stationary_center_and_expanding_directions hG1 hAcc (by norm_num) hDiv_sum
  have hdet_cv : det2 v₀ c₀ ≠ 0 :=
    det2_linear_indep_of_eigenvectors (by norm_num) hc₀_ne hv₀_ne hc₀ hv₀
  exact ⟨hDiv, hDet, hCH, c₀, v₀, hc₀_ne, hv₀_ne, hdet_cv, hc₀, hv₀⟩

/-- `nonisolatedSet Ψ L` is relatively closed in `D = areaHalfDiskInterior L`. -/
lemma nonisolatedSet_closed_in_interior {Ψ : Scalar} {L : ℝ} (hΨ : SmoothAxisRegular Ψ)
    {p : Plane} (hpD : p ∈ areaHalfDiskInterior L)
    (hpCl : p ∈ closure (nonisolatedSet Ψ L)) :
    NonisolatedStationary (physicalAreaDrift Ψ) p := by
  let G := physicalAreaDrift Ψ
  have hG_cont : ContinuousAt G p :=
    (physicalAreaDrift_contDiffAt hpD.1 hΨ.1.contDiffAt).continuousAt
  have hpG : G p = 0 := by
    by_contra hne
    obtain ⟨y, hyN, hyK⟩ := (mem_closure_iff_nhds.mp hpCl) (G ⁻¹' {0}ᶜ)
      (hG_cont.preimage_mem_nhds (isOpen_compl_singleton.mem_nhds hne))
    exact hyN hyK.2.1
  refine ⟨hpG, ?_⟩
  rw [mem_closure_iff_nhds]
  intro V hV
  rcases Metric.mem_nhds_iff.mp hV with ⟨ε, hε, hVball⟩
  obtain ⟨y, hyB, hyK⟩ := (mem_closure_iff_nhds.mp hpCl) (ball p (ε / 2))
    (ball_mem_nhds p (by positivity))
  by_cases hyp : y = p
  · subst hyp
    exact ((mem_closure_iff_nhds.mp hyK.2.2) V hV)
  · let δ := min (dist y p) (ε / 2)
    have hδ : 0 < δ := lt_min (dist_pos.mpr hyp) (by positivity)
    obtain ⟨z, hzB, hzS⟩ := (mem_closure_iff_nhds.mp hyK.2.2) (ball y δ) (ball_mem_nhds y hδ)
    have hzp : z ∈ ball p ε := by
      rw [mem_ball] at hyB hzB ⊢
      calc
        dist z p ≤ dist z y + dist y p := dist_triangle z y p
        _ < δ + ε / 2 := add_lt_add hzB hyB
        _ ≤ ε / 2 + ε / 2 := by linarith [min_le_right (dist y p) (ε / 2)]
        _ = ε := add_halves ε
    have hz_ne : z ≠ p := by
      intro hEq
      subst hEq
      rw [mem_ball, dist_comm] at hzB
      exact lt_irrefl _ (hzB.trans_le (min_le_left _ _))
    exact ⟨z, hVball hzp, hzS.1, hz_ne⟩

/-- Local curve `q(s)` and moving basis `(v(s), q'(s))` near a nonisolated stationary point `e`
constructed in Section 3.1. -/
structure LocalStationaryCurve (Ψ : Scalar) (L : ℝ) (U_open : Set Plane) (e : Plane) where
  δ₀ : ℝ
  hδ₀ : 0 < δ₀
  I₀ : Set ℝ := Ioo (-δ₀) δ₀
  g : Plane → ℝ
  U_q : Set Plane
  q : ℝ → Plane
  v : ℝ → Plane
  s_coord : Plane → ℝ
  S : Set ℝ := {s ∈ I₀ | NonisolatedStationary (physicalAreaDrift Ψ) (q s)}
  hI₀_eq : I₀ = Ioo (-δ₀) δ₀
  hS_eq : S = {s ∈ I₀ | NonisolatedStationary (physicalAreaDrift Ψ) (q s)}
  hU_q_open : IsOpen U_q
  he_mem : e ∈ U_q
  hU_q_sub : U_q ⊆ U_open ∩ areaHalfDiskInterior L
  q_smooth : ContDiffOn ℝ ∞ q I₀
  v_smooth : ContDiffOn ℝ ∞ v I₀
  s_coord_cont : ContinuousOn s_coord U_q
  q_zero : q 0 = e
  q_mem : ∀ s ∈ I₀, q s ∈ U_q
  s_coord_q : ∀ s ∈ I₀, s_coord (q s) = s
  q_inj : InjOn q I₀
  q_deriv_ne : ∀ s ∈ I₀, deriv q s ≠ 0
  g_zero_iff : ∀ p ∈ U_q, g p = 0 ↔ ∃ s ∈ I₀, q s = p
  g_zero_of_G_zero : ∀ p ∈ U_q, physicalAreaDrift Ψ p = 0 → g p = 0
  zero_S : 0 ∈ S
  S_rel_closed : closure S ∩ I₀ = S
  kernel_on_S : ∀ s ∈ S, fderiv ℝ (physicalAreaDrift Ψ) (q s) (deriv q s) = 0
  det_norm : ∀ s ∈ I₀, det2 (v s) (deriv q s) = 1
  kappa_eigen : ∀ s ∈ S,
    fderiv ℝ (physicalAreaDrift Ψ) (q s) (v s) = (3 / 2 : ℝ) • v s

/-- **Section 3.1**: Construction of the local zero-component curve `q(s)`, nonisolated parameter set
`S`, and normalized moving basis `(v(s), q'(s))` near any `e ∈ K ∩ U_open`. -/
theorem section31_local_geometry {Ψ : Scalar} {L : ℝ} (hΨ : SmoothAxisRegular Ψ)
    {U_open : Set Plane} (hU : IsOpen U_open)
    {e : Plane} (heU : e ∈ U_open) (heD : e ∈ areaHalfDiskInterior L)
    (heK : NonisolatedStationary (physicalAreaDrift Ψ) e) :
    Nonempty (LocalStationaryCurve Ψ L U_open e) := by
  let G := physicalAreaDrift Ψ
  have hD_open : IsOpen (areaHalfDiskInterior L) := ActualHalfDiskEnergy.interior_open L
  have hUD_open : IsOpen (U_open ∩ areaHalfDiskInterior L) := hU.inter hD_open
  have heUD : e ∈ U_open ∩ areaHalfDiskInterior L := ⟨heU, heD⟩
  have hG_cd : ContDiffOn ℝ ∞ G (U_open ∩ areaHalfDiskInterior L) := fun x hx =>
    (physicalAreaDrift_contDiffAt hx.2.1 hΨ.1.contDiffAt).contDiffWithinAt
  obtain ⟨_, _, _, _, v₀, _, hv₀_ne, _, _, hv₀⟩ :=
    nonisolated_linearization hΨ heD heK
  have hv₀_not_zero : fderiv ℝ G e v₀ ≠ 0 := by
    rw [hv₀]
    exact smul_ne_zero (by norm_num) hv₀_ne
  let g : Plane → ℝ :=
    if (fderiv ℝ G e v₀).1 ≠ 0 then fun p => (G p).1 else fun p => (G p).2
  have hg_cd : ContDiffOn ℝ ∞ g (U_open ∩ areaHalfDiskInterior L) := by
    by_cases h1 : (fderiv ℝ G e v₀).1 ≠ 0
    · simp only [g, ite_eq_left h1]
      exact contDiffOn_fst.comp hG_cd (mapsTo_univ _ _)
    · simp only [g, ite_eq_right h1]
      exact contDiffOn_snd.comp hG_cd (mapsTo_univ _ _)
  have hg_fderiv_v₀ : fderiv ℝ g e v₀ ≠ 0 := by
    have hGe_diff : DifferentiableAt ℝ G e :=
      ((physicalAreaDrift_contDiffAt heD.1 hΨ.1.contDiffAt).differentiableAt (by simp))
    by_cases h1 : (fderiv ℝ G e v₀).1 ≠ 0
    · have hfd : HasFDerivAt (fun p => (G p).1)
          ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (fderiv ℝ G e)) e :=
        (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp e hGe_diff.hasFDerivAt
      have hg_eq : g = fun p => (G p).1 := by funext p; dsimp only [g]; rw [ite_eq_left h1]
      rw [hg_eq, hfd.fderiv]
      exact h1
    · have h2 : (fderiv ℝ G e v₀).2 ≠ 0 := fun h2' =>
        hv₀_not_zero (by ext <;> [exact not_ne_iff.mp h1; exact h2'])
      have hfd : HasFDerivAt (fun p => (G p).2)
          ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (fderiv ℝ G e)) e :=
        (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp e hGe_diff.hasFDerivAt
      have hg_eq : g = fun p => (G p).2 := by funext p; dsimp only [g]; rw [ite_eq_right h1]
      rw [hg_eq, hfd.fderiv]
      exact h2
  have hg_ne_zero : fderiv ℝ g e ≠ 0 := fun h0 => by
    apply hg_fderiv_v₀
    rw [h0]
    simp
  have hg_basis : fderiv ℝ g e (1, 0) ≠ 0 ∨ fderiv ℝ g e (0, 1) ≠ 0 := by
    by_contra hBoth
    rw [not_or, not_ne_iff, not_ne_iff] at hBoth
    apply hg_ne_zero
    apply ContinuousLinearMap.ext
    intro w
    have hw : w = w.1 • (1, 0) + w.2 • (0, 1) := by ext <;> simp
    rw [hw, map_add, map_smul, map_smul, hBoth.1, hBoth.2, smul_zero, smul_zero, add_zero]
    rfl
  have he_g0 : g e = 0 := by
    by_cases h1 : (fderiv ℝ G e v₀).1 ≠ 0
    · dsimp only [g]; rw [ite_eq_left h1]; exact congrArg Prod.fst heK.1
    · dsimp only [g]; rw [ite_eq_right h1]; exact congrArg Prod.snd heK.1
  let Φ : Plane → Plane :=
    if fderiv ℝ g e (1, 0) ≠ 0 then fun p => (g p, p.2 - e.2) else fun p => (g p, p.1 - e.1)
  have hΦ_e : Φ e = (0, 0) := by
    by_cases hx : fderiv ℝ g e (1, 0) ≠ 0
    · simp only [Φ, ite_eq_left hx, he_g0, sub_self]
    · simp only [Φ, ite_eq_right hx, he_g0, sub_self]
  have hΦ_cd : ContDiffOn ℝ ∞ Φ (U_open ∩ areaHalfDiskInterior L) := by
    by_cases hx : fderiv ℝ g e (1, 0) ≠ 0
    · simp only [Φ, ite_eq_left hx]
      exact hg_cd.prodMk ((contDiffOn_snd.sub contDiffOn_const).mono (subset_univ _))
    · simp only [Φ, ite_eq_right hx]
      exact hg_cd.prodMk ((contDiffOn_fst.sub contDiffOn_const).mono (subset_univ _))
  have hΦ_fderiv_det : det2 (fderiv ℝ Φ e (1, 0)) (fderiv ℝ Φ e (0, 1)) ≠ 0 := by
    have hg_at : DifferentiableAt ℝ g e :=
      ((hg_cd.contDiffAt (hUD_open.mem_nhds heUD)).differentiableAt (by simp))
    by_cases hx : fderiv ℝ g e (1, 0) ≠ 0
    · have hΦ_eq : Φ = fun p => (g p, p.2 - e.2) := by funext p; dsimp only [Φ]; rw [ite_eq_left hx]
      have hfd : HasFDerivAt Φ
          ((fderiv ℝ g e).prod (ContinuousLinearMap.snd ℝ ℝ ℝ)) e := by
        rw [hΦ_eq]
        exact hg_at.hasFDerivAt.prodMk
          ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.sub_const e.2)
      rw [hfd.fderiv]
      simpa [det2] using hx
    · have hy : fderiv ℝ g e (0, 1) ≠ 0 := hg_basis.resolve_left hx
      have hΦ_eq : Φ = fun p => (g p, p.1 - e.1) := by funext p; dsimp only [Φ]; rw [ite_eq_right hx]
      have hfd : HasFDerivAt Φ
          ((fderiv ℝ g e).prod (ContinuousLinearMap.fst ℝ ℝ ℝ)) e := by
        rw [hΦ_eq]
        exact hg_at.hasFDerivAt.prodMk
          ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.sub_const e.1)
      rw [hfd.fderiv]
      simpa [det2] using hy
  obtain ⟨r_s, r_t, Φ_inv, hr_s_pos, hr_t_pos, hrs_sub, hΦ_left, hΦ_right, hΦ_mem, hΦ_inv_cd, hΦ_inv0⟩ :=
    plane_localInverse_contDiffOn hUD_open heUD hΦ_cd hΦ_fderiv_det
  rw [hΦ_e] at hΦ_right hΦ_mem hΦ_inv_cd hΦ_inv0
  let q : ℝ → Plane := fun s => Φ_inv (0, s)
  have hq_maps : ∀ δ : ℝ, δ ≤ r_t → MapsTo (fun s : ℝ => ((0 : ℝ), s)) (Ioo (-δ) δ) (ball (0, 0) r_t) := by
    intro δ hδ s hs
    change max (dist (0 : ℝ) 0) (dist s 0) < r_t
    rw [dist_self, dist_zero_right, Real.norm_eq_abs, max_eq_right (abs_nonneg s)]
    exact lt_of_lt_of_le (abs_lt.mpr hs) hδ
  have hq_cd_full : ContDiffOn ℝ ∞ q (Ioo (-r_t) r_t) :=
    hΦ_inv_cd.comp ((contDiffOn_const.prodMk contDiffOn_id).mono (subset_univ _))
      (hq_maps r_t le_rfl)
  have hq_deriv_ne_full : ∀ s ∈ Ioo (-r_t) r_t, deriv q s ≠ 0 := by
    intro s hs
    have hq_at : ContDiffAt ℝ 1 q s :=
      (hq_cd_full.contDiffAt (isOpen_Ioo.mem_nhds hs)).of_le (by decide)
    have hqs_mem : q s ∈ ball e r_s := hΦ_mem (0, s) (hq_maps r_t le_rfl hs)
    have hΦ_at : DifferentiableAt ℝ Φ (q s) :=
      ((hΦ_cd.contDiffAt (hUD_open.mem_nhds (hrs_sub hqs_mem))).differentiableAt (by simp))
    have hId : (fun τ => Φ (q τ)) =ᶠ[𝓝 s] fun τ => ((0 : ℝ), τ) := by
      filter_upwards [isOpen_Ioo.mem_nhds hs] with τ hτ
      exact hΦ_right (0, τ) (hq_maps r_t le_rfl hτ)
    have hd_rhs : HasDerivAt (fun τ : ℝ => ((0 : ℝ), τ)) (0, (1 : ℝ)) s :=
      (hasDerivAt_const s (0 : ℝ)).prodMk (hasDerivAt_id s)
    have hd_lhs : HasDerivAt (fun τ => Φ (q τ)) (fderiv ℝ Φ (q s) (deriv q s)) s :=
      hΦ_at.hasFDerivAt.comp_hasDerivAt s (hq_at.differentiableAt (by decide)).hasDerivAt
    have hEq := (hd_lhs.congr_of_eventuallyEq hId.symm).unique hd_rhs
    intro h0
    rw [h0, map_zero] at hEq
    have h1 := congrArg Prod.snd hEq
    norm_num at h1
  let num : ℝ → Plane := fun s => fderiv ℝ G (q s) v₀
  let den : ℝ → ℝ := fun s => det2 (num s) (deriv q s)
  have hq_deriv_cont : ContinuousOn (deriv q) (Ioo (-r_t) r_t) :=
    hq_cd_full.continuousOn_deriv_of_isOpen isOpen_Ioo (by simp)
  have hDG_cont : ContinuousOn (fderiv ℝ G) (U_open ∩ areaHalfDiskInterior L) :=
    hG_cd.continuousOn_fderiv_of_isOpen hUD_open (by simp)
  have hq_maps_UD : MapsTo q (Ioo (-r_t) r_t) (U_open ∩ areaHalfDiskInterior L) := fun s hs =>
    hrs_sub (hΦ_mem (0, s) (hq_maps r_t le_rfl hs))
  have hnum_cont : ContinuousOn num (Ioo (-r_t) r_t) :=
    (hDG_cont.comp hq_cd_full.continuousOn hq_maps_UD).clm_apply continuousOn_const
  have hden_cont : ContinuousOn den (Ioo (-r_t) r_t) :=
    ((continuous_fst.comp_continuousOn hnum_cont).mul (continuous_snd.comp_continuousOn hq_deriv_cont)).sub
      ((continuous_snd.comp_continuousOn hnum_cont).mul (continuous_fst.comp_continuousOn hq_deriv_cont))
  have hAcc_general : ∀ δ : ℝ, 0 < δ → δ ≤ r_t →
      ∀ s ∈ Ioo (-δ) δ, NonisolatedStationary G (q s) →
        fderiv ℝ G (q s) (deriv q s) = 0 := by
    intro δ hδ hδ_le s hs hK
    have hs_rt : s ∈ Ioo (-r_t) r_t := ⟨by linarith [hs.1], by linarith [hs.2]⟩
    have hq_mem_rs : q s ∈ ball e r_s := hΦ_mem (0, s) (hq_maps r_t le_rfl hs_rt)
    have hq_mem_D : q s ∈ areaHalfDiskInterior L := (hrs_sub hq_mem_rs).2
    have hAcc_s : ∃ᶠ τ in 𝓝[≠] s, G (q τ) = 0 := by
      rw [Filter.frequently_iff]
      intro V hV
      rw [mem_nhdsWithin] at hV
      rcases hV with ⟨W_s, hW_open, hsW, hWV⟩
      let V_p := ball e r_s ∩ (Φ ⁻¹' (ball (0, 0) r_t ∩ Prod.snd ⁻¹' W_s))
      have hV_open : IsOpen V_p := by
        have hPre : IsOpen ((U_open ∩ areaHalfDiskInterior L) ∩
            (Φ ⁻¹' (ball (0, 0) r_t ∩ Prod.snd ⁻¹' W_s))) :=
          hΦ_cd.continuousOn.isOpen_inter_preimage hUD_open
            (isOpen_ball.inter (continuous_snd.isOpen_preimage W_s hW_open))
        have hEq : V_p = (U_open ∩ areaHalfDiskInterior L) ∩
            (Φ ⁻¹' (ball (0, 0) r_t ∩ Prod.snd ⁻¹' W_s)) ∩ ball e r_s := by
          ext p
          simp only [V_p, mem_inter_iff]
          exact ⟨fun ⟨h1, h2⟩ => ⟨⟨hrs_sub h1, h2⟩, h1⟩, fun ⟨⟨_, h2⟩, h1⟩ => ⟨h1, h2⟩⟩
        rw [hEq]
        exact hPre.inter isOpen_ball
      have hqs_Vp : q s ∈ V_p := by
        refine ⟨hq_mem_rs, ?_⟩
        simp only [mem_preimage, mem_inter_iff]
        dsimp [q]
        rw [hΦ_right ((0 : ℝ), s) (hq_maps r_t le_rfl hs_rt)]
        exact ⟨hq_maps r_t le_rfl hs_rt, hsW⟩
      obtain ⟨p, hpV, hpS⟩ := (mem_closure_iff_nhds.mp hK.2) V_p (hV_open.mem_nhds hqs_Vp)
      have hp_g0 : g p = 0 := by
        by_cases h1 : (fderiv ℝ G e v₀).1 ≠ 0
        · dsimp only [g]; rw [ite_eq_left h1]; exact congrArg Prod.fst hpS.1
        · dsimp only [g]; rw [ite_eq_right h1]; exact congrArg Prod.snd hpS.1
      have hΦp_1 : (Φ p).1 = 0 := by
        by_cases hx : fderiv ℝ g e (1, 0) ≠ 0
        · dsimp only [Φ]; rw [ite_eq_left hx]; exact hp_g0
        · dsimp only [Φ]; rw [ite_eq_right hx]; exact hp_g0
      let s_p := (Φ p).2
      have hΦp_eq : Φ p = (0, s_p) := by ext <;> [exact hΦp_1; rfl]
      have hq_sp : q s_p = p := by
        change Φ_inv (0, s_p) = p
        rw [← hΦp_eq]
        exact hΦ_left p hpV.1
      have hsp_nes : s_p ≠ s := by
        intro hEq
        apply hpS.2
        rw [← hq_sp, hEq]
        rfl
      refine ⟨s_p, hWV ⟨hpV.2.2, hsp_nes⟩, ?_⟩
      rw [hq_sp]
      exact hpS.1
    have hGq_deriv : HasDerivAt (G ∘ q) (fderiv ℝ G (q s) (deriv q s)) s := by
      have hGs : DifferentiableAt ℝ G (q s) :=
        (physicalAreaDrift_contDiffAt hq_mem_D.1 hΨ.1.contDiffAt).differentiableAt (by simp)
      have hq1 : ContDiffAt ℝ 1 q s :=
        (hq_cd_full.contDiffAt (isOpen_Ioo.mem_nhds hs_rt)).of_le (by decide)
      exact hGs.hasFDerivAt.comp_hasDerivAt s (hq1.differentiableAt (by decide)).hasDerivAt
    have hlim : Tendsto (slope (G ∘ q) s) (𝓝[≠] s) (𝓝 (fderiv ℝ G (q s) (deriv q s))) :=
      hGq_deriv.tendsto_slope
    have hZero_freq : ∃ᶠ τ in 𝓝[≠] s, slope (G ∘ q) s τ = 0 :=
      hAcc_s.mono fun τ hτ => by simp [slope, hτ, hK.1]
    by_contra hne
    have hEv : ∀ᶠ τ in 𝓝[≠] s, slope (G ∘ q) s τ ≠ 0 :=
      hlim (compl_singleton_mem_nhds_iff.mpr hne)
    rcases (hZero_freq.and_eventually hEv).exists with ⟨τ, h0, h1⟩
    exact h1 h0
  have hden_0 : den 0 ≠ 0 := by
    have h0_mem : (0 : ℝ) ∈ Ioo (-r_t) r_t := ⟨by linarith, hr_t_pos⟩
    have hq_at0 : q 0 = e := hΦ_inv0
    have hKer0 : fderiv ℝ G e (deriv q 0) = 0 := by
      rw [← hq_at0]
      exact hAcc_general r_t hr_t_pos le_rfl 0 h0_mem (hq_at0.symm ▸ heK)
    dsimp [den, num]
    rw [hq_at0, hv₀, det2_smul_left]
    exact mul_ne_zero (by norm_num)
      (det2_linear_indep_of_eigenvectors (by norm_num) (hq_deriv_ne_full 0 h0_mem) hv₀_ne hKer0 hv₀)
  have hden_nhds : {s ∈ Ioo (-r_t) r_t | den s ≠ 0} ∈ 𝓝 (0 : ℝ) := by
    have hAt : ContinuousAt den 0 := hden_cont.continuousAt (isOpen_Ioo.mem_nhds ⟨by linarith, hr_t_pos⟩)
    have hNe : den ⁻¹' {0}ᶜ ∈ 𝓝 (0 : ℝ) := hAt.preimage_mem_nhds (isOpen_compl_singleton.mem_nhds hden_0)
    exact Filter.inter_mem (isOpen_Ioo.mem_nhds ⟨by linarith, hr_t_pos⟩) hNe
  rcases Metric.mem_nhds_iff.mp hden_nhds with ⟨δ₀_raw, hδ₀_raw, hδ₀_sub⟩
  let δ₀ := min δ₀_raw r_t
  have hδ₀_pos : 0 < δ₀ := lt_min hδ₀_raw hr_t_pos
  let I₀ : Set ℝ := Ioo (-δ₀) δ₀
  have hδ₀_le_rt : δ₀ ≤ r_t := min_le_right _ _
  have hI₀_sub : I₀ ⊆ Ioo (-r_t) r_t := fun s hs => ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hden_ne : ∀ s ∈ I₀, den s ≠ 0 := fun s hs => by
    have hs_ball : s ∈ ball (0 : ℝ) δ₀_raw := by
      rw [mem_ball, dist_zero_right, Real.norm_eq_abs, abs_lt]
      exact ⟨by linarith [hs.1, min_le_left δ₀_raw r_t], by linarith [hs.2, min_le_left δ₀_raw r_t]⟩
    exact (hδ₀_sub hs_ball).2
  let U_q : Set Plane := ball e r_s ∩ (Φ ⁻¹' (ball (0, 0) r_t ∩ Prod.snd ⁻¹' I₀))
  have hU_q_open : IsOpen U_q := by
    have hPre : IsOpen ((U_open ∩ areaHalfDiskInterior L) ∩
        (Φ ⁻¹' (ball (0, 0) r_t ∩ Prod.snd ⁻¹' I₀))) :=
      hΦ_cd.continuousOn.isOpen_inter_preimage hUD_open
        (isOpen_ball.inter (continuous_snd.isOpen_preimage I₀ isOpen_Ioo))
    have hEq : U_q = (U_open ∩ areaHalfDiskInterior L) ∩
        (Φ ⁻¹' (ball (0, 0) r_t ∩ Prod.snd ⁻¹' I₀)) ∩ ball e r_s := by
      ext p
      simp only [U_q, mem_inter_iff]
      exact ⟨fun ⟨h1, h2⟩ => ⟨⟨hrs_sub h1, h2⟩, h1⟩, fun ⟨⟨_, h2⟩, h1⟩ => ⟨h1, h2⟩⟩
    rw [hEq]
    exact hPre.inter isOpen_ball
  have he_mem : e ∈ U_q := by
    refine ⟨mem_ball_self hr_s_pos, ?_⟩
    change Φ e ∈ ball (0, 0) r_t ∩ Prod.snd ⁻¹' I₀
    rw [hΦ_e]
    exact ⟨mem_ball_self hr_t_pos, ⟨neg_lt_zero.mpr hδ₀_pos, hδ₀_pos⟩⟩
  have hU_q_sub : U_q ⊆ U_open ∩ areaHalfDiskInterior L := fun p hp => hrs_sub hp.1
  let v : ℝ → Plane := fun s => (den s)⁻¹ • num s
  let s_coord : Plane → ℝ := fun p => (Φ p).2
  let S : Set ℝ := {s ∈ I₀ | NonisolatedStationary G (q s)}
  have hq_mem : ∀ s ∈ I₀, q s ∈ U_q := fun s hs => by
    have hs_ball : ((0 : ℝ), s) ∈ ball ((0 : ℝ), (0 : ℝ)) r_t := hq_maps r_t le_rfl (hI₀_sub hs)
    refine ⟨hΦ_mem ((0 : ℝ), s) hs_ball, ?_⟩
    change Φ (q s) ∈ ball ((0 : ℝ), (0 : ℝ)) r_t ∩ Prod.snd ⁻¹' I₀
    dsimp [q]
    rw [hΦ_right ((0 : ℝ), s) hs_ball]
    exact ⟨hs_ball, hs⟩
  have hs_coord_q : ∀ s ∈ I₀, s_coord (q s) = s := fun s hs => by
    dsimp [s_coord, q]
    rw [hΦ_right ((0 : ℝ), s) (hq_maps r_t le_rfl (hI₀_sub hs))]
  have hs_coord_cont : ContinuousOn s_coord U_q :=
    continuous_snd.comp_continuousOn (hΦ_cd.continuousOn.mono hU_q_sub)
  have hv_smooth : ContDiffOn ℝ ∞ v I₀ := by
    have hq_cd_I₀ : ContDiffOn ℝ ∞ q I₀ := hq_cd_full.mono hI₀_sub
    have hq_deriv_cd : ContDiffOn ℝ ∞ (deriv q) I₀ :=
      (hq_cd_full.deriv_of_isOpen isOpen_Ioo (by simp)).mono hI₀_sub
    have hDG_cd : ContDiffOn ℝ ∞ (fderiv ℝ G) (U_open ∩ areaHalfDiskInterior L) :=
      hG_cd.fderiv_of_isOpen hUD_open (by simp)
    have hnum_cd : ContDiffOn ℝ ∞ num I₀ :=
      (hDG_cd.comp hq_cd_I₀ fun s hs => hrs_sub (hq_mem s hs).1).clm_apply contDiffOn_const
    have hden_cd : ContDiffOn ℝ ∞ den I₀ :=
      ((contDiffOn_fst.comp hnum_cd (mapsTo_univ _ _)).mul
        (contDiffOn_snd.comp hq_deriv_cd (mapsTo_univ _ _))).sub
        ((contDiffOn_snd.comp hnum_cd (mapsTo_univ _ _)).mul
          (contDiffOn_fst.comp hq_deriv_cd (mapsTo_univ _ _)))
    exact (hden_cd.inv hden_ne).smul hnum_cd
  have hg_zero_iff : ∀ p ∈ U_q, g p = 0 ↔ ∃ s ∈ I₀, q s = p := by
    intro p hp
    constructor
    · intro hgp0
      have hΦp1 : (Φ p).1 = 0 := by
        by_cases hx : fderiv ℝ g e (1, 0) ≠ 0
        · dsimp only [Φ]; rw [ite_eq_left hx]; exact hgp0
        · dsimp only [Φ]; rw [ite_eq_right hx]; exact hgp0
      refine ⟨s_coord p, hp.2.2, ?_⟩
      have hΦp_eq : Φ p = (0, s_coord p) := by ext <;> [exact hΦp1; rfl]
      change Φ_inv (0, s_coord p) = p
      rw [← hΦp_eq]
      exact hΦ_left p hp.1
    · rintro ⟨s, hs, rfl⟩
      have hEq := hΦ_right ((0 : ℝ), s) (hq_maps r_t le_rfl (hI₀_sub hs))
      have h1 : (Φ (q s)).1 = 0 := congrArg Prod.fst hEq
      by_cases hx : fderiv ℝ g e (1, 0) ≠ 0
      · dsimp only [Φ] at h1; rw [ite_eq_left hx] at h1; exact h1
      · dsimp only [Φ] at h1; rw [ite_eq_right hx] at h1; exact h1
  have hS_rel_closed : closure S ∩ I₀ = S := by
    refine Subset.antisymm ?_ (subset_inter subset_closure (fun _ h => h.1))
    rintro s ⟨hs_cl, hsI₀⟩
    refine ⟨hsI₀, ?_⟩
    have hq_cont : ContinuousAt q s :=
      (hq_cd_full.continuousOn.continuousAt (isOpen_Ioo.mem_nhds (hI₀_sub hsI₀)))
    have hpD : q s ∈ areaHalfDiskInterior L := (hU_q_sub (hq_mem s hsI₀)).2
    have hq_cl : q s ∈ closure (nonisolatedSet Ψ L) := by
      rw [mem_closure_iff_nhds]
      intro V hV
      obtain ⟨r', hr'V, hr'S⟩ := (mem_closure_iff_nhds.mp hs_cl) (q ⁻¹' V) (hq_cont.preimage_mem_nhds hV)
      exact ⟨q r', hr'V, (hU_q_sub (hq_mem r' hr'S.1)).2, hr'S.2⟩
    exact nonisolatedSet_closed_in_interior hΨ hpD hq_cl
  have hKappa : ∀ s ∈ S, fderiv ℝ G (q s) (v s) = (3 / 2 : ℝ) • v s := by
    intro s hs
    have hqsD : q s ∈ areaHalfDiskInterior L := (hU_q_sub (hq_mem s hs.1)).2
    obtain ⟨_, _, hCH_s, _⟩ := nonisolated_linearization hΨ hqsD hs.2
    dsimp [v, num]
    rw [map_smul, hCH_s v₀, smul_comm]
  refine ⟨⟨δ₀, hδ₀_pos, I₀, g, U_q, q, v, s_coord, S, rfl, rfl, hU_q_open, he_mem, hU_q_sub,
    hq_cd_full.mono hI₀_sub, hv_smooth, hs_coord_cont, hΦ_inv0, hq_mem, hs_coord_q,
    fun s₁ hs₁ s₂ hs₂ hEq => by
      rw [← hs_coord_q s₁ hs₁, ← hs_coord_q s₂ hs₂, hEq],
    fun s hs => hq_deriv_ne_full s (hI₀_sub hs),
    hg_zero_iff,
    fun p _ hp0 => by
      by_cases h1 : (fderiv ℝ G e v₀).1 ≠ 0
      · dsimp only [g]; rw [ite_eq_left h1]; exact congrArg Prod.fst hp0
      · dsimp only [g]; rw [ite_eq_right h1]; exact congrArg Prod.snd hp0,
    ⟨⟨neg_lt_zero.mpr hδ₀_pos, hδ₀_pos⟩, by
      change NonisolatedStationary G (Φ_inv ((0 : ℝ), (0 : ℝ)))
      rw [hΦ_inv0]
      exact heK⟩,
    hS_rel_closed,
    fun s hs => hAcc_general δ₀ hδ₀_pos hδ₀_le_rt s hs.1 hs.2,
    fun s hs => by
      dsimp [v]
      rw [det2_smul_left, inv_mul_cancel₀ (hden_ne s hs)],
    hKappa⟩⟩

/-- Iterated derivatives of a smooth function on an open interval remain smooth on that interval. -/
lemma contDiffOn_iteratedDeriv_of_isOpen {k m : ℕ} {f : ℝ → Plane} {U : Set ℝ}
    (hU : IsOpen U) (hf : ContDiffOn ℝ (k + m : ℕ) f U) :
    ContDiffOn ℝ m (iteratedDeriv k f) U := by
  induction k generalizing m with
  | zero => simpa using hf
  | succ k ih =>
    have hf' : ContDiffOn ℝ ((k + (m + 1) : ℕ)) f U := by
      have : (k + (m + 1) : ℕ) = (k + 1 + m : ℕ) := by omega
      rwa [this]
    have hk : ContDiffOn ℝ (m + 1 : ℕ) (iteratedDeriv k f) U := ih hf'
    rw [iteratedDeriv_succ]
    exact hk.deriv_of_isOpen hU (by norm_cast)

/-- Local equality on a neighborhood implies equality of `iteratedDeriv n`. -/
lemma eventuallyEq_iteratedDeriv_eq {f g : ℝ → Plane} {x : ℝ} {n : ℕ} (h : f =ᶠ[𝓝 x] g) :
    iteratedDeriv n f x = iteratedDeriv n g x := by
  induction n generalizing x with
  | zero => simpa using h.eq_of_nhds
  | succ n ih =>
    have h' : iteratedDeriv n f =ᶠ[𝓝 x] iteratedDeriv n g := by
      filter_upwards [eventually_eventually_nhds.mpr h] with y hy
      exact ih hy
    rw [iteratedDeriv_succ, iteratedDeriv_succ, h'.deriv_eq]

/-- Product rule for `iteratedDeriv n (τ ↦ τ • deriv f τ) b = b • f^{(n+1)}(b) + n • f^{(n)}(b)`. -/
lemma iteratedDeriv_id_smul_deriv {n : ℕ} {f : ℝ → Plane} {U : Set ℝ}
    (hU : IsOpen U) (hf : ContDiffOn ℝ (n + 1) f U) {b : ℝ} (hb : b ∈ U) :
    iteratedDeriv n (fun τ => τ • deriv f τ) b =
      b • iteratedDeriv (n + 1) f b + (n : ℝ) • iteratedDeriv n f b := by
  induction n generalizing f b with
  | zero => simp [iteratedDeriv_one]
  | succ n ih =>
    have hEq_nhds : iteratedDeriv n (fun τ => τ • deriv f τ) =ᶠ[𝓝 b]
        fun τ => τ • iteratedDeriv (n + 1) f τ + (n : ℝ) • iteratedDeriv n f τ := by
      filter_upwards [hU.mem_nhds hb] with τ hτ
      exact ih (hf.of_le (by exact_mod_cast Nat.le_succ (n + 1))) hτ
    have hf_nat : ContDiffOn ℝ ((n + 2 : ℕ)) f U := by
      simpa [Nat.cast_add, add_assoc, one_add_one_eq_two] using hf
    have h1_cd : ContDiffAt ℝ 1 (iteratedDeriv (n + 1) f) b := by
      have hOn : ContDiffOn ℝ (1 : ℕ) (iteratedDeriv (n + 1) f) U :=
        contDiffOn_iteratedDeriv_of_isOpen hU hf_nat
      exact hOn.contDiffAt (hU.mem_nhds hb)
    have h0_cd : ContDiffAt ℝ 1 (iteratedDeriv n f) b := by
      have hOn : ContDiffOn ℝ (1 : ℕ) (iteratedDeriv n f) U :=
        contDiffOn_iteratedDeriv_of_isOpen hU (hf_nat.of_le (by exact_mod_cast Nat.le_succ (n + 1)))
      exact hOn.contDiffAt (hU.mem_nhds hb)
    have hd1 : HasDerivAt (fun τ => τ • iteratedDeriv (n + 1) f τ)
        (1 • iteratedDeriv (n + 1) f b + b • deriv (iteratedDeriv (n + 1) f) b) b := by
      have hProd := (hasDerivAt_id' b).smul (h1_cd.differentiableAt (by decide)).hasDerivAt
      exact (hProd.congr_of_eventuallyEq (Eventually.of_forall fun _ => rfl)).congr_deriv
        (by simp [add_comm])
    have hd0 : HasDerivAt (fun τ => (n : ℝ) • iteratedDeriv n f τ)
        ((n : ℝ) • deriv (iteratedDeriv n f) b) b :=
      (h0_cd.differentiableAt (by decide)).hasDerivAt.const_smul (n : ℝ)
    have hSum : deriv (fun τ => τ • iteratedDeriv (n + 1) f τ + (n : ℝ) • iteratedDeriv n f τ) b =
        (1 • iteratedDeriv (n + 1) f b + b • deriv (iteratedDeriv (n + 1) f) b) +
          (n : ℝ) • deriv (iteratedDeriv n f) b :=
      (hd1.add hd0).deriv
    rw [iteratedDeriv_succ, hEq_nhds.deriv_eq, hSum]
    rw [← iteratedDeriv_succ (f := f) (n := n), ← iteratedDeriv_succ (f := f) (n := n + 1)]
    push_cast
    simp only [one_smul, add_smul]
    abel

/-- Higher derivatives (`n ≥ 2`) of an affine function vanish. -/
lemma iteratedDeriv_affine_eq_zero {n : ℕ} (hn : 2 ≤ n) (c₀ c₁ : Plane) (b : ℝ) :
    iteratedDeriv n (fun τ : ℝ => c₀ + τ • c₁) b = 0 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  have hIt : ∀ k, iteratedDeriv (k + 2) (fun τ : ℝ => c₀ + τ • c₁) = fun _ => 0 := by
    intro k
    induction k with
    | zero =>
      funext τ
      rw [iteratedDeriv_succ, iteratedDeriv_one]
      have hd1 : deriv (fun r : ℝ => c₀ + r • c₁) = fun _ => c₁ := funext fun r => by
        simpa using (((hasDerivAt_id r).smul_const c₁).const_add c₀).deriv
      rw [hd1, deriv_const]
    | succ k ih =>
      rw [show k + 1 + 2 = (k + 2) + 1 by omega, iteratedDeriv_succ, ih]
      funext τ
      exact deriv_const τ 0
  exact congrFun (hIt m) b

/-- Smooth transverse chart `X(b, s)` and its dilation and invariant-fiber properties from
Lemma 12 (`lem:fibers`). -/
structure TransverseChart (Ψ : Scalar) (L : ℝ) (U_open : Set Plane) (e : Plane) where
  geom : LocalStationaryCurve Ψ L U_open e
  b_star : ℝ
  s_star : ℝ
  hb_star : 0 < b_star
  hs_star : 0 < s_star
  I_star : Set ℝ := Ioo (-s_star) s_star
  Q_star : Set Plane := Ioo (-b_star) b_star ×ˢ I_star
  X : Plane → Plane
  X_inv : Plane → Plane
  U_X : Set Plane := X '' Q_star
  hI_star_eq : I_star = Ioo (-s_star) s_star
  hQ_star_eq : Q_star = Ioo (-b_star) b_star ×ˢ I_star
  hU_X_eq : U_X = X '' Q_star
  hI_star_sub : I_star ⊆ geom.I₀
  X_smooth : ContDiffOn ℝ ∞ X Q_star
  U_X_open : IsOpen U_X
  U_X_sub : U_X ⊆ geom.U_q
  e_mem_U_X : e ∈ U_X
  X_inv_smooth : ContDiffOn ℝ ∞ X_inv U_X
  left_inv : ∀ p ∈ Q_star, X_inv (X p) = p
  right_inv : ∀ x ∈ U_X, X (X_inv x) = x
  g_zero_eq_axis : ∀ p ∈ Q_star, geom.g (X p) = 0 ↔ p.1 = 0
  X_init : ∀ s ∈ I_star, X (0, s) = geom.q s
  Xb_init : ∀ s ∈ I_star, deriv (fun b => X (b, s)) 0 = geom.v s
  J : Plane → ℝ := fun p => det2 (fderiv ℝ X p (1, 0)) (fderiv ℝ X p (0, 1))
  hJ_eq : J = fun p => det2 (fderiv ℝ X p (1, 0)) (fderiv ℝ X p (0, 1))
  J_pos : ∀ p ∈ Q_star, 0 < J p
  J_init : ∀ s ∈ I_star, J (0, s) = 1
  prepared_transport : ∀ p ∈ Q_star,
    let G := physicalAreaDrift Ψ
    let P := G ∘ X
    ((3 / 2 : ℝ) * p.1) • deriv (fun b => X (b, p.2)) p.1 =
      P p - P (0, p.2) + p.1 • ((3 / 2 : ℝ) • geom.v p.2 - deriv (fun b => P (b, p.2)) 0)
  diff_dilation : ∀ p ∈ Q_star, ∀ n : ℕ, 2 ≤ n →
    let P := physicalAreaDrift Ψ ∘ X
    (3 / 2 : ℝ) • (p.1 • iteratedDeriv (n + 1) (fun b => X (b, p.2)) p.1 +
        (n : ℝ) • iteratedDeriv n (fun b => X (b, p.2)) p.1) =
      iteratedDeriv n (fun b => P (b, p.2)) p.1
  stationary_fiber : ∀ s ∈ geom.S ∩ I_star, ∀ b ∈ Ioo (-b_star) b_star,
    physicalAreaDrift Ψ (X (b, s)) = ((3 / 2 : ℝ) * b) • deriv (fun τ => X (τ, s)) b

set_option maxHeartbeats 600000 in
/-- **Lemma 12 (`lem:fibers`)**: Construction of the smooth transverse chart `X(b, s)` satisfying
initial conditions `eq:Y-initial`, normalized Jacobian `eq:J-initial`, differentiated dilation
equation `eq:diff-dilation`, and invariant fiber equation `eq:stationary-fiber` on `S ∩ I_*`. -/
theorem lemma12_transverse_fibers {Ψ : Scalar} {L : ℝ} (hΨ : SmoothAxisRegular Ψ)
    {U_open : Set Plane} (hU : IsOpen U_open)
    {e : Plane} (heU : e ∈ U_open) (heD : e ∈ areaHalfDiskInterior L)
    (heK : NonisolatedStationary (physicalAreaDrift Ψ) e) :
    Nonempty (TransverseChart Ψ L U_open e) := by
  obtain ⟨geom⟩ := section31_local_geometry hΨ hU heU heD heK
  let G := physicalAreaDrift Ψ
  have hD_open : IsOpen (areaHalfDiskInterior L) := ActualHalfDiskEnergy.interior_open L
  have hG_cd : ContDiffOn ℝ ∞ G (areaHalfDiskInterior L) := fun x hx =>
    (physicalAreaDrift_contDiffAt hx.1 hΨ.1.contDiffAt).contDiffWithinAt
  have hc₀_det : det2 (deriv geom.q 0) (geom.v 0) ≠ 0 := by
    have h1 := geom.det_norm 0 (by rw [geom.hI₀_eq]; exact ⟨by linarith [geom.hδ₀], geom.hδ₀⟩)
    dsimp [det2] at h1 ⊢
    linarith
  have hc₀_ker : fderiv ℝ G e (deriv geom.q 0) = 0 := by
    rw [show fderiv ℝ G e = fderiv ℝ G (geom.q 0) from congrArg (fderiv ℝ G) geom.q_zero.symm]
    exact geom.kernel_on_S 0 geom.zero_S
  have hv₀_eig : fderiv ℝ G e (geom.v 0) = (3 / 2 : ℝ) • geom.v 0 := by
    rw [show fderiv ℝ G e = fderiv ℝ G (geom.q 0) from congrArg (fderiv ℝ G) geom.q_zero.symm]
    exact geom.kappa_eigen 0 geom.zero_S
  obtain ⟨sol⟩ := lemma13_dilation_general (κ := (3 / 2 : ℝ)) (by norm_num)
    (hD_open.mem_nhds heD) hG_cd hc₀_det hc₀_ker hv₀_eig
  let paramMap : Plane → Plane × Plane := fun p => (geom.q p.2, p.1 • geom.v p.2)
  have hParam0 : paramMap (0, 0) = (e, 0) := by simp [paramMap, geom.q_zero]
  have hI₀_open : IsOpen geom.I₀ := by rw [geom.hI₀_eq]; exact isOpen_Ioo
  have hParam_cont : ContinuousAt paramMap ((0 : ℝ), (0 : ℝ)) := by
    have hq_cont : ContinuousAt geom.q 0 :=
      geom.q_smooth.continuousOn.continuousAt (hI₀_open.mem_nhds (by rw [geom.hI₀_eq]; exact ⟨by linarith [geom.hδ₀], geom.hδ₀⟩))
    have hv_cont : ContinuousAt geom.v 0 :=
      geom.v_smooth.continuousOn.continuousAt (hI₀_open.mem_nhds (by rw [geom.hI₀_eq]; exact ⟨by linarith [geom.hδ₀], geom.hδ₀⟩))
    have hsnd : ContinuousAt (fun p : Plane => p.2) ((0 : ℝ), (0 : ℝ)) := continuous_snd.continuousAt
    have hfst : ContinuousAt (fun p : Plane => p.1) ((0 : ℝ), (0 : ℝ)) := continuous_fst.continuousAt
    have hq_comp : ContinuousAt (fun p : Plane => geom.q p.2) ((0 : ℝ), (0 : ℝ)) :=
      hq_cont.tendsto.comp hsnd.tendsto
    have hv_comp : ContinuousAt (fun p : Plane => geom.v p.2) ((0 : ℝ), (0 : ℝ)) :=
      hv_cont.tendsto.comp hsnd.tendsto
    exact hq_comp.prodMk (hfst.smul hv_comp)
  have hParam_nhds : paramMap ⁻¹' (ball e sol.r_a ×ˢ ball 0 sol.r_u) ∈ 𝓝 ((0 : ℝ), (0 : ℝ)) := by
    apply hParam_cont.preimage_mem_nhds
    rw [hParam0]
    exact (isOpen_ball.prod isOpen_ball).mem_nhds ⟨mem_ball_self sol.hr_a, mem_ball_self sol.hr_u⟩
  rcases Metric.mem_nhds_iff.mp
      (Filter.inter_mem hParam_nhds
        ((isOpen_univ.prod hI₀_open).mem_nhds
          ⟨mem_univ _, by rw [geom.hI₀_eq]; exact ⟨by linarith [geom.hδ₀], geom.hδ₀⟩⟩)) with
    ⟨δ₁, hδ₁_pos, hδ₁_sub⟩
  let Q₁ : Set Plane := Ioo (-δ₁) δ₁ ×ˢ Ioo (-δ₁) δ₁
  have hQ₁_open : IsOpen Q₁ := isOpen_Ioo.prod isOpen_Ioo
  have hQ₁_ball : Q₁ ⊆ ball (0, 0) δ₁ := fun p hp => by
    change max (dist p.1 0) (dist p.2 0) < δ₁
    rw [dist_zero_right, dist_zero_right, Real.norm_eq_abs, Real.norm_eq_abs]
    exact max_lt (abs_lt.mpr hp.1) (abs_lt.mpr hp.2)
  let X : Plane → Plane := fun p =>
    geom.q p.2 + p.1 • geom.v p.2 + sol.w (geom.q p.2) (p.1 • geom.v p.2) 1
  have hX_cd1 : ContDiffOn ℝ ∞ X Q₁ := by
    have hq_cd : ContDiffOn ℝ ∞ (fun p : Plane => geom.q p.2) Q₁ :=
      geom.q_smooth.comp contDiffOn_snd (fun p hp => (hδ₁_sub (hQ₁_ball hp)).2.2)
    have hv_cd : ContDiffOn ℝ ∞ (fun p : Plane => p.1 • geom.v p.2) Q₁ :=
      contDiffOn_fst.smul (geom.v_smooth.comp contDiffOn_snd (fun p hp => (hδ₁_sub (hQ₁_ball hp)).2.2))
    have hW1_cd : ContDiffOn ℝ ∞ (fun p : Plane => sol.w (geom.q p.2) (p.1 • geom.v p.2) 1) Q₁ :=
      sol.smooth_eval_one.comp (hq_cd.prodMk hv_cd) (fun p hp => (hδ₁_sub (hQ₁_ball hp)).1)
    exact (hq_cd.add hv_cd).add hW1_cd
  have hX_transfer : ∀ p ∈ Q₁, ∀ t ∈ I1Set,
      X (t * p.1, p.2) = geom.q p.2 + (t * p.1) • geom.v p.2 +
        sol.w (geom.q p.2) (p.1 • geom.v p.2) t := by
    intro p hp t ht
    have hpa : geom.q p.2 ∈ ball e sol.r_a := (hδ₁_sub (hQ₁_ball hp)).1.1
    have hpu : p.1 • geom.v p.2 ∈ ball 0 sol.r_u := (hδ₁_sub (hQ₁_ball hp)).1.2
    have hSymm := sol.dilation_symm _ hpa _ hpu t ht 1 one_mem_I1Set
    dsimp [X]
    rw [mul_one] at hSymm
    rw [mul_smul, hSymm]
  have hX_init1 : ∀ s ∈ Ioo (-δ₁) δ₁, X (0, s) = geom.q s := by
    intro s hs
    have hp0 : ((0 : ℝ), s) ∈ Q₁ := ⟨⟨neg_lt_zero.mpr hδ₁_pos, hδ₁_pos⟩, hs⟩
    have hpa : geom.q s ∈ ball e sol.r_a := (hδ₁_sub (hQ₁_ball hp0)).1.1
    have hpu : (0 : ℝ) • geom.v s ∈ ball 0 sol.r_u := (hδ₁_sub (hQ₁_ball hp0)).1.2
    have h0_u : (0 : Plane) ∈ ball 0 sol.r_u := by simpa using hpu
    have hw0 : sol.w (geom.q s) 0 1 = 0 := by
      have hS := sol.dilation_symm (geom.q s) hpa 0 h0_u 0 zero_mem_I1Set 1 one_mem_I1Set
      rw [zero_smul, zero_mul] at hS
      rw [hS, sol.init_zero (geom.q s) hpa 0 h0_u]
    simp [X, hw0]
  have hXb_init1 : ∀ s ∈ Ioo (-δ₁) δ₁, deriv (fun b => X (b, s)) 0 = geom.v s := by
    intro s hs
    let b₀ := δ₁ / 2
    have hb₀_pos : 0 < b₀ := by positivity
    have hb₀_Ioo : b₀ ∈ Ioo (-δ₁) δ₁ := by dsimp [b₀]; exact ⟨by linarith, by linarith⟩
    have hp0 : (b₀, s) ∈ Q₁ := ⟨hb₀_Ioo, hs⟩
    have hpa : geom.q s ∈ ball e sol.r_a := (hδ₁_sub (hQ₁_ball hp0)).1.1
    have hpu : b₀ • geom.v s ∈ ball 0 sol.r_u := (hδ₁_sub (hQ₁_ball hp0)).1.2
    have hL_cd : ContDiffAt ℝ 1 (fun b => X (b, s)) 0 :=
      (hX_cd1.contDiffAt (hQ₁_open.mem_nhds ⟨⟨neg_lt_zero.mpr hδ₁_pos, hδ₁_pos⟩, hs⟩)).comp 0
        (contDiffAt_id.prodMk contDiffAt_const) |>.of_le (by decide)
    have hL_deriv : HasDerivAt (fun t => X (t * b₀, s))
        (b₀ • deriv (fun b => X (b, s)) 0) 0 := by
      have hM : HasDerivAt (fun t : ℝ => t * b₀) b₀ 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).mul_const b₀
      have hX0 : HasDerivAt (fun b => X (b, s)) (deriv (fun b => X (b, s)) 0) (0 * b₀) := by
        simpa using (hL_cd.differentiableAt (by decide)).hasDerivAt
      have hC := HasDerivAt.scomp (0 : ℝ) hX0 hM
      simpa [Function.comp_def] using hC
    have hR_eq : (fun t => X (t * b₀, s)) =ᶠ[𝓝 0]
        fun t => geom.q s + (t * b₀) • geom.v s + sol.w (geom.q s) (b₀ • geom.v s) t := by
      filter_upwards [Icc_mem_nhds (by norm_num : (-1 : ℝ) < 0) (by norm_num : (0 : ℝ) < 1)] with t ht
      exact hX_transfer (b₀, s) hp0 t ht
    have hR_deriv : HasDerivAt
        (fun t => geom.q s + (t * b₀) • geom.v s + sol.w (geom.q s) (b₀ • geom.v s) t)
        (b₀ • geom.v s + 0) 0 := by
      have h1 : HasDerivAt (fun t : ℝ => geom.q s + (t * b₀) • geom.v s) (b₀ • geom.v s) 0 := by
        have h' := ((hasDerivAt_id (0 : ℝ)).mul_const b₀).smul_const (geom.v s) |>.const_add (geom.q s)
        simpa using h'
      have hw1 : ContDiff ℝ 1 (sol.w (geom.q s) (b₀ • geom.v s)) :=
        (sol.contDiff_t _ hpa _ hpu).of_le (by decide)
      have h2 : HasDerivAt (sol.w (geom.q s) (b₀ • geom.v s)) 0 0 := by
        rw [← sol.init_deriv _ hpa _ hpu]
        exact (hw1.differentiable (by decide) 0).hasDerivAt
      exact h1.add h2
    have hEq := (hL_deriv.congr_of_eventuallyEq hR_eq.symm).unique hR_deriv
    rw [add_zero] at hEq
    exact smul_right_injective Plane hb₀_pos.ne' hEq
  have hXs_init1 : ∀ s ∈ Ioo (-δ₁) δ₁, deriv (fun σ => X (0, σ)) s = deriv geom.q s := by
    intro s hs
    have hEq : (fun σ => X (0, σ)) =ᶠ[𝓝 s] geom.q := by
      filter_upwards [isOpen_Ioo.mem_nhds hs] with σ hσ
      exact hX_init1 σ hσ
    exact hEq.deriv_eq
  have hX_fderiv_0s : ∀ s ∈ Ioo (-δ₁) δ₁,
      fderiv ℝ X (0, s) (1, 0) = geom.v s ∧ fderiv ℝ X (0, s) (0, 1) = deriv geom.q s := by
    intro s hs
    have hX_at : DifferentiableAt ℝ X (0, s) :=
      ((hX_cd1.contDiffAt (hQ₁_open.mem_nhds ⟨⟨neg_lt_zero.mpr hδ₁_pos, hδ₁_pos⟩, hs⟩)).differentiableAt (by simp))
    have h1 : HasDerivAt (fun b => X (b, s)) (fderiv ℝ X (0, s) (1, 0)) 0 := by
      have hm : HasDerivAt (fun b : ℝ => (b, s)) (1, (0 : ℝ)) 0 :=
        (hasDerivAt_id 0).prodMk (hasDerivAt_const 0 s)
      exact hX_at.hasFDerivAt.comp_hasDerivAt 0 hm
    have h2 : HasDerivAt (fun σ => X (0, σ)) (fderiv ℝ X (0, s) (0, 1)) s := by
      have hm : HasDerivAt (fun σ : ℝ => (0, σ)) ((0 : ℝ), 1) s :=
        (hasDerivAt_const s (0 : ℝ)).prodMk (hasDerivAt_id s)
      exact hX_at.hasFDerivAt.comp_hasDerivAt s hm
    exact ⟨h1.deriv.symm.trans (hXb_init1 s hs), h2.deriv.symm.trans (hXs_init1 s hs)⟩
  have hJ00 : det2 (fderiv ℝ X (0, 0) (1, 0)) (fderiv ℝ X (0, 0) (0, 1)) = 1 := by
    have h := hX_fderiv_0s 0 ⟨neg_lt_zero.mpr hδ₁_pos, hδ₁_pos⟩
    rw [h.1, h.2]
    exact geom.det_norm 0 (by rw [geom.hI₀_eq]; exact ⟨by linarith [geom.hδ₀], geom.hδ₀⟩)
  have h00_Q₁ : ((0 : ℝ), (0 : ℝ)) ∈ Q₁ :=
    ⟨⟨neg_lt_zero.mpr hδ₁_pos, hδ₁_pos⟩, ⟨neg_lt_zero.mpr hδ₁_pos, hδ₁_pos⟩⟩
  obtain ⟨r_s, r_t, X_inv, hr_s_pos, hr_t_pos, hrs_Q₁, hX_left, hX_right, hX_mem, hX_inv_cd, _⟩ :=
    plane_localInverse_contDiffOn hQ₁_open h00_Q₁ hX_cd1 (by rw [hJ00]; exact one_ne_zero)
  have hX00 : X (0, 0) = e := by
    rw [hX_init1 0 ⟨neg_lt_zero.mpr hδ₁_pos, hδ₁_pos⟩, geom.q_zero]
  let J : Plane → ℝ := fun p => det2 (fderiv ℝ X p (1, 0)) (fderiv ℝ X p (0, 1))
  have hJ_cont : ContinuousOn J Q₁ := by
    have hDX : ContinuousOn (fderiv ℝ X) Q₁ := hX_cd1.continuousOn_fderiv_of_isOpen hQ₁_open (by decide)
    have hC1 : ContinuousOn (fun p => fderiv ℝ X p (1, 0)) Q₁ := hDX.clm_apply continuousOn_const
    have hC2 : ContinuousOn (fun p => fderiv ℝ X p (0, 1)) Q₁ := hDX.clm_apply continuousOn_const
    exact ((continuous_fst.comp_continuousOn hC1).mul (continuous_snd.comp_continuousOn hC2)).sub
      ((continuous_snd.comp_continuousOn hC1).mul (continuous_fst.comp_continuousOn hC2))
  have hJ_pos_nhds : {p ∈ Q₁ | 0 < J p} ∈ 𝓝 ((0 : ℝ), (0 : ℝ)) := by
    have hAt := hJ_cont.continuousAt (hQ₁_open.mem_nhds h00_Q₁)
    exact Filter.inter_mem (hQ₁_open.mem_nhds h00_Q₁)
      (hAt.preimage_mem_nhds ((isOpen_Ioi (a := (0 : ℝ))).mem_nhds (by dsimp [J]; rw [hJ00]; norm_num)))
  have hX_cont0 : ContinuousAt X ((0 : ℝ), (0 : ℝ)) :=
    hX_cd1.continuousOn.continuousAt (hQ₁_open.mem_nhds h00_Q₁)
  have hX_Uq : X ⁻¹' geom.U_q ∈ 𝓝 ((0 : ℝ), (0 : ℝ)) := by
    apply hX_cont0.preimage_mem_nhds
    rw [hX00]
    exact geom.hU_q_open.mem_nhds geom.he_mem
  have hX_ball_rt : X ⁻¹' ball e r_t ∈ 𝓝 ((0 : ℝ), (0 : ℝ)) := by
    apply hX_cont0.preimage_mem_nhds
    rw [hX00]
    exact ball_mem_nhds e hr_t_pos
  rcases Metric.mem_nhds_iff.mp
      (Filter.inter_mem (Filter.inter_mem hJ_pos_nhds (ball_mem_nhds ((0 : ℝ), (0 : ℝ)) hr_s_pos))
        (Filter.inter_mem hX_Uq hX_ball_rt)) with
    ⟨δ₂_raw, hδ₂_raw, hδ₂_sub⟩
  let δ₂ := min δ₂_raw δ₁
  have hδ₂_pos : 0 < δ₂ := lt_min hδ₂_raw hδ₁_pos
  have hδ₂_sub' : ∀ p ∈ ball ((0 : ℝ), (0 : ℝ)) δ₂,
      p ∈ {p ∈ Q₁ | 0 < J p} ∩ ball ((0 : ℝ), (0 : ℝ)) r_s ∩ (X ⁻¹' geom.U_q ∩ X ⁻¹' ball e r_t) :=
    fun p hp => hδ₂_sub (ball_subset_ball (min_le_left _ _) hp)
  have hS_star_tube : ∃ b_star s_star : ℝ, 0 < b_star ∧ 0 < s_star ∧ b_star ≤ δ₂ ∧ s_star ≤ δ₂ / 2 ∧
      (∀ p ∈ Ioo (-b_star) b_star ×ˢ Ioo (-s_star) s_star,
        geom.s_coord (X p) ∈ Ioo (-δ₂) δ₂) := by
    let s_st := δ₂ / 4
    have hs_st : 0 < s_st := by positivity
    let K_s : Set ℝ := Icc (-s_st) s_st
    have hK_sub : ∀ s ∈ K_s, s ∈ Ioo (-δ₂) δ₂ := fun s hs => by
      dsimp [K_s, s_st] at hs
      exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
    have hSc_on : ContinuousOn (fun p => geom.s_coord (X p)) (ball ((0 : ℝ), (0 : ℝ)) δ₂) := by
      have hSub_Uq : MapsTo X (ball ((0 : ℝ), (0 : ℝ)) δ₂) geom.U_q := fun p hp => (hδ₂_sub' p hp).2.1
      have hSub_Q₁ : ball ((0 : ℝ), (0 : ℝ)) δ₂ ⊆ Q₁ := fun p hp => (hδ₂_sub' p hp).1.1.1
      exact geom.s_coord_cont.comp (hX_cd1.continuousOn.mono hSub_Q₁) hSub_Uq
    have hMap_box : ∀ b s, b ∈ Ioo (-δ₂) δ₂ → s ∈ Ioo (-δ₂) δ₂ → (b, s) ∈ ball ((0 : ℝ), (0 : ℝ)) δ₂ := by
      intro b s hb hs
      change max (dist b 0) (dist s 0) < δ₂
      rw [dist_zero_right, dist_zero_right, Real.norm_eq_abs, Real.norm_eq_abs]
      exact max_lt (abs_lt.mpr hb) (abs_lt.mpr hs)
    let V : Set Plane := ball ((0 : ℝ), (0 : ℝ)) δ₂ ∩ (fun p => geom.s_coord (X p)) ⁻¹' Ioo (-δ₂) δ₂
    have hV_open : IsOpen V := hSc_on.isOpen_inter_preimage isOpen_ball isOpen_Ioo
    have hZero_sub : (0 : ℝ) ∈ Ioo (-δ₂) δ₂ := ⟨neg_lt_zero.mpr hδ₂_pos, hδ₂_pos⟩
    have hCover : ({(0 : ℝ)} ×ˢ K_s) ⊆ V := by
      rintro ⟨b, s⟩ ⟨hb, hs⟩
      rw [mem_singleton_iff] at hb
      subst hb
      have h0s : ((0 : ℝ), s) ∈ ball ((0 : ℝ), (0 : ℝ)) δ₂ := hMap_box 0 s hZero_sub (hK_sub s hs)
      refine ⟨h0s, ?_⟩
      have hsI₁ : s ∈ Ioo (-δ₁) δ₁ :=
        ⟨by linarith [(hK_sub s hs).1, min_le_right δ₂_raw δ₁],
         by linarith [(hK_sub s hs).2, min_le_right δ₂_raw δ₁]⟩
      have hsI₀ : s ∈ geom.I₀ := by
        have hPair : ((0 : ℝ), s) ∈ ball ((0 : ℝ), (0 : ℝ)) δ₁ :=
          hQ₁_ball ⟨⟨neg_lt_zero.mpr hδ₁_pos, hδ₁_pos⟩, hsI₁⟩
        exact (hδ₁_sub hPair).2.2
      change geom.s_coord (X (0, s)) ∈ Ioo (-δ₂) δ₂
      rw [hX_init1 s hsI₁, geom.s_coord_q s hsI₀]
      exact hK_sub s hs
    have hTube := generalized_tube_lemma (isCompact_singleton (x := (0 : ℝ))) isCompact_Icc hV_open hCover
    rcases hTube with ⟨U_b, W_s, hU_op, _, h0Ub, hKsWs, hUW_sub⟩
    rcases Metric.mem_nhds_iff.mp (hU_op.mem_nhds (h0Ub rfl)) with ⟨b_st, hb_st_pos, hb_st_sub⟩
    refine ⟨min b_st δ₂, s_st, lt_min hb_st_pos hδ₂_pos, hs_st, min_le_right _ _, by dsimp [s_st]; linarith, ?_⟩
    intro p hp
    have hp_b : p.1 ∈ U_b := hb_st_sub (by
      rw [mem_ball, dist_zero_right, Real.norm_eq_abs, abs_lt]
      exact ⟨by linarith [hp.1.1, min_le_left b_st δ₂], by linarith [hp.1.2, min_le_left b_st δ₂]⟩)
    have hp_s : p.2 ∈ W_s := hKsWs ⟨by linarith [hp.2.1], by linarith [hp.2.2]⟩
    exact (hUW_sub ⟨hp_b, hp_s⟩).2
  obtain ⟨b_star, s_star, hb_star, hs_star, hb_le_δ₂, hs_le_half, hSc_tube⟩ := hS_star_tube
  let I_star : Set ℝ := Ioo (-s_star) s_star
  let Q_star : Set Plane := Ioo (-b_star) b_star ×ˢ I_star
  have hQ_star_open : IsOpen Q_star := isOpen_Ioo.prod isOpen_Ioo
  have hQ_star_δ₂ : Q_star ⊆ ball ((0 : ℝ), (0 : ℝ)) δ₂ := fun p hp => by
    change max (dist p.1 0) (dist p.2 0) < δ₂
    rw [dist_zero_right, dist_zero_right, Real.norm_eq_abs, Real.norm_eq_abs]
    exact max_lt (lt_of_lt_of_le (abs_lt.mpr hp.1) hb_le_δ₂)
      (lt_of_lt_of_le (abs_lt.mpr hp.2) (by linarith))
  have hQ_star_Q₁ : Q_star ⊆ Q₁ := fun p hp => (hδ₂_sub' p (hQ_star_δ₂ hp)).1.1.1
  have hQ_star_rs : Q_star ⊆ ball (0, 0) r_s := fun p hp => (hδ₂_sub' p (hQ_star_δ₂ hp)).1.2
  have hQ_star_δ₁ : Q_star ⊆ Ioo (-δ₁) δ₁ ×ˢ Ioo (-δ₁) δ₁ := hQ_star_Q₁
  have hI_star_δ₁ : I_star ⊆ Ioo (-δ₁) δ₁ := fun s hs =>
    (hQ_star_Q₁ (⟨⟨neg_lt_zero.mpr hb_star, hb_star⟩, hs⟩ : ((0 : ℝ), s) ∈ Q_star)).2
  have hI_star_sub : I_star ⊆ geom.I₀ := fun s hs => by
    have hPair : ((0 : ℝ), s) ∈ ball ((0 : ℝ), (0 : ℝ)) δ₁ :=
      hQ₁_ball ⟨⟨neg_lt_zero.mpr hδ₁_pos, hδ₁_pos⟩, hI_star_δ₁ hs⟩
    exact (hδ₁_sub hPair).2.2
  let U_X : Set Plane := X '' Q_star
  have hX_right' : ∀ y ∈ ball e r_t, X (X_inv y) = y := by simpa [hX00] using hX_right
  have hU_X_open : IsOpen U_X := by
    have hSub_ball : U_X = X_inv ⁻¹' Q_star ∩ ball e r_t := by
      ext x
      constructor
      · rintro ⟨p, hp, rfl⟩
        refine ⟨?_, (hδ₂_sub' p (hQ_star_δ₂ hp)).2.2⟩
        rw [mem_preimage, hX_left p (hQ_star_rs hp)]
        exact hp
      · rintro ⟨hxQ, hxb⟩
        refine ⟨X_inv x, hxQ, ?_⟩
        exact hX_right' x hxb
    rw [hSub_ball]
    have hXinv_cont : ContinuousOn X_inv (ball e r_t) := by
      simpa [hX00] using hX_inv_cd.continuousOn
    have hPre := hXinv_cont.isOpen_inter_preimage isOpen_ball hQ_star_open
    rwa [inter_comm]
  have hU_X_sub_ball_rt : U_X ⊆ ball e r_t := by
    rintro x ⟨p, hp, rfl⟩
    exact (hδ₂_sub' p (hQ_star_δ₂ hp)).2.2
  have hU_X_sub : U_X ⊆ geom.U_q := by
    rintro x ⟨p, hp, rfl⟩
    exact (hδ₂_sub' p (hQ_star_δ₂ hp)).2.1
  have he_mem_U_X : e ∈ U_X :=
    ⟨((0 : ℝ), (0 : ℝ)), ⟨⟨neg_lt_zero.mpr hb_star, hb_star⟩, ⟨neg_lt_zero.mpr hs_star, hs_star⟩⟩, hX00⟩
  have hP_deriv0 : ∀ s ∈ Ioo (-δ₁) δ₁,
      deriv (fun b => G (X (b, s))) 0 = fderiv ℝ G (geom.q s) (geom.v s) := by
    intro s hs
    have hPair : ((0 : ℝ), s) ∈ ball ((0 : ℝ), (0 : ℝ)) δ₁ :=
      hQ₁_ball ⟨⟨neg_lt_zero.mpr hδ₁_pos, hδ₁_pos⟩, hs⟩
    have hqs_mem : geom.q s ∈ areaHalfDiskInterior L :=
      (geom.hU_q_sub (geom.q_mem s (hδ₁_sub hPair).2.2)).2
    have hG_at : DifferentiableAt ℝ G (X (0, s)) := by
      rw [hX_init1 s hs]
      exact (hG_cd.contDiffAt (hD_open.mem_nhds hqs_mem)).differentiableAt (by simp)
    have hx_cd : ContDiffAt ℝ 1 (fun b => X (b, s)) 0 :=
      (hX_cd1.contDiffAt (hQ₁_open.mem_nhds ⟨⟨neg_lt_zero.mpr hδ₁_pos, hδ₁_pos⟩, hs⟩)).comp 0
        (contDiffAt_id.prodMk contDiffAt_const) |>.of_le (by decide)
    have hx_deriv : HasDerivAt (fun b => X (b, s)) (geom.v s) 0 := by
      rw [← hXb_init1 s hs]
      exact (hx_cd.differentiableAt (by decide)).hasDerivAt
    have hComp := hG_at.hasFDerivAt.comp_hasDerivAt 0 hx_deriv
    rw [hX_init1 s hs] at hComp
    exact hComp.deriv
  have hPrepared : ∀ p ∈ Q_star,
      let P := G ∘ X
      ((3 / 2 : ℝ) * p.1) • deriv (fun b => X (b, p.2)) p.1 =
        P p - P (0, p.2) + p.1 • ((3 / 2 : ℝ) • geom.v p.2 - deriv (fun b => P (b, p.2)) 0) := by
    intro p hp
    dsimp only
    by_cases hb0 : p.1 = 0
    · have hp0 : p = ((0 : ℝ), p.2) := by ext <;> [exact hb0; rfl]
      rw [hp0]
      simp
    · have hpQ₁ : p ∈ Q₁ := hQ_star_Q₁ hp
      have hpa : geom.q p.2 ∈ ball e sol.r_a := (hδ₁_sub (hQ₁_ball hpQ₁)).1.1
      have hpu : p.1 • geom.v p.2 ∈ ball 0 sol.r_u := (hδ₁_sub (hQ₁_ball hpQ₁)).1.2
      have hOde := sol.solves_ode _ hpa _ hpu 1 one_mem_I1Set
      dsimp only at hOde
      let W : ℝ → Plane := fun τ =>
        geom.q p.2 + τ • (p.1 • geom.v p.2) + sol.w (geom.q p.2) (p.1 • geom.v p.2) τ
      have hW1 : W 1 = X p := by
        dsimp [W, X]
        rw [one_smul]
      have hW_cd : ContDiff ℝ 1 W := by
        have h1 : ContDiff ℝ 1 (fun τ : ℝ => geom.q p.2 + τ • (p.1 • geom.v p.2)) :=
          contDiff_const.add (contDiff_id.smul contDiff_const)
        exact h1.add ((sol.contDiff_t _ hpa _ hpu).of_le (by decide))
      have hW_deriv1 : HasDerivWithinAt W (deriv W 1) I1Set 1 :=
        (hW_cd.differentiable (by decide) 1).hasDerivAt.hasDerivWithinAt
      have hX_cd_line : ContDiffAt ℝ 1 (fun b => X (b, p.2)) p.1 :=
        (hX_cd1.contDiffAt (hQ₁_open.mem_nhds hpQ₁)).comp p.1
          (contDiffAt_id.prodMk contDiffAt_const) |>.of_le (by decide)
      have hX_line_deriv : HasDerivWithinAt (fun τ => X (τ * p.1, p.2))
          (p.1 • deriv (fun b => X (b, p.2)) p.1) I1Set 1 := by
        have hMul : HasDerivAt (fun τ : ℝ => τ * p.1) p.1 1 := by
          simpa using (hasDerivAt_id (1 : ℝ)).mul_const p.1
        have hXp : HasDerivAt (fun b => X (b, p.2)) (deriv (fun b => X (b, p.2)) p.1) (1 * p.1) := by
          simpa using (hX_cd_line.differentiableAt (by decide)).hasDerivAt
        have hC := HasDerivAt.scomp (g₁ := fun b => X (b, p.2)) (h := fun τ => τ * p.1) (1 : ℝ) hXp hMul
        exact (hC.hasDerivWithinAt).congr (fun _ _ => rfl) rfl
      have hX_line_deriv' := hX_line_deriv.congr (fun τ hτ => (hX_transfer p hpQ₁ τ hτ).symm)
        (hX_transfer p hpQ₁ 1 one_mem_I1Set).symm
      have hX_line_deriv'' : HasDerivWithinAt W (p.1 • deriv (fun b => X (b, p.2)) p.1) I1Set 1 :=
        hX_line_deriv'.congr (fun τ _ => by dsimp only [W]; rw [mul_smul])
          (by dsimp only [W]; rw [mul_smul])
      have hud : UniqueDiffWithinAt ℝ I1Set 1 :=
        (uniqueDiffOn_Icc (by norm_num : (-1 : ℝ) < 1)) 1 one_mem_I1Set
      have hDeriv_eq : deriv W 1 = p.1 • deriv (fun b => X (b, p.2)) p.1 := by
        rw [← hW_deriv1.derivWithin hud, hX_line_deriv''.derivWithin hud]
      change ((3 / 2 : ℝ) * 1) • deriv W 1 =
          G (W 1) - G (geom.q p.2) + (1 : ℝ) • ((3 / 2 : ℝ) • (p.1 • geom.v p.2) -
            fderiv ℝ G (geom.q p.2) (p.1 • geom.v p.2)) at hOde
      rw [mul_one, one_smul, hDeriv_eq, hW1] at hOde
      rw [smul_smul (3 / 2 : ℝ) p.1, map_smul, smul_comm (3 / 2 : ℝ) p.1,
        ← hP_deriv0 p.2 (hI_star_δ₁ hp.2), ← smul_sub,
        ← hX_init1 p.2 (hI_star_δ₁ hp.2)] at hOde
      simpa [smul_smul] using hOde
  have hDiffDilation : ∀ p ∈ Q_star, ∀ n : ℕ, 2 ≤ n →
      let P := G ∘ X
      (3 / 2 : ℝ) • (p.1 • iteratedDeriv (n + 1) (fun b => X (b, p.2)) p.1 +
          (n : ℝ) • iteratedDeriv n (fun b => X (b, p.2)) p.1) =
        iteratedDeriv n (fun b => P (b, p.2)) p.1 := by
    intro p hp n hn
    dsimp only
    let s := p.2
    let x : ℝ → Plane := fun b => X (b, s)
    let P_s : ℝ → Plane := fun b => G (X (b, s))
    let c₀ : Plane := -(P_s 0)
    let c₁ : Plane := (3 / 2 : ℝ) • geom.v s - deriv P_s 0
    have hs_star' : s ∈ I_star := hp.2
    have hI_b_open : IsOpen (Ioo (-b_star) b_star) := isOpen_Ioo
    have hx_cd : ContDiffOn ℝ ∞ x (Ioo (-b_star) b_star) :=
      (hX_cd1.mono hQ_star_Q₁).comp (contDiffOn_id.prodMk contDiffOn_const)
        (fun b hb => ⟨hb, hs_star'⟩)
    have hP_s_cd : ContDiffOn ℝ ∞ P_s (Ioo (-b_star) b_star) := by
      refine hG_cd.comp hx_cd (fun b hb => ?_)
      exact (geom.hU_q_sub (hU_X_sub ⟨(b, s), ⟨hb, hs_star'⟩, rfl⟩)).2
    have hLHS_eq : (fun b => (3 / 2 : ℝ) • (b • deriv x b)) =ᶠ[𝓝 p.1]
        fun b => P_s b + (c₀ + b • c₁) := by
      filter_upwards [hI_b_open.mem_nhds hp.1] with b hb
      have hPr := hPrepared (b, s) ⟨hb, hs_star'⟩
      dsimp only at hPr
      rw [← smul_smul] at hPr
      change (3 / 2 : ℝ) • (b • deriv x b) = P_s b - P_s 0 + b • c₁ at hPr
      rw [hPr, sub_eq_add_neg, add_assoc]
    have hIter := eventuallyEq_iteratedDeriv_eq (n := n) hLHS_eq
    have hx_n1 : ContDiffOn ℝ (n + 1) x (Ioo (-b_star) b_star) :=
      hx_cd.of_le (by exact_mod_cast le_top)
    have hId_smul := iteratedDeriv_id_smul_deriv hI_b_open hx_n1 hp.1
    have hx_bd_cd : ContDiffAt ℝ n (fun b => b • deriv x b) p.1 := by
      have h1 : ContDiffAt ℝ n (fun b : ℝ => b) p.1 := contDiffAt_id
      have h2 : ContDiffAt ℝ n (deriv x) p.1 :=
        ((hx_cd.of_le (m := ((n + 1 : ℕ) : WithTop ℕ∞)) (by exact_mod_cast le_top)).deriv_of_isOpen
          hI_b_open (by norm_cast)).contDiffAt (hI_b_open.mem_nhds hp.1)
      exact h1.smul h2
    have hLHS_iter : iteratedDeriv n (fun b => (3 / 2 : ℝ) • (b • deriv x b)) p.1 =
        (3 / 2 : ℝ) • (p.1 • iteratedDeriv (n + 1) x p.1 + (n : ℝ) • iteratedDeriv n x p.1) := by
      change iteratedDeriv n ((3 / 2 : ℝ) • fun b => b • deriv x b) p.1 = _
      rw [iteratedDeriv_const_smul hx_bd_cd, hId_smul]
    have hP_cd_at : ContDiffAt ℝ n P_s p.1 :=
      (hP_s_cd.contDiffAt (hI_b_open.mem_nhds hp.1)).of_le (by exact_mod_cast le_top)
    have hAff_cd_at : ContDiffAt ℝ n (fun b : ℝ => c₀ + b • c₁) p.1 :=
      contDiffAt_const.add (contDiffAt_id.smul contDiffAt_const)
    have hRHS_iter : iteratedDeriv n (fun b => P_s b + (c₀ + b • c₁)) p.1 =
        iteratedDeriv n P_s p.1 := by
      change iteratedDeriv n (P_s + fun b : ℝ => c₀ + b • c₁) p.1 = _
      rw [iteratedDeriv_add hP_cd_at hAff_cd_at, iteratedDeriv_affine_eq_zero hn c₀ c₁ p.1, add_zero]
    rw [← hLHS_iter, hIter, hRHS_iter]
    rfl
  have hStationaryFiber : ∀ s ∈ geom.S ∩ I_star, ∀ b ∈ Ioo (-b_star) b_star,
      G (X (b, s)) = ((3 / 2 : ℝ) * b) • deriv (fun τ => X (τ, s)) b := by
    intro s hs b hb
    have hPr := hPrepared (b, s) ⟨hb, hs.2⟩
    dsimp only at hPr
    have hP0 : (G ∘ X) ((0 : ℝ), s) = 0 := by
      change G (X (0, s)) = 0
      rw [hX_init1 s (hI_star_δ₁ hs.2)]
      have hsS : s ∈ {s ∈ geom.I₀ | NonisolatedStationary G (geom.q s)} := by
        rw [← geom.hS_eq]
        exact hs.1
      exact hsS.2.1
    have hP'0 : deriv (fun τ => (G ∘ X) (τ, s)) 0 = (3 / 2 : ℝ) • geom.v s := by
      change deriv (fun τ => G (X (τ, s))) 0 = _
      rw [hP_deriv0 s (hI_star_δ₁ hs.2)]
      exact geom.kappa_eigen s hs.1
    rw [hP0, sub_zero, hP'0, sub_self, smul_zero, add_zero] at hPr
    exact hPr.symm
  have hg_zero_eq_axis : ∀ p ∈ Q_star, geom.g (X p) = 0 ↔ p.1 = 0 := by
    intro p hp
    constructor
    · intro hgp
      obtain ⟨s', hs'I₀, hqs'⟩ := (geom.g_zero_iff (X p) (hU_X_sub ⟨p, hp, rfl⟩)).mp hgp
      have hs'δ₂ : s' ∈ Ioo (-δ₂) δ₂ := by
        have hEq := hSc_tube p hp
        rwa [← hqs', geom.s_coord_q s' hs'I₀] at hEq
      have h0s'_rs : ((0 : ℝ), s') ∈ ball ((0 : ℝ), (0 : ℝ)) r_s := by
        refine (hδ₂_sub' ((0 : ℝ), s') ?_).1.2
        change max (dist (0 : ℝ) 0) (dist s' 0) < δ₂
        rw [dist_zero_right, dist_zero_right, norm_zero, Real.norm_eq_abs]
        exact max_lt hδ₂_pos (abs_lt.mpr hs'δ₂)
      have hs'δ₁ : s' ∈ Ioo (-δ₁) δ₁ :=
        ⟨by linarith [hs'δ₂.1, min_le_right δ₂_raw δ₁],
         by linarith [hs'δ₂.2, min_le_right δ₂_raw δ₁]⟩
      have hX0s'_eq : X ((0 : ℝ), s') = X p := by
        rw [hX_init1 s' hs'δ₁, hqs']
      have hInv := congrArg X_inv hX0s'_eq
      rw [hX_left ((0 : ℝ), s') h0s'_rs, hX_left p (hQ_star_rs hp)] at hInv
      exact (congrArg Prod.fst hInv).symm
    · intro hp0
      have hp_eq : p = (0, p.2) := by ext <;> [exact hp0; rfl]
      rw [hp_eq, hX_init1 p.2 (hI_star_δ₁ hp.2)]
      exact (geom.g_zero_iff (geom.q p.2) (geom.q_mem p.2 (hI_star_sub hp.2))).mpr
        ⟨p.2, hI_star_sub hp.2, rfl⟩
  have hJ_init : ∀ s ∈ I_star, J (0, s) = 1 := by
    intro s hs
    have h := hX_fderiv_0s s (hI_star_δ₁ hs)
    dsimp [J]
    rw [h.1, h.2]
    exact geom.det_norm s (hI_star_sub hs)
  have hJ_pos : ∀ p ∈ Q_star, 0 < J p := fun p hp => (hδ₂_sub' p (hQ_star_δ₂ hp)).1.1.2
  have hX_inv_smooth : ContDiffOn ℝ ∞ X_inv U_X := by
    have hcd : ContDiffOn ℝ ∞ X_inv (ball e r_t) := by simpa [hX00] using hX_inv_cd
    exact hcd.mono hU_X_sub_ball_rt
  exact ⟨⟨geom, b_star, s_star, hb_star, hs_star, I_star, Q_star, X, X_inv, U_X,
    rfl, rfl, rfl, hI_star_sub, hX_cd1.mono hQ_star_Q₁, hU_X_open, hU_X_sub, he_mem_U_X,
    hX_inv_smooth, fun p hp => hX_left p (hQ_star_rs hp), hX_right' |> fun h x hx => h x (hU_X_sub_ball_rt hx),
    hg_zero_eq_axis, fun s hs => hX_init1 s (hI_star_δ₁ hs),
    fun s hs => hXb_init1 s (hI_star_δ₁ hs), J, rfl, hJ_pos, hJ_init,
    hPrepared, hDiffDilation, hStationaryFiber⟩⟩

/-- **Backward invariant fiber flow** (`eq:backward-fiber-flow` and `eq:backward-fiber-limit`):
for `s ∈ S ∩ I_*` and `|b| < b_*`, the backward `G`-trajectory starting at `X(b, s)` stays on the
fiber `t ↦ X(b e^{3t/2}, s)` for `t ≤ 0` and converges to `q(s)` as `t → -∞`. -/
theorem backward_fiber_flow {Ψ : Scalar} {L : ℝ} {U_open : Set Plane} {e : Plane}
    (F : HalfDiskFlow Ψ L) (chart : TransverseChart Ψ L U_open e)
    {s : ℝ} (hs : s ∈ chart.geom.S ∩ chart.I_star)
    {b : ℝ} (hb : b ∈ Ioo (-chart.b_star) chart.b_star) :
    (∀ t ≤ (0 : ℝ), F.flow (chart.X (b, s)) t = chart.X (b * Real.exp ((3 / 2 : ℝ) * t), s)) ∧
    Tendsto (fun t => F.flow (chart.X (b, s)) t) atBot (𝓝 (chart.geom.q s)) := by
  let κ : ℝ := 3 / 2
  let γ : ℝ → Plane := fun t => chart.X (b * Real.exp (κ * t), s)
  have hMem : ∀ t ≤ (0 : ℝ), (b * Real.exp (κ * t), s) ∈ chart.Q_star := by
    intro t ht
    have hExp_pos : 0 < Real.exp (κ * t) := Real.exp_pos _
    have hExp_le : Real.exp (κ * t) ≤ 1 := Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos (by positivity) ht)
    have hb_abs : |b| < chart.b_star := abs_lt.mpr hb
    have hProd_abs : |b * Real.exp (κ * t)| < chart.b_star := by
      rw [abs_mul, abs_of_pos hExp_pos]
      exact lt_of_le_of_lt (mul_le_of_le_one_right (abs_nonneg b) hExp_le) hb_abs
    rw [chart.hQ_star_eq]
    exact ⟨abs_lt.mp hProd_abs, hs.2⟩
  have hQ_open : IsOpen chart.Q_star := by
    rw [chart.hQ_star_eq, chart.hI_star_eq]
    exact isOpen_Ioo.prod isOpen_Ioo
  have hγ_ode : ∀ t ≤ (0 : ℝ), HasDerivAt γ (F.field (γ t)) t := by
    intro t ht
    have hq_mem : (b * Real.exp (κ * t), s) ∈ chart.Q_star := hMem t ht
    have hU_mem : γ t ∈ chart.U_X := by
      rw [chart.hU_X_eq]
      exact ⟨_, hq_mem, rfl⟩
    have hInt_mem : γ t ∈ areaHalfDiskInterior L := (chart.geom.hU_q_sub (chart.U_X_sub hU_mem)).2
    have hAgree : F.field (γ t) = physicalAreaDrift Ψ (γ t) := F.agrees_on_interior hInt_mem
    have hb_t : b * Real.exp (κ * t) ∈ Ioo (-chart.b_star) chart.b_star := by
      rw [chart.hQ_star_eq] at hq_mem
      exact hq_mem.1
    have hFib := chart.stationary_fiber s hs (b * Real.exp (κ * t)) hb_t
    have hLine_cd : ContDiffAt ℝ 1 (fun τ => chart.X (τ, s)) (b * Real.exp (κ * t)) :=
      (chart.X_smooth.contDiffAt (hQ_open.mem_nhds hq_mem)).comp (b * Real.exp (κ * t))
        (contDiffAt_id.prodMk contDiffAt_const) |>.of_le (by decide)
    have hLine_deriv : HasDerivAt (fun τ => chart.X (τ, s))
        (deriv (fun τ => chart.X (τ, s)) (b * Real.exp (κ * t))) (b * Real.exp (κ * t)) :=
      (hLine_cd.differentiableAt (by decide)).hasDerivAt
    have hExp_deriv : HasDerivAt (fun τ => b * Real.exp (κ * τ))
        (b * (κ * Real.exp (κ * t))) t := by
      have h1 : HasDerivAt (fun τ => κ * τ) κ t := by
        simpa using (hasDerivAt_id t).const_mul κ
      simpa [mul_comm] using (h1.exp.const_mul b)
    have hComp : HasDerivAt γ
        ((b * (κ * Real.exp (κ * t))) • deriv (fun τ => chart.X (τ, s)) (b * Real.exp (κ * t))) t := by
      simpa [γ, Function.comp_def] using
        HasDerivAt.scomp (g₁ := fun τ => chart.X (τ, s)) (h := fun τ => b * Real.exp (κ * τ))
          t hLine_deriv hExp_deriv
    have hDer_eq : (b * (κ * Real.exp (κ * t))) •
        deriv (fun τ => chart.X (τ, s)) (b * Real.exp (κ * t)) = F.field (γ t) := by
      rw [hAgree, hFib]
      congr 1
      dsimp [κ]
      ring
    rwa [hDer_eq] at hComp
  have hFlow_eq : ∀ t ≤ (0 : ℝ), F.flow (chart.X (b, s)) t = γ t := by
    intro t₀ ht₀
    have hLip : ∀ t ∈ Ioc t₀ 0, LipschitzOnWith F.lip ((fun (_ : ℝ) (x : Plane) => F.field x) t) univ :=
      fun _ _ => F.lipschitz.lipschitzOnWith
    have hContF : ContinuousOn (F.flow (chart.X (b, s))) (Icc t₀ 0) :=
      continuous_iff_continuousAt.mpr (fun t => (F.ode (chart.X (b, s)) t).continuousAt) |>.continuousOn
    have hF' : ∀ t ∈ Ioc t₀ 0, HasDerivWithinAt (F.flow (chart.X (b, s)))
        (F.field (F.flow (chart.X (b, s)) t)) (Iic t) t :=
      fun t _ => (F.ode (chart.X (b, s)) t).hasDerivWithinAt
    have hContγ : ContinuousOn γ (Icc t₀ 0) := by
      intro t ht
      exact ((hγ_ode t ht.2).continuousAt).continuousWithinAt
    have hγ' : ∀ t ∈ Ioc t₀ 0, HasDerivWithinAt γ (F.field (γ t)) (Iic t) t :=
      fun t ht => (hγ_ode t ht.2).hasDerivWithinAt
    have hb0 : F.flow (chart.X (b, s)) 0 = γ 0 := by
      simp [γ, F.at_zero]
    exact ODE_solution_unique_of_mem_Icc_left hLip hContF hF' (fun _ _ => mem_univ _)
      hContγ hγ' (fun _ _ => mem_univ _) hb0 ⟨le_rfl, ht₀⟩
  refine ⟨hFlow_eq, ?_⟩
  have hEv : (fun t => F.flow (chart.X (b, s)) t) =ᶠ[atBot] γ := by
    filter_upwards [eventually_le_atBot (0 : ℝ)] with t ht
    exact hFlow_eq t ht
  refine Tendsto.congr' hEv.symm ?_
  have hExp_zero : Tendsto (fun t => b * Real.exp (κ * t)) atBot (𝓝 (0 : ℝ)) := by
    have h1 : Tendsto (fun t : ℝ => κ * t) atBot atBot :=
      tendsto_id.const_mul_atBot (by positivity : (0 : ℝ) < κ)
    have h2 : Tendsto (fun t => Real.exp (κ * t)) atBot (𝓝 0) := Real.tendsto_exp_atBot.comp h1
    simpa using h2.const_mul b
  have hPair : Tendsto (fun t => (b * Real.exp (κ * t), s)) atBot (𝓝 ((0 : ℝ), s)) :=
    hExp_zero.prodMk_nhds tendsto_const_nhds
  have h0s : ((0 : ℝ), s) ∈ chart.Q_star := by
    rw [chart.hQ_star_eq]
    exact ⟨⟨neg_lt_zero.mpr chart.hb_star, chart.hb_star⟩, hs.2⟩
  have hX_cont0s : ContinuousAt chart.X ((0 : ℝ), s) :=
    chart.X_smooth.continuousOn.continuousAt (hQ_open.mem_nhds h0s)
  have hLim := hX_cont0s.tendsto.comp hPair
  have hs_star : s ∈ chart.I_star := hs.2
  rwa [chart.X_init s hs_star] at hLim

end

end CurrentEuler.Section3
