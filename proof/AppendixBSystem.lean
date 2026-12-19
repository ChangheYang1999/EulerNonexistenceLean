import Mathlib
import Section2Global
import Section3Chart
import Section3Confinement
import InsetElliptic
import SmoothEnergyLimit
import AnalyticClosure

/-!
# Appendix B.1 & Positive-Determinant Elliptic Estimate (`app:vorticity-source`)

Formalizes Appendix B.1 of `main.tex`:
- Pullback of divergence and weighted curl under `X`, derivation of the vorticity source identity
  `eq:source` (`2 y J ω_X = c(s) ∫₀¹ D_θ ∂_b y dθ`) and the uniformly elliptic system `eq:E` on `Q₁`.
- **Positive-determinant interior `H³` elliptic estimate**: Generalization of `InsetElliptic`
  from unit Jacobian `det = 1` to `0 < jMin ≤ det ≤ jMax`.
-/

open Filter Set Function MeasureTheory Metric Topology
open scoped ContDiff NNReal ENNReal Interval BigOperators

namespace CurrentEuler.AppendixB

open CurrentEuler.Section2 CurrentEuler.Section3
open CriticalEuler CriticalEuler.HalfDiskFlux CriticalEuler.ActualEulerCap
open CriticalEuler.OffAxisChartEquations CriticalEuler.CapLevels
open CriticalEuler.EllipticEnergy CriticalEuler.InteriorElliptic CriticalEuler.ChartElliptic
open CriticalEuler.RectangleNorms CriticalEuler.RectangleAlgebra CriticalEuler.InteriorC3
open CriticalEuler.SmoothEnergyLimit CriticalEuler.AnalyticClosure
open Module

noncomputable section

/-! ## Part B.1: Elliptic system and vorticity source in chart coordinates -/

/-- The dilation operator `(D_θ f)(b, s) := f(θ b, s)`. -/
def dilationOp (θ : ℝ) (f : Scalar) : Scalar := fun p => f (θ * p.1, p.2)

/-- Smooth vorticity source coefficient `c(s) := F'(s) / (3 y(0, s))`. -/
def vorticityCoeff (U : Scalar) (q : ℝ → Plane) (s : ℝ) : ℝ :=
  deriv (fun t => angularMomentumSq U (q t)) s / (3 * (q s).1)

private lemma det2_eq_fderiv_det (A : Plane →L[ℝ] Plane) :
    A.det = det2 (A (1, 0)) (A (0, 1)) := by
  rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix (Basis.finTwoProd ℝ), Matrix.det_fin_two]
  simp [det2, LinearMap.toMatrix_apply, Basis.coe_finTwoProd_repr]
  ring

private lemma linear_coords (A : Plane →L[ℝ] ℝ) (x : Plane) :
    A x = x.1 * A (1, 0) + x.2 * A (0, 1) := by
  have hx : x.1 • ((1, 0) : Plane) + x.2 • ((0, 1) : Plane) = x := by ext <;> simp
  conv_lhs => rw [← hx]
  rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]

private lemma qstar_mem_nhds {Ψ : Scalar} {L : ℝ} {U_open : Set Plane} {e : Plane}
    (chart : TransverseChart Ψ L U_open e) {q : Plane} (hq : q ∈ chart.Q_star) :
    chart.Q_star ∈ 𝓝 q := by
  rw [chart.hQ_star_eq, chart.hI_star_eq] at hq ⊢
  exact (isOpen_Ioo.prod isOpen_Ioo).mem_nhds hq

private lemma geom_I0_mem_nhds {Ψ : Scalar} {L : ℝ} {U_open : Set Plane} {e : Plane}
    (geom : LocalStationaryCurve Ψ L U_open e) {s : ℝ} (hs : s ∈ geom.I₀) :
    geom.I₀ ∈ 𝓝 s := by
  rw [geom.hI₀_eq] at hs ⊢
  exact isOpen_Ioo.mem_nhds hs

private lemma first_comp_eq (X : Plane → Plane) (u : Scalar) (p : Plane)
    (hX : DifferentiableAt ℝ X p) (hu : DifferentiableAt ℝ u (X p)) :
    first (u ∘ X) p =
      (fderiv ℝ X p (1, 0)).1 * first u (X p) + (fderiv ℝ X p (1, 0)).2 * second u (X p) := by
  unfold first second
  rw [fderiv_comp p hu hX, ContinuousLinearMap.comp_apply]
  exact linear_coords (fderiv ℝ u (X p)) (fderiv ℝ X p (1, 0))

private lemma second_comp_eq (X : Plane → Plane) (u : Scalar) (p : Plane)
    (hX : DifferentiableAt ℝ X p) (hu : DifferentiableAt ℝ u (X p)) :
    second (u ∘ X) p =
      (fderiv ℝ X p (0, 1)).1 * first u (X p) + (fderiv ℝ X p (0, 1)).2 * second u (X p) := by
  unfold first second
  rw [fderiv_comp p hu hX, ContinuousLinearMap.comp_apply]
  exact linear_coords (fderiv ℝ u (X p)) (fderiv ℝ X p (0, 1))

/-- `L_y (u ∘ X) = J * ∂_y u(X)` for arbitrary smooth chart `X` (without `J = 1`). -/
lemma pullFirst_comp_det (X : Plane → Plane) (u : Scalar) (p : Plane)
    (hX : DifferentiableAt ℝ X p) (hu : DifferentiableAt ℝ u (X p)) :
    pullFirst X (u ∘ X) p = (fderiv ℝ X p).det * first u (X p) := by
  unfold pullFirst
  rw [first_comp_eq X u p hX hu, second_comp_eq X u p hX hu, det2_eq_fderiv_det]
  unfold det2
  ring

/-- `L_z (u ∘ X) = J * ∂_z u(X)` for arbitrary smooth chart `X` (without `J = 1`). -/
lemma pullSecond_comp_det (X : Plane → Plane) (u : Scalar) (p : Plane)
    (hX : DifferentiableAt ℝ X p) (hu : DifferentiableAt ℝ u (X p)) :
    pullSecond X (u ∘ X) p = (fderiv ℝ X p).det * second u (X p) := by
  unfold pullSecond
  rw [first_comp_eq X u p hX hu, second_comp_eq X u p hX hu, det2_eq_fderiv_det]
  unfold det2
  ring

/-- Pullback of divergence and weighted curl under general smooth chart `X`. -/
lemma chartDivergence_comp_det (X : Plane → Plane) (u v : Scalar) (p : Plane)
    (hX : DifferentiableAt ℝ X p) (hu : DifferentiableAt ℝ u (X p))
    (hv : DifferentiableAt ℝ v (X p)) :
    chartDivergence X (u ∘ X) (v ∘ X) p =
      (fderiv ℝ X p).det * divergencePart u v (X p) := by
  unfold chartDivergence divergencePart
  rw [pullFirst_comp_det X u p hX hu, pullSecond_comp_det X v p hX hv]
  ring

lemma chartCurl_comp_det (X : Plane → Plane) (u v : Scalar) (p : Plane)
    (hX : DifferentiableAt ℝ X p) (hu : DifferentiableAt ℝ u (X p))
    (hv : DifferentiableAt ℝ v (X p)) :
    chartCurl X (u ∘ X) (v ∘ X) p =
      (fderiv ℝ X p).det * curlPart u v (X p) := by
  unfold chartCurl curlPart
  rw [pullSecond_comp_det X u p hX hu, pullFirst_comp_det X v p hX hv]
  ring

lemma chartOperatorSquares_comp_det (X : Plane → Plane) (u v : Scalar) (p : Plane)
    (hX : DifferentiableAt ℝ X p) (hu : DifferentiableAt ℝ u (X p))
    (hv : DifferentiableAt ℝ v (X p)) :
    chartOperatorSquares X (u ∘ X) (v ∘ X) p =
      (fderiv ℝ X p).det ^ 2 * operatorSquares u v (X p) := by
  unfold chartOperatorSquares operatorSquares
  rw [chartDivergence_comp_det X u v p hX hu hv, chartCurl_comp_det X u v p hX hu hv]
  ring

private lemma physical_equations_on_area_interior_at {U Ω Ψ : Scalar} {L : ℝ}
    (hEq : CriticalEquationsOn U Ω Ψ {p | 0 < p.1 ∧ radiusSquared p < L ^ 2})
    {p : Plane} (hp : p ∈ areaHalfDiskInterior L) :
    (physicalTransport Ψ U (physical p) +
        (1 - 2 * second Ψ (physical p)) * U (physical p) = 0) ∧
      (physicalTransport Ψ Ω (physical p) + (3 / 2 : ℝ) * Ω (physical p) =
        second (fun q => U q ^ 2) (physical p)) ∧
      (-axisymmetricLaplacian Ψ (physical p) = Ω (physical p)) := by
  have hPhys : (physical p).1 > 0 ∧ radiusSquared (physical p) < L ^ 2 := by
    refine ⟨radius_pos hp.1, ?_⟩
    unfold radiusSquared physical
    rw [radius_sq hp.1]
    exact hp.2
  exact hEq _ hPhys

/-- `eq:div-pullback`: `chartDivergence X P^y P^z = (3/2) * J` on `Q₁`. -/
lemma chart_div_pullback {U Ψ : Scalar} {L : ℝ} {E : EulerCap U Ψ L} {e : Plane}
    (hΨ : SmoothAxisRegular Ψ) (cc : ConfinementChart U Ψ L E e)
    {p : Plane} (hp : p ∈ cc.Q₁) :
    let X := cc.chart.X
    let P := physicalAreaDrift Ψ ∘ X
    chartDivergence X (fun q => (P q).1) (fun q => (P q).2) p = (3 / 2 : ℝ) * cc.chart.J p := by
  dsimp only
  have hpQ : p ∈ cc.chart.Q_star := cc.hQ₁_sub hp
  have hXpD : cc.chart.X p ∈ areaHalfDiskInterior L :=
    (cc.chart.geom.hU_q_sub (cc.chart.U_X_sub (cc.chart.hU_X_eq ▸ ⟨p, hpQ, rfl⟩))).2
  have hX_diff : DifferentiableAt ℝ cc.chart.X p :=
    (cc.chart.X_smooth.contDiffAt (qstar_mem_nhds cc.chart hpQ)).differentiableAt (by simp)
  have hG_cd : ContDiffAt ℝ (∞ : WithTop ℕ∞) (physicalAreaDrift Ψ) (cc.chart.X p) :=
    physicalAreaDrift_contDiffAt hXpD.1 hΨ.1.contDiffAt
  have hd₁ : DifferentiableAt ℝ (drift₁ Ψ) (cc.chart.X p) := by
    change DifferentiableAt ℝ (Prod.fst ∘ physicalAreaDrift Ψ) (cc.chart.X p)
    exact differentiableAt_fst.comp (cc.chart.X p) (hG_cd.differentiableAt (by simp))
  have hd₂ : DifferentiableAt ℝ (drift₂ Ψ) (cc.chart.X p) := by
    change DifferentiableAt ℝ (Prod.snd ∘ physicalAreaDrift Ψ) (cc.chart.X p)
    exact differentiableAt_snd.comp (cc.chart.X p) (hG_cd.differentiableAt (by simp))
  have hJ_val : (fderiv ℝ cc.chart.X p).det = cc.chart.J p := by
    rw [det2_eq_fderiv_det, ← congrFun cc.chart.hJ_eq p]
  change chartDivergence cc.chart.X (drift₁ Ψ ∘ cc.chart.X) (drift₂ Ψ ∘ cc.chart.X) p = _
  rw [chartDivergence_comp_det cc.chart.X (drift₁ Ψ) (drift₂ Ψ) p hX_diff hd₁ hd₂, hJ_val]
  change cc.chart.J p * (first (drift₁ Ψ) (cc.chart.X p) + second (drift₂ Ψ) (cc.chart.X p)) = _
  rw [area_divergence hXpD.1 (hΨ.1.contDiffAt.of_le (by decide))]
  ring

private lemma linear_surjective_of_det_pos {A : Plane →L[ℝ] Plane} (hdet : 0 < A.det) :
    Function.Surjective A := by
  have hUnit : IsUnit A.toLinearMap.det := isUnit_iff_ne_zero.mpr hdet.ne'
  let e : Plane ≃L[ℝ] Plane := (LinearMap.equivOfIsUnitDet hUnit).toContinuousLinearEquiv
  have hE : (e : Plane →L[ℝ] Plane) = A := by
    apply ContinuousLinearMap.ext; intro x
    exact LinearMap.equivOfIsUnitDet_apply hUnit x
  rw [← hE]
  exact e.surjective

/-- Helper for `eq:J-equals-one`: differentiating `(3/2) * J = L_y(P^y) + L_z(P^z)` when
`P(b, s') = ((3/2) * b) • ∂_b X(b, s')` yields `b * ∂_b J(b, s) = 0`, hence `J(b, s) = 1`. -/
private lemma jacobian_eq_one_on_fiber {U Ψ : Scalar} {L : ℝ} {E : EulerCap U Ψ L} {e : Plane}
    (hΨ : SmoothAxisRegular Ψ) (cc : ConfinementChart U Ψ L E e)
    {s : ℝ} (hs : s ∈ cc.I) (_hS_nhds : Ioo (s - (0 : ℝ)) s ⊆ cc.I → True)
    {δ : ℝ} (hδ : 0 < δ) (hSub_S : Ioo (s - δ) (s + δ) ⊆ cc.chart.geom.S ∩ cc.I)
    {b : ℝ} (hb : b ∈ Ioo (-cc.b₁) cc.b₁) :
    cc.chart.J (b, s) = 1 := by
  have hOpen_strip : IsOpen (Ioo (-cc.b₁) cc.b₁ ×ˢ Ioo (s - δ) (s + δ)) :=
    isOpen_Ioo.prod isOpen_Ioo
  have hStrip_sub_Q : Ioo (-cc.b₁) cc.b₁ ×ˢ Ioo (s - δ) (s + δ) ⊆ cc.chart.Q_star := by
    intro q hq
    have h2 : q.2 ∈ cc.I := (hSub_S hq.2).2
    rw [cc.hI_eq] at h2
    exact cc.hQ₁_sub (by rw [cc.hQ₁_eq, cc.hI_eq]; exact ⟨hq.1, h2⟩)
  have hX_cd : ∀ q ∈ Ioo (-cc.b₁) cc.b₁ ×ˢ Ioo (s - δ) (s + δ),
      ContDiffAt ℝ (∞ : WithTop ℕ∞) cc.chart.X q := fun q hq =>
    cc.chart.X_smooth.contDiffAt (qstar_mem_nhds cc.chart (hStrip_sub_Q hq))
  let y_fn : Scalar := fun q => (cc.chart.X q).1
  let z_fn : Scalar := fun q => (cc.chart.X q).2
  have hy_cd : ∀ q ∈ Ioo (-cc.b₁) cc.b₁ ×ˢ Ioo (s - δ) (s + δ), ContDiffAt ℝ 3 y_fn q :=
    fun q hq => (contDiffAt_fst.comp q (hX_cd q hq)).of_le (WithTop.coe_le_coe.mpr le_top)
  have hz_cd : ∀ q ∈ Ioo (-cc.b₁) cc.b₁ ×ˢ Ioo (s - δ) (s + δ), ContDiffAt ℝ 3 z_fn q :=
    fun q hq => (contDiffAt_snd.comp q (hX_cd q hq)).of_le (WithTop.coe_le_coe.mpr le_top)
  have hCol1 (q : Plane) (hq : q ∈ Ioo (-cc.b₁) cc.b₁ ×ˢ Ioo (s - δ) (s + δ)) :
      fderiv ℝ cc.chart.X q (1, 0) = (first y_fn q, first z_fn q) := by
    have hd := (hX_cd q hq).differentiableAt (by simp)
    have h1 := (hasFDerivAt_fst.comp q hd.hasFDerivAt).fderiv
    have h2 := (hasFDerivAt_snd.comp q hd.hasFDerivAt).fderiv
    ext
    · exact (congrArg (fun L : Plane →L[ℝ] ℝ => L (1, 0)) h1).symm
    · exact (congrArg (fun L : Plane →L[ℝ] ℝ => L (1, 0)) h2).symm
  have hCol2 (q : Plane) (hq : q ∈ Ioo (-cc.b₁) cc.b₁ ×ˢ Ioo (s - δ) (s + δ)) :
      fderiv ℝ cc.chart.X q (0, 1) = (second y_fn q, second z_fn q) := by
    have hd := (hX_cd q hq).differentiableAt (by simp)
    have h1 := (hasFDerivAt_fst.comp q hd.hasFDerivAt).fderiv
    have h2 := (hasFDerivAt_snd.comp q hd.hasFDerivAt).fderiv
    ext
    · exact (congrArg (fun L : Plane →L[ℝ] ℝ => L (0, 1)) h1).symm
    · exact (congrArg (fun L : Plane →L[ℝ] ℝ => L (0, 1)) h2).symm
  have hJEq : ∀ q ∈ Ioo (-cc.b₁) cc.b₁ ×ˢ Ioo (s - δ) (s + δ),
      cc.chart.J q = first y_fn q * second z_fn q - second y_fn q * first z_fn q := by
    intro q hq
    rw [congrFun cc.chart.hJ_eq q, hCol1 q hq, hCol2 q hq]
    simp [det2]; ring
  have hPEq : EqOn (fun q => physicalAreaDrift Ψ (cc.chart.X q))
      (fun q => (((3 / 2 : ℝ) * q.1) * first y_fn q, ((3 / 2 : ℝ) * q.1) * first z_fn q))
      (Ioo (-cc.b₁) cc.b₁ ×ˢ Ioo (s - δ) (s + δ)) := by
    intro q hq
    have hqS : q.2 ∈ cc.chart.geom.S ∩ cc.chart.I_star :=
      ⟨(hSub_S hq.2).1, cc.hI_sub (hSub_S hq.2).2⟩
    have hqb : q.1 ∈ Ioo (-cc.chart.b_star) cc.chart.b_star :=
      ⟨by linarith [hq.1.1, cc.hb₁_lt], by linarith [hq.1.2, cc.hb₁_lt]⟩
    have hFib := cc.chart.stationary_fiber q.2 hqS q.1 hqb
    have hLine : deriv (fun τ => cc.chart.X (τ, q.2)) q.1 = fderiv ℝ cc.chart.X q (1, 0) := by
      have hX_d := (hX_cd q hq).differentiableAt (by simp)
      have hL : HasDerivAt (fun τ => (τ, q.2)) (1, 0) q.1 :=
        (hasDerivAt_id q.1).prodMk (hasDerivAt_const q.1 q.2)
      exact (hX_d.hasFDerivAt.comp_hasDerivAt q.1 hL).deriv
    change physicalAreaDrift Ψ (cc.chart.X (q.1, q.2)) = _
    rw [hFib, hLine, hCol1 q hq]
    ext <;> simp [Prod.smul_def, smul_eq_mul]
  have hbJ_zero : ∀ b' ∈ Ioo (-cc.b₁) cc.b₁,
      b' * deriv (fun τ => cc.chart.J (τ, s)) b' = 0 := by
    intro b' hb'
    have hq : (b', s) ∈ Ioo (-cc.b₁) cc.b₁ ×ˢ Ioo (s - δ) (s + δ) :=
      ⟨hb', ⟨by linarith, by linarith⟩⟩
    have hq_nhds := hOpen_strip.mem_nhds hq
    have hqQ₁ : (b', s) ∈ cc.Q₁ := by rw [cc.hQ₁_eq]; exact ⟨hb', hs⟩
    have hDiv := chart_div_pullback hΨ cc hqQ₁
    have hPF1 : (fun q => (physicalAreaDrift Ψ (cc.chart.X q)).1) =ᶠ[𝓝 (b', s)]
        (fun q => (3 / 2 : ℝ) * q.1 * first y_fn q) :=
      eventuallyEq_of_mem hq_nhds fun q hq => congrArg Prod.fst (hPEq hq)
    have hPF2 : (fun q => (physicalAreaDrift Ψ (cc.chart.X q)).2) =ᶠ[𝓝 (b', s)]
        (fun q => (3 / 2 : ℝ) * q.1 * first z_fn q) :=
      eventuallyEq_of_mem hq_nhds fun q hq => congrArg Prod.snd (hPEq hq)
    have hy₃ := hy_cd (b', s) hq
    have hz₃ := hz_cd (b', s) hq
    have hPull1 : pullFirst cc.chart.X (fun q => (physicalAreaDrift Ψ (cc.chart.X q)).1) (b', s) =
        pullFirst cc.chart.X (fun q => (3 / 2 : ℝ) * q.1 * first y_fn q) (b', s) := by
      unfold pullFirst first second
      rw [hPF1.fderiv_eq]; rfl
    have hPull2 : pullSecond cc.chart.X (fun q => (physicalAreaDrift Ψ (cc.chart.X q)).2) (b', s) =
        pullSecond cc.chart.X (fun q => (3 / 2 : ℝ) * q.1 * first z_fn q) (b', s) := by
      unfold pullSecond first second
      rw [hPF2.fderiv_eq]; rfl
    have hy1D := (hy₃.fderiv_right (by norm_num : (2 : WithTop ℕ∞) + 1 ≤ 3)).clm_apply
      (contDiffAt_const (c := (1 : ℝ) |> fun _ => ((1, 0) : Plane)))
    have hz1D := (hz₃.fderiv_right (by norm_num : (2 : WithTop ℕ∞) + 1 ≤ 3)).clm_apply
      (contDiffAt_const (c := ((1, 0) : Plane)))
    change ContDiffAt ℝ 2 (first y_fn) (b', s) at hy1D
    change ContDiffAt ℝ 2 (first z_fn) (b', s) at hz1D
    have hy2D := (hy₃.fderiv_right (by norm_num : (2 : WithTop ℕ∞) + 1 ≤ 3)).clm_apply
      (contDiffAt_const (c := ((0, 1) : Plane)))
    have hz2D := (hz₃.fderiv_right (by norm_num : (2 : WithTop ℕ∞) + 1 ≤ 3)).clm_apply
      (contDiffAt_const (c := ((0, 1) : Plane)))
    change ContDiffAt ℝ 2 (second y_fn) (b', s) at hy2D
    change ContDiffAt ℝ 2 (second z_fn) (b', s) at hz2D
    have hDer1 : first (fun q => (3 / 2 : ℝ) * q.1 * first y_fn q) (b', s) =
        (3 / 2 : ℝ) * first y_fn (b', s) + (3 / 2 : ℝ) * b' * first (first y_fn) (b', s) := by
      have d1 := ((hasDerivAt_id b').const_mul (3 / 2 : ℝ)).mul
        (hasDerivAt_first (hy1D.differentiableAt (by norm_num)))
      have d0 : DifferentiableAt ℝ (fun q : Plane => (3 / 2 : ℝ) * q.1 * first y_fn q) (b', s) :=
        ((differentiableAt_const (3 / 2 : ℝ)).mul differentiableAt_fst).mul (hy1D.differentiableAt (by norm_num))
      rw [(hasDerivAt_first d0).unique d1]
      simp [id_eq]
    have hDer2 : second (fun q => (3 / 2 : ℝ) * q.1 * first y_fn q) (b', s) =
        (3 / 2 : ℝ) * b' * second (first y_fn) (b', s) := by
      have d1 := ((hasDerivAt_const s b').const_mul (3 / 2 : ℝ)).mul
        (hasDerivAt_second (hy1D.differentiableAt (by norm_num)))
      have d0 : DifferentiableAt ℝ (fun q : Plane => (3 / 2 : ℝ) * q.1 * first y_fn q) (b', s) :=
        ((differentiableAt_const (3 / 2 : ℝ)).mul differentiableAt_fst).mul (hy1D.differentiableAt (by norm_num))
      rw [(hasDerivAt_second d0).unique d1]
      simp
    have hDer3 : first (fun q => (3 / 2 : ℝ) * q.1 * first z_fn q) (b', s) =
        (3 / 2 : ℝ) * first z_fn (b', s) + (3 / 2 : ℝ) * b' * first (first z_fn) (b', s) := by
      have d1 := ((hasDerivAt_id b').const_mul (3 / 2 : ℝ)).mul
        (hasDerivAt_first (hz1D.differentiableAt (by norm_num)))
      have d0 : DifferentiableAt ℝ (fun q : Plane => (3 / 2 : ℝ) * q.1 * first z_fn q) (b', s) :=
        ((differentiableAt_const (3 / 2 : ℝ)).mul differentiableAt_fst).mul (hz1D.differentiableAt (by norm_num))
      rw [(hasDerivAt_first d0).unique d1]
      simp [id_eq]
    have hDer4 : second (fun q => (3 / 2 : ℝ) * q.1 * first z_fn q) (b', s) =
        (3 / 2 : ℝ) * b' * second (first z_fn) (b', s) := by
      have d1 := ((hasDerivAt_const s b').const_mul (3 / 2 : ℝ)).mul
        (hasDerivAt_second (hz1D.differentiableAt (by norm_num)))
      have d0 : DifferentiableAt ℝ (fun q : Plane => (3 / 2 : ℝ) * q.1 * first z_fn q) (b', s) :=
        ((differentiableAt_const (3 / 2 : ℝ)).mul differentiableAt_fst).mul (hz1D.differentiableAt (by norm_num))
      rw [(hasDerivAt_second d0).unique d1]
      simp
    have hJ_eq_nhds : (fun τ => cc.chart.J (τ, s)) =ᶠ[𝓝 b']
        (fun τ => first y_fn (τ, s) * second z_fn (τ, s) -
          second y_fn (τ, s) * first z_fn (τ, s)) := by
      have hLine_mem : (fun τ => (τ, s)) ⁻¹' (Ioo (-cc.b₁) cc.b₁ ×ˢ Ioo (s - δ) (s + δ)) ∈ 𝓝 b' :=
        ((continuous_id.prodMk continuous_const).continuousAt).preimage_mem_nhds hq_nhds
      filter_upwards [hLine_mem] with τ hτ
      exact hJEq (τ, s) hτ
    have hJ_deriv : deriv (fun τ => cc.chart.J (τ, s)) b' =
        first (first y_fn) (b', s) * second z_fn (b', s) +
          first y_fn (b', s) * first (second z_fn) (b', s) -
        (first (second y_fn) (b', s) * first z_fn (b', s) +
          second y_fn (b', s) * first (first z_fn) (b', s)) := by
      rw [hJ_eq_nhds.deriv_eq]
      have hA := (hasDerivAt_first (hy1D.differentiableAt (by norm_num))).mul
        (hasDerivAt_first (hz2D.differentiableAt (by norm_num)))
      have hB := (hasDerivAt_first (hy2D.differentiableAt (by norm_num))).mul
        (hasDerivAt_first (hz1D.differentiableAt (by norm_num)))
      exact (hA.sub hB).deriv
    change pullFirst cc.chart.X (fun q => (physicalAreaDrift Ψ (cc.chart.X q)).1) (b', s) +
      pullSecond cc.chart.X (fun q => (physicalAreaDrift Ψ (cc.chart.X q)).2) (b', s) =
      (3 / 2 : ℝ) * cc.chart.J (b', s) at hDiv
    rw [hPull1, hPull2] at hDiv
    unfold pullFirst pullSecond at hDiv
    rw [hCol1 (b', s) hq, hCol2 (b', s) hq, hDer1, hDer2, hDer3, hDer4, hJEq (b', s) hq] at hDiv
    have hFS_y := first_second (hy₃.of_le (by norm_num))
    have hFS_z := first_second (hz₃.of_le (by norm_num))
    rw [hFS_y, hFS_z] at hJ_deriv
    dsimp only at hDiv
    rw [hJ_deriv]
    linarith [hDiv]
  have hJ_diff_b : ∀ b' ∈ Ioo (-cc.b₁) cc.b₁,
      DifferentiableAt ℝ (fun τ => cc.chart.J (τ, s)) b' := by
    intro b' hb'
    have hq : (b', s) ∈ Ioo (-cc.b₁) cc.b₁ ×ˢ Ioo (s - δ) (s + δ) :=
      ⟨hb', ⟨by linarith, by linarith⟩⟩
    have hy₃ := hy_cd (b', s) hq
    have hz₃ := hz_cd (b', s) hq
    have hy1D := (hy₃.fderiv_right (by norm_num : (2 : WithTop ℕ∞) + 1 ≤ 3)).clm_apply
      (contDiffAt_const (c := ((1, 0) : Plane)))
    have hz1D := (hz₃.fderiv_right (by norm_num : (2 : WithTop ℕ∞) + 1 ≤ 3)).clm_apply
      (contDiffAt_const (c := ((1, 0) : Plane)))
    have hy2D := (hy₃.fderiv_right (by norm_num : (2 : WithTop ℕ∞) + 1 ≤ 3)).clm_apply
      (contDiffAt_const (c := ((0, 1) : Plane)))
    have hz2D := (hz₃.fderiv_right (by norm_num : (2 : WithTop ℕ∞) + 1 ≤ 3)).clm_apply
      (contDiffAt_const (c := ((0, 1) : Plane)))
    have hJ_eq_nhds : (fun τ => cc.chart.J (τ, s)) =ᶠ[𝓝 b']
        (fun τ => first y_fn (τ, s) * second z_fn (τ, s) -
          second y_fn (τ, s) * first z_fn (τ, s)) := by
      have hLine_mem : (fun τ => (τ, s)) ⁻¹' (Ioo (-cc.b₁) cc.b₁ ×ˢ Ioo (s - δ) (s + δ)) ∈ 𝓝 b' :=
        ((continuous_id.prodMk continuous_const).continuousAt).preimage_mem_nhds
          (hOpen_strip.mem_nhds hq)
      filter_upwards [hLine_mem] with τ hτ
      exact hJEq (τ, s) hτ
    have hd : DifferentiableAt ℝ (fun τ => first y_fn (τ, s) * second z_fn (τ, s) -
        second y_fn (τ, s) * first z_fn (τ, s)) b' :=
      (((hasDerivAt_first (hy1D.differentiableAt (by norm_num))).mul
        (hasDerivAt_first (hz2D.differentiableAt (by norm_num)))).sub
        ((hasDerivAt_first (hy2D.differentiableAt (by norm_num))).mul
        (hasDerivAt_first (hz1D.differentiableAt (by norm_num))))).differentiableAt
    exact hd.congr_of_eventuallyEq hJ_eq_nhds
  have hJ_cont : ContinuousOn (fun τ => cc.chart.J (τ, s)) (Ioo (-cc.b₁) cc.b₁) := fun b' hb' =>
    (hJ_diff_b b' hb').continuousAt.continuousWithinAt
  have hDeriv_zero_ne : ∀ b' ∈ Ioo (-cc.b₁) cc.b₁, b' ≠ 0 →
      deriv (fun τ => cc.chart.J (τ, s)) b' = 0 := fun b' hb' hne =>
    mul_left_cancel₀ hne (by rw [hbJ_zero b' hb', mul_zero])
  have hJ0 : cc.chart.J (0, s) = 1 := cc.chart.J_init s (cc.hI_sub hs)
  rcases lt_trichotomy b 0 with hlt | rfl | hgt
  · have hConst : ∀ τ ∈ Ioo (-cc.b₁) 0, cc.chart.J (τ, s) = cc.chart.J (b, s) := by
      intro τ hτ
      exact (convex_Ioo (-cc.b₁) 0).is_const_of_fderivWithin_eq_zero
        (fun x hx => (hJ_diff_b x ⟨hx.1, hx.2.trans cc.hb₁⟩).differentiableWithinAt)
        (fun x hx => by
          have hx' : x ∈ Ioo (-cc.b₁) cc.b₁ := ⟨hx.1, hx.2.trans cc.hb₁⟩
          rw [fderivWithin_of_isOpen isOpen_Ioo hx, (hJ_diff_b x hx').hasDerivAt.hasFDerivAt.fderiv]
          ext; simp [hDeriv_zero_ne x hx' hx.2.ne])
        hτ ⟨hb.1, hlt⟩
    have hTend1 : Tendsto (fun τ => cc.chart.J (τ, s)) (𝓝[<] 0) (𝓝 (cc.chart.J (b, s))) :=
      tendsto_const_nhds.congr' (eventually_nhdsWithin_iff.mpr
        (Metric.mem_nhds_iff.mpr ⟨cc.b₁, cc.hb₁, fun x hx hneg =>
          (hConst x ⟨(abs_lt.mp (by simpa [Real.dist_eq] using hx)).1, hneg⟩).symm⟩))
    have hTend2 : Tendsto (fun τ => cc.chart.J (τ, s)) (𝓝[<] 0) (𝓝 (cc.chart.J (0, s))) :=
      (hJ_diff_b 0 ⟨neg_lt_zero.mpr cc.hb₁, cc.hb₁⟩).continuousAt.continuousWithinAt.tendsto
    exact (tendsto_nhds_unique hTend1 hTend2).trans hJ0
  · exact hJ0
  · have hConst : ∀ τ ∈ Ioo 0 cc.b₁, cc.chart.J (τ, s) = cc.chart.J (b, s) := by
      intro τ hτ
      exact (convex_Ioo 0 cc.b₁).is_const_of_fderivWithin_eq_zero
        (fun x hx => (hJ_diff_b x ⟨(neg_lt_zero.mpr cc.hb₁).trans hx.1, hx.2⟩).differentiableWithinAt)
        (fun x hx => by
          have hx' : x ∈ Ioo (-cc.b₁) cc.b₁ := ⟨(neg_lt_zero.mpr cc.hb₁).trans hx.1, hx.2⟩
          rw [fderivWithin_of_isOpen isOpen_Ioo hx, (hJ_diff_b x hx').hasDerivAt.hasFDerivAt.fderiv]
          ext; simp [hDeriv_zero_ne x hx' hx.1.ne'])
        hτ ⟨hgt, hb.2⟩
    have hTend1 : Tendsto (fun τ => cc.chart.J (τ, s)) (𝓝[>] 0) (𝓝 (cc.chart.J (b, s))) :=
      tendsto_const_nhds.congr' (eventually_nhdsWithin_iff.mpr
        (Metric.mem_nhds_iff.mpr ⟨cc.b₁, cc.hb₁, fun x hx hpos =>
          (hConst x ⟨hpos, (abs_lt.mp (by simpa [Real.dist_eq] using hx)).2⟩).symm⟩))
    have hTend2 : Tendsto (fun τ => cc.chart.J (τ, s)) (𝓝[>] 0) (𝓝 (cc.chart.J (0, s))) :=
      (hJ_diff_b 0 ⟨neg_lt_zero.mpr cc.hb₁, cc.hb₁⟩).continuousAt.continuousWithinAt.tendsto
    exact (tendsto_nhds_unique hTend1 hTend2).trans hJ0

/-- **Vorticity source formula (`eq:source`)** and **elliptic system (`eq:E`)** on `cc.Q₁`. -/
theorem appendixB1_elliptic_system {U Ω Ψ : Scalar} {L : ℝ} {E : EulerCap U Ψ L} {e : Plane}
    (hL : 0 < L) (hU : SmoothAxisRegular U) (hΩ : SmoothAxisRegular Ω) (hΨ : SmoothAxisRegular Ψ)
    (hEq : CriticalEquationsOn U Ω Ψ {p | 0 < p.1 ∧ radiusSquared p < L ^ 2})
    (hOut : StrictlyOutward Ψ L)
    (cc : ConfinementChart U Ψ L E e) :
    let X := cc.chart.X
    let P := physicalAreaDrift Ψ ∘ X
    let y : Scalar := fun q => (X q).1
    let c := vorticityCoeff U cc.chart.geom.q
    ∀ p ∈ cc.Q₁,
      (2 * y p * cc.chart.J p * area Ω (X p) =
        c p.2 * ∫ θ in (0 : ℝ)..1, dilationOp θ (first y) p) ∧
      (chartDivergence X (fun q => (P q).1) (fun q => (P q).2) p = (3 / 2 : ℝ) * cc.chart.J p) ∧
      (chartCurl X (fun q => (P q).1) (fun q => (P q).2) p =
        c p.2 * ∫ θ in (0 : ℝ)..1, dilationOp θ (first y) p) := by
  intro X P y c p hp
  have hQ₁_open : IsOpen cc.Q₁ := by
    rw [cc.hQ₁_eq, cc.hI_eq]; exact isOpen_Ioo.prod isOpen_Ioo
  have hI_open : IsOpen cc.I := by
    rw [cc.hI_eq]; exact isOpen_Ioo
  have hDiv : chartDivergence X (fun q => (P q).1) (fun q => (P q).2) p = (3 / 2 : ℝ) * cc.chart.J p :=
    chart_div_pullback hΨ cc hp
  have hCurl_eq : chartCurl X (fun q => (P q).1) (fun q => (P q).2) p =
      2 * y p * cc.chart.J p * area Ω (X p) := by
    have hpQ : p ∈ cc.chart.Q_star := cc.hQ₁_sub hp
    have hXpD : X p ∈ areaHalfDiskInterior L :=
      (cc.chart.geom.hU_q_sub (cc.chart.U_X_sub (cc.chart.hU_X_eq ▸ ⟨p, hpQ, rfl⟩))).2
    have hX_diff : DifferentiableAt ℝ X p :=
      (cc.chart.X_smooth.contDiffAt (qstar_mem_nhds cc.chart hpQ)).differentiableAt (by simp)
    have hG_cd : ContDiffAt ℝ (∞ : WithTop ℕ∞) (physicalAreaDrift Ψ) (X p) :=
      physicalAreaDrift_contDiffAt hXpD.1 hΨ.1.contDiffAt
    have hd₁ : DifferentiableAt ℝ (drift₁ Ψ) (X p) := by
      change DifferentiableAt ℝ (Prod.fst ∘ physicalAreaDrift Ψ) (X p)
      exact differentiableAt_fst.comp (X p) (hG_cd.differentiableAt (by simp))
    have hd₂ : DifferentiableAt ℝ (drift₂ Ψ) (X p) := by
      change DifferentiableAt ℝ (Prod.snd ∘ physicalAreaDrift Ψ) (X p)
      exact differentiableAt_snd.comp (X p) (hG_cd.differentiableAt (by simp))
    have hJ_val : (fderiv ℝ X p).det = cc.chart.J p := by
      rw [det2_eq_fderiv_det, ← congrFun cc.chart.hJ_eq p]
    change chartCurl X (drift₁ Ψ ∘ X) (drift₂ Ψ ∘ X) p = _
    rw [chartCurl_comp_det X (drift₁ Ψ) (drift₂ Ψ) p hX_diff hd₁ hd₂, hJ_val]
    have hPois := (physical_equations_on_area_interior_at hEq hXpD).2.2
    unfold curlPart
    rw [area_curl hXpD.1 (hΨ.1.of_le (by decide)) hPois]
    ring
  have hSource : 2 * y p * cc.chart.J p * area Ω (X p) =
      c p.2 * ∫ θ in (0 : ℝ)..1, dilationOp θ (first y) p := by
    have hFTC (q : Plane) (hq : q ∈ cc.Q₁) :
        y q - y (0, q.2) = q.1 * ∫ θ in (0 : ℝ)..1, dilationOp θ (first y) q := by
      have hLine : ∀ θ ∈ uIcc (0 : ℝ) 1,
          HasDerivAt (fun t => y (t * q.1, q.2)) (q.1 * dilationOp θ (first y) q) θ := by
        intro θ hθ
        rw [uIcc_of_le zero_le_one] at hθ
        have hq_b : θ * q.1 ∈ Ioo (-cc.b₁) cc.b₁ := by
          have hbq : |q.1| < cc.b₁ := abs_lt.mpr (by rw [cc.hQ₁_eq] at hq; exact hq.1)
          have hmul : |θ * q.1| < cc.b₁ := by
            rw [abs_mul, abs_of_nonneg hθ.1]
            exact (mul_le_of_le_one_left (abs_nonneg _) hθ.2).trans_lt hbq
          exact abs_lt.mp hmul
        have hMem : (θ * q.1, q.2) ∈ cc.Q₁ := by
          rw [cc.hQ₁_eq] at hq ⊢; exact ⟨hq_b, hq.2⟩
        have hXd := (cc.chart.X_smooth.contDiffAt
          (qstar_mem_nhds cc.chart (cc.hQ₁_sub hMem))).differentiableAt (by simp)
        have hy_d : DifferentiableAt ℝ y (θ * q.1, q.2) :=
          differentiableAt_fst.comp _ hXd
        have hLin : HasDerivAt (fun t => (t * q.1, q.2)) (q.1 • ((1, 0) : Plane)) θ := by
          have h1 : HasDerivAt (fun t => t * q.1) q.1 θ := by
            simpa using (hasDerivAt_id θ).mul_const q.1
          convert h1.prodMk (hasDerivAt_const θ q.2) using 1
          ext <;> simp [Prod.smul_def]
        have hC := hy_d.hasFDerivAt.comp_hasDerivAt θ hLin
        exact hC.congr_deriv (by rw [map_smul, smul_eq_mul]; rfl)
      have hCont : ContinuousOn (fun θ => q.1 * dilationOp θ (first y) q) (uIcc 0 1) := by
        rw [uIcc_of_le zero_le_one]
        intro θ hθ
        have hq_b : θ * q.1 ∈ Ioo (-cc.b₁) cc.b₁ := by
          have hbq : |q.1| < cc.b₁ := abs_lt.mpr (by rw [cc.hQ₁_eq] at hq; exact hq.1)
          have hmul : |θ * q.1| < cc.b₁ := by
            rw [abs_mul, abs_of_nonneg hθ.1]
            exact (mul_le_of_le_one_left (abs_nonneg _) hθ.2).trans_lt hbq
          exact abs_lt.mp hmul
        have hMem : (θ * q.1, q.2) ∈ cc.Q₁ := by
          rw [cc.hQ₁_eq] at hq ⊢; exact ⟨hq_b, hq.2⟩
        have hX_cd : ContDiffAt ℝ 2 X (θ * q.1, q.2) :=
          (cc.chart.X_smooth.contDiffAt (qstar_mem_nhds cc.chart (cc.hQ₁_sub hMem))).of_le
            (WithTop.coe_le_coe.mpr le_top)
        have hy_1 : ContDiffAt ℝ 1 (first y) (θ * q.1, q.2) :=
          ((contDiffAt_fst.comp _ hX_cd).fderiv_right (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).clm_apply
            contDiffAt_const
        have hMap : ContinuousAt (fun t : ℝ => (t * q.1, q.2)) θ :=
          (continuous_id.mul continuous_const).prodMk continuous_const |>.continuousAt
        exact (continuousAt_const.mul (ContinuousAt.comp (g := first y) (f := fun t : ℝ => (t * q.1, q.2))
          hy_1.continuousAt hMap)).continuousWithinAt
      have hInt := intervalIntegral.integral_eq_sub_of_hasDerivAt hLine hCont.intervalIntegrable
      simp only [one_mul, zero_mul] at hInt
      rw [intervalIntegral.integral_const_mul] at hInt
      exact hInt.symm
    have hF_smooth : ContDiffOn ℝ (∞ : WithTop ℕ∞) cc.F_theta cc.I := by
      intro s' hs'
      have hqI₀ : s' ∈ cc.chart.geom.I₀ := cc.chart.hI_star_sub (cc.hI_sub hs')
      have hqD : cc.chart.geom.q s' ∈ areaHalfDiskInterior L :=
        (cc.chart.geom.hU_q_sub (cc.chart.geom.q_mem s' hqI₀)).2
      have hq_cd : ContDiffAt ℝ (∞ : WithTop ℕ∞) cc.chart.geom.q s' :=
        cc.chart.geom.q_smooth.contDiffAt (geom_I0_mem_nhds cc.chart.geom hqI₀)
      have hΘ_cd : ContDiffAt ℝ (∞ : WithTop ℕ∞) (angularMomentumSq U) (cc.chart.geom.q s') :=
        angularMomentumSq_contDiffAt_off_axis hqD.1 hU.1.contDiffAt
      rw [cc.hF_eq]
      exact (hΘ_cd.comp s' hq_cd).contDiffWithinAt
    by_cases hFs : deriv cc.F_theta p.2 = 0
    · have hXpQ₁ : p ∈ cc.Q₁ := hp
      have hXpD : X p ∈ areaHalfDiskInterior L :=
        (cc.chart.geom.hU_q_sub (cc.chart.U_X_sub (cc.chart.hU_X_eq ▸ ⟨p, cc.hQ₁_sub hp, rfl⟩))).2
      have hX_diff : DifferentiableAt ℝ X p :=
        (cc.chart.X_smooth.contDiffAt (qstar_mem_nhds cc.chart (cc.hQ₁_sub hp))).differentiableAt (by simp)
      have hΘ_diff : DifferentiableAt ℝ (angularMomentumSq U) (X p) :=
        (angularMomentumSq_contDiffAt_off_axis hXpD.1 hU.1.contDiffAt).differentiableAt (by simp)
      have hLoc : (angularMomentumSq U ∘ X) =ᶠ[𝓝 p] (fun q => cc.F_theta q.2) :=
        Filter.mem_of_superset (hQ₁_open.mem_nhds hp) fun q hq => cc.theta_eq_F q hq
      have hfderiv_zero : fderiv ℝ (fun q => cc.F_theta q.2) p = 0 := by
        have hF_diff : DifferentiableAt ℝ cc.F_theta p.2 :=
          (hF_smooth.contDiffAt (hI_open.mem_nhds (by rw [cc.hQ₁_eq] at hp; exact hp.2))).differentiableAt
            (by simp)
        have hC := hF_diff.hasFDerivAt.comp p hasFDerivAt_snd
        rw [show (fun q : Plane => cc.F_theta q.2) = cc.F_theta ∘ Prod.snd from rfl, hC.fderiv]
        apply ContinuousLinearMap.ext; intro v
        simp [hFs]
      have hComp_zero : (fderiv ℝ (angularMomentumSq U) (X p)).comp (fderiv ℝ X p) = 0 := by
        rw [← fderiv_comp p hΘ_diff hX_diff, hLoc.fderiv_eq, hfderiv_zero]
      have hDet_pos : 0 < (fderiv ℝ X p).det := by
        rw [det2_eq_fderiv_det]
        change 0 < det2 (fderiv ℝ cc.chart.X p (1, 0)) (fderiv ℝ cc.chart.X p (0, 1))
        rw [← congrFun cc.chart.hJ_eq p]
        exact cc.chart.J_pos p (cc.hQ₁_sub hp)
      have hCrit : fderiv ℝ (angularMomentumSq U) (X p) = 0 := by
        apply ContinuousLinearMap.ext; intro v
        obtain ⟨w, rfl⟩ := linear_surjective_of_det_pos hDet_pos v
        simpa using ContinuousLinearMap.ext_iff.mp hComp_zero w
      have hVac := lemma7_vorticity_on_critical_set hL hU hΩ hΨ hEq hOut hXpD hCrit
      have hc0 : c p.2 = 0 := by
        dsimp [c, vorticityCoeff]
        have hF_eq' : (fun t => angularMomentumSq U (cc.chart.geom.q t)) = cc.F_theta :=
          cc.hF_eq.symm
        rw [hF_eq', hFs, zero_div]
      rw [hVac, hc0, mul_zero, zero_mul]
    · have hpI : p.2 ∈ cc.I := by rw [cc.hQ₁_eq] at hp; exact hp.2
      have hpb : p.1 ∈ Ioo (-cc.b₁) cc.b₁ := by rw [cc.hQ₁_eq] at hp; exact hp.1
      have hF1 : ContDiffOn ℝ 1 cc.F_theta cc.I :=
        hF_smooth.of_le (WithTop.coe_le_coe.mpr le_top)
      have hDF_cont : ContinuousOn (deriv cc.F_theta) cc.I :=
        (hF1.deriv_of_isOpen hI_open (by norm_num : (0 : WithTop ℕ∞) + 1 ≤ 1)).continuousOn
      have hDF_ne_nhds : (deriv cc.F_theta) ⁻¹' {0}ᶜ ∈ 𝓝 p.2 :=
        (hDF_cont.continuousAt (hI_open.mem_nhds hpI)).preimage_mem_nhds
          (isClosed_singleton.isOpen_compl.mem_nhds hFs)
      rcases Metric.mem_nhds_iff.mp (Filter.inter_mem hDF_ne_nhds (hI_open.mem_nhds hpI)) with
        ⟨δ, hδ, hδ_sub⟩
      have hSub_S : Ioo (p.2 - δ) (p.2 + δ) ⊆ cc.chart.geom.S ∩ cc.I := by
        intro s' hs'
        have hs'_ball : s' ∈ ball p.2 δ := by
          rw [mem_ball, Real.dist_eq, abs_lt]; exact ⟨by linarith [hs'.1], by linarith [hs'.2]⟩
        have hs'_mem := hδ_sub hs'_ball
        refine ⟨?_, hs'_mem.2⟩
        by_contra hs'_notS
        exact hs'_mem.1 (cc.F_deriv_zero_off_S s' ⟨hs'_mem.2, hs'_notS⟩)
      have hJ_one_on_fiber : ∀ b' ∈ Ioo (-cc.b₁) cc.b₁, cc.chart.J (b', p.2) = 1 :=
        fun b' hb' => jacobian_eq_one_on_fiber hΨ cc hpI (fun _ => trivial) hδ hSub_S hb'
      let ω_line : ℝ → ℝ := fun τ => area Ω (X (τ, p.2))
      let y_line : ℝ → ℝ := fun τ => (X (τ, p.2)).1
      let lhs_fn : ℝ → ℝ := fun τ => (3 / 2 : ℝ) * τ * ω_line τ
      let rhs_fn : ℝ → ℝ := fun τ => (deriv cc.F_theta p.2 / 4) * ((y_line 0)⁻¹ - (y_line τ)⁻¹)
      have hDeriv_eq : ∀ τ ∈ Ioo (-cc.b₁) cc.b₁,
          HasDerivAt lhs_fn (deriv cc.F_theta p.2 * (first y (τ, p.2)) / (4 * y_line τ ^ 2)) τ ∧
          HasDerivAt rhs_fn (deriv cc.F_theta p.2 * (first y (τ, p.2)) / (4 * y_line τ ^ 2)) τ := by
        intro τ hτ
        have hq : (τ, p.2) ∈ cc.Q₁ := by rw [cc.hQ₁_eq]; exact ⟨hτ, hpI⟩
        have hqQ : (τ, p.2) ∈ cc.chart.Q_star := cc.hQ₁_sub hq
        have hXqD : X (τ, p.2) ∈ areaHalfDiskInterior L :=
          (cc.chart.geom.hU_q_sub (cc.chart.U_X_sub (cc.chart.hU_X_eq ▸ ⟨(τ, p.2), hqQ, rfl⟩))).2
        have hX_cd : ContDiffAt ℝ 2 X (τ, p.2) :=
          (cc.chart.X_smooth.contDiffAt (qstar_mem_nhds cc.chart hqQ)).of_le
            (WithTop.coe_le_coe.mpr le_top)
        have hL_d : HasDerivAt (fun t => (t, p.2)) (1, 0) τ :=
          (hasDerivAt_id τ).prodMk (hasDerivAt_const τ p.2)
        have hX_line_d : HasDerivAt (fun t => X (t, p.2)) (fderiv ℝ X (τ, p.2) (1, 0)) τ :=
          (hX_cd.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt τ hL_d
        have hΩ_diff : DifferentiableAt ℝ (area Ω) (X (τ, p.2)) :=
          (area_smooth hXqD.1 (hΩ.1.contDiffAt.of_le (by decide))).differentiableAt (by simp)
        have hω_d : HasDerivAt ω_line
            (fderiv ℝ (area Ω) (X (τ, p.2)) (fderiv ℝ X (τ, p.2) (1, 0))) τ :=
          hΩ_diff.hasFDerivAt.comp_hasDerivAt (f := fun t => X (t, p.2)) τ hX_line_d
        have hy_d : HasDerivAt y_line (first y (τ, p.2)) τ := by
          have h1 : first y (τ, p.2) = (fderiv ℝ X (τ, p.2) (1, 0)).1 := by
            have hc := congrArg (fun L : Plane →L[ℝ] ℝ => L (1, 0))
              (hasFDerivAt_fst.comp (τ, p.2) (hX_cd.differentiableAt (by norm_num)).hasFDerivAt).fderiv
            exact hc
          rw [h1]
          exact hasFDerivAt_fst.comp_hasDerivAt τ hX_line_d
        have hLHS_d : HasDerivAt lhs_fn
            ((3 / 2 : ℝ) * ω_line τ + (3 / 2 : ℝ) * τ *
              fderiv ℝ (area Ω) (X (τ, p.2)) (fderiv ℝ X (τ, p.2) (1, 0))) τ := by
          exact (((hasDerivAt_id τ).const_mul (3 / 2 : ℝ)).mul hω_d).congr_deriv (by simp only [id_eq]; ring)
        have hp_S : p.2 ∈ cc.chart.geom.S ∩ cc.chart.I_star :=
          ⟨(hSub_S ⟨by linarith, by linarith⟩).1, cc.hI_sub hpI⟩
        have hτ_b : τ ∈ Ioo (-cc.chart.b_star) cc.chart.b_star :=
          ⟨by linarith [hτ.1, cc.hb₁_lt], by linarith [hτ.2, cc.hb₁_lt]⟩
        have hFib := cc.chart.stationary_fiber p.2 hp_S τ hτ_b
        have hG_eq : physicalAreaDrift Ψ (X (τ, p.2)) =
            ((3 / 2 : ℝ) * τ) • fderiv ℝ X (τ, p.2) (1, 0) := by
          rw [hFib, hX_line_d.deriv]
        have hTrans : areaTransport Ψ (area Ω) (X (τ, p.2)) =
            ((3 / 2 : ℝ) * τ) * fderiv ℝ (area Ω) (X (τ, p.2)) (fderiv ℝ X (τ, p.2) (1, 0)) := by
          have hAT : areaTransport Ψ (area Ω) (X (τ, p.2)) =
              fderiv ℝ (area Ω) (X (τ, p.2)) (physicalAreaDrift Ψ (X (τ, p.2))) := by
            rw [AxisymmetricRadialLift.profile_fderiv_apply]
            simp [areaTransport, physicalAreaDrift, drift₁, drift₂]
            ring
          rw [hAT, hG_eq, map_smul, smul_eq_mul]
        have hVort := vorticity_in_area hXqD.1
          (hU.1.differentiable (by simp) _) (hΩ.1.differentiable (by simp) _)
          (hΨ.1.differentiable (by simp) _)
          (physical_equations_on_area_interior_at hEq hXqD).2.1
        have hΘ_diff : DifferentiableAt ℝ (angularMomentumSq U) (X (τ, p.2)) :=
          (angularMomentumSq_contDiffAt_off_axis hXqD.1 hU.1.contDiffAt).differentiableAt (by simp)
        have hPull2 := pullSecond_comp_det X (angularMomentumSq U) (τ, p.2)
          (hX_cd.differentiableAt (by norm_num)) hΘ_diff
        have hDet1 : (fderiv ℝ X (τ, p.2)).det = 1 := by
          rw [det2_eq_fderiv_det, ← congrFun cc.chart.hJ_eq (τ, p.2), hJ_one_on_fiber τ hτ]
        have hLoc : (angularMomentumSq U ∘ X) =ᶠ[𝓝 (τ, p.2)] (fun q => cc.F_theta q.2) :=
          Filter.mem_of_superset (hQ₁_open.mem_nhds hq) fun q' hq' => cc.theta_eq_F q' hq'
        have hF_diff : DifferentiableAt ℝ cc.F_theta p.2 :=
          (hF_smooth.contDiffAt (hI_open.mem_nhds hpI)).differentiableAt (by simp)
        have hF_at := (hF_diff.hasFDerivAt.comp (τ, p.2)
          (hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := (τ, p.2)))).fderiv
        change fderiv ℝ (fun q : Plane => cc.F_theta q.2) (τ, p.2) = _ at hF_at
        have hFirst_Θ : first (angularMomentumSq U ∘ X) (τ, p.2) = 0 := by
          unfold first
          rw [show fderiv ℝ (angularMomentumSq U ∘ X) (τ, p.2) =
            fderiv ℝ (fun q : Plane => cc.F_theta q.2) (τ, p.2) from hLoc.fderiv_eq, hF_at]
          simp
        have hSecond_Θ : second (angularMomentumSq U ∘ X) (τ, p.2) = deriv cc.F_theta p.2 := by
          unfold second
          rw [show fderiv ℝ (angularMomentumSq U ∘ X) (τ, p.2) =
            fderiv ℝ (fun q : Plane => cc.F_theta q.2) (τ, p.2) from hLoc.fderiv_eq, hF_at]
          simp
        have hSecond_phys : second (angularMomentumSq U) (X (τ, p.2)) =
            deriv cc.F_theta p.2 * first y (τ, p.2) := by
          rw [← one_mul (second _ _), ← hDet1, ← hPull2]
          unfold pullSecond
          rw [hFirst_Θ, hSecond_Θ]
          have h1 : first y (τ, p.2) = (fderiv ℝ X (τ, p.2) (1, 0)).1 := by
            have hf := ((hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := X (τ, p.2))).comp
              (τ, p.2) (hX_cd.differentiableAt (by norm_num)).hasFDerivAt).fderiv
            exact congrArg (fun L : Plane →L[ℝ] ℝ => L (1, 0)) hf
          change _ + ((fderiv ℝ X (τ, p.2)) (1, 0)).1 * deriv cc.F_theta p.2 = _
          rw [← h1]; ring
        rw [hSecond_phys] at hVort
        have hy_pos : 0 < y_line τ := hXqD.1
        have hRHS_d : HasDerivAt rhs_fn
            (deriv cc.F_theta p.2 * first y (τ, p.2) / (4 * y_line τ ^ 2)) τ := by
          have hinv := (hy_d.inv hy_pos.ne')
          have hsub := (hasDerivAt_const τ (y_line 0)⁻¹).sub hinv
          have hmul := hsub.const_mul (deriv cc.F_theta p.2 / 4)
          convert hmul using 1
          field_simp [hy_pos.ne']
          ring
        refine ⟨?_, hRHS_d⟩
        convert hLHS_d using 1
        rw [← hTrans]
        have hVort' : areaTransport Ψ (area Ω) (X (τ, p.2)) + (3 / 2 : ℝ) * ω_line τ =
            deriv cc.F_theta p.2 * first y (τ, p.2) / (4 * y_line τ ^ 2) := hVort
        linarith [hVort']
      have hConst_diff : ∀ τ ∈ Ioo (-cc.b₁) cc.b₁, lhs_fn τ = rhs_fn τ := by
        intro τ hτ
        have h0_eq : lhs_fn 0 = rhs_fn 0 := by simp [lhs_fn, rhs_fn]
        have hDiff_sub : ∀ t ∈ Ioo (-cc.b₁) cc.b₁, HasDerivAt (fun x => lhs_fn x - rhs_fn x) 0 t :=
          fun t ht => by
            convert (hDeriv_eq t ht).1.sub (hDeriv_eq t ht).2 using 1
            ring
        have h0_mem : (0 : ℝ) ∈ Ioo (-cc.b₁) cc.b₁ := ⟨neg_lt_zero.mpr cc.hb₁, cc.hb₁⟩
        have hEq := (convex_Ioo (-cc.b₁) cc.b₁).is_const_of_fderivWithin_eq_zero
          (fun x hx => (hDiff_sub x hx).differentiableAt.differentiableWithinAt)
          (fun x hx => by
            rw [fderivWithin_of_isOpen isOpen_Ioo hx, (hDiff_sub x hx).hasFDerivAt.fderiv]
            ext; simp)
          hτ h0_mem
        linarith
      have hOn_ne : ∀ b' ∈ Ioo (-cc.b₁) cc.b₁, b' ≠ 0 →
          2 * y (b', p.2) * cc.chart.J (b', p.2) * area Ω (X (b', p.2)) =
            c p.2 * ∫ θ in (0 : ℝ)..1, dilationOp θ (first y) (b', p.2) := by
        intro b' hb' hne
        have hq : (b', p.2) ∈ cc.Q₁ := by rw [cc.hQ₁_eq]; exact ⟨hb', hpI⟩
        have hqD : X (b', p.2) ∈ areaHalfDiskInterior L :=
          (cc.chart.geom.hU_q_sub (cc.chart.U_X_sub (cc.chart.hU_X_eq ▸ ⟨(b', p.2), cc.hQ₁_sub hq, rfl⟩))).2
        have h0Q₁ : (0, p.2) ∈ cc.Q₁ := by
          rw [cc.hQ₁_eq]; exact ⟨⟨neg_lt_zero.mpr cc.hb₁, cc.hb₁⟩, hpI⟩
        have h0D : X (0, p.2) ∈ areaHalfDiskInterior L :=
          (cc.chart.geom.hU_q_sub (cc.chart.U_X_sub (cc.chart.hU_X_eq ▸ ⟨(0, p.2),
            cc.hQ₁_sub h0Q₁, rfl⟩))).2
        have hyb_pos : (0 : ℝ) < y_line b' := hqD.1
        have hy0_pos : (0 : ℝ) < y_line 0 := h0D.1
        have hEq1 := hConst_diff b' hb'
        change (3 / 2 : ℝ) * b' * ω_line b' =
          (deriv cc.F_theta p.2 / 4) * ((y_line 0)⁻¹ - (y_line b')⁻¹) at hEq1
        have hJ1 : cc.chart.J (b', p.2) = 1 := hJ_one_on_fiber b' hb'
        have hFTC_b := hFTC (b', p.2) hq
        have hc_eq : c p.2 = deriv cc.F_theta p.2 / (3 * y (0, p.2)) := by
          dsimp [c, vorticityCoeff]
          rw [show (fun t => angularMomentumSq U (cc.chart.geom.q t)) = cc.F_theta from cc.hF_eq.symm,
            ← cc.chart.X_init p.2 (cc.hI_sub hpI)]
        rw [hJ1, mul_one, hc_eq]
        change 2 * y_line b' * ω_line b' =
          (deriv cc.F_theta p.2 / (3 * y_line 0)) * ∫ θ in (0 : ℝ)..1, dilationOp θ (first y) (b', p.2)
        have hDiff_sub_eq : y_line b' - y_line 0 = b' * ∫ θ in (0 : ℝ)..1, dilationOp θ (first y) (b', p.2) :=
          hFTC_b
        have hFinal : 2 * y_line b' * ω_line b' * (3 * y_line 0 * b') =
            deriv cc.F_theta p.2 * (b' * ∫ θ in (0 : ℝ)..1, dilationOp θ (first y) (b', p.2)) := by
          rw [← hDiff_sub_eq]
          have hMul : ((3 / 2 : ℝ) * b' * ω_line b') * (4 * y_line 0 * y_line b') =
              (deriv cc.F_theta p.2 / 4 * ((y_line 0)⁻¹ - (y_line b')⁻¹)) * (4 * y_line 0 * y_line b') := by
            rw [hEq1]
          have hAlg : (deriv cc.F_theta p.2 / 4 * ((y_line 0)⁻¹ - (y_line b')⁻¹)) *
              (4 * y_line 0 * y_line b') = deriv cc.F_theta p.2 * (y_line b' - y_line 0) := by
            field_simp [hy0_pos.ne', hyb_pos.ne']
          rw [hAlg] at hMul
          linarith [hMul]
        have hDen : (3 * y_line 0 * b') ≠ 0 :=
          mul_ne_zero (mul_ne_zero (by norm_num) hy0_pos.ne') hne
        field_simp [hy0_pos.ne']
        exact mul_right_cancel₀ hne (by linarith [hFinal])
      by_cases hp1_ne : p.1 = 0
      · have hL_cont : ContinuousAt (fun b' => 2 * y (b', p.2) * cc.chart.J (b', p.2) * area Ω (X (b', p.2))) 0 := by
          have h0_mem : (0, p.2) ∈ cc.Q₁ := by
            rw [cc.hQ₁_eq]; exact ⟨⟨neg_lt_zero.mpr cc.hb₁, cc.hb₁⟩, hpI⟩
          have h0D : X (0, p.2) ∈ areaHalfDiskInterior L :=
            (cc.chart.geom.hU_q_sub (cc.chart.U_X_sub (cc.chart.hU_X_eq ▸ ⟨(0, p.2), cc.hQ₁_sub h0_mem, rfl⟩))).2
          have hLine : ContinuousAt (fun b' : ℝ => (b', p.2)) 0 :=
            (continuous_id.prodMk continuous_const).continuousAt
          have hX_cd0 := cc.chart.X_smooth.contDiffAt (qstar_mem_nhds cc.chart (cc.hQ₁_sub h0_mem))
          have hJ_c : ContinuousAt (fun b' => cc.chart.J (b', p.2)) 0 := by
            have hDc : ContinuousAt (fderiv ℝ X) (0, p.2) :=
              ((hX_cd0.of_le (WithTop.coe_le_coe.mpr le_top : (1 : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞))).fderiv_right
                (by norm_num : (0 : WithTop ℕ∞) + 1 ≤ 1)).continuousAt
            have hc1 := hDc.clm_apply (continuousAt_const (y := ((1, 0) : Plane)))
            have hc2 := hDc.clm_apply (continuousAt_const (y := ((0, 1) : Plane)))
            have hDet_c : ContinuousAt (fun b' => det2 (fderiv ℝ X (b', p.2) (1, 0)) (fderiv ℝ X (b', p.2) (0, 1))) 0 :=
              (((hc1.comp (f := fun b' => (b', p.2)) hLine).fst.mul
                (hc2.comp (f := fun b' => (b', p.2)) hLine).snd).sub
                ((hc1.comp (f := fun b' => (b', p.2)) hLine).snd.mul
                (hc2.comp (f := fun b' => (b', p.2)) hLine).fst))
            exact hDet_c.congr (Eventually.of_forall fun b' => (congrFun cc.chart.hJ_eq (b', p.2)).symm)
          have hΩ_c : ContinuousAt (area Ω) (X (0, p.2)) :=
            (area_smooth h0D.1 (hΩ.1.contDiffAt.of_le (by decide))).continuousAt
          have hX_line_c : ContinuousAt (fun b' => X (b', p.2)) 0 :=
            hX_cd0.continuousAt.comp (f := fun b' => (b', p.2)) hLine
          exact ((((continuousAt_const (y := (2 : ℝ))).mul hX_line_c.fst).mul hJ_c).mul
            (hΩ_c.comp (f := fun b' => X (b', p.2)) hX_line_c))
        have hR_cont : ContinuousAt (fun b' => c p.2 * ∫ θ in (0 : ℝ)..1, dilationOp θ (first y) (b', p.2)) 0 := by
          let fInt : ℝ × ℝ → ℝ := fun z => dilationOp z.2 (first y) (z.1, p.2)
          have hb_half : 0 < cc.b₁ / 2 := half_pos cc.hb₁
          let K_box : Set (ℝ × ℝ) := Icc (-cc.b₁ / 2) (cc.b₁ / 2) ×ˢ Icc (0 : ℝ) 1
          have hSub : MapsTo (fun z : ℝ × ℝ => (z.2 * z.1, p.2)) K_box cc.Q₁ := by
            rintro ⟨b', θ⟩ ⟨hb', hθ⟩
            rw [cc.hQ₁_eq]
            have hb_abs : |b'| ≤ cc.b₁ / 2 := abs_le.mpr ⟨by linarith [hb'.1], by linarith [hb'.2]⟩
            have habs : |θ * b'| ≤ cc.b₁ / 2 := by
              rw [abs_mul, abs_of_nonneg hθ.1]
              exact (mul_le_of_le_one_left (abs_nonneg _) hθ.2).trans hb_abs
            exact ⟨abs_lt.mp (habs.trans_lt (by linarith [cc.hb₁])), hpI⟩
          have hFy_cont : ContinuousOn (first y) cc.Q₁ := fun q hq => by
            have hq_cd := cc.chart.X_smooth.contDiffAt (qstar_mem_nhds cc.chart (cc.hQ₁_sub hq))
            exact ((((contDiffAt_fst.comp q hq_cd).of_le
              (WithTop.coe_le_coe.mpr le_top : (1 : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞))).fderiv_right
              (by norm_num : (0 : WithTop ℕ∞) + 1 ≤ 1)).continuousAt.clm_apply
              (continuousAt_const (y := ((1, 0) : Plane)))).continuousWithinAt
          have hF_cont : ContinuousOn fInt K_box :=
            hFy_cont.comp ((continuous_snd.mul continuous_fst).prodMk continuous_const).continuousOn hSub
          have hUC := (isCompact_Icc.prod isCompact_Icc).uniformContinuousOn_of_continuous hF_cont
          have hInt_cont : ContinuousAt (fun b' => ∫ θ in (0 : ℝ)..1, dilationOp θ (first y) (b', p.2)) 0 := by
            rw [Metric.continuousAt_iff]
            intro ε hε
            obtain ⟨η, hη, hη_spec⟩ := Metric.uniformContinuousOn_iff.mp hUC (ε / 2) (half_pos hε)
            refine ⟨min (cc.b₁ / 2) η, lt_min hb_half hη, fun {b'} hb' => ?_⟩
            have hb_dist : |b'| < min (cc.b₁ / 2) η := by simpa [Real.dist_eq] using hb'
            have hb'_box : b' ∈ Icc (-cc.b₁ / 2) (cc.b₁ / 2) := by
              have h1 := hb_dist.trans_le (min_le_left _ _)
              exact ⟨by linarith [(abs_lt.mp h1).1], by linarith [(abs_lt.mp h1).2]⟩
            have h0_box : (0 : ℝ) ∈ Icc (-cc.b₁ / 2) (cc.b₁ / 2) :=
              ⟨by linarith, by linarith⟩
            have hInt1 : IntervalIntegrable (fun θ => dilationOp θ (first y) (b', p.2)) volume 0 1 :=
              (hF_cont.comp (continuous_const.prodMk continuous_id).continuousOn
                (fun θ hθ => ⟨hb'_box, by rw [uIcc_of_le zero_le_one] at hθ; exact hθ⟩)).intervalIntegrable
            have hInt0 : IntervalIntegrable (fun θ => dilationOp θ (first y) (0, p.2)) volume 0 1 :=
              (hF_cont.comp (continuous_const.prodMk continuous_id).continuousOn
                (fun θ hθ => ⟨h0_box, by rw [uIcc_of_le zero_le_one] at hθ; exact hθ⟩)).intervalIntegrable
            rw [Real.dist_eq, ← Real.norm_eq_abs, ← intervalIntegral.integral_sub hInt1 hInt0]
            have hBound : ∀ θ ∈ Ι (0 : ℝ) 1,
                ‖dilationOp θ (first y) (b', p.2) - dilationOp θ (first y) (0, p.2)‖ ≤ ε / 2 := by
              intro θ hθ
              rw [uIoc_of_le zero_le_one] at hθ
              have hθ' : θ ∈ Icc (0 : ℝ) 1 := Ioc_subset_Icc_self hθ
              have hD_prod : dist (b', θ) (0, θ) < η := by
                change max (dist b' 0) (dist θ θ) < η
                rw [dist_self, max_eq_left dist_nonneg, Real.dist_eq, sub_zero]
                exact hb_dist.trans_le (min_le_right _ _)
              exact (hη_spec (b', θ) ⟨hb'_box, hθ'⟩ (0, θ) ⟨h0_box, hθ'⟩ hD_prod).le
            have hLe := intervalIntegral.norm_integral_le_of_norm_le_const hBound
            simp only [sub_zero, abs_one, mul_one] at hLe
            linarith
          exact continuousAt_const.mul hInt_cont
        have hEv : (fun b' => 2 * y (b', p.2) * cc.chart.J (b', p.2) * area Ω (X (b', p.2))) =ᶠ[𝓝[≠] 0]
            (fun b' => c p.2 * ∫ θ in (0 : ℝ)..1, dilationOp θ (first y) (b', p.2)) := by
          filter_upwards [nhdsWithin_le_nhds (isOpen_Ioo.mem_nhds ⟨neg_lt_zero.mpr cc.hb₁, cc.hb₁⟩),
            self_mem_nhdsWithin] with b' hb' hne
          exact hOn_ne b' hb' hne
        have hEq0 : 2 * y (0, p.2) * cc.chart.J (0, p.2) * area Ω (X (0, p.2)) =
            c p.2 * ∫ θ in (0 : ℝ)..1, dilationOp θ (first y) (0, p.2) :=
          tendsto_nhds_unique (hL_cont.tendsto.mono_left nhdsWithin_le_nhds)
            ((hR_cont.tendsto.mono_left nhdsWithin_le_nhds).congr' hEv.symm)
        have hp_eq : p = (0, p.2) := Prod.ext hp1_ne rfl
        rwa [hp_eq]
      · exact hOn_ne p.1 hpb hp1_ne
  exact ⟨hSource, hDiv, hCurl_eq.trans hSource⟩

/-! ## Part 2: Positive-determinant interior `H³` elliptic estimate (`PosDetChart`) -/

/-- Smooth injective chart on `Icc l r` whose Jacobian determinant satisfies `0 < jMin ≤ det ≤ jMax`. -/
structure PosDetChart (X : Plane → Plane) (l r : Plane) (jMin jMax : ℝ) where
  domain : Set Plane
  open_domain : IsOpen domain
  contains_rect : Icc l r ⊆ domain
  smooth : ContDiffOn ℝ 2 X domain
  injective_on : InjOn X (Icc l r)
  hjMin : 0 < jMin
  det_bounds : ∀ p ∈ Icc l r, jMin ≤ (fderiv ℝ X p).det ∧ (fderiv ℝ X p).det ≤ jMax

private lemma posDet_contDiffAt {X : Plane → Plane} {l r : Plane} {jMin jMax : ℝ}
    (h : PosDetChart X l r jMin jMax) {p : Plane} (hp : p ∈ Icc l r) : ContDiffAt ℝ 2 X p :=
  h.smooth.contDiffAt (h.open_domain.mem_nhds (h.contains_rect hp))

private lemma posDet_image_closed {X : Plane → Plane} {l r : Plane} {jMin jMax : ℝ}
    (h : PosDetChart X l r jMin jMax) : IsClosed (X '' Icc l r) :=
  (isCompact_Icc.image_of_continuousOn (h.smooth.continuousOn.mono h.contains_rect)).isClosed

private lemma posDet_change_of_variables_bounds {X : Plane → Plane} {l r a b : Plane}
    {jMin jMax : ℝ} (h : PosDetChart X l r jMin jMax)
    (hbox : X '' Icc l r ⊆ Icc a b) (g : Scalar) (hg_nonneg : ∀ q, 0 ≤ g q)
    (hg_int : IntegrableOn (fun p => g (X p)) (Icc l r))
    (hzero : ∀ q ∉ X '' Icc l r, g q = 0) :
    jMin * (∫ p in Icc l r, g (X p)) ≤ (∫ q in Icc a b, g q) ∧
      (∫ q in Icc a b, g q) ≤ jMax * (∫ p in Icc l r, g (X p)) := by
  have hderiv (p : Plane) (hp : p ∈ Icc l r) :
      HasFDerivWithinAt X (fderiv ℝ X p) (Icc l r) p :=
    ((posDet_contDiffAt h hp).differentiableAt (by norm_num)).hasFDerivAt.hasFDerivWithinAt
  have hEq : (∫ q in Icc a b, g q) = ∫ p in Icc l r, |(fderiv ℝ X p).det| • g (X p) := by
    calc
      _ = ∫ q in X '' Icc l r, g q :=
        setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Icc hbox
          (fun q hq => hzero q hq.2)
      _ = ∫ p in Icc l r, |(fderiv ℝ X p).det| • g (X p) :=
        integral_image_eq_integral_abs_det_fderiv_smul volume measurableSet_Icc hderiv h.injective_on g
  have hj_abs (p : Plane) (hp : p ∈ Icc l r) : |(fderiv ℝ X p).det| = (fderiv ℝ X p).det :=
    abs_of_pos (h.hjMin.trans_le (h.det_bounds p hp).1)
  have hDet_cont : ContinuousOn (fun p => (fderiv ℝ X p).det) (Icc l r) := by
    intro p hp
    have hDc := ((posDet_contDiffAt h hp).fderiv_right (by norm_num : (0 : WithTop ℕ∞) + 1 ≤ 2)).continuousAt
    have hC' : ContinuousWithinAt (fun x => det2 (fderiv ℝ X x (1, 0)) (fderiv ℝ X x (0, 1))) (Icc l r) p := by
      have hc1 := hDc.clm_apply (continuousAt_const (y := ((1, 0) : Plane)))
      have hc2 := hDc.clm_apply (continuousAt_const (y := ((0, 1) : Plane)))
      exact ((hc1.fst.mul hc2.snd).sub (hc1.snd.mul hc2.fst)).continuousWithinAt
    exact hC'.congr (fun x _ => det2_eq_fderiv_det _) (det2_eq_fderiv_det _)
  have h_prod_int : IntegrableOn (fun p => |(fderiv ℝ X p).det| • g (X p)) (Icc l r) := by
    have hBd : ∃ C, ∀ p ∈ Icc l r, |(fderiv ℝ X p).det| ≤ C := by
      refine ⟨max jMax 0, fun p hp => ?_⟩
      rw [hj_abs p hp]; exact (h.det_bounds p hp).2.trans (le_max_left _ _)
    refine (hg_int.const_mul (max jMax 0)).mono' ?_ ?_
    · exact (hDet_cont.abs.aestronglyMeasurable measurableSet_Icc).mul hg_int.aestronglyMeasurable
    · filter_upwards [ae_restrict_mem measurableSet_Icc] with p hp
      rw [smul_eq_mul, Real.norm_eq_abs, abs_mul, abs_abs, abs_of_nonneg (hg_nonneg _), hj_abs p hp]
      exact mul_le_mul_of_nonneg_right ((h.det_bounds p hp).2.trans (le_max_left _ _)) (hg_nonneg _)
  rw [hEq]
  constructor
  · rw [← integral_const_mul]
    refine integral_mono_ae (hg_int.const_mul jMin) h_prod_int ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with p hp
    rw [smul_eq_mul, hj_abs p hp]
    exact mul_le_mul_of_nonneg_right (h.det_bounds p hp).1 (hg_nonneg _)
  · rw [← integral_const_mul]
    refine integral_mono_ae h_prod_int (hg_int.const_mul jMax) ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with p hp
    rw [smul_eq_mul, hj_abs p hp]
    exact mul_le_mul_of_nonneg_right (h.det_bounds p hp).2 (hg_nonneg _)

/-- Physical `C¹` zero extension on a `PosDetChart`. -/
lemma exists_physical_zero_extension_posDet {X : Plane → Plane} {l r : Plane} {jMin jMax : ℝ}
    {K : Set Plane} {f : Scalar} (chart : PosDetChart X l r jMin jMax) (hK : IsCompact K)
    (hKin : K ⊆ interior (Icc l r)) (hsupport : Function.support f ⊆ K)
    (hregular : ∀ p ∈ Icc l r, ContDiffAt ℝ 1 f p) :
    ∃ F : Scalar, ContDiff ℝ 1 F ∧ (∀ q ∉ X '' Icc l r, F q = 0) ∧
      ∀ p ∈ Icc l r, F ∘ X =ᶠ[𝓝 p] f := by
  classical
  let F : Scalar := fun q => if h : q ∈ X '' Icc l r then f h.choose else 0
  have hAt (p : Plane) (hp : p ∈ Icc l r) : ContDiffAt ℝ 1 X p :=
    (posDet_contDiffAt chart hp).of_le (by norm_num)
  have hFcomp (p : Plane) (hp : p ∈ Icc l r) : F (X p) = f p := by
    let h : X p ∈ X '' Icc l r := ⟨p, hp, rfl⟩
    rw [show F (X p) = f h.choose from dite_eq_left h]
    congr 1
    exact chart.injective_on h.choose_spec.1 hp h.choose_spec.2
  have hFzero (q : Plane) (hq : q ∉ X '' K) : F q = 0 := by
    by_cases h : q ∈ X '' Icc l r
    · rw [show F q = f h.choose from dite_eq_left h]
      by_contra hn
      exact hq ⟨h.choose, hsupport hn, h.choose_spec.2⟩
    · exact dite_eq_right h
  have hKY : IsClosed (X '' K) :=
    (hK.image_of_continuousOn
      (fun p hp => (hAt p (interior_subset (hKin hp))).continuousAt.continuousWithinAt)).isClosed
  refine ⟨F, contDiff_iff_contDiffAt.mpr ?_, fun q hq => dite_eq_right hq, ?_⟩
  · intro q
    by_cases hq : q ∈ X '' K
    · obtain ⟨p, hp, rfl⟩ := hq
      have hp' : p ∈ Icc l r := interior_subset (hKin hp)
      let L := fderiv ℝ X p
      have hdet : L.toLinearMap.det ≠ 0 :=
        (chart.hjMin.trans_le (chart.det_bounds p hp').1).ne'
      let unitDet : IsUnit L.toLinearMap.det := isUnit_iff_ne_zero.mpr hdet
      let A := (LinearMap.equivOfIsUnitDet unitDet).toContinuousLinearEquiv
      have hA : (A : Plane →L[ℝ] Plane) = L := by
        apply ContinuousLinearMap.ext; intro x
        exact LinearMap.equivOfIsUnitDet_apply unitDet x
      have hd : HasFDerivAt X (A : Plane →L[ℝ] Plane) p := by
        rw [hA]; exact ((hAt p hp').differentiableAt (by norm_num)).hasFDerivAt
      let e := (hAt p hp').toOpenPartialHomeomorph X hd (by norm_num)
      have hpT : X p ∈ e.target := (hAt p hp').image_mem_toOpenPartialHomeomorph_target hd (by norm_num)
      have hpInv : e.symm (X p) = p := (hAt p hp').localInverse_apply_image hd (by norm_num)
      have hInv : ContDiffAt ℝ 1 e.symm (X p) := (hAt p hp').to_localInverse hd (by norm_num)
      have hPull : ContDiffAt ℝ 1 (f ∘ e.symm) (X p) :=
        (hpInv ▸ hregular p hp').comp (X p) hInv
      apply hPull.congr_of_eventuallyEq
      have hn : ∀ᶠ x in 𝓝 (X p), e.symm x ∈ Icc l r := by
        apply hInv.continuousAt.tendsto; rw [hpInv]; exact mem_interior_iff_mem_nhds.mp (hKin hp)
      filter_upwards [e.open_target.mem_nhds hpT, hn] with x hx hxR
      calc
        F x = F (X (e.symm x)) := congrArg F (e.right_inv hx).symm
        _ = f (e.symm x) := hFcomp (e.symm x) hxR
    · exact (contDiffAt_const : ContDiffAt ℝ 1 (fun _ : Plane => (0 : ℝ)) q).congr_of_eventuallyEq
        (Filter.mem_of_superset (hKY.isOpen_compl.mem_nhds hq) fun z hz => hFzero z hz)
  · intro p hp
    by_cases hpI : p ∈ interior (Icc l r)
    · exact Filter.mem_of_superset (mem_interior_iff_mem_nhds.mp hpI) fun x hx => hFcomp x hx
    · have hpK : p ∉ K := fun h => hpI (hKin h)
      have hpYK : X p ∉ X '' K := fun ⟨z, hz, hzp⟩ =>
        hpK (chart.injective_on (interior_subset (hKin hz)) hp hzp ▸ hz)
      have hY0 := (hAt p hp).continuousAt.tendsto (hKY.isOpen_compl.mem_nhds hpYK)
      have hf0 := hK.isClosed.isOpen_compl.mem_nhds hpK
      filter_upwards [hY0, hf0] with x hxY hx
      change F (X x) = f x
      rw [hFzero _ hxY]
      by_contra h
      exact hx (hsupport (Ne.symm h))

private lemma posDet_extension_deriv_zero {X : Plane → Plane} {l r : Plane} {jMin jMax : ℝ}
    {u : Scalar} (h : PosDetChart X l r jMin jMax) (hzero : ∀ q ∉ X '' Icc l r, u q = 0)
    {q : Plane} (hq : q ∉ X '' Icc l r) : fderiv ℝ u q = 0 := by
  have hz : u =ᶠ[𝓝 q] (fun _ => 0) :=
    Filter.mem_of_superset ((posDet_image_closed h).isOpen_compl.mem_nhds hq)
      (fun y hy => hzero y hy)
  rw [hz.fderiv_eq]
  exact (hasFDerivAt_const (c := (0 : ℝ)) q).fderiv

private lemma posDet_gradient_continuousAt {u v : Scalar} {p : Plane}
    (hu : ContDiffAt ℝ 1 u p) (hv : ContDiffAt ℝ 1 v p) :
    ContinuousAt (gradientSquares u v) p := by
  have h1 := ((hu.fderiv_right (by norm_num : (0 : WithTop ℕ∞) + 1 ≤ 1)).clm_apply (contDiffAt_const (c := ((1, 0) : Plane)))).continuousAt
  have h2 := ((hu.fderiv_right (by norm_num : (0 : WithTop ℕ∞) + 1 ≤ 1)).clm_apply (contDiffAt_const (c := ((0, 1) : Plane)))).continuousAt
  have h3 := ((hv.fderiv_right (by norm_num : (0 : WithTop ℕ∞) + 1 ≤ 1)).clm_apply (contDiffAt_const (c := ((1, 0) : Plane)))).continuousAt
  have h4 := ((hv.fderiv_right (by norm_num : (0 : WithTop ℕ∞) + 1 ≤ 1)).clm_apply (contDiffAt_const (c := ((0, 1) : Plane)))).continuousAt
  exact (((h1.pow 2).add (h2.pow 2)).add (h3.pow 2)).add (h4.pow 2)

private lemma posDet_padded_subset {a b : Plane} {δ : ℝ} (hδ : 0 ≤ δ) :
    Icc (a + (δ, δ)) (b - (δ, δ)) ⊆ Icc a b := by
  intro q hq
  rcases hq with ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩
  change a.1 + δ ≤ q.1 at h1
  change a.2 + δ ≤ q.2 at h2
  change q.1 ≤ b.1 - δ at h3
  change q.2 ≤ b.2 - δ at h4
  exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

private lemma posDet_rect_mono {l r : Plane} {g h : Scalar}
    (hg : ContinuousOn g (Icc l r)) (hh : ContinuousOn h (Icc l r))
    (hle : ∀ p ∈ Icc l r, g p ≤ h p) :
    (∫ p in Icc l r, g p) ≤ ∫ p in Icc l r, h p :=
  integral_mono_ae (hg.integrableOn_compact isCompact_Icc) (hh.integrableOn_compact isCompact_Icc)
    ((ae_restrict_iff' measurableSet_Icc).2 (Eventually.of_forall hle))

private lemma chart_elliptic_energy_C1_posDet {X : Plane → Plane} {l r a b : Plane}
    {jMin jMax : ℝ} {u v : Scalar}
    (h : PosDetChart X l r jMin jMax) (hab : a ≤ b) {δ : ℝ} (hδ : 0 < δ)
    (hpad : X '' Icc l r ⊆ Icc (a + (δ, δ)) (b - (δ, δ)))
    (hu : ContDiff ℝ 1 u) (hv : ContDiff ℝ 1 v)
    (huZero : ∀ q ∉ X '' Icc l r, u q = 0) (hvZero : ∀ q ∉ X '' Icc l r, v q = 0)
    {m K : ℝ} (hm : 0 < m) (hma : m ≤ a.1) (hjMax : 0 < jMax)
    (hB : ∀ p ∈ Icc l r, ‖fderiv ℝ X p‖ ≤ K) :
    let c := min 1 (min (4 * m ^ 2) m)
    (c * jMin) * (∫ p in Icc l r, gradientSquares (u ∘ X) (v ∘ X) p) ≤
      4 * K ^ 2 * (max (2 * b.1) 1 * (jMax / jMin ^ 2) *
        (∫ p in Icc l r, chartOperatorSquares X (u ∘ X) (v ∘ X) p) +
        (4 * jMax / m) * (∫ p in Icc l r, u (X p) ^ 2)) := by
  intro c
  have hc : 0 < c := lt_min zero_lt_one (lt_min (by positivity) hm)
  have hsu : Function.support u ⊆ Icc (a + (δ, δ)) (b - (δ, δ)) := fun q hq => by
    by_cases himg : q ∈ X '' Icc l r
    · exact hpad himg
    · exact (hq (huZero q himg)).elim
  have hsv : Function.support v ⊆ Icc (a + (δ, δ)) (b - (δ, δ)) := fun q hq => by
    by_cases himg : q ∈ X '' Icc l r
    · exact hpad himg
    · exact (hq (hvZero q himg)).elim
  have huD := hu.differentiable (by norm_num)
  have hvD := hv.differentiable (by norm_num)
  have hgrad : ContinuousOn (gradientSquares (u ∘ X) (v ∘ X)) (Icc l r) := fun p hp =>
    (posDet_gradient_continuousAt (hu.contDiffAt.comp p ((posDet_contDiffAt h hp).of_le (by norm_num)))
      (hv.contDiffAt.comp p ((posDet_contDiffAt h hp).of_le (by norm_num)))).continuousWithinAt
  have hgradPhys : ContinuousOn (fun p => gradientSquares u v (X p)) (Icc l r) := fun p hp =>
    ((posDet_gradient_continuousAt hu.contDiffAt hv.contDiffAt).comp
      (posDet_contDiffAt h hp).continuousAt).continuousWithinAt
  have hgrad_pos : ∀ q, 0 ≤ gradientSquares u v q := fun q => by unfold gradientSquares; positivity
  have hop_pos : ∀ q, 0 ≤ operatorSquares u v q := fun q => by unfold operatorSquares; positivity
  have hmass_pos : ∀ q, 0 ≤ u q ^ 2 := fun q => sq_nonneg _
  have grad_zero (q : Plane) (hq : q ∉ X '' Icc l r) : gradientSquares u v q = 0 := by
    simp [gradientSquares, first, second, posDet_extension_deriv_zero h huZero hq,
      posDet_extension_deriv_zero h hvZero hq]
  have op_zero (q : Plane) (hq : q ∉ X '' Icc l r) : operatorSquares u v q = 0 := by
    simp [operatorSquares, divergencePart, curlPart, first, second,
      posDet_extension_deriv_zero h huZero hq, posDet_extension_deriv_zero h hvZero hq]
  have mass_zero (q : Plane) (hq : q ∉ X '' Icc l r) : u q ^ 2 = 0 := by simp [huZero q hq]
  have hchart_grad := posDet_rect_mono hgrad (continuousOn_const.mul hgradPhys)
    (fun p hp => chartGradient_bound ((posDet_contDiffAt h hp).differentiableAt (by norm_num))
      (huD (X p)) (hvD (X p)) (hB p hp))
  change (∫ p in Icc l r, gradientSquares (u ∘ X) (v ∘ X) p) ≤
    (∫ p in Icc l r, 4 * K ^ 2 * gradientSquares u v (X p)) at hchart_grad
  rw [integral_const_mul] at hchart_grad
  have hbox := hpad.trans (posDet_padded_subset hδ.le)
  have hGrad_cov := (posDet_change_of_variables_bounds h hbox (gradientSquares u v) hgrad_pos
    (hgradPhys.integrableOn_compact isCompact_Icc) grad_zero).1
  have hOp_contAt : ∀ p ∈ Icc l r, ContinuousAt (fun q => operatorSquares u v (X q)) p := by
    intro p hp
    have h1 := ((hu.contDiffAt (x := X p).fderiv_right (by norm_num : (0 : WithTop ℕ∞) + 1 ≤ 1)).clm_apply
      (contDiffAt_const (c := ((1, 0) : Plane)))).continuousAt
    have h2 := ((hu.contDiffAt (x := X p).fderiv_right (by norm_num : (0 : WithTop ℕ∞) + 1 ≤ 1)).clm_apply
      (contDiffAt_const (c := ((0, 1) : Plane)))).continuousAt
    have h3 := ((hv.contDiffAt (x := X p).fderiv_right (by norm_num : (0 : WithTop ℕ∞) + 1 ≤ 1)).clm_apply
      (contDiffAt_const (c := ((1, 0) : Plane)))).continuousAt
    have h4 := ((hv.contDiffAt (x := X p).fderiv_right (by norm_num : (0 : WithTop ℕ∞) + 1 ≤ 1)).clm_apply
      (contDiffAt_const (c := ((0, 1) : Plane)))).continuousAt
    have hDivC : ContinuousAt (divergencePart u v) (X p) := h1.add h4
    have hCurlC : ContinuousAt (curlPart u v) (X p) :=
      h2.sub (((continuousAt_const (y := (2 : ℝ))).mul continuousAt_fst).mul h3)
    exact ((hDivC.pow 2).add (hCurlC.pow 2)).comp (posDet_contDiffAt h hp).continuousAt
  have hOp_cont : ContinuousOn (fun p => operatorSquares u v (X p)) (Icc l r) := fun p hp =>
    (hOp_contAt p hp).continuousWithinAt
  have hOp_cov := (posDet_change_of_variables_bounds h hbox (operatorSquares u v) hop_pos
    (hOp_cont.integrableOn_compact isCompact_Icc) op_zero).2
  have hMass_cont : ContinuousOn (fun p => u (X p) ^ 2) (Icc l r) := fun p hp =>
    ((hu.continuous.continuousAt.comp (posDet_contDiffAt h hp).continuousAt).pow 2).continuousWithinAt
  have hMass_cov := (posDet_change_of_variables_bounds h hbox (fun q => u q ^ 2) hmass_pos
    (hMass_cont.integrableOn_compact isCompact_Icc) mass_zero).2
  have hOp_chart : (∫ p in Icc l r, operatorSquares u v (X p)) ≤
      (1 / jMin ^ 2) * ∫ p in Icc l r, chartOperatorSquares X (u ∘ X) (v ∘ X) p := by
    have hChart_cont : ContinuousOn (fun p => (1 / jMin ^ 2) * chartOperatorSquares X (u ∘ X) (v ∘ X) p) (Icc l r) := by
      intro p hp
      have hDc := ((posDet_contDiffAt h hp).fderiv_right (by norm_num : (0 : WithTop ℕ∞) + 1 ≤ 2)).continuousAt
      have hc1 := hDc.clm_apply (continuousAt_const (y := ((1, 0) : Plane)))
      have hc2 := hDc.clm_apply (continuousAt_const (y := ((0, 1) : Plane)))
      have hDetC : ContinuousAt (fun q => (fderiv ℝ X q).det) p :=
        ((hc1.fst.mul hc2.snd).sub (hc1.snd.mul hc2.fst)).congr
          (Eventually.of_forall fun q => (det2_eq_fderiv_det _).symm)
      have hEqOp : ContinuousAt (fun q => (fderiv ℝ X q).det ^ 2 * operatorSquares u v (X q)) p :=
        (hDetC.pow 2).mul (hOp_contAt p hp)
      have hLoc_eq : (fun q => (fderiv ℝ X q).det ^ 2 * operatorSquares u v (X q)) =ᶠ[𝓝 p]
          (fun q => chartOperatorSquares X (u ∘ X) (v ∘ X) q) := by
        filter_upwards [h.open_domain.mem_nhds (h.contains_rect hp)] with q hq
        have hXd := ((h.smooth.contDiffAt (h.open_domain.mem_nhds hq)).differentiableAt (by norm_num))
        exact (chartOperatorSquares_comp_det X u v q hXd (huD (X q)) (hvD (X q))).symm
      exact (continuousAt_const.mul (hEqOp.congr hLoc_eq)).continuousWithinAt
    have hMono := posDet_rect_mono hOp_cont hChart_cont fun p hp => by
      have hXd := ((posDet_contDiffAt h hp).differentiableAt (by norm_num))
      rw [chartOperatorSquares_comp_det X u v p hXd (huD (X p)) (hvD (X p))]
      have hjSq : jMin ^ 2 ≤ (fderiv ℝ X p).det ^ 2 :=
        pow_le_pow_left₀ h.hjMin.le (h.det_bounds p hp).1 2
      have hLe : operatorSquares u v (X p) ≤
          (1 / jMin ^ 2) * ((fderiv ℝ X p).det ^ 2 * operatorSquares u v (X p)) := by
        have h1 : jMin ^ 2 * operatorSquares u v (X p) ≤ (fderiv ℝ X p).det ^ 2 * operatorSquares u v (X p) :=
          mul_le_mul_of_nonneg_right hjSq (hop_pos (X p))
        have hj2 : 0 < jMin ^ 2 := sq_pos_of_pos h.hjMin
        rw [one_div, inv_mul_eq_div, le_div_iff₀ hj2]
        linarith
      exact hLe
    change (∫ p in Icc l r, operatorSquares u v (X p)) ≤
      ∫ p in Icc l r, (1 / jMin ^ 2) * chartOperatorSquares X (u ∘ X) (v ∘ X) p at hMono
    rwa [integral_const_mul] at hMono
  obtain ⟨_, hphys⟩ := rectangle_elliptic_energy_C1 hu hv hab hδ hm hma hsu hsv
  have hOp_comb : (∫ q in Icc a b, operatorSquares u v q) ≤
      (jMax / jMin ^ 2) * ∫ p in Icc l r, chartOperatorSquares X (u ∘ X) (v ∘ X) p := by
    calc
      _ ≤ jMax * ∫ p in Icc l r, operatorSquares u v (X p) := hOp_cov
      _ ≤ jMax * ((1 / jMin ^ 2) * ∫ p in Icc l r, chartOperatorSquares X (u ∘ X) (v ∘ X) p) :=
        mul_le_mul_of_nonneg_left hOp_chart hjMax.le
      _ = _ := by ring
  have hK_step : (c * jMin) * (∫ p in Icc l r, gradientSquares (u ∘ X) (v ∘ X) p) ≤
      4 * K ^ 2 * (c * ∫ q in Icc a b, gradientSquares u v q) := by
    calc
      (c * jMin) * (∫ p in Icc l r, gradientSquares (u ∘ X) (v ∘ X) p)
        ≤ (c * jMin) * (4 * K ^ 2 * ∫ p in Icc l r, gradientSquares u v (X p)) :=
          mul_le_mul_of_nonneg_left hchart_grad (mul_nonneg hc.le h.hjMin.le)
      _ = 4 * K ^ 2 * (c * (jMin * ∫ p in Icc l r, gradientSquares u v (X p))) := by ring
      _ ≤ 4 * K ^ 2 * (c * ∫ q in Icc a b, gradientSquares u v q) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hGrad_cov hc.le) (by positivity)
  have hMax_pos : 0 ≤ max (2 * b.1) 1 := zero_le_one.trans (le_max_right _ _)
  have hRHS_comb : max (2 * b.1) 1 * (∫ q in Icc a b, operatorSquares u v q) +
        (4 / m) * (∫ q in Icc a b, u q ^ 2) ≤
      max (2 * b.1) 1 * (jMax / jMin ^ 2) *
          (∫ p in Icc l r, chartOperatorSquares X (u ∘ X) (v ∘ X) p) +
        (4 * jMax / m) * (∫ p in Icc l r, u (X p) ^ 2) := by
    have h1 : max (2 * b.1) 1 * (∫ q in Icc a b, operatorSquares u v q) ≤
        max (2 * b.1) 1 * (jMax / jMin ^ 2) *
          (∫ p in Icc l r, chartOperatorSquares X (u ∘ X) (v ∘ X) p) := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left hOp_comb hMax_pos
    have h2 : (4 / m) * (∫ q in Icc a b, u q ^ 2) ≤ (4 * jMax / m) * (∫ p in Icc l r, u (X p) ^ 2) := by
      have h4m : (0 : ℝ) ≤ 4 / m := div_nonneg (by norm_num) hm.le
      have h0 := mul_le_mul_of_nonneg_left hMass_cov h4m
      calc
        (4 / m) * (∫ q in Icc a b, u q ^ 2)
          ≤ (4 / m) * (jMax * ∫ p in Icc l r, u (X p) ^ 2) := h0
        _ = (4 * jMax / m) * (∫ p in Icc l r, u (X p) ^ 2) := by ring
    exact add_le_add h1 h2
  exact hK_step.trans (mul_le_mul_of_nonneg_left (hphys.trans hRHS_comb) (by positivity))

private lemma posDet_pullFirst_reg {n : ℕ} {X : Plane → Plane} {u : Scalar} {p : Plane}
    (hX : ContDiffAt ℝ ((n : WithTop ℕ∞) + 1) X p) (hu : ContDiffAt ℝ ((n : WithTop ℕ∞) + 1) u p) :
    ContDiffAt ℝ n (pullFirst X u) p :=
  ((contDiffAt_snd.comp p ((hX.fderiv_right le_rfl).clm_apply contDiffAt_const)).mul
    ((hu.fderiv_right le_rfl).clm_apply contDiffAt_const)).sub
  ((contDiffAt_snd.comp p ((hX.fderiv_right le_rfl).clm_apply contDiffAt_const)).mul
    ((hu.fderiv_right le_rfl).clm_apply contDiffAt_const))

private lemma posDet_pullSecond_reg {n : ℕ} {X : Plane → Plane} {u : Scalar} {p : Plane}
    (hX : ContDiffAt ℝ ((n : WithTop ℕ∞) + 1) X p) (hu : ContDiffAt ℝ ((n : WithTop ℕ∞) + 1) u p) :
    ContDiffAt ℝ n (pullSecond X u) p :=
  ((contDiffAt_fst.comp p ((hX.fderiv_right le_rfl).clm_apply contDiffAt_const)).neg.mul
    ((hu.fderiv_right le_rfl).clm_apply contDiffAt_const)).add
  ((contDiffAt_fst.comp p ((hX.fderiv_right le_rfl).clm_apply contDiffAt_const)).mul
    ((hu.fderiv_right le_rfl).clm_apply contDiffAt_const))

private lemma posDet_op_reg {n : ℕ} {X : Plane → Plane} {u v : Scalar} {p : Plane}
    (hX : ContDiffAt ℝ ((n : WithTop ℕ∞) + 1) X p) (hu : ContDiffAt ℝ ((n : WithTop ℕ∞) + 1) u p)
    (hv : ContDiffAt ℝ ((n : WithTop ℕ∞) + 1) v p) :
    ContDiffAt ℝ n (chartDivergence X u v) p ∧ ContDiffAt ℝ n (chartCurl X u v) p :=
  ⟨(posDet_pullFirst_reg hX hu).add (posDet_pullSecond_reg hX hv),
    (posDet_pullSecond_reg hX hu).sub ((contDiffAt_const.mul (contDiffAt_fst.comp p
      (hX.of_le (le_add_of_nonneg_right (zero_le_one : (0 : WithTop ℕ∞) ≤ 1))))).mul
      (posDet_pullFirst_reg hX hv))⟩

private lemma chart_cutoff_elliptic_energy_C1_posDet {X : Plane → Plane} {l r a b : Plane}
    {jMin jMax : ℝ} {u v χ w₁ w₂ : Scalar}
    (h : PosDetChart X l r jMin jMax) (hab : a ≤ b) {δ : ℝ} (hδ : 0 < δ)
    (hpad : X '' Icc l r ⊆ Icc (a + (δ, δ)) (b - (δ, δ)))
    (hu : ContDiff ℝ 1 u) (hv : ContDiff ℝ 1 v)
    (huZero : ∀ q ∉ X '' Icc l r, u q = 0) (hvZero : ∀ q ∉ X '' Icc l r, v q = 0)
    (hχ : ∀ p ∈ Icc l r, ContDiffAt ℝ 1 χ p)
    (hw₁ : ∀ p ∈ Icc l r, ContDiffAt ℝ 1 w₁ p) (hw₂ : ∀ p ∈ Icc l r, ContDiffAt ℝ 1 w₂ p)
    (cut₁ : ∀ p ∈ Icc l r, (u ∘ X) =ᶠ[𝓝 p] fun x => χ x * w₁ x)
    (cut₂ : ∀ p ∈ Icc l r, (v ∘ X) =ᶠ[𝓝 p] fun x => χ x * w₂ x)
    {m K : ℝ} (hm : 0 < m) (hma : m ≤ a.1) (hjMax : 0 < jMax)
    (hB : ∀ p ∈ Icc l r, ‖fderiv ℝ X p‖ ≤ K) :
    let c := min 1 (min (4 * m ^ 2) m)
    (c * jMin) * (∫ p in Icc l r, gradientSquares (fun x => χ x * w₁ x) (fun x => χ x * w₂ x) p) ≤
      4 * K ^ 2 * (max (2 * b.1) 1 * (jMax / jMin ^ 2) *
        (2 * (∫ p in Icc l r, χ p ^ 2 * chartOperatorSquares X w₁ w₂ p) +
         2 * (∫ p in Icc l r, cutoffErrorSquares X χ w₁ w₂ p)) +
        (4 * jMax / m) * (∫ p in Icc l r, (χ p * w₁ p) ^ 2)) := by
  intro c
  let z₁ : Scalar := fun x => χ x * w₁ x
  let z₂ : Scalar := fun x => χ x * w₂ x
  have heq {g : Scalar → Scalar → Scalar}
      (hg : ∀ p ∈ Icc l r, g (u ∘ X) (v ∘ X) p = g z₁ z₂ p) :
      (∫ p in Icc l r, g (u ∘ X) (v ∘ X) p) = ∫ p in Icc l r, g z₁ z₂ p :=
    setIntegral_congr_fun measurableSet_Icc hg
  have hgrad := heq (g := gradientSquares) (fun p hp => by
    simp only [gradientSquares, first, second, z₁, z₂, (cut₁ p hp).fderiv_eq, (cut₂ p hp).fderiv_eq])
  have hop := heq (g := chartOperatorSquares X) (fun p hp => by
    simp only [chartOperatorSquares, chartDivergence, chartCurl, pullFirst, pullSecond, first, second, z₁, z₂,
      (cut₁ p hp).fderiv_eq, (cut₂ p hp).fderiv_eq])
  have hmass : (∫ p in Icc l r, u (X p) ^ 2) = ∫ p in Icc l r, z₁ p ^ 2 := by
    apply setIntegral_congr_fun measurableSet_Icc
    intro p hp
    exact congrArg (fun y : ℝ => y ^ 2) (cut₁ p hp).eq_of_nhds
  have hbase := chart_elliptic_energy_C1_posDet h hab hδ hpad hu hv huZero hvZero hm hma hjMax hB
  dsimp only [c] at hbase ⊢
  rw [hgrad, hop, hmass] at hbase
  have hOp : ContinuousOn (chartOperatorSquares X z₁ z₂) (Icc l r) := fun p hp => by
    have hr := posDet_op_reg ((posDet_contDiffAt h hp).of_le (by norm_num))
      ((hχ p hp).mul (hw₁ p hp)) ((hχ p hp).mul (hw₂ p hp))
    exact ((hr.1.continuousAt.pow 2).add (hr.2.continuousAt.pow 2)).continuousWithinAt
  have hBulk : ContinuousOn (fun p => χ p ^ 2 * chartOperatorSquares X w₁ w₂ p) (Icc l r) := fun p hp => by
    have hr := posDet_op_reg ((posDet_contDiffAt h hp).of_le (by norm_num)) (hw₁ p hp) (hw₂ p hp)
    exact (((hχ p hp).continuousAt.pow 2).mul
      ((hr.1.continuousAt.pow 2).add (hr.2.continuousAt.pow 2))).continuousWithinAt
  have hErr : ContinuousOn (cutoffErrorSquares X χ w₁ w₂) (Icc l r) := fun p hp => by
    have hS := (posDet_pullFirst_reg ((posDet_contDiffAt h hp).of_le (by norm_num)) (hχ p hp)).continuousAt
    have hZ := (posDet_pullSecond_reg ((posDet_contDiffAt h hp).of_le (by norm_num)) (hχ p hp)).continuousAt
    have hd := (hS.mul (hw₁ p hp).continuousAt).add (hZ.mul (hw₂ p hp).continuousAt)
    have hc' := (hZ.mul (hw₁ p hp).continuousAt).sub
      ((((continuousAt_const (y := (2 : ℝ))).mul (posDet_contDiffAt h hp).continuousAt.fst).mul hS).mul
        (hw₂ p hp).continuousAt)
    exact ((hd.pow 2).add (hc'.pow 2)).continuousWithinAt
  have hBound := posDet_rect_mono hOp ((continuousOn_const.mul hBulk).add (continuousOn_const.mul hErr))
    (fun p hp => chartOperator_cutoff_bound ((hχ p hp).differentiableAt (by norm_num))
      ((hw₁ p hp).differentiableAt (by norm_num)) ((hw₂ p hp).differentiableAt (by norm_num)))
  change (∫ p in Icc l r, chartOperatorSquares X z₁ z₂ p) ≤
    ∫ p in Icc l r, 2 * (χ p ^ 2 * chartOperatorSquares X w₁ w₂ p) +
      2 * cutoffErrorSquares X χ w₁ w₂ p at hBound
  rw [integral_add ((hBulk.integrableOn_compact isCompact_Icc).const_mul 2)
    ((hErr.integrableOn_compact isCompact_Icc).const_mul 2), integral_const_mul, integral_const_mul] at hBound
  refine hbase.trans ?_
  have hmax : 0 ≤ max (2 * b.1) 1 * (jMax / jMin ^ 2) :=
    mul_nonneg (zero_le_one.trans (le_max_right _ _)) (div_nonneg hjMax.le (sq_nonneg _))
  gcongr

private lemma jet_smooth_1 (J : JetIndex) {u : Scalar} {p : Plane} (hu : ContDiffAt ℝ 3 u p) :
    ContDiffAt ℝ 1 (jet J u) p := by
  have hD {n : ℕ} (i : Bool) {f : Scalar} (hf : ContDiffAt ℝ ((n : WithTop ℕ∞) + 1) f p) :
      ContDiffAt ℝ n (D i f) p := by
    cases i <;> exact (hf.fderiv_right le_rfl).clm_apply contDiffAt_const
  rcases J with _ | (i | ⟨i, j⟩)
  · exact hu.of_le (by norm_num)
  · exact hD i (hu.of_le (by norm_num))
  · exact hD i (hD (n := 2) j hu)

private lemma jet_H2_integrable {u v : Scalar} {l r : Plane}
    (hu : ∀ p ∈ Icc l r, ContDiffAt ℝ 2 u p) (hv : ∀ p ∈ Icc l r, ContDiffAt ℝ 2 v p) :
    IntegrableOn (H2Squares u v) (Icc l r) := by
  unfold IntegrableOn H2Squares
  apply integrable_finsetSum; intro J _
  apply ContinuousOn.integrableOn_compact isCompact_Icc; intro p hp
  have hc {f : Scalar} (hf : ContDiffAt ℝ 2 f p) : ContinuousAt (jet J f) p := by
    have hD {n : ℕ} (i : Bool) {g : Scalar} (hg : ContDiffAt ℝ ((n : WithTop ℕ∞) + 1) g p) :
        ContDiffAt ℝ n (D i g) p := by
      cases i <;> exact (hg.fderiv_right le_rfl).clm_apply contDiffAt_const
    rcases J with _ | (i | ⟨i, j⟩)
    · exact hf.continuousAt
    · exact (hD (n := 1) i hf).continuousAt
    · exact (hD (n := 0) i (hD (n := 1) j hf)).continuousAt
  exact (((hc (hu p hp)).pow 2).add ((hc (hv p hp)).pow 2)).continuousWithinAt

private lemma interior_H3_squared_C3_posDet {X : Plane → Plane} {l r a b l' r' : Plane}
    {jMin jMax : ℝ} {χ u v : Scalar}
    (h : PosDetChart X l r jMin jMax) (hab : a ≤ b) {δ : ℝ} (hδ : 0 < δ)
    (hpad : X '' Icc l r ⊆ Icc (a + (δ, δ)) (b - (δ, δ)))
    (hsub : Icc l' r' ⊆ Icc l r)
    (hX₃ : ∀ p ∈ Icc l r, ContDiffAt ℝ 3 X p)
    (hχ : ∀ p ∈ Icc l r, ContDiffAt ℝ 1 χ p)
    (hu : ∀ p ∈ Icc l r, ContDiffAt ℝ 3 u p) (hv : ∀ p ∈ Icc l r, ContDiffAt ℝ 3 v p)
    (hOne : ∀ p ∈ Icc l' r', χ =ᶠ[𝓝 p] (fun _ => 1))
    (hχAbs : ∀ p ∈ Icc l r, |χ p| ≤ 1)
    (extensions : ∀ J : JetIndex, Nonempty (C1Extension X l r
      (fun p => χ p * jet J u p) (fun p => χ p * jet J v p)))
    {m K C G : ℝ} (hm : 0 < m) (hma : m ≤ a.1) (hjMax : 0 < jMax)
    (hK : ∀ p ∈ Icc l r, ‖fderiv ℝ X p‖ ≤ K)
    (hG : ∀ p ∈ Icc l r, first χ p ^ 2 + second χ p ^ 2 ≤ G ^ 2)
    (hC₁ : ∀ p ∈ Icc l r, ∀ (k : Bool) ij,
      |D k (divRow X ij) p| ≤ C ∧ |D k (curlRow X ij) p| ≤ C)
    (hC₂ : ∀ p ∈ Icc l r, ∀ (k j : Bool) ij,
      |D k (D j (divRow X ij)) p| ≤ C ∧ |D k (D j (curlRow X ij)) p| ≤ C) :
    let c := min 1 (min (4 * m ^ 2) m) * jMin
    let A := max (2 * b.1) 1 * (jMax / jMin ^ 2)
    let E := 4 * K ^ 2 * (2 + 4 * b.1 ^ 2)
    c * (∫ p in Icc l' r', H3Squares u v p) ≤
      c * (∫ p in Icc l r, H2Squares u v p) +
      28 * K ^ 2 * (A * (16 * (∫ p in Icc l r, H2Squares (chartDivergence X u v) (chartCurl X u v) p) +
        (384 * C ^ 2 + 2 * E * G ^ 2) * (∫ p in Icc l r, H2Squares u v p)) +
        (4 * jMax / m) * (∫ p in Icc l r, H2Squares u v p)) := by
  intro c A E
  have hbox := hpad.trans (posDet_padded_subset hδ.le)
  let UW := ∫ p in Icc l r, H2Squares u v p
  let UL := ∫ p in Icc l r, H2Squares (chartDivergence X u v) (chartCurl X u v) p
  let RHS := 4 * K ^ 2 * (A * (16 * UL + (384 * C ^ 2 + 2 * E * G ^ 2) * UW) + (4 * jMax / m) * UW)
  have hc0 : 0 < min 1 (min (4 * m ^ 2) m) := lt_min zero_lt_one (lt_min (by positivity) hm)
  have hc : 0 ≤ c := mul_nonneg hc0.le h.hjMin.le
  have hA : 0 ≤ A := mul_nonneg (zero_le_one.trans (le_max_right _ _)) (div_nonneg hjMax.le (sq_nonneg _))
  have hE : 0 ≤ E := by dsimp only [E]; positivity
  have hu₂ (p : Plane) (hp : p ∈ Icc l r) : ContDiffAt ℝ 2 u p := (hu p hp).of_le (by norm_num)
  have hv₂ (p : Plane) (hp : p ∈ Icc l r) : ContDiffAt ℝ 2 v p := (hv p hp).of_le (by norm_num)
  have hOp p hp := posDet_op_reg (hX₃ p hp) (hu p hp) (hv p hp)
  have hIW := jet_H2_integrable hu₂ hv₂
  have hIL := jet_H2_integrable (fun p hp => (hOp p hp).1) (fun p hp => (hOp p hp).2)
  have hGrad (J : JetIndex) : IntegrableOn (gradientSquares (jet J u) (jet J v)) (Icc l' r') := by
    apply ContinuousOn.integrableOn_compact isCompact_Icc; intro p hp
    exact (posDet_gradient_continuousAt (jet_smooth_1 J (hu p (hsub hp)))
      (jet_smooth_1 J (hv p (hsub hp)))).continuousWithinAt
  have hMass : IntegrableOn (pairSquares u v) (Icc l r) := by
    apply ContinuousOn.integrableOn_compact isCompact_Icc; intro p hp
    exact (((hu p hp).continuousAt.pow 2).add ((hv p hp).continuousAt.pow 2)).continuousWithinAt
  have hMass_le (J : JetIndex) (p : Plane) : pairSquares (jet J u) (jet J v) p ≤ H2Squares u v p :=
    Finset.single_le_sum (f := fun I => pairSquares (jet I u) (jet I v) p)
      (fun _ _ => add_nonneg (sq_nonneg _) (sq_nonneg _)) (Finset.mem_univ J)
  have perJet (J : JetIndex) : c * (∫ p in Icc l' r', gradientSquares (jet J u) (jet J v) p) ≤ RHS := by
    let U := jet J u
    let V := jet J v
    let Ext := Classical.choice (extensions J)
    have hU (p : Plane) (hp : p ∈ Icc l r) : ContDiffAt ℝ 1 U p := jet_smooth_1 J (hu p hp)
    have hV (p : Plane) (hp : p ∈ Icc l r) : ContDiffAt ℝ 1 V p := jet_smooth_1 J (hv p hp)
    have hχsq (p : Plane) (hp : p ∈ Icc l r) : χ p ^ 2 ≤ 1 := by
      simpa only [sq_abs, one_pow] using pow_le_pow_left₀ (abs_nonneg _) (hχAbs p hp) 2
    have hBulkInt : IntegrableOn (fun p => χ p ^ 2 * chartOperatorSquares X U V p) (Icc l r) := by
      apply ContinuousOn.integrableOn_compact isCompact_Icc; intro p hp
      have hr := posDet_op_reg ((hX₃ p hp).of_le (by norm_num)) (hU p hp) (hV p hp)
      exact (((hχ p hp).continuousAt.pow 2).mul
        ((hr.1.continuousAt.pow 2).add (hr.2.continuousAt.pow 2))).continuousWithinAt
    have hErrInt : IntegrableOn (cutoffErrorSquares X χ U V) (Icc l r) := by
      apply ContinuousOn.integrableOn_compact isCompact_Icc; intro p hp
      have hS := (posDet_pullFirst_reg ((hX₃ p hp).of_le (by norm_num)) (hχ p hp)).continuousAt
      have hZ := (posDet_pullSecond_reg ((hX₃ p hp).of_le (by norm_num)) (hχ p hp)).continuousAt
      have hd := (hS.mul (hU p hp).continuousAt).add (hZ.mul (hV p hp).continuousAt)
      have hc' := (hZ.mul (hU p hp).continuousAt).sub
        ((((continuousAt_const (y := (2 : ℝ))).mul (hX₃ p hp).continuousAt.fst).mul hS).mul (hV p hp).continuousAt)
      exact ((hd.pow 2).add (hc'.pow 2)).continuousWithinAt
    have hLowInt : IntegrableOn (fun p => (χ p * U p) ^ 2) (Icc l r) := by
      apply ContinuousOn.integrableOn_compact isCompact_Icc; intro p hp
      exact (((hχ p hp).continuousAt.mul (hU p hp).continuousAt).pow 2).continuousWithinAt
    have hCutGrad : IntegrableOn (gradientSquares (fun p => χ p * U p) (fun p => χ p * V p)) (Icc l r) := by
      apply ContinuousOn.integrableOn_compact isCompact_Icc; intro p hp
      exact (posDet_gradient_continuousAt ((hχ p hp).mul (hU p hp))
        ((hχ p hp).mul (hV p hp))).continuousWithinAt
    have hRHSBulk : IntegrableOn (fun p => 8 * H2Squares (chartDivergence X u v) (chartCurl X u v) p +
        192 * C ^ 2 * H2Squares u v p) (Icc l r) :=
      (hIL.const_mul 8).add (hIW.const_mul (192 * C ^ 2))
    have hbulk : (∫ p in Icc l r, χ p ^ 2 * chartOperatorSquares X U V p) ≤
        8 * UL + 192 * C ^ 2 * UW := by
      have hM : (∫ p in Icc l r, χ p ^ 2 * chartOperatorSquares X U V p) ≤
          ∫ p in Icc l r, 8 * H2Squares (chartDivergence X u v) (chartCurl X u v) p +
            192 * C ^ 2 * H2Squares u v p :=
        integral_mono_ae hBulkInt hRHSBulk
          ((ae_restrict_iff' measurableSet_Icc).2 (Eventually.of_forall fun p hp => by
            have hn : 0 ≤ chartOperatorSquares X U V p := by unfold chartOperatorSquares; positivity
            have hmul := mul_le_mul_of_nonneg_right (hχsq p hp) hn
            exact (by simpa only [one_mul] using hmul : _ ≤ chartOperatorSquares X U V p).trans
              (jet_operator_square_bound J (hX₃ p hp) (hu p hp) (hv p hp) (hC₁ p hp) (hC₂ p hp))))
      rw [integral_add (hIL.const_mul 8) (hIW.const_mul (192 * C ^ 2)),
        integral_const_mul, integral_const_mul] at hM
      exact hM
    have hRHSErr : IntegrableOn (fun p => (E * G ^ 2) * H2Squares u v p) (Icc l r) :=
      hIW.const_mul (E * G ^ 2)
    have herr : (∫ p in Icc l r, cutoffErrorSquares X χ U V p) ≤ (E * G ^ 2) * UW := by
      have hM : (∫ p in Icc l r, cutoffErrorSquares X χ U V p) ≤
          ∫ p in Icc l r, (E * G ^ 2) * H2Squares u v p :=
        integral_mono_ae hErrInt hRHSErr
          ((ae_restrict_iff' measurableSet_Icc).2 (Eventually.of_forall fun p hp => by
            have hs := hbox (mem_image_of_mem X hp)
            have hsAbs : |(X p).1| ≤ b.1 := by
              rw [abs_of_pos (hm.trans_le (hma.trans hs.1.1))]
              exact hs.2.1
            calc
              _ ≤ E * (first χ p ^ 2 + second χ p ^ 2) * pairSquares U V p :=
                cutoff_error_derivative_bound (hK p hp) hsAbs
              _ ≤ (E * G ^ 2) * pairSquares U V p :=
                mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hG p hp) hE)
                  (by unfold pairSquares; positivity)
              _ ≤ _ := mul_le_mul_of_nonneg_left (hMass_le J p) (by positivity)))
      rwa [integral_const_mul] at hM
    have hlow : (∫ p in Icc l r, (χ p * U p) ^ 2) ≤ UW := by
      change (∫ p in Icc l r, (χ p * U p) ^ 2) ≤ ∫ p in Icc l r, H2Squares u v p
      refine integral_mono_ae hLowInt hIW
        ((ae_restrict_iff' measurableSet_Icc).2 (Eventually.of_forall fun p hp => ?_))
      have hmul := mul_le_mul_of_nonneg_right (hχsq p hp) (sq_nonneg (U p))
      have hmass : U p ^ 2 + V p ^ 2 ≤ H2Squares u v p := hMass_le J p
      dsimp only
      rw [mul_pow]
      linarith only [hmul, hmass, sq_nonneg (V p)]
    have hgradEq : (∫ p in Icc l' r', gradientSquares U V p) =
        ∫ p in Icc l' r', gradientSquares (fun x => χ x * U x) (fun x => χ x * V x) p := by
      apply setIntegral_congr_fun measurableSet_Icc; intro p hp
      have hEq₁ : (fun x => χ x * U x) =ᶠ[𝓝 p] U := by
        filter_upwards [hOne p hp] with x hx; simp [hx]
      have hEq₂ : (fun x => χ x * V x) =ᶠ[𝓝 p] V := by
        filter_upwards [hOne p hp] with x hx; simp [hx]
      simp only [gradientSquares, first, second, hEq₁.fderiv_eq, hEq₂.fderiv_eq]
    have hgradLarger := setIntegral_mono_set hCutGrad
      (Eventually.of_forall (fun p => by unfold gradientSquares; positivity))
      (Eventually.of_forall hsub)
    have hcut := chart_cutoff_elliptic_energy_C1_posDet h hab hδ hpad Ext.uSmooth Ext.vSmooth
      Ext.uZero Ext.vZero hχ hU hV Ext.uPull Ext.vPull hm hma hjMax hK
    rw [hgradEq]
    apply (mul_le_mul_of_nonneg_left hgradLarger hc).trans
    apply hcut.trans
    have htotalA := mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left hbulk (by norm_num : (0 : ℝ) ≤ 2))
      (mul_le_mul_of_nonneg_left herr (by norm_num : (0 : ℝ) ≤ 2))) hA
    have htotalB := mul_le_mul_of_nonneg_left hlow (show 0 ≤ 4 * jMax / m by positivity)
    exact mul_le_mul_of_nonneg_left ((add_le_add htotalA htotalB).trans_eq (by ring)) (by positivity)
  have hSum : (∑ J : JetIndex, c * (∫ p in Icc l' r', gradientSquares (jet J u) (jet J v) p)) ≤ 7 * RHS := by
    calc
      _ ≤ ∑ _J : JetIndex, RHS := Finset.sum_le_sum fun J _ => perJet J
      _ = _ := by simp [JetIndex]
  rw [← Finset.mul_sum, ← integral_finsetSum Finset.univ (fun J _ => hGrad J)] at hSum
  have hMassL := setIntegral_mono_set hMass
    (Eventually.of_forall (fun p => by unfold pairSquares; positivity)) (Eventually.of_forall hsub)
  have hMassH2 := integral_mono_ae hMass hIW
    ((ae_restrict_iff' measurableSet_Icc).2 (Eventually.of_forall fun p _ => hMass_le none p))
  have hMassC := mul_le_mul_of_nonneg_left (hMassL.trans hMassH2) hc
  unfold H3Squares
  rw [integral_add (hMass.mono_set hsub) (integrable_finsetSum Finset.univ (fun J _ => hGrad J)), mul_add]
  change _ ≤ c * UW + _
  exact (add_le_add hMassC hSum).trans_eq (by dsimp only [RHS, UL, UW]; ring)

/-- Generalized `uniform_inset_divCurl_H3` for `PosDetChart`: gives the interior `H³` norm bound
`H3(Q_σ) ≤ J_const * (operatorH2 X Q_s + (1 + 1/(σ - s)) * fieldH2 Q_s)` uniformly in `0 ≤ s < σ`. -/
lemma uniform_inset_divCurl_H3_posDet {X : Plane → Plane} {l r a b : Plane} {jMin jMax : ℝ}
    (chart : PosDetChart X l r jMin jMax) (hab : a ≤ b) {δ : ℝ} (hδ : 0 < δ)
    (hpad : X '' Icc l r ⊆ Icc (a + (δ, δ)) (b - (δ, δ)))
    (hX : ∀ p ∈ Icc l r, ContDiffAt ℝ 3 X p)
    {m K C : ℝ} (hm : 0 < m) (hma : m ≤ a.1)
    (hK : ∀ p ∈ Icc l r, ‖fderiv ℝ X p‖ ≤ K)
    (hC₁ : ∀ p ∈ Icc l r, ∀ (k : Bool) ij,
      |D k (divRow X ij) p| ≤ C ∧ |D k (curlRow X ij) p| ≤ C)
    (hC₂ : ∀ p ∈ Icc l r, ∀ (k j : Bool) ij,
      |D k (D j (divRow X ij)) p| ≤ C ∧ |D k (D j (curlRow X ij)) p| ≤ C) :
    ∃ A > 0, ∀ {s σ : ℝ}, 0 ≤ s → s < σ →
      ∀ {u v : Scalar},
      ClassicalH3 (lowerInset l s) (upperInset r s) u →
      ClassicalH3 (lowerInset l s) (upperInset r s) v →
      H3 (lowerInset l σ) (upperInset r σ) u v ≤ A *
        ((H2 (lowerInset l s) (upperInset r s) (chartDivergence X u v) +
          H2 (lowerInset l s) (upperInset r s) (chartCurl X u v)) +
        (1 + 1 / (σ - s)) *
          (H2 (lowerInset l s) (upperInset r s) u + H2 (lowerInset l s) (upperInset r s) v)) := by
  classical
  by_cases hEmpty : (Icc l r).Nonempty
  swap
  · refine ⟨1, zero_lt_one, ?_⟩
    intro s σ hs hsσ u v _ _
    have hSub : Icc (lowerInset l σ) (upperInset r σ) ⊆ Icc l r :=
      slab_subset (hs.trans hsσ.le)
    have hEmpσ : Icc (lowerInset l σ) (upperInset r σ) = ∅ :=
      eq_empty_iff_forall_notMem.mpr fun p hp => hEmpty ⟨p, hSub hp⟩
    have hH3_0 : H3 (lowerInset l σ) (upperInset r σ) u v = 0 := by
      unfold H3; rw [hEmpσ]; simp
    rw [hH3_0, one_mul]
    exact add_nonneg (add_nonneg (H2_nonnegative _ _ _) (H2_nonnegative _ _ _))
      (mul_nonneg (add_nonneg zero_le_one (div_nonneg zero_le_one (sub_pos.mpr hsσ).le))
        (add_nonneg (H2_nonnegative _ _ _) (H2_nonnegative _ _ _)))
  obtain ⟨p₀, hp₀⟩ := hEmpty
  have hjMax : 0 < jMax := chart.hjMin.trans_le ((chart.det_bounds p₀ hp₀).1.trans (chart.det_bounds p₀ hp₀).2)
  obtain ⟨Cχ, hCχ, hcutoff⟩ := RectangleCutoff.exists_rectangle_inset_cutoff
  let c := min 1 (min (4 * m ^ 2) m) * jMin
  have hc0 : 0 < min 1 (min (4 * m ^ 2) m) := lt_min zero_lt_one (lt_min (by positivity) hm)
  have hc : 0 < c := mul_pos hc0 chart.hjMin
  let A_op := max (2 * b.1) 1 * (jMax / jMin ^ 2)
  let E_op := 4 * K ^ 2 * (2 + 4 * b.1 ^ 2)
  let a_coef := 28 * K ^ 2 * A_op * 16
  let b_coef := c + 28 * K ^ 2 * (A_op * (384 * C ^ 2 + 2 * E_op * Cχ) + 4 * jMax / m)
  let M_coef := max a_coef b_coef + 1
  have ha_coef : 0 ≤ a_coef := by dsimp only [a_coef, A_op]; positivity
  have hb_coef : 0 ≤ b_coef := by dsimp only [b_coef, A_op, E_op]; positivity
  have hM_pos : 0 < M_coef := by dsimp only [M_coef]; linarith [le_max_left a_coef b_coef]
  refine ⟨Real.sqrt ((M_coef + M_coef) / c), Real.sqrt_pos.2 (by positivity), ?_⟩
  intro s σ hs hsσ u v hu hv
  let l' := lowerInset l s
  let r' := upperInset r s
  let η := σ - s
  have hη : 0 < η := sub_pos.mpr hsσ
  have hsub' : Icc l' r' ⊆ Icc l r := slab_subset hs
  let subchart : PosDetChart X l' r' jMin jMax :=
    ⟨chart.domain, chart.open_domain, hsub'.trans chart.contains_rect, chart.smooth,
      chart.injective_on.mono hsub', chart.hjMin, fun p hp => chart.det_bounds p (hsub' hp)⟩
  have hpad' : X '' Icc l' r' ⊆ Icc (a + (δ, δ)) (b - (δ, δ)) := (image_mono hsub').trans hpad
  obtain ⟨χ, hχ, hVal, hSupp, hOne, hDerivative⟩ := hcutoff l' r' η hη
  let K_buf := Icc (l' + (η / 4, η / 4)) (r' - (η / 4, η / 4))
  have hKin : K_buf ⊆ interior (Icc l' r') := fun p hp => by
    rcases hp with ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩
    change l'.1 + η / 4 ≤ p.1 at h1
    change l'.2 + η / 4 ≤ p.2 at h2
    change p.1 ≤ r'.1 - η / 4 at h3
    change p.2 ≤ r'.2 - η / 4 at h4
    apply mem_interior_iff_mem_nhds.mpr
    have hN : (Ioo l'.1 r'.1 ×ˢ Ioo l'.2 r'.2) ∈ 𝓝 p :=
      (isOpen_Ioo.prod isOpen_Ioo).mem_nhds
        ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
    exact Filter.mem_of_superset hN fun _ hp' =>
      ⟨⟨hp'.1.1.le, hp'.2.1.le⟩, ⟨hp'.1.2.le, hp'.2.2.le⟩⟩
  have hsub_inset : Icc (l' + (η, η)) (r' - (η, η)) ⊆ Icc l' r' := fun p hp => by
    rcases hp with ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩
    change l'.1 + η ≤ p.1 at h1
    change l'.2 + η ≤ p.2 at h2
    change p.1 ≤ r'.1 - η at h3
    change p.2 ≤ r'.2 - η at h4
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  have hl_eq : l' + (η, η) = lowerInset l σ := by ext <;> [change l.1 + s + (σ - s) = l.1 + σ; change l.2 + s + (σ - s) = l.2 + σ] <;> ring
  have hr_eq : r' - (η, η) = upperInset r σ := by ext <;> [change r.1 - s - (σ - s) = r.1 - σ; change r.2 - s - (σ - s) = r.2 - σ] <;> ring
  have hχ₁ : ∀ p ∈ Icc l' r', ContDiffAt ℝ 1 χ p := fun _ _ =>
    (hχ.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞))).contDiffAt
  have hExt : ∀ J : JetIndex, Nonempty (C1Extension X l' r' (fun p => χ p * jet J u p) (fun p => χ p * jet J v p)) := fun J => by
    have hSuppJ (w : Scalar) : Function.support (fun p => χ p * jet J w p) ⊆ K_buf := fun p hp =>
      hSupp (fun h0 => hp (show χ p * jet J w p = 0 by rw [h0, zero_mul]))
    obtain ⟨U, hU, hUz, hUp⟩ := exists_physical_zero_extension_posDet subchart isCompact_Icc hKin (hSuppJ u)
      (fun p hp => (hχ₁ p hp).mul (jet_smooth_1 J (hu p hp)))
    obtain ⟨V, hV, hVz, hVp⟩ := exists_physical_zero_extension_posDet subchart isCompact_Icc hKin (hSuppJ v)
      (fun p hp => (hχ₁ p hp).mul (jet_smooth_1 J (hv p hp)))
    exact ⟨⟨U, V, hU, hV, hUz, hVz, hUp, hVp⟩⟩
  have hSq : (Real.sqrt (Cχ / η ^ 2)) ^ 2 = Cχ / η ^ 2 := Real.sq_sqrt (by positivity)
  have hEst := interior_H3_squared_C3_posDet subchart hab hδ hpad' hsub_inset
    (fun p hp => hX p (hsub' hp)) hχ₁ hu hv hOne
    (fun p _ => (abs_of_nonneg (hVal p).1).symm ▸ (hVal p).2) hExt hm hma hjMax
    (fun p hp => hK p (hsub' hp))
    (fun p hp => show _ ≤ (Real.sqrt (Cχ / η ^ 2)) ^ 2 by rw [hSq]; exact hDerivative p)
    (fun p hp => hC₁ p (hsub' hp)) (fun p hp => hC₂ p (hsub' hp))
  rw [hl_eq, hr_eq, hSq] at hEst
  have hu₂ : ClassicalH2 l' r' u := fun p hp => (hu p hp).of_le (by norm_num)
  have hv₂ : ClassicalH2 l' r' v := fun p hp => (hv p hp).of_le (by norm_num)
  have hOp p hp := posDet_op_reg (hX p (hsub' hp)) (hu p hp) (hv p hp)
  have hUW_pos : 0 ≤ ∫ p in Icc l' r', H2Squares u v p :=
    integral_nonneg fun p => Finset.sum_nonneg fun J _ => add_nonneg (sq_nonneg _) (sq_nonneg _)
  have hUL_pos : 0 ≤ ∫ p in Icc l' r', H2Squares (chartDivergence X u v) (chartCurl X u v) p :=
    integral_nonneg fun p => Finset.sum_nonneg fun J _ => add_nonneg (sq_nonneg _) (sq_nonneg _)
  have he_gap : 1 + (η ^ 2)⁻¹ ≤ (1 + 1 / η) ^ 2 := by
    rw [← inv_pow, ← one_div]; nlinarith [div_nonneg zero_le_one hη.le]
  have hEnergy : c * (∫ p in Icc (lowerInset l σ) (upperInset r σ), H3Squares u v p) ≤
      M_coef * (∫ p in Icc l' r', H2Squares (chartDivergence X u v) (chartCurl X u v) p) +
      M_coef * (1 + 1 / η) ^ 2 * (∫ p in Icc l' r', H2Squares u v p) := by
    let UL := ∫ p in Icc l' r', H2Squares (chartDivergence X u v) (chartCurl X u v) p
    let UW := ∫ p in Icc l' r', H2Squares u v p
    have haM : a_coef ≤ M_coef := (le_max_left _ _).trans (le_add_of_nonneg_right zero_le_one)
    have hbM : b_coef ≤ M_coef := (le_max_right _ _).trans (le_add_of_nonneg_right zero_le_one)
    have hAlg : c * UW + 28 * K ^ 2 * (A_op * (16 * UL + (384 * C ^ 2 + 2 * E_op * (Cχ / η ^ 2)) * UW) +
          (4 * jMax / m) * UW) ≤
        M_coef * UL + M_coef * (1 + (η ^ 2)⁻¹) * UW := by
      have hCχ_le : 28 * K ^ 2 * (A_op * (2 * E_op * (Cχ / η ^ 2))) ≤ M_coef * (η ^ 2)⁻¹ := by
        rw [div_eq_mul_inv]
        have h1 : 28 * K ^ 2 * (A_op * (2 * E_op * Cχ)) ≤ b_coef := by
          dsimp only [b_coef]
          have h0 : 0 ≤ c + 28 * K ^ 2 * (A_op * (384 * C ^ 2)) + 28 * K ^ 2 * (4 * jMax / m) := by
            dsimp only [A_op]; positivity
          nlinarith
        have h2 : 28 * K ^ 2 * (A_op * (2 * E_op * Cχ)) ≤ M_coef := h1.trans hbM
        calc
          28 * K ^ 2 * (A_op * (2 * E_op * (Cχ * (η ^ 2)⁻¹))) =
              (28 * K ^ 2 * (A_op * (2 * E_op * Cχ))) * (η ^ 2)⁻¹ := by ring
          _ ≤ M_coef * (η ^ 2)⁻¹ := mul_le_mul_of_nonneg_right h2 (by positivity)
      have hB_le : c + 28 * K ^ 2 * (A_op * (384 * C ^ 2) + 4 * jMax / m) ≤ M_coef := by
        have h1 : c + 28 * K ^ 2 * (A_op * (384 * C ^ 2) + 4 * jMax / m) ≤ b_coef := by
          dsimp only [b_coef]
          have h0 : 0 ≤ 28 * K ^ 2 * (A_op * (2 * E_op * Cχ)) := by dsimp only [A_op, E_op]; positivity
          linarith
        exact h1.trans hbM
      have h1 : a_coef * UL ≤ M_coef * UL := mul_le_mul_of_nonneg_right haM hUL_pos
      have h2 := add_le_add (mul_le_mul_of_nonneg_right hB_le hUW_pos)
        (mul_le_mul_of_nonneg_right hCχ_le hUW_pos)
      calc
        _ = a_coef * UL + ((c + 28 * K ^ 2 * (A_op * (384 * C ^ 2) + 4 * jMax / m)) * UW +
            (28 * K ^ 2 * (A_op * (2 * E_op * (Cχ / η ^ 2)))) * UW) := by
          dsimp only [a_coef]; ring
        _ ≤ M_coef * UL + (M_coef * UW + (M_coef * (η ^ 2)⁻¹) * UW) := add_le_add h1 h2
        _ = M_coef * UL + M_coef * (1 + (η ^ 2)⁻¹) * UW := by ring
    exact hEst.trans (hAlg.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left he_gap hM_pos.le) hUW_pos)))
  exact H3_from_squared hc hM_pos.le hM_pos.le (div_nonneg zero_le_one hη.le) hu₂ hv₂
    (fun p hp => (hOp p hp).1) (fun p hp => (hOp p hp).2) hEnergy

end

end CurrentEuler.AppendixB
