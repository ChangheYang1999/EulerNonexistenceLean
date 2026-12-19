import FullRegularityBootstrap
import ActualBackwardIdentity
import FundamentalMatrix
import ParametricJetContinuity

open Set Filter MeasureTheory
open scoped Topology ContDiff Interval

namespace EulerNonexistence.FullChartNormalInduction

open FullRegularityBootstrap CharacteristicBootstrap ParametricJetContinuity

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- The finite-time driver at normal order `j`. -/
noncomputable def chartDriver
    (β φ : ℝ → ℝ → ℝ) (H : ℝ × ℝ → E) (j : ℕ) (p : ℝ × ℝ) (u : ℝ) : E :=
  (β u p.2)^j • normalJet j H (backwardChart (β u) (φ u) p)

omit [CompleteSpace E] in
private theorem driver_continuousOn_halfline
    {β φ : ℝ → ℝ → ℝ} {H : ℝ × ℝ → E} {j : ℕ}
    {P : Set (ℝ × ℝ)} {p : ℝ × ℝ}
    (hp : p ∈ P)
    (hβcont : ContinuousOn (fun z : (ℝ × ℝ) × ℝ => β z.2 z.1.2) (P ×ˢ Ici 0))
    (hχcont : ContinuousOn (fun z : (ℝ × ℝ) × ℝ =>
      backwardChart (β z.2) (φ z.2) z.1) (P ×ˢ Ici 0))
    (hTrap : ∀ u ≥ 0, MapsTo (backwardChart (β u) (φ u)) P P)
    (hH : ContinuousOn (normalJet j H) P) :
    ContinuousOn (chartDriver β φ H j p) (Ici 0) := by
  have hEmb : Continuous (fun u : ℝ => (p, u)) := continuous_const.prodMk continuous_id
  have hMaps : MapsTo (fun u : ℝ => (p, u)) (Ici 0) (P ×ˢ Ici 0) := fun _ hu => ⟨hp, hu⟩
  have hχ := hχcont.comp hEmb.continuousOn hMaps
  exact ((hβcont.comp hEmb.continuousOn hMaps).pow j).smul
    (hH.comp hχ (fun u hu => hTrap u hu hp))

omit [CompleteSpace E] in
/-- Finite commutation on the actual open trapped chart. The flow and
the source continuity are restricted to the chart and nonnegative
backward times. -/
theorem chart_finite_commuted_characteristic
    {β φ : ℝ → ℝ → ℝ} {Y H : ℝ × ℝ → E} {j : ℕ}
    {P : Set (ℝ × ℝ)} (hP : IsOpen P)
    (hβ0 : ∀ t, β 0 t = 1) (hφ0 : ∀ t, φ 0 t = t)
    (hβcont : ContinuousOn (fun z : (ℝ × ℝ) × ℝ => β z.2 z.1.2) (P ×ˢ Ici 0))
    (hχcont : ContinuousOn (fun z : (ℝ × ℝ) × ℝ =>
      backwardChart (β z.2) (φ z.2) z.1) (P ×ˢ Ici 0))
    (hTrap : ∀ u ≥ 0, MapsTo (backwardChart (β u) (φ u)) P P)
    (hY : ∀ i < j, ContDiffOn ℝ 1 (normalJet i Y) P)
    (hH : ∀ i ≤ j, ContDiffOn ℝ 1 (normalJet i H) P)
    (hChar : ∀ U ≥ 0, ∀ p ∈ P, Y (backwardChart (β U) (φ U) p) =
      Y p - ∫ u in 0..U, H (backwardChart (β u) (φ u) p)) :
    ∀ U ≥ 0, ∀ p ∈ P, chartDriver β φ Y j p U =
      normalJet j Y p - ∫ u in 0..U, chartDriver β φ H j p u := by
  intro U hU p hp
  let J := (fun x : ℝ => (x,p.2)) ⁻¹' P
  have hJ : IsOpen J := hP.preimage (continuous_id.prodMk continuous_const)
  obtain ⟨a, ha, hBall⟩ := Metric.mem_nhds_iff.mp (hJ.mem_nhds hp)
  let l := p.1-a/2
  let r := p.1+a/2
  have hp' : p.1 ∈ Ioo l r := ⟨by dsimp [l]; linarith, by dsimp [r]; linarith⟩
  have hInside (x : ℝ) (hx : x ∈ Icc l r) : (x,p.2) ∈ P := by
    apply hBall
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    have hxL := hx.1
    have hxR := hx.2
    dsimp [l, r] at hxL hxR
    exact ⟨by linarith, by linarith⟩
  let e (z : ℝ × ℝ) : (ℝ × ℝ) × ℝ := ((z.1,p.2),z.2)
  have he : Continuous e := (continuous_fst.prodMk continuous_const).prodMk continuous_snd
  have hE : MapsTo e (Icc l r ×ˢ Icc 0 U) (P ×ˢ Ici 0) :=
    fun z hz => ⟨hInside z.1 hz.1, hz.2.1⟩
  have hβC := hβcont.comp he.continuousOn hE
  have hχC := hχcont.comp he.continuousOn hE
  have hFlowP : MapsTo (fun z : ℝ × ℝ => backwardChart (β z.2) (φ z.2) (z.1,p.2))
      (Icc l r ×ˢ Icc 0 U) P :=
    fun z hz => hTrap z.2 hz.2.1 (hInside z.1 hz.1)
  let B (u : ℝ) := β u p.2
  let YS (u x : ℝ) := Y (x,φ u p.2)
  let HS (u x : ℝ) := H (x,φ u p.2)
  have hYlocal (i : ℕ) (hi : i < j) (u : ℝ) (hu : u ∈ Icc 0 U)
      (x : ℝ) (hx : x ∈ Ioo l r) :
      DifferentiableAt ℝ (iteratedDeriv i (YS u)) (B u*x) := by
    have hc := hTrap u hu.1 (hInside x (Ioo_subset_Icc_self hx))
    have h := normalJet_hasDerivAt hP (hY i hi) hc
    simpa only [normalJet, backwardChart, YS, B, mul_comm] using h.differentiableAt
  have hHlocal (i : ℕ) (hi : i < j) (u : ℝ) (hu : u ∈ Icc 0 U)
      (x : ℝ) (hx : x ∈ Ioo l r) :
      DifferentiableAt ℝ (iteratedDeriv i (HS u)) (B u*x) := by
    have hc := hTrap u hu.1 (hInside x (Ioo_subset_Icc_self hx))
    have h := normalJet_hasDerivAt hP (hH i hi.le) hc
    simpa only [normalJet, backwardChart, HS, B, mul_comm] using h.differentiableAt
  have hCont (i : ℕ) (hi : i ≤ j) : ContinuousOn
      (fun z : ℝ × ℝ => B z.2 ^ i • iteratedDeriv i (HS z.2) (B z.2*z.1))
      (Icc l r ×ˢ Icc 0 U) := by
    have h1 : ContinuousOn (fun z : ℝ × ℝ => β z.2 p.2 ^ i) (Icc l r ×ˢ Icc 0 U) := hβC.pow i
    have h2 : ContinuousOn (fun z : ℝ × ℝ => normalJet i H (backwardChart (β z.2) (φ z.2) (z.1, p.2)))
        (Icc l r ×ˢ Icc 0 U) := (hH i hi).continuousOn.comp hχC hFlowP
    have h : ContinuousOn
        (fun z : ℝ × ℝ => β z.2 p.2 ^ i • normalJet i H (backwardChart (β z.2) (φ z.2) (z.1, p.2)))
        (Icc l r ×ˢ Icc 0 U) :=
      h1.fun_smul h2
    simpa only [normalJet, backwardChart, HS, B, mul_comm] using h
  have hEq (x : ℝ) (hx : x ∈ Ioo l r) :
      YS U (B U*x) = YS 0 x - ∫ u in 0..U, HS u (B u*x) := by
    simpa only [YS, HS, B, backwardChart, hφ0, mul_comm] using
      hChar U hU (x,p.2) (hInside x (Ioo_subset_Icc_self hx))
  have h := ActualBackwardIdentity.local_finite_commuted_characteristic
    hU (hβ0 p.2) hYlocal hHlocal hCont hEq p.1 hp'
  simpa only [chartDriver, normalJet, backwardChart, YS, HS, B, hφ0, mul_comm] using h

/-- The actual triangular transport equation supplies the finite
characteristic identity on the given open trapped chart. -/
theorem chart_finite_characteristic_of_transport
    {β φ : ℝ → ℝ → ℝ} {A f : ℝ → ℝ} {Y H : ℝ × ℝ → E}
    {P : Set (ℝ × ℝ)} (hP : IsOpen P)
    (hβ0 : ∀ t, β 0 t = 1) (hφ0 : ∀ t, φ 0 t = t)
    (hβODE : ∀ p ∈ P, ∀ u ≥ 0,
      HasDerivWithinAt (fun v => β v p.2) (-A (φ u p.2) * β u p.2) (Ici 0) u)
    (hφODE : ∀ p ∈ P, ∀ u ≥ 0,
      HasDerivWithinAt (fun v => φ v p.2) (-f (φ u p.2)) (Ici 0) u)
    (hTrap : ∀ u ≥ 0, MapsTo (backwardChart (β u) (φ u)) P P)
    (hY : ContDiffOn ℝ 1 Y P) (hH : ContinuousOn H P)
    (hTransport : ∀ p ∈ P, fderiv ℝ Y p (A p.2*p.1, f p.2) = H p) :
    ∀ U ≥ 0, ∀ p ∈ P, Y (backwardChart (β U) (φ U) p) =
      Y p - ∫ u in 0..U, H (backwardChart (β u) (φ u) p) := by
  intro U hU p hp
  have hβ : ContinuousOn (fun u => β u p.2) (Ici 0) :=
    fun u hu => (hβODE p hp u hu).continuousWithinAt
  have hφ : ContinuousOn (fun u => φ u p.2) (Ici 0) :=
    fun u hu => (hφODE p hp u hu).continuousWithinAt
  have hFlow : ContinuousOn (fun u => (β u p.2 * p.1, φ u p.2)) (Ici 0) :=
    (hβ.mul continuousOn_const).prodMk hφ
  have hP' (u : ℝ) (hu : 0 ≤ u) : (β u p.2*p.1,φ u p.2) ∈ P := by
    simpa [backwardChart, mul_comm] using hTrap u hu hp
  have h := ActualBackwardIdentity.triangular_transport_finite_characteristic
    hU (hβ0 p.2) (hφ0 p.2) (hβODE p hp) (hφODE p hp)
    (fun u hu => ((hY.contDiffAt (hP.mem_nhds (hP' u hu.1))).differentiableAt one_ne_zero))
    (fun u hu => hTransport _ (hP' u hu.1))
    (hH.comp (hFlow.mono Icc_subset_Ici_self) (fun u hu => hP' u hu.1))
  simpa only [backwardChart, mul_comm] using h


/-- Finite commutation, the exact nonlinear source decomposition, and
the actual inverse variational ODE give the weighted integral identity.
The boundary term vanishes by homogeneous growth and normal contraction. -/
theorem chart_inverse_weighted_representation
    {β φ : ℝ → ℝ → ℝ} {B : E → E} {Y F : ℝ × ℝ → E}
    {K : ℝ → ℝ × ℝ → E →L[ℝ] E} {j r : ℕ} {M κ : ℝ}
    {P : Set (ℝ × ℝ)} (hP : IsOpen P) (hr : 1 ≤ r) (hj : 0 < j)
    (hβ0 : ∀ t, β 0 t = 1) (hφ0 : ∀ t, φ 0 t = t)
    (hβcont : ContinuousOn (fun z : (ℝ × ℝ) × ℝ => β z.2 z.1.2) (P ×ˢ Ici 0))
    (hχcont : ContinuousOn (fun z : (ℝ × ℝ) × ℝ =>
      backwardChart (β z.2) (φ z.2) z.1) (P ×ˢ Ici 0))
    (hTrap : ∀ u ≥ 0, MapsTo (backwardChart (β u) (φ u)) P P)
    (hβ : ∀ p ∈ P, ∀ u ≥ 0, 0 ≤ β u p.2 ∧ β u p.2 ≤ Real.exp (-κ*u))
    (hB : ContDiff ℝ ((r + 1 + j : ℕ) : WithTop ENat) B)
    (hY : ∀ i ≤ j, boundedFullJet r P (normalJet i Y))
    (hF : ∀ i ≤ j + 1, boundedFullJet r P (normalJet i F)) [ProperSpace E]
    (hChar : let H := B ∘ Y + F
      ∀ U ≥ 0, ∀ p ∈ P, Y (backwardChart (β U) (φ U) p) =
        Y p - ∫ u in 0..U, H (backwardChart (β u) (φ u) p))
    (hA : ∀ p ∈ P, ∀ u ≥ 0, ‖fderiv ℝ B (Y (backwardChart (β u) (φ u) p))‖ ≤ M)
    (hK : ∀ p ∈ P, ∀ u ≥ 0, HasDerivWithinAt (fun v => K v p)
      ((K u p).comp (fderiv ℝ B (Y (backwardChart (β u) (φ u) p)))) (Ici 0) u)
    (hK0 : ∀ p ∈ P, K 0 p = ContinuousLinearMap.id ℝ E)
    (hRate : M < (j : ℝ)*κ)
    (hInt : ∀ p ∈ P, IntegrableOn
      (fun u => weightedPullback (β u) (φ u) (K u) (normalSource B j Y F) j p) (Ioi 0)) :
    EqOn (normalJet j Y)
      (fun p => ∫ u in Ioi (0 : ℝ),
        weightedPullback (β u) (φ u) (K u) (normalSource B j Y F) j p) P := by
  intro p hp
  let H := B ∘ Y + F
  let χ (u : ℝ) := backwardChart (β u) (φ u) p
  let A (u : ℝ) := fderiv ℝ B (Y (χ u))
  let X (u : ℝ) := chartDriver β φ Y j p u
  let S (u : ℝ) := chartDriver β φ H j p u
  let Q (u : ℝ) := (β u p.2)^j • normalSource B j Y F (χ u)
  have hH := nonlinear_chart_bounded_normal_jets hP hr hB hY hF
  have hr1 : (1 : WithTop ENat) ≤ (r : WithTop ENat) := by exact_mod_cast hr
  have hX0 : X 0 = normalJet j Y p := by
    simp [X, chartDriver, backwardChart, hβ0, hφ0]
  have hXEq (u : ℝ) (hu : 0 ≤ u) : X u = X 0 - ∫ v in 0..u, S v := by
    rw [hX0]
    exact chart_finite_commuted_characteristic hP hβ0 hφ0 hβcont hχcont hTrap
      (fun i hi => (hY i hi.le).1.of_le hr1) (fun i hi => (hH i hi).1.of_le hr1)
      hChar u hu p hp
  have hS : ContinuousOn S (Ici 0) :=
    driver_continuousOn_halfline hp hβcont hχcont hTrap (hH j le_rfl).1.continuousOn
  have hSplit (u : ℝ) (hu : 0 ≤ u) : S u = A u (X u) + Q u := by
    have hb' : ContDiff ℝ (j : WithTop ENat) B :=
      hB.of_le (by exact_mod_cast (show j ≤ r + 1 + j by omega))
    have hdecomp := normalJet_nonlinear_eq hP hj hb'
      (fun i hi => (hY i hi).1.of_le hr1)
      (fun i hi => (hF i (hi.trans (Nat.le_succ _))).1.of_le hr1) (hTrap u hu hp)
    simp only [S, H, A, X, Q, χ, chartDriver]
    rw [hdecomp, smul_add, map_smul]
  have hD (u : ℝ) (hu : 0 ≤ u) :
      HasDerivWithinAt X (-A u (X u) - Q u) (Ici 0) u := by
    apply (right_deriv_of_characteristic_integral hS hXEq u hu).congr_deriv
    rw [hSplit u hu, neg_add, sub_eq_add_neg]
  obtain ⟨_, C, hC⟩ := hY j le_rfl
  have hJet (u : ℝ) (hu : 0 ≤ u) : ‖normalJet j Y (χ u)‖ ≤ C := by
    simpa only [norm_iteratedFDeriv_zero] using hC 0 (Nat.zero_le _) _ (hTrap u hu hp)
  have hLimit := FundamentalMatrix.contracted_fundamental_boundary_decay j
    (hA p hp) (hK p hp) (hβ p hp) hJet hRate
  have hKernel (u : ℝ) : K u p (Q u) =
      weightedPullback (β u) (φ u) (K u) (normalSource B j Y F) j p := by
    simp only [Q, χ, weightedPullback, map_smul]
  have hQI : IntegrableOn (fun u => K u p (Q u)) (Ioi 0) := by
    simpa only [hKernel] using hInt p hp
  have hRep := infinite_inverse_variation_right (hK p hp) hD hQI (hK0 p hp) hLimit
  simpa only [hX0, hKernel] using hRep


/-- Fixed finite-order estimates for the trapped backward characteristic
and the inverse variational matrix. The constants do not depend on the
normal order in the bootstrap. -/
structure FixedBackwardChartBounds
    (P : Set (ℝ × ℝ)) (r : ℕ) (β φ : ℝ → ℝ → ℝ)
    (K Kb : ℝ → ℝ × ℝ → E →L[ℝ] E) where
  κ : ℝ
  M : ℝ
  dW : ℝ
  dK : ℝ
  dχ : ℝ
  CW : ℝ
  CK : ℝ
  Cχ : ℝ
  kappa_nonneg : 0 ≤ κ
  weight_amplitude_nonneg : 0 ≤ CW
  matrix_amplitude_nonneg : 0 ≤ CK
  chart_amplitude_one_le : 1 ≤ Cχ
  chart_rate_nonneg : 0 ≤ dχ
  beta_zero : ∀ t, β 0 t = 1
  center_zero : ∀ t, φ 0 t = t
  beta_joint : ContinuousOn (fun z : (ℝ × ℝ) × ℝ => β z.2 z.1.2) (P ×ˢ Ici 0)
  chart_joint : ContinuousOn (fun z : (ℝ × ℝ) × ℝ =>
    backwardChart (β z.2) (φ z.2) z.1) (P ×ˢ Ici 0)
  trap : ∀ u ≥ 0, MapsTo (backwardChart (β u) (φ u)) P P
  contraction : ∀ p ∈ P, ∀ u ≥ 0, 0 ≤ β u p.2 ∧ β u p.2 ≤ Real.exp (-κ*u)
  beta_spatial : ∀ u > 0, ContDiffOn ℝ (r : WithTop ENat) (fun p : ℝ × ℝ => β u p.2) P
  center_spatial : ∀ u > 0, ContDiffOn ℝ (r : WithTop ENat) (fun p : ℝ × ℝ => φ u p.2) P
  matrix_spatial : ∀ u > 0, ContDiffOn ℝ (r : WithTop ENat) (K u) P
  matrix_normal_spatial : ∀ u > 0, ContDiffOn ℝ (r : WithTop ENat) (Kb u) P
  matrix_normal_eq : ∀ u > 0, ∀ p ∈ P, HasDerivAt (fun b => K u (b,p.2)) (Kb u p) p.1
  weight_growth : ∀ j : ℕ, 1 ≤ j → ∀ i ≤ r, ∀ u > 0, ∀ p ∈ P,
    ‖iteratedFDeriv ℝ i (fun q : ℝ × ℝ => (β u q.2)^j) p‖ ≤
      CW * (1 + (j : ℝ)*u)^r * Real.exp ((dW - (j : ℝ)*κ)*u)
  matrix_growth : ∀ i ≤ r, ∀ u > 0, ∀ p ∈ P, ‖iteratedFDeriv ℝ i (K u) p‖ ≤ CK * Real.exp (dK*u)
  matrix_normal_growth :
    ∀ i ≤ r, ∀ u > 0, ∀ p ∈ P, ‖iteratedFDeriv ℝ i (Kb u) p‖ ≤ CK * Real.exp (dK*u)
  chart_growth : ∀ i, 1 ≤ i → i ≤ r → ∀ u > 0, ∀ p ∈ P,
    ‖iteratedFDeriv ℝ i (backwardChart (β u) (φ u)) p‖ ≤ (Cχ * Real.exp (dχ*u))^i
  beta_time : ∀ i ≤ r, ∀ p ∈ P,
    ContinuousOn (fun u => iteratedFDeriv ℝ i (fun q : ℝ × ℝ => β u q.2) p) (Ioi 0)
  center_time : ∀ i ≤ r, ∀ p ∈ P,
    ContinuousOn (fun u => iteratedFDeriv ℝ i (fun q : ℝ × ℝ => φ u q.2) p) (Ioi 0)
  matrix_time : ∀ i ≤ r, ∀ p ∈ P,
    ContinuousOn (fun u => iteratedFDeriv ℝ i (K u) p) (Ioi 0)
  matrix_normal_time : ∀ i ≤ r, ∀ p ∈ P,
    ContinuousOn (fun u => iteratedFDeriv ℝ i (Kb u) p) (Ioi 0)

omit [CompleteSpace E] in
private theorem envelope_weighted_kernel
    {P : Set (ℝ × ℝ)} {r j : ℕ} {β φ : ℝ → ℝ → ℝ}
    {K Kb L : ℝ → ℝ × ℝ → E →L[ℝ] E}
    {G : ℝ × ℝ → E} (hP : IsOpen P)
    (D : FixedBackwardChartBounds P r β φ K Kb) (hL : L = K ∨ L = Kb)
    (hj : 1 ≤ j) (hG : boundedFullJet r P G) :
    ∃ C ≥ 0, KernelJetEnvelope (fun p u => weightedPullback (β u) (φ u) (L u) G j p) P r
      ((j : ℝ)*D.κ - (D.dW + D.dK + (r : ℝ)*(D.dχ+1))) C := by
  let G0 := Classical.choose hG.2
  have hG0 := Classical.choose_spec hG.2
  let CG := max 0 G0
  have hCG : 0 ≤ CG := le_max_left _ _
  refine ⟨(4 : ℝ)^r * (D.CW * (j : ℝ)^r) * D.CK * ((r.factorial : ℝ) * CG * D.Cχ^r), ?_, ?_⟩
  · have hCW := D.weight_amplitude_nonneg
    have hCK := D.matrix_amplitude_nonneg
    have hCχ : 0 ≤ D.Cχ := zero_le_one.trans D.chart_amplitude_one_le
    positivity
  have hβ : TimeSpatialJets P (Ioi 0) r (fun u p => β u p.2) := ⟨D.beta_spatial, D.beta_time⟩
  have hφ : TimeSpatialJets P (Ioi 0) r (fun u p => φ u p.2) := ⟨D.center_spatial, D.center_time⟩
  have hLeft : TimeSpatialJets P (Ioi 0) r (fun _ p => p.1) := .const contDiffOn_fst
  have hχ : TimeSpatialJets P (Ioi 0) r (fun u => backwardChart (β u) (φ u)) :=
    (hLeft.mul hP hβ).prodMk hP hφ
  have hLt : TimeSpatialJets P (Ioi 0) r L := by
    rcases hL with rfl | rfl
    · exact ⟨D.matrix_spatial, D.matrix_time⟩
    · exact ⟨D.matrix_normal_spatial, D.matrix_normal_time⟩
  have hPull := hχ.comp_fixed hP hP hG.1 (fun u hu => D.trap u hu.le)
  have hWt : TimeSpatialJets P (Ioi 0) r (fun u => weightedPullback (β u) (φ u) (L u) G j) :=
    (hβ.pow hP j).smul hP (hLt.clm_apply hP hPull)
  refine ⟨hWt.time, fun i hi u hu p hp => ?_⟩
  have hLreg : ContDiffOn ℝ (r : WithTop ENat) (L u) P := by
    rcases hL with rfl | rfl
    · exact D.matrix_spatial u hu
    · exact D.matrix_normal_spatial u hu
  have hLbound (k : ℕ) (hk : k ≤ r) : ‖iteratedFDeriv ℝ k (L u) p‖ ≤ D.CK * Real.exp (D.dK*u) := by
    rcases hL with rfl | rfl
    · exact D.matrix_growth k hk u hu p hp
    · exact D.matrix_normal_growth k hk u hu p hp
  exact weightedPullback_exponential_jet_bound hP hP hp hi hj hu.le D.weight_amplitude_nonneg
    D.chart_amplitude_one_le D.chart_rate_nonneg ((D.beta_spatial u hu).pow j)
    (backwardChart_contDiffOn (D.beta_spatial u hu) (D.center_spatial u hu)) hLreg hG.1
    (D.trap u hu.le) (fun k hk => D.weight_growth j hj k hk u hu p hp) hLbound
    (fun k hk => (hG0 k hk _ (D.trap u hu.le hp)).trans (le_max_right _ _))
    (fun k hk hkr => D.chart_growth k hk hkr u hu p hp)

omit [CompleteSpace E] in
private theorem KernelJetEnvelope_weaken_rate
    {W : (ℝ × ℝ) → ℝ → E} {P : Set (ℝ × ℝ)} {r : ℕ} {d d' C : ℝ}
    (hW : KernelJetEnvelope W P r d' C) (hC : 0 ≤ C) (hRate : d ≤ d') :
    KernelJetEnvelope W P r d C := by
  refine ⟨hW.timeContinuous, fun i hi u hu p hp => (hW.normBound i hi u hu p hp).trans ?_⟩
  exact mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by linarith) hu.le)) hC

omit [CompleteSpace E] in
private theorem add_kernel_envelopes
    {W V : (ℝ × ℝ) → ℝ → E} {P : Set (ℝ × ℝ)} {r : ℕ} {d CW CV : ℝ}
    (hP : IsOpen P) (hW : KernelJetEnvelope W P r d CW) (hV : KernelJetEnvelope V P r d CV)
    (hWreg : ∀ u > 0, ContDiffOn ℝ (r : WithTop ENat) (W · u) P)
    (hVreg : ∀ u > 0, ContDiffOn ℝ (r : WithTop ENat) (V · u) P) :
    KernelJetEnvelope (fun p u => W p u + V p u) P r d (CW+CV) := by
  have hAdd (i : ℕ) (hi : i ≤ r) (u : ℝ) (hu : 0 < u) (p : ℝ × ℝ) (hp : p ∈ P) :
      iteratedFDeriv ℝ i (fun q => W q u + V q u) p =
        iteratedFDeriv ℝ i (W · u) p + iteratedFDeriv ℝ i (V · u) p := by
    have hh : (i : WithTop ENat) ≤ (r : WithTop ENat) := by exact_mod_cast hi
    exact fun_iteratedFDeriv_add_apply
      (((hWreg u hu).contDiffAt (hP.mem_nhds hp)).of_le hh)
      (((hVreg u hu).contDiffAt (hP.mem_nhds hp)).of_le hh)
  refine ⟨fun i hi p hp => ?_, fun i hi u hu p hp => ?_⟩
  · exact ((hW.timeContinuous i hi p hp).add (hV.timeContinuous i hi p hp)).congr
      (fun u hu => hAdd i hi u hu p hp)
  · rw [hAdd i hi u hu p hp, add_mul]
    exact norm_add_le_of_le (hW.normBound i hi u hu p hp) (hV.normBound i hi u hu p hp)

set_option maxHeartbeats 1000000 in
/-- One closed step of the qualitative normal bootstrap on the same
trapped chart, with the exact inverse variational kernel and uniform
bounds on each newly gained full spatial jet. -/
theorem chart_bootstrap_one_full_normal_order [ProperSpace E]
    {β φ : ℝ → ℝ → ℝ} {B : E → E} {Y F : ℝ × ℝ → E}
    {K Kb : ℝ → ℝ × ℝ → E →L[ℝ] E} {j r : ℕ}
    {P : Set (ℝ × ℝ)} (hP : IsOpen P) (hr : 1 ≤ r) (hj : 1 ≤ j)
    (D : FixedBackwardChartBounds P r β φ K Kb)
    (hB : ContDiff ℝ ((r + 1 + j : ℕ) : WithTop ENat) B)
    (hY : ∀ i ≤ j, boundedFullJet r P (normalJet i Y))
    (hF : ∀ i ≤ j + 1, boundedFullJet r P (normalJet i F))
    (hChar : let H := B ∘ Y + F
      ∀ U ≥ 0, ∀ p ∈ P, Y (backwardChart (β U) (φ U) p) =
        Y p - ∫ u in 0..U, H (backwardChart (β u) (φ u) p))
    (hA : ∀ p ∈ P, ∀ u ≥ 0, ‖fderiv ℝ B (Y (backwardChart (β u) (φ u) p))‖ ≤ D.M)
    (hK : ∀ p ∈ P, ∀ u ≥ 0, HasDerivWithinAt (fun v => K v p)
      ((K u p).comp (fderiv ℝ B (Y (backwardChart (β u) (φ u) p)))) (Ici 0) u)
    (hK0 : ∀ p ∈ P, K 0 p = ContinuousLinearMap.id ℝ E)
    (hBoundary : D.M < (j : ℝ)*D.κ)
    (hDecay : D.dW + D.dK + (r : ℝ)*(D.dχ+1) < (j : ℝ)*D.κ) :
    boundedFullJet r P (normalJet (j + 1) Y) := by
  let G := normalSource B j Y F
  let Gb := normalSourceDerivative B j Y F
  let W (p : ℝ × ℝ) (u : ℝ) := weightedPullback (β u) (φ u) (K u) G j p
  let U (p : ℝ × ℝ) (u : ℝ) := weightedPullback (β u) (φ u) (Kb u) G j p
  let V (p : ℝ × ℝ) (u : ℝ) := weightedPullback (β u) (φ u) (K u) Gb (j+1) p
  let d := (j : ℝ)*D.κ - (D.dW + D.dK + (r : ℝ)*(D.dχ+1))
  have hd : 0 < d := sub_pos.mpr hDecay
  have hFj : boundedFullJet r P (normalJet j F) := hF j (Nat.le_succ _)
  have hFj' : boundedFullJet r P (normalJet (j+1) F) := hF (j+1) le_rfl
  obtain ⟨hG, hGb⟩ := normalSource_bounded_full_jets hP hB hY hFj hFj'
  obtain ⟨CW, _, hW⟩ : ∃ C ≥ 0, KernelJetEnvelope W P r d C :=
    envelope_weighted_kernel hP D (Or.inl rfl) hj hG
  obtain ⟨CU, _, hU⟩ : ∃ C ≥ 0, KernelJetEnvelope U P r d C :=
    envelope_weighted_kernel hP D (Or.inr rfl) hj hG
  let d' := ((j+1 : ℕ) : ℝ)*D.κ - (D.dW + D.dK + (r : ℝ)*(D.dχ+1))
  obtain ⟨CV, hCV, hV⟩ : ∃ C ≥ 0, KernelJetEnvelope V P r d' C :=
    envelope_weighted_kernel hP D (Or.inl rfl) (Nat.le_succ_of_le hj) hGb
  have hRate : d ≤ d' := by
    dsimp [d, d']
    push_cast
    linarith [D.kappa_nonneg]
  have hUreg (u : ℝ) (hu : 0 < u) : ContDiffOn ℝ (r : WithTop ENat) (U · u) P :=
    weightedPullback_contDiffOn (D.beta_spatial u hu) (D.center_spatial u hu)
      (D.matrix_normal_spatial u hu) hG.1 (D.trap u hu.le)
  have hVreg (u : ℝ) (hu : 0 < u) : ContDiffOn ℝ (r : WithTop ENat) (V · u) P :=
    weightedPullback_contDiffOn (D.beta_spatial u hu) (D.center_spatial u hu)
      (D.matrix_spatial u hu) hGb.1 (D.trap u hu.le)
  have hNormal (u : ℝ) (hu : 0 < u) (p : ℝ × ℝ) (hp : p ∈ P) :
      HasDerivAt (fun b => W (b,p.2) u) (U p u + V p u) p.1 := by
    have hGDerivative := (normalSource_full_regularities hP hr hB
      (fun i hi => (hY i hi).1) hFj.1 hFj'.1).2.2
    exact weightedPullback_hasDerivAt_normal (D.matrix_normal_eq u hu p hp)
      (hGDerivative _ (D.trap u hu.le hp))
  have hInt (p : ℝ × ℝ) (hp : p ∈ P) : IntegrableOn (W p) (Ioi 0) := by
    have hMeas := (continuousMultilinearCurryFin0 ℝ (ℝ × ℝ) E).continuous.comp_continuousOn
      (hW.timeContinuous 0 (Nat.zero_le _) p hp)
    have hMeas' : ContinuousOn (W p) (Ioi 0) := by
      simpa [Function.comp_def, iteratedFDeriv_zero_eq_comp] using hMeas
    apply ((integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hd) 0).const_mul CW).mono'
      (hMeas'.aestronglyMeasurable measurableSet_Ioi)
    exact (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun u hu => by
      simpa only [norm_iteratedFDeriv_zero] using hW.normBound 0 (Nat.zero_le _) u hu p hp)
  have hRep : EqOn (normalJet j Y) (fun p => ∫ u in Ioi (0 : ℝ), W p u) P :=
    chart_inverse_weighted_representation hP hr hj D.beta_zero D.center_zero
      D.beta_joint D.chart_joint D.trap D.contraction hB hY hF hChar hA hK hK0 hBoundary hInt
  have hUV := add_kernel_envelopes hP hU (KernelJetEnvelope_weaken_rate hV hCV hRate) hUreg hVreg
  exact bounded_full_normal_gain_from_dominated_kernel hP hd hW hUV
    (fun u hu => (hUreg u hu).add (hVreg u hu)) hNormal hRep

/-- Starting from a fixed sufficiently high normal order, the exact
transport and inverse variational equations propagate bounded full
spatial derivatives to every actual normal derivative. -/
theorem chart_bootstrap_all_full_normal_orders [ProperSpace E]
    {β φ : ℝ → ℝ → ℝ} {B : E → E} {Y F : ℝ × ℝ → E}
    {K Kb : ℝ → ℝ × ℝ → E →L[ℝ] E} {j0 r : ℕ}
    {P : Set (ℝ × ℝ)} (hP : IsOpen P) (hr : 1 ≤ r) (hj0 : 1 ≤ j0)
    (D : FixedBackwardChartBounds P r β φ K Kb)
    (hB : ContDiff ℝ ∞ B)
    (hInit : ∀ i ≤ j0, boundedFullJet r P (normalJet i Y))
    (hF : ∀ i, boundedFullJet r P (normalJet i F))
    (hChar : let H := B ∘ Y + F
      ∀ U ≥ 0, ∀ p ∈ P, Y (backwardChart (β U) (φ U) p) =
        Y p - ∫ u in 0..U, H (backwardChart (β u) (φ u) p))
    (hA : ∀ p ∈ P, ∀ u ≥ 0, ‖fderiv ℝ B (Y (backwardChart (β u) (φ u) p))‖ ≤ D.M)
    (hK : ∀ p ∈ P, ∀ u ≥ 0, HasDerivWithinAt (fun v => K v p)
      ((K u p).comp (fderiv ℝ B (Y (backwardChart (β u) (φ u) p)))) (Ici 0) u)
    (hK0 : ∀ p ∈ P, K 0 p = ContinuousLinearMap.id ℝ E)
    (hBoundary : D.M < (j0 : ℝ)*D.κ)
    (hDecay : D.dW + D.dK + (r : ℝ)*(D.dχ+1) < (j0 : ℝ)*D.κ) :
    ∀ i, boundedFullJet r P (normalJet i Y) := by
  have hAll (j : ℕ) (hj : j0 ≤ j) : ∀ i ≤ j, boundedFullJet r P (normalJet i Y) := by
    induction j, hj using Nat.le_induction with
    | base => exact hInit
    | succ j hj ih =>
      intro i hi
      rcases lt_or_eq_of_le hi with hlt | rfl
      · exact ih i (Nat.lt_succ_iff.mp hlt)
      · have hRate := mul_le_mul_of_nonneg_right (by exact_mod_cast hj : (j0 : ℝ) ≤ j) D.kappa_nonneg
        exact chart_bootstrap_one_full_normal_order hP hr (hj0.trans hj) D
          (hB.of_le (WithTop.coe_le_coe.mpr le_top)) ih (fun k _ => hF k) hChar hA hK hK0
          (hBoundary.trans_le hRate) (hDecay.trans_le hRate)
  intro i
  exact hAll (max i j0) (le_max_right _ _) i (le_max_left _ _)

end EulerNonexistence.FullChartNormalInduction
