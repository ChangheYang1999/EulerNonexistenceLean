import ScalarPhaseDerivative
import ScalarFlowUpgrade
import ParametricJetContinuity
import ActualBackwardIdentity

open Set Filter MeasureTheory
open scoped Topology ContDiff Interval NNReal

namespace EulerNonexistence.ActualScalarPhaseGrowth

open ScalarCenterFlow ScalarPhaseDerivative ScalarFlowUpgrade ParametricJetContinuity
open CharacteristicBootstrap

private theorem phase_trapped_interior
    {f : ℝ → ℝ} {left right : ℝ} {K : ℝ≥0} (h : left ≤ right)
    (hLip : LipschitzOnWith K f (Icc left right)) (hl : f left ≤ 0) (hr : 0 ≤ f right)
    {Φ : ℝ → ℝ → ℝ} (h₀ : ∀ x, Φ x 0 = x)
    (hD : ∀ x t, HasDerivAt (Φ x) (clampedBackward f h (Φ x t)) t)
    (hAdd : ∀ x s t, Φ x (s + t) = Φ (Φ x s) t)
    {x t : ℝ} (hx : x ∈ Ioo left right) (ht : 0 ≤ t) : Φ x t ∈ Ioo left right := by
  have hIn := trapped_center_flow_maps_inset h hLip hl hr h₀ hD hAdd (σ := 0) (by norm_num) ht
  simpa only [zero_mul, add_zero, sub_zero] using hIn (by simpa only [add_zero, sub_zero] using hx)

private theorem differentiableAt_scalar_iteratedDeriv
    {f : ℝ → ℝ} {i N : ℕ} {x : ℝ}
    (hf : ContDiffAt ℝ (N : WithTop ENat) f x) (hi : (i : WithTop ENat) < N) :
    DifferentiableAt ℝ (iteratedDeriv i f) x := by
  let L := ContinuousMultilinearMap.apply ℝ (fun _ : Fin i => ℝ) ℝ (fun _ => 1)
  have he : iteratedDeriv i f = (fun p => L (iteratedFDeriv ℝ i f p)) := by
    funext p
    rw [iteratedDeriv_eq_iteratedFDeriv]
    rfl
  rw [he]
  exact L.differentiableAt.comp x (hf.differentiableAt_iteratedFDeriv hi)

private theorem scalar_eval_iterated_contDiffOn
    {U : ℝ} {P : Set ℝ} {N : ℕ} {A : ℝ → C(Icc (0 : ℝ) U,ℝ)}
    {F : ℝ → ℝ → ℝ}
    (hA : ContDiffOn ℝ (N : WithTop ENat) A P)
    (hEq : ∀ p ∈ P, ∀ t : Icc (0 : ℝ) U, A p t = F t p) :
    ∀ t ∈ Icc 0 U, ContDiffOn ℝ (N : WithTop ENat) (F t) P := by
  intro t ht
  let v : Icc (0 : ℝ) U := ⟨t,ht⟩
  exact ((ContinuousMap.evalCLM (R := ℝ) (M := ℝ) v).contDiff.comp_contDiffOn hA).congr
    (fun p hp => (hEq p hp v).symm)

private theorem scalar_eval_iterated_joint_continuous
    {U : ℝ} (hU : 0 ≤ U) {P : Set ℝ} {N : ℕ} {A : ℝ → C(Icc (0 : ℝ) U,ℝ)}
    {F : ℝ → ℝ → ℝ}
    (hP : IsOpen P) (hA : ContDiffOn ℝ (N : WithTop ENat) A P)
    (hEq : ∀ p ∈ P, ∀ t : Icc (0 : ℝ) U, A p t = F t p) :
    ∀ i ≤ N, ContinuousOn (fun q : ℝ × ℝ => iteratedDeriv i (F q.2) q.1) (P ×ˢ Icc 0 U) := by
  intro i hi
  have hJ := joint_continuousOn_time_iteratedFDeriv_of_path hP hA hi
  let e (q : ℝ × ℝ) := (q.1,projIcc 0 U hU q.2)
  have he : Continuous e := continuous_fst.prodMk (continuous_projIcc.comp continuous_snd)
  have hm : MapsTo e (P ×ˢ Icc 0 U) (P ×ˢ univ) := fun _ hq => ⟨hq.1,trivial⟩
  let L := ContinuousMultilinearMap.apply ℝ (fun _ : Fin i => ℝ) ℝ (fun _ => 1)
  have hD := L.continuous.comp_continuousOn (hJ.comp he.continuousOn hm)
  refine hD.congr fun q hq => ?_
  let t : Icc (0 : ℝ) U := ⟨q.2,hq.2⟩
  have heg : F q.2 =ᶠ[𝓝 q.1] (fun p => A p t) := by
    filter_upwards [hP.mem_nhds hq.1] with p hp
    exact (hEq p hp t).symm
  change iteratedDeriv i (F q.2) q.1 =
    iteratedFDeriv ℝ i (fun p => A p (projIcc 0 U hU q.2)) q.1 (fun _ => 1)
  rw [projIcc_of_mem hU hq.2, iteratedDeriv_eq_iteratedFDeriv]
  exact congrArg (fun L : ℝ [×i]→L[ℝ] ℝ => L (fun _ => 1))
    ((heg.iteratedFDeriv ℝ i).eq_of_nhds)

/-- Construct the actual finite-time path in the sup norm at a prescribed order. -/
theorem actual_phase_finite_path
    {f : ℝ → ℝ} {left right : ℝ} {K : ℝ≥0} {Φ : ℝ → ℝ → ℝ} {U : ℝ} {N : ℕ}
    (h : left ≤ right) (hU : 0 ≤ U) (hf : ContDiff ℝ ((N+1 : ℕ) : WithTop ENat) f)
    (hLip : LipschitzOnWith K f (Icc left right))
    (hl : f left ≤ 0) (hr : 0 ≤ f right)
    (h₀ : ∀ x, Φ x 0 = x)
    (hD : ∀ x u, HasDerivAt (Φ x) (clampedBackward f h (Φ x u)) u)
    (hAdd : ∀ x u v, Φ x (u+v) = Φ (Φ x u) v) :
    ∃ A : ℝ → C(Icc (0 : ℝ) U,ℝ),
      ContDiffOn ℝ ((N+1 : ℕ) : WithTop ENat) A (Ioo left right) ∧
        ∀ p ∈ Ioo left right, ∀ t : Icc (0 : ℝ) U, A p t = Φ p t := by
  have hC := (autonomous_flow_continuousOn_timeSlab (clampedBackward_lipschitz h hLip) h₀ hD U).mono
    (prod_mono (subset_univ (Ioo left right)) Subset.rfl)
  have hf1 : ContDiff ℝ 1 f := hf.of_le (by exact_mod_cast Nat.succ_pos N)
  have hg : ContDiff ℝ (N : WithTop ENat) (fun q => -deriv f q) := by
    have hd : ContDiff ℝ (N : WithTop ENat) (deriv f) := by
      rw [← contDiffOn_univ]
      exact hf.contDiffOn.deriv_of_isOpen isOpen_univ (by exact_mod_cast le_rfl)
    exact hd.neg
  apply actual_scalar_flow_has_contDiff_finite_path (φ := fun u x => Φ x u) hU isOpen_Ioo hg hC
  intro p hp u hu
  have hΦ := trapped_backward_flow_hasDerivAt_label h
    (fun x _ => ((hf1.differentiable one_ne_zero) x).hasDerivAt) hLip hl hr h₀ hD hAdd hp hu.1
  simpa only [CenterOrbit.normalContraction, intervalIntegral.integral_neg] using hΦ

/-- For the actual clamped flow, the commuted scalar ODE holds at all
finite normal-label orders on the interior of the original trapped interval. -/
theorem actual_phase_label_jet_ode
    {f : ℝ → ℝ} {left right : ℝ} {K : ℝ≥0} {Φ : ℝ → ℝ → ℝ} {N : ℕ}
    (h : left ≤ right) (hf : ContDiff ℝ ((N+1 : ℕ) : WithTop ENat) f)
    (hLip : LipschitzOnWith K f (Icc left right))
    (hl : f left ≤ 0) (hr : 0 ≤ f right)
    (h₀ : ∀ x, Φ x 0 = x)
    (hD : ∀ x u, HasDerivAt (Φ x) (clampedBackward f h (Φ x u)) u)
    (hAdd : ∀ x u v, Φ x (u+v) = Φ (Φ x u) v) :
    let φ := fun u x => Φ x u
    (∀ u ≥ 0, ContDiffOn ℝ (N : WithTop ENat) (φ u) (Ioo left right)) ∧
      ∀ j ≤ N, ∀ x ∈ Ioo left right, ∀ u ≥ 0,
        HasDerivWithinAt (fun v => iteratedDeriv j (φ v) x)
          (-iteratedDeriv j (f ∘ φ u) x) (Ici 0) u := by
  intro φ
  let P := Ioo left right
  have hfN : ContDiff ℝ (N : WithTop ENat) f := hf.of_le (by exact_mod_cast Nat.le_succ N)
  have hPF (U : ℝ) (hU : 0 ≤ U) :
      ∃ A : ℝ → C(Icc (0 : ℝ) U,ℝ), ContDiffOn ℝ (N : WithTop ENat) A P ∧
        ∀ p ∈ P, ∀ t : Icc (0 : ℝ) U, A p t = φ t p := by
    obtain ⟨A,hA,hEq⟩ := actual_phase_finite_path h hU hf hLip hl hr h₀ hD hAdd
    exact ⟨A,hA.of_le (by exact_mod_cast Nat.le_succ N),hEq⟩
  have hPSource (U : ℝ) (hU : 0 ≤ U) :
      ∃ A : ℝ → C(Icc (0 : ℝ) U,ℝ), ContDiffOn ℝ (N : WithTop ENat) A P ∧
        ∀ p ∈ P, ∀ t : Icc (0 : ℝ) U, A p t = (f ∘ φ t) p := by
    obtain ⟨A,hA,hEq⟩ := hPF U hU
    let fC : C(ℝ,ℝ) := ⟨f,hf.continuous⟩
    refine ⟨fun p => superpose fC (A p), superpose_contDiffOn isOpen_Ioo hA hfN, ?_⟩
    intro p hp t
    exact congrArg f (hEq p hp t)
  have hφ (u : ℝ) (hu : 0 ≤ u) : ContDiffOn ℝ (N : WithTop ENat) (φ u) P := by
    obtain ⟨A,hA,hEq⟩ := hPF u hu
    exact scalar_eval_iterated_contDiffOn hA hEq u ⟨hu,le_rfl⟩
  refine ⟨hφ, ?_⟩
  intro j hj x hx u hu
  have hXEq (U : ℝ) (hU : 0 ≤ U) :
      iteratedDeriv j (φ U) x = iteratedDeriv j (φ 0) x -
        ∫ v in 0..U, iteratedDeriv j (f ∘ φ v) x := by
    let l := (left+x)/2
    let r := (right+x)/2
    have hxl : left < x := hx.1
    have hxr : x < right := hx.2
    have hx' : x ∈ Ioo l r := ⟨by dsimp [l]; linarith,by dsimp [r]; linarith⟩
    have hSub : Icc l r ⊆ P := by
      intro p hp
      have hl' := hp.1
      have hr' := hp.2
      dsimp [l,r] at hl' hr'
      exact ⟨by linarith,by linarith⟩
    obtain ⟨A,hA,hEq⟩ := hPSource U hU
    have hCont (i : ℕ) (hi : i ≤ j) :
        ContinuousOn (fun q : ℝ × ℝ => (1 : ℝ)^i •
          iteratedDeriv i (f ∘ φ q.2) (1*q.1)) (Icc l r ×ˢ Icc 0 U) := by
      simpa only [one_pow, one_smul, one_mul] using
        (scalar_eval_iterated_joint_continuous (F := fun v => f ∘ φ v) hU isOpen_Ioo hA hEq i (hi.trans hj)).mono
          (prod_mono hSub Subset.rfl)
    have hJ (i : ℕ) (hi : i < j) (v : ℝ) (hv : v ∈ Icc 0 U) (p : ℝ) (hp : p ∈ Ioo l r) :
        DifferentiableAt ℝ (iteratedDeriv i (φ v)) (1*p) := by
      have hp' := hSub (Ioo_subset_Icc_self hp)
      have hlt : (i : WithTop ENat) < (N : WithTop ENat) := by exact_mod_cast hi.trans_le hj
      simpa only [one_mul] using
        differentiableAt_scalar_iteratedDeriv ((hφ v hv.1).contDiffAt (isOpen_Ioo.mem_nhds hp')) hlt
    have hJF (i : ℕ) (hi : i < j) (v : ℝ) (hv : v ∈ Icc 0 U) (p : ℝ) (hp : p ∈ Ioo l r) :
        DifferentiableAt ℝ (iteratedDeriv i (f ∘ φ v)) (1*p) := by
      have hp' := hSub (Ioo_subset_Icc_self hp)
      have hlt : (i : WithTop ENat) < (N : WithTop ENat) := by exact_mod_cast hi.trans_le hj
      have hCp := hfN.comp_contDiffOn (hφ v hv.1)
      simpa only [one_mul] using
        differentiableAt_scalar_iteratedDeriv (hCp.contDiffAt (isOpen_Ioo.mem_nhds hp')) hlt
    have hChar (p : ℝ) (hp : p ∈ Ioo l r) :
        φ U (1*p) = φ 0 p - ∫ v in 0..U, (f ∘ φ v) (1*p) := by
      have hp' := hSub (Ioo_subset_Icc_self hp)
      have hDer (v : ℝ) (hv : v ∈ Icc 0 U) : HasDerivAt (Φ p) (-f (Φ p v)) v := by
        have hStay := Ioo_subset_Icc_self (phase_trapped_interior h hLip hl hr h₀ hD hAdd hp' hv.1)
        simpa only [clampedBackward_eq h hStay] using hD p v
      have hContinuous : Continuous (fun v => f (Φ p v)) := hf.continuous.comp
        (continuous_iff_continuousAt.mpr fun v => (hD p v).continuousAt)
      have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := U)
        (fun v hv => hDer v (by simpa only [uIcc_of_le hU] using hv))
        (hContinuous.neg.intervalIntegrable 0 U)
      rw [intervalIntegral.integral_neg] at hFTC
      simp only [φ, one_mul, Function.comp_apply]
      linarith
    have hComm := ActualBackwardIdentity.local_finite_commuted_characteristic
      (β := fun _ => 1) (Y := φ) (W := fun v => f ∘ φ v)
      hU rfl hJ hJF hCont hChar x hx'
    simpa only [one_mul,one_pow,one_smul] using hComm
  have hQJets : TimeSpatialJets P (Ici 0) N (fun v => f ∘ φ v) :=
    TimeSpatialJets.of_finite_paths isOpen_Ioo (fun U hU => hPSource U hU.le)
  have hQ : ContinuousOn (fun v => iteratedDeriv j (f ∘ φ v) x) (Ici 0) := by
    let L := ContinuousMultilinearMap.apply ℝ (fun _ : Fin j => ℝ) ℝ (fun _ => 1)
    have hJ := L.continuous.comp_continuousOn (hQJets.time j hj x hx)
    simpa only [iteratedDeriv_eq_iteratedFDeriv, Function.comp_def, L,
      ContinuousMultilinearMap.apply_apply] using hJ
  exact right_deriv_of_characteristic_integral hQ hXEq u hu


private theorem damped_scalar_bound
    {Z a q : ℝ → ℝ} {η C : ℝ} (hη : 0 < η) (hC : 0 ≤ C)
    (hZ : ∀ u ≥ 0, HasDerivWithinAt Z (a u * Z u + q u) (Ici 0) u)
    (ha : ∀ u ≥ 0, a u ≤ -η) (hq : ∀ u ≥ 0, ‖q u‖ ≤ η*C)
    (h0 : ‖Z 0‖ ≤ C) :
    ∀ u ≥ 0, ‖Z u‖ ≤ C := by
  let W (u : ℝ) := Real.exp (η*u) * (Z u ^ 2 - C^2)
  have hContZ : ContinuousOn Z (Ici 0) := fun u hu => (hZ u hu).continuousWithinAt
  have hCont : ContinuousOn W (Ici 0) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul
      ((hContZ.pow 2).sub continuousOn_const)
  have hWT (u : ℝ) (hu : u ∈ Ioi 0) :
      HasDerivAt W (Real.exp (η*u) *
        (η * (Z u ^ 2-C^2) + 2 * Z u * (a u * Z u + q u))) u := by
    have hD := (hZ u hu.le).hasDerivAt (Ici_mem_nhds hu)
    convert (((hasDerivAt_id' u).const_mul η).exp.mul ((hD.pow 2).sub_const (C^2))) using 1
    simp only [Pi.pow_apply]
    ring
  have hNeg (u : ℝ) (hu : u ∈ Ioi 0) : deriv W u ≤ 0 := by
    rw [(hWT u hu).deriv]
    apply mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le
    have h1 := mul_le_mul_of_nonneg_right (ha u hu.le) (sq_nonneg (Z u))
    have h2 : Z u*q u ≤ |Z u| * (η*C) := by
      calc
        _ ≤ |Z u * q u| := le_abs_self _
        _ = |Z u| * ‖q u‖ := by rw [abs_mul, Real.norm_eq_abs]
        _ ≤ _ := mul_le_mul_of_nonneg_left (hq u hu.le) (abs_nonneg _)
    have h3 := mul_nonneg hη.le (sq_nonneg (|Z u| - C))
    rw [show (|Z u| - C)^2 = (Z u)^2-2*|Z u| * C+C^2 by rw [sub_sq, sq_abs] ] at h3
    nlinarith
  have hAnti : AntitoneOn W (Ici 0) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ici _) hCont
    · rw [interior_Ici]
      exact fun u hu => (hWT u hu).differentiableAt.differentiableWithinAt
    · rwa [interior_Ici]
  intro u hu
  have hW0 : W 0 ≤ 0 := by
    have hZ0 : |Z 0| ≤ C := by simpa only [Real.norm_eq_abs] using h0
    have hz : (Z 0)^2 ≤ C^2 := by
      rw [← sq_abs (Z 0)]
      exact pow_le_pow_left₀ (abs_nonneg _) hZ0 2
    simpa [W] using hz
  have hWu := (hAnti (show (0 : ℝ) ∈ Ici 0 from mem_Ici.mpr le_rfl) hu hu).trans hW0
  have hz : Z u ^ 2 - C^2 ≤ 0 := nonpos_of_mul_nonpos_right hWu (Real.exp_pos _)
  rw [Real.norm_eq_abs]
  nlinarith [sq_abs (Z u), abs_nonneg (Z u)]

/-- The actual clamped scalar phase has a uniform bound on its first
N label derivatives on the whole open trapped interval and for every
nonnegative time. The exponential rate of the derivative of order i is iε. -/
theorem actual_clamped_phase_uniform_jet_growth
    {f : ℝ → ℝ} {left right : ℝ} {K : ℝ≥0} {Φ : ℝ → ℝ → ℝ} {N : ℕ} {ε C : ℝ}
    (h : left ≤ right) (hf : ContDiff ℝ ((N+1 : ℕ) : WithTop ENat) f)
    (hLip : LipschitzOnWith K f (Icc left right))
    (hl : f left ≤ 0) (hr : 0 ≤ f right)
    (h₀ : ∀ x, Φ x 0 = x)
    (hD : ∀ x u, HasDerivAt (Φ x) (clampedBackward f h (Φ x u)) u)
    (hAdd : ∀ x u v, Φ x (u+v) = Φ (Φ x u) v)
    (hε : 0 < ε) (hC : 0 ≤ C)
    (hFast : ∀ x ∈ Icc left right, ‖deriv f x‖ ≤ ε)
    (hHigher : ∀ i, 2 ≤ i → i ≤ N → ∀ x ∈ Icc left right, ‖iteratedDeriv i f x‖ ≤ C) :
    ∃ B ≥ 1, ∀ i, 1 ≤ i → i ≤ N → ∀ x ∈ Ioo left right, ∀ u ≥ 0,
      ‖iteratedDeriv i (fun p => Φ p u) x‖ ≤ (B * Real.exp (ε*u))^i := by
  let φ (u x : ℝ) := Φ x u
  let I := Ioo left right
  obtain ⟨hφ,hVar⟩ := actual_phase_label_jet_ode (N := N) h hf hLip hl hr h₀ hD hAdd
  have hfN : ContDiff ℝ (N : WithTop ENat) f := hf.of_le (by exact_mod_cast Nat.le_succ N)
  have hf1 : ContDiff ℝ 1 f := hf.of_le (by exact_mod_cast Nat.succ_pos N)
  have hStay (x : ℝ) (hx : x ∈ I) (u : ℝ) (hu : 0 ≤ u) : φ u x ∈ Icc left right :=
    Ioo_subset_Icc_self (phase_trapped_interior h hLip hl hr h₀ hD hAdd hx hu)
  have hBase (x : ℝ) (hx : x ∈ I) (u : ℝ) (hu : 0 ≤ u) :
      ‖iteratedDeriv 1 (φ u) x‖ ≤ Real.exp (ε*u) := by
    have hFirst := trapped_backward_flow_hasDerivAt_label h
      (fun y _ => ((hf1.differentiable one_ne_zero) y).hasDerivAt) hLip hl hr h₀ hD hAdd hx hu
    have hTime : Continuous (Φ x) :=
      continuous_iff_continuousAt.mpr fun v => (hD x v).continuousAt
    have hDC : Continuous (deriv f) := hf1.continuous_deriv_one
    have hInt := intervalIntegral.integral_mono_on (μ := volume) hu ((hDC.comp hTime).neg.intervalIntegrable 0 u)
      (intervalIntegrable_const (c := ε)) (fun v hv => (neg_le_abs (deriv f (Φ x v))).trans
        (by simpa only [Real.norm_eq_abs] using hFast _ (hStay x hx v hv.1)))
    simp only [Pi.neg_apply, Function.comp_apply] at hInt
    rw [intervalIntegral.integral_neg] at hInt
    have hEq : iteratedDeriv 1 (φ u) x = Real.exp (-(∫ v in 0..u, deriv f (Φ x v))) := by
      rw [iteratedDeriv_one]
      exact hFirst.deriv
    rw [hEq, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_exp.mpr (by
      simpa only [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_comm] using hInt)
  have hInit (i : ℕ) (hi : 1 ≤ i) (x : ℝ) : ‖iteratedDeriv i (φ 0) x‖ ≤ 1 := by
    have hId : φ 0 = id := funext h₀
    rw [hId, iteratedDeriv_id, ite_eq_right (by omega : i ≠ 0)]
    split <;> simp
  have hG (n : ℕ) (hn : n ≤ N) :
      ∃ B ≥ 1, ∀ i, 1 ≤ i → i ≤ n → ∀ x ∈ I, ∀ u ≥ 0,
        ‖iteratedDeriv i (φ u) x‖ ≤ (B * Real.exp (ε*u))^i := by
    induction n with
    | zero => exact ⟨1,le_rfl,fun i hi hi0 _ _ _ _ => by omega⟩
    | succ n ih =>
      by_cases hn0 : n = 0
      · subst n
        refine ⟨1,le_rfl,fun i hi hi1 x hx u hu => ?_⟩
        have hI : i = 1 := by omega
        subst i
        simpa only [one_mul,pow_one] using hBase x hx u hu
      obtain ⟨B,hB,hPrev⟩ := ih ((Nat.le_succ n).trans hn)
      let j := n+1
      let D := (j : ℝ)*ε
      let η := (n : ℝ)*ε
      let Q := (Fintype.card (OrderedFinpartition j) : ℝ)*C*B^j
      let B' := max B (max 1 (Q/η))
      have hB' : 1 ≤ B' := hB.trans (le_max_left _ _)
      have hη : 0 < η := mul_pos (by exact_mod_cast Nat.pos_of_ne_zero hn0) hε
      have hQ : 0 ≤ Q := by dsimp [Q]; positivity
      have hD : D = η+ε := by dsimp [D,η,j]; push_cast; ring
      have hQ' : Q ≤ η*B' := by
        have hl' : Q/η ≤ B' := (le_max_right _ _).trans (le_max_right _ _)
        exact (mul_comm η B') ▸ (div_le_iff₀ hη).mp hl'
      refine ⟨B',hB',fun i hi hij x hx u hu => ?_⟩
      rcases lt_or_eq_of_le hij with hlt | rfl
      · exact (hPrev i hi (Nat.lt_succ_iff.mp hlt) x hx u hu).trans
          (pow_le_pow_left₀ (by positivity)
            (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le) _)
      let Y (v : ℝ) := iteratedDeriv j (φ v) x
      let a (v : ℝ) := -deriv f (φ v x)
      let q (v : ℝ) := -(iteratedDeriv j (f ∘ φ v) x - deriv f (φ v x) * Y v)
      let Z (v : ℝ) := Real.exp (-D*v)*Y v
      have hj : j ≤ N := hn
      have hj' : (j : WithTop ENat) ≤ (N : WithTop ENat) := by exact_mod_cast hj
      have ha (v : ℝ) (hv : 0 ≤ v) : a v - D ≤ -η := by
        have hs : a v ≤ ε := (neg_le_abs _).trans
          (by simpa only [Real.norm_eq_abs] using hFast _ (hStay x hx v hv))
        rw [hD]
        linarith
      have hY (v : ℝ) (hv : 0 ≤ v) :
          HasDerivWithinAt Y (a v * Y v + q v) (Ici 0) v := by
        have h' := hVar j hj x hx v hv
        apply h'.congr_deriv
        dsimp [Y,a,q,φ]
        ring
      have hq (v : ℝ) (hv : 0 ≤ v) : ‖q v‖ ≤ Q*Real.exp (D*v) := by
        have hg := scalar_composition_remainder_bound (Nat.succ_pos n)
          (show 0 ≤ B * Real.exp (ε*v) by positivity) hC (hfN.of_le hj').contDiffAt
          (((hφ v hv).of_le hj').contDiffAt (isOpen_Ioo.mem_nhds hx))
          (fun k hk hkj => hHigher k hk (hkj.trans hj) _ (hStay x hx v hv))
          (fun k hk hkj => hPrev k hk (Nat.lt_succ_iff.mp hkj) x hx v hv)
        rw [mul_pow, ← Real.exp_natCast_mul] at hg
        have hh : (Fintype.card (OrderedFinpartition j) : ℝ) * C *
            (B^j * Real.exp ((j : ℝ)*(ε*v))) = Q*Real.exp (D*v) := by
          simp only [Q,D,mul_assoc]
        change ‖iteratedDeriv j (f ∘ φ v) x - deriv f (φ v x) * Y v‖ ≤ _ at hg
        rw [show (Fintype.card (OrderedFinpartition n.succ) : ℝ) * C *
          (B^n.succ * Real.exp ((n.succ : ℝ)*(ε*v))) = Q*Real.exp (D*v) from hh] at hg
        simpa only [q,norm_neg] using hg
      have hZ (v : ℝ) (hv : 0 ≤ v) :
          HasDerivWithinAt Z ((a v-D) * Z v + Real.exp (-D*v)*q v) (Ici 0) v := by
        convert (((hasDerivAt_id' v).const_mul (-D)).exp.hasDerivWithinAt.mul (hY v hv)) using 1
        simp only [Z,mul_one]
        ring
      have hqNorm (v : ℝ) (hv : 0 ≤ v) :
          ‖Real.exp (-D*v)*q v‖ ≤ η*B' := by
        rw [norm_mul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
        calc
          _ ≤ Real.exp (-D*v) * (Q*Real.exp (D*v)) :=
            mul_le_mul_of_nonneg_left (hq v hv) (Real.exp_pos _).le
          _ = Q := by
            rw [show Real.exp (-D*v) * (Q*Real.exp (D*v)) =
              Q*(Real.exp (-D*v)*Real.exp (D*v)) by ring,
              ← Real.exp_add, show -D*v + D*v=0 by ring, Real.exp_zero, mul_one]
          _ ≤ _ := hQ'
      have hZ0 : ‖Z 0‖ ≤ B' := by
        dsimp [Z,Y]
        simp only [mul_zero,Real.exp_zero,one_mul]
        exact (hInit j (Nat.succ_pos _) x).trans hB'
      have hTop := damped_scalar_bound hη (zero_le_one.trans hB') hZ ha hqNorm hZ0 u hu
      have hExpOne : Real.exp (D*u) * Real.exp (-D*u) = 1 := by
        rw [← Real.exp_add,show D*u + -D*u=0 by ring,Real.exp_zero]
      have hYeq : ‖Y u‖ = Real.exp (D*u)*‖Z u‖ := by
        rw [show ‖Z u‖ = ‖Real.exp (-D*u) * Y u‖ from rfl, norm_mul,
          Real.norm_eq_abs (Real.exp _), abs_of_pos (Real.exp_pos _), ← mul_assoc, hExpOne, one_mul]
      have hPow : B' ≤ B'^j := by
        simpa only [pow_one] using pow_le_pow_right₀ hB' (Nat.succ_pos n)
      calc
        ‖iteratedDeriv j (φ u) x‖ = ‖Y u‖ := rfl
        _ ≤ Real.exp (D*u) * B' := by
          rw [hYeq]
          exact mul_le_mul_of_nonneg_left hTop (Real.exp_pos _).le
        _ ≤ (B' * Real.exp (ε*u))^j := by
          rw [mul_pow, ← Real.exp_natCast_mul, mul_comm (B'^j), show (j:ℝ)*(ε*u)=D*u by dsimp [D]; ring]
          exact mul_le_mul_of_nonneg_left hPow (Real.exp_pos _).le
  exact hG N le_rfl

end EulerNonexistence.ActualScalarPhaseGrowth
