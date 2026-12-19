import ActualScalarPhaseGrowth
import WeightedJets
import ScalarDriftExtension
import TrappedChartGains
import FullChartNormalInduction

/-! Actual finite-time path and logarithmic weight of the triangular flow. -/

open Set Filter MeasureTheory Module
open scoped ContDiff Topology Interval NNReal

namespace EulerNonexistence.ActualBackwardChart

open CharacteristicBootstrap ParametricJetContinuity FundamentalDependence ScalarFlowUpgrade
open FullRegularityBootstrap (backwardChart)

abbrev Plane := ℝ × ℝ

private noncomputable def pairPath (T : Type*) [TopologicalSpace T] [CompactSpace T] :
    (C(T,ℝ) × C(T,ℝ)) →L[ℝ] C(T,Plane) :=
  (show (C(T,ℝ) × C(T,ℝ)) →ₗ[ℝ] C(T,Plane) from {
    toFun z := z.1.prodMk z.2
    map_add' _ _ := by ext t <;> rfl
    map_smul' _ _ := by ext t <;> rfl }).mkContinuous 1 fun z => by
      rw [one_mul]
      exact (ContinuousMap.norm_le _ (norm_nonneg z)).mpr fun t => by
        change max ‖z.1 t‖ ‖z.2 t‖ ≤ max ‖z.1‖ ‖z.2‖
        exact max_le_max (ContinuousMap.norm_coe_le_norm _ _) (ContinuousMap.norm_coe_le_norm _ _)

/-- The logarithm of the normal contraction of the actual triangular flow. -/
noncomputable def logWeight (f : ℝ → ℝ) (Φ : ℝ → ℝ → ℝ) (u x : ℝ) :=
  ∫ v in 0..u, (deriv f (Φ x v) - 3 / 2)

theorem logWeight_exp_eq_contraction (f : ℝ → ℝ) (Φ : ℝ → ℝ → ℝ) (u x : ℝ) :
    Real.exp (logWeight f Φ u x) = CenterOrbit.normalContraction
      (fun y => 3 / 2 - deriv f y) (Φ x) u := by
  rw [logWeight, CenterOrbit.normalContraction, ← intervalIntegral.integral_neg]
  congr 1
  exact intervalIntegral.integral_congr fun v _ => by ring

private theorem volterra_one_eval {U : ℝ} (hU : 0 ≤ U) {A : C(Icc (0 : ℝ) U, ℝ)}
    (t : Icc (0 : ℝ) U) :
    volterra (R := ℝ) hU 1 A t = ∫ v in 0..(t : ℝ), extendPath hU A v := by
  rw [volterra_apply]
  apply intervalIntegral.integral_congr
  intro v _
  simp [extendPath]

/-- The physical logarithmic normal factor is the bounded Volterra operator
applied to the scalar drift derivative along the actual center path. -/
theorem logarithm_finite_path {U : ℝ} (hU : 0 ≤ U) {k : ℕ}
    {f : ℝ → ℝ} {Φ : ℝ → ℝ → ℝ} {s : Set ℝ} (hs : IsOpen s)
    {A : ℝ → C(Icc (0 : ℝ) U,ℝ)} (hA : ContDiffOn ℝ (k : ℕ) A s)
    (hEq : ∀ x ∈ s, ∀ t, A x t = Φ x t)
    (hf : ContDiff ℝ (k : ℕ) (deriv f)) :
    ∃ L : ℝ → C(Icc (0 : ℝ) U,ℝ), ContDiffOn ℝ (k : ℕ) L s ∧
      ∀ x ∈ s, ∀ t, L x t = logWeight f Φ t x := by
  let g : C(ℝ,ℝ) := ⟨fun x => deriv f x - 3 / 2, hf.continuous.sub continuous_const⟩
  have hg : ContDiff ℝ (k : ℕ) (g : ℝ → ℝ) := hf.sub contDiff_const
  let V := volterra (R := ℝ) hU (1 : C(Icc (0 : ℝ) U,ℝ))
  refine ⟨fun x => V (superpose g (A x)), V.contDiff.comp_contDiffOn (superpose_contDiffOn hs hA hg), ?_⟩
  intro x hx t
  rw [volterra_one_eval]
  apply intervalIntegral.integral_congr
  intro v hv
  rw [uIcc_of_le t.2.1] at hv
  have hv' : v ∈ Icc (0 : ℝ) U := ⟨hv.1,hv.2.trans t.2.2⟩
  change g (A x (projIcc 0 U hU v)) = deriv f (Φ x v) - 3 / 2
  rw [projIcc_of_mem hU hv', hEq x hx]
  rfl

/-- The actual triangular chart has finite-order spatial smoothness as a map
into the full continuous path space on any compact time window. -/
theorem triangular_finite_path {U : ℝ} (hU : 0 ≤ U) {k : ℕ}
    {f : ℝ → ℝ} {Φ : ℝ → ℝ → ℝ} {s : Set ℝ} (hs : IsOpen s)
    {A : ℝ → C(Icc (0 : ℝ) U,ℝ)} (hA : ContDiffOn ℝ (k : ℕ) A s)
    (hEq : ∀ x ∈ s, ∀ t, A x t = Φ x t)
    (hf : ContDiff ℝ (k : ℕ) (deriv f)) :
    ∃ P : Plane → C(Icc (0 : ℝ) U,Plane),
      ContDiffOn ℝ (k : ℕ) P ((univ : Set ℝ) ×ˢ s) ∧
      ∀ p ∈ (univ : Set ℝ) ×ˢ s, ∀ t, P p t =
        backwardChart (fun x => Real.exp (logWeight f Φ t x)) (fun x => Φ x t) p := by
  let T : Type := Icc (0 : ℝ) U
  obtain ⟨L,hL,hLData⟩ := logarithm_finite_path hU hs hA hEq hf
  let expC : C(ℝ,ℝ) := ⟨Real.exp,Real.continuous_exp⟩
  let C : ℝ →L[ℝ] C(T,ℝ) := ContinuousLinearMap.const (R := ℝ) T
  let N : ℝ → C(T,ℝ) := fun x => superpose expC (L x)
  have hN : ContDiffOn ℝ (k : ℕ) N s := superpose_contDiffOn hs hL Real.contDiff_exp
  have hsnd : MapsTo (Prod.snd : Plane → ℝ) ((univ : Set ℝ) ×ˢ s) s := fun _ hp => hp.2
  let P (p : Plane) := pairPath T (C p.1 * N p.2, A p.2)
  refine ⟨P, (pairPath T).contDiff.comp_contDiffOn ?_, ?_⟩
  · exact (((C.contDiff.comp contDiff_fst).contDiffOn).mul
      (hN.comp contDiff_snd.contDiffOn hsnd)).prodMk (hA.comp contDiff_snd.contDiffOn hsnd)
  · intro p hp t
    change ((C p.1) t * Real.exp (L p.2 t), A p.2 t) = _
    rw [hLData p.2 hp.2, hEq p.2 hp.2]
    rfl

private theorem path_eval_iteratedDeriv {U : ℝ} {A : ℝ → C(Icc (0 : ℝ) U,ℝ)}
    {i : ℕ} {x : ℝ} (hA : ContDiffAt ℝ (i : ℕ) A x) (t : Icc (0 : ℝ) U) :
    iteratedDeriv i (fun y => A y t) x = iteratedDeriv i A x t := by
  let L := ContinuousMap.evalCLM (R := ℝ) (M := ℝ) t
  simp only [iteratedDeriv_eq_iteratedFDeriv]
  change iteratedFDeriv ℝ i (L ∘ A) x (fun _ => 1) = L (iteratedFDeriv ℝ i A x (fun _ => 1))
  rw [L.iteratedFDeriv_comp_left hA le_rfl]
  rfl

/-- The logarithmic contraction gains a factor of the time horizon, by the
actual bounded path integral. Its input bound involves the genuine source jet. -/
theorem logarithm_jet_bound {u : ℝ} (hu : 0 ≤ u) {i : ℕ}
    {f : ℝ → ℝ} {Φ : ℝ → ℝ → ℝ} {t : ℝ} {C : ℝ} (hC : 0 ≤ C)
    {A : ℝ → C(Icc (0 : ℝ) u,ℝ)} (hA : ContDiff ℝ (i : ℕ) A)
    (hEq : ∀ x v, A x v = Φ x v) (hf : ContDiff ℝ (i : ℕ) (deriv f))
    (hBound : ∀ v ∈ Icc 0 u, ‖iteratedDeriv i (fun x => deriv f (Φ x v) - 3 / 2) t‖ ≤ C) :
    ‖iteratedDeriv i (logWeight f Φ u) t‖ ≤ u * C := by
  let T : Type := Icc (0 : ℝ) u
  let g : C(ℝ,ℝ) := ⟨fun x => deriv f x - 3 / 2, hf.continuous.sub continuous_const⟩
  have hg : ContDiff ℝ (i : ℕ) (g : ℝ → ℝ) := hf.sub contDiff_const
  let V := volterra (R := ℝ) hu (1 : C(T,ℝ))
  let r : T := ⟨u,hu,le_rfl⟩
  let E := ContinuousMap.evalCLM (R := ℝ) (M := ℝ) r
  let P : ℝ → C(T,ℝ) := fun x => superpose g (A x)
  have hP : ContDiff ℝ (i : ℕ) P :=
    contDiffOn_univ.mp (superpose_contDiffOn isOpen_univ hA.contDiffOn hg)
  have hPEval (v : T) : (fun x => P x v) = (fun x => deriv f (Φ x v) - 3 / 2) := by
    funext x
    rw [show P x v = g (A x v) from rfl, hEq x v]
    rfl
  have hPNorm : ‖iteratedDeriv i P t‖ ≤ C := (ContinuousMap.norm_le _ hC).mpr fun v => by
    rw [← path_eval_iteratedDeriv hP.contDiffAt v, hPEval v]
    exact hBound v v.2
  have hEV : ‖E.comp V‖ ≤ u := by
    have hE : ‖E‖ ≤ 1 := E.opNorm_le_bound zero_le_one fun Q => by
      change ‖Q r‖ ≤ 1 * ‖Q‖
      simpa only [one_mul] using ContinuousMap.norm_coe_le_norm Q r
    have hOne : ‖(1 : C(T,ℝ))‖ ≤ 1 := (ContinuousMap.norm_le _ zero_le_one).mpr (by intro v; simp)
    have hV : ‖V‖ ≤ u := (norm_volterra_le (R := ℝ) hu _).trans
      (by simpa only [mul_one] using mul_le_mul_of_nonneg_left hOne hu)
    exact ((E.opNorm_comp_le V).trans (mul_le_mul hE hV (norm_nonneg _) zero_le_one)).trans_eq (one_mul u)
  have hL : logWeight f Φ u = E.comp V ∘ P := by
    funext x
    change logWeight f Φ u x = V (P x) r
    rw [volterra_one_eval]
    apply intervalIntegral.integral_congr
    intro v hv
    rw [uIcc_of_le hu] at hv
    change deriv f (Φ x v) - 3 / 2 = g (A x (projIcc 0 u hu v))
    rw [projIcc_of_mem hu hv, hEq x]
    rfl
  rw [hL, ← norm_iteratedFDeriv_eq_norm_iteratedDeriv]
  exact (((E.comp V).norm_iteratedFDeriv_comp_left hP.contDiffAt le_rfl).trans
    (mul_le_mul hEV (by rwa [norm_iteratedFDeriv_eq_norm_iteratedDeriv]) (norm_nonneg _) hu))

/-- The globally extended scalar flow agrees on the trapped interval with the
clamped flow used for the sharp inset and high-order estimates. -/
theorem global_phase_agrees_clamped
    {f : ℝ → ℝ} {Φ Ψ : ℝ → ℝ → ℝ} {left right : ℝ} {K L : ℝ≥0}
    (h : left ≤ right) (hLip : LipschitzWith L (fun x => -f x))
    (hLocal : LipschitzOnWith K f (Icc left right)) (hl : f left ≤ 0) (hr : 0 ≤ f right)
    (hΦ₀ : ∀ x, Φ x 0 = x) (hΨ₀ : ∀ x, Ψ x 0 = x)
    (hΦD : ∀ x u, HasDerivAt (Φ x) (-f (Φ x u)) u)
    (hΨD : ∀ x u, HasDerivAt (Ψ x) (ScalarCenterFlow.clampedBackward f h (Ψ x u)) u) :
    ∀ x ∈ Icc left right, ∀ u ≥ 0, Φ x u = Ψ x u := by
  intro x hx u hu
  let g := ScalarCenterFlow.clampedBackward f h
  have hGlob : LipschitzWith K g := ScalarCenterFlow.clampedBackward_lipschitz h hLocal
  have hΦStay := (CenterOrbit.trapped_center_trajectory hLip (hΦD x) ((hΦ₀ x).symm ▸ hx)
    (by simpa only [neg_nonneg] using hl) (by simpa only [neg_nonpos] using hr)).1
  have hEqD (v : ℝ) (hv : v ∈ Ico 0 u) : HasDerivWithinAt (Φ x) (g (Φ x v)) (Ici v) v := by
    rw [show g (Φ x v) = _ from ScalarCenterFlow.clampedBackward_eq h (hΦStay v hv.1)]
    exact (hΦD x v).hasDerivWithinAt
  have hC {γ : ℝ → ℝ} {a : ℝ → ℝ} (hd : ∀ v, HasDerivAt γ (a v) v) :
      ContinuousOn γ (Icc 0 u) := fun v _ => (hd v).continuousAt.continuousWithinAt
  have hCmp := ODE_solution_unique_of_mem_Icc_right
    (s := fun _ => (univ : Set ℝ)) (v := fun _ => g)
    (fun _ _ => hGlob.lipschitzOnWith) (hC (hΦD x)) hEqD (fun _ _ => trivial)
    (hC (hΨD x)) (fun v _ => (hΨD x v).hasDerivWithinAt) (fun _ _ => trivial)
    ((hΦ₀ x).trans (hΨ₀ x).symm)
  exact hCmp ⟨hu,le_rfl⟩

/-- Sharp bounds for the actual globally extended scalar flow, including
label jets at both endpoints of the closed trapped interval. -/
theorem global_phase_closed_jet_bounds
    {f : ℝ → ℝ} {left right : ℝ} {L : ℝ≥0} {Φ : ℝ → ℝ → ℝ} {N : ℕ} {ε C : ℝ}
    (h : left < right) (hf : ContDiff ℝ ((N+1 : ℕ) : WithTop ENat) f)
    (hLip : LipschitzWith L (fun x => -f x)) (hl : f left ≤ 0) (hr : 0 ≤ f right)
    (h₀ : ∀ x, Φ x 0 = x) (hD : ∀ x u, HasDerivAt (Φ x) (-f (Φ x u)) u)
    (hAdd : ∀ x u v, Φ x (u+v) = Φ (Φ x u) v)
    (hε : 0 < ε) (hC : 0 ≤ C)
    (hSmall : ∀ x ∈ Icc left right, ‖deriv f x‖ ≤ ε)
    (hHigher : ∀ i, 2 ≤ i → i ≤ N → ∀ x ∈ Icc left right, ‖iteratedDeriv i f x‖ ≤ C) :
    ∃ B ≥ 1, ∀ i, 1 ≤ i → i ≤ N → ∀ x ∈ Icc left right, ∀ u ≥ 0,
      ‖iteratedDeriv i (fun p => Φ p u) x‖ ≤ (B * Real.exp (ε*u))^i := by
  let K : ℝ≥0 := ⟨ε,hε.le⟩
  have hf1 : ContDiff ℝ 1 f := hf.of_le (by exact_mod_cast Nat.succ_pos N)
  have hdf (x : ℝ) (_ : x ∈ Icc left right) : HasDerivAt f (deriv f x) x :=
    (hf1.differentiable one_ne_zero x).hasDerivAt
  have hLocal := ScalarCenterFlow.interval_lipschitz_of_derivative_bound hdf (K := K) hSmall
  obtain ⟨Ψ,hΨ₀,hΨD,hΨAdd,_⟩ := ScalarCenterFlow.exists_trapped_backward_center_flow h.le hdf
    (K := K) hSmall hl hr
  obtain ⟨B,hB,hGrowth⟩ := ActualScalarPhaseGrowth.actual_clamped_phase_uniform_jet_growth
    h.le hf hLocal hl hr hΨ₀ hΨD hΨAdd hε hC hSmall hHigher
  have hEq := global_phase_agrees_clamped h.le hLip hLocal hl hr h₀ hΨ₀ hD hΨD
  refine ⟨B,hB,fun i hi hiN x hx u hu => ?_⟩
  obtain ⟨A,hA,hAeq⟩ := ScalarDriftExtension.global_scalar_flow_finite_path hu hf.neg hLip h₀ hD hAdd
  let T : Type := Icc (0 : ℝ) u
  let v : T := ⟨u,hu,le_rfl⟩
  let E := ContinuousMap.evalCLM (R := ℝ) (M := ℝ) v
  have hTime : ContDiff ℝ ((N+1 : ℕ) : WithTop ENat) (fun p => Φ p u) := by
    have he : (fun p => Φ p u) = E ∘ A := funext fun p => (hAeq p v).symm
    rw [he]
    exact E.contDiff.comp hA
  have hCont := (hTime.continuous_iteratedDeriv i (by exact_mod_cast hiN.trans (Nat.le_succ N))).norm
  have hInterior (t : ℝ) (ht : t ∈ Ioo left right) :
      ‖iteratedDeriv i (fun p => Φ p u) t‖ ≤ (B * Real.exp (ε*u))^i := by
    have hfEq : (fun p => Φ p u) =ᶠ[𝓝 t] (fun p => Ψ p u) := by
      filter_upwards [isOpen_Ioo.mem_nhds ht] with p hp
      exact hEq p (Ioo_subset_Icc_self hp) u hu
    rw [hfEq.iteratedDeriv_eq]
    exact hGrowth i hi hiN t ht u hu
  have hx' : x ∈ closure (Ioo left right) := (closure_Ioo h.ne).symm ▸ hx
  exact le_on_closure hInterior hCont.continuousOn continuousOn_const hx'

/-- The sharp uniform contraction exponent follows from the actual logarithm
on the closed trapped interval. -/
theorem logWeight_le {f : ℝ → ℝ} {Φ : ℝ → ℝ → ℝ} {left right ε u x : ℝ}
    (hu : 0 ≤ u) (hdf : Continuous (deriv f)) (hTime : Continuous (Φ x))
    (hStay : ∀ v ∈ Icc 0 u, Φ x v ∈ Icc left right)
    (hSmall : ∀ t ∈ Icc left right, ‖deriv f t‖ ≤ ε) :
    logWeight f Φ u x ≤ -(3 / 2 - ε) * u := by
  have hI := intervalIntegral.integral_mono_on (μ := volume)
    (f := fun t => deriv f (Φ x t) - 3 / 2) (g := fun _ => ε - 3 / 2) hu
    (((hdf.comp hTime).sub continuous_const).intervalIntegrable 0 u) intervalIntegrable_const
    (fun t ht => sub_le_sub_right ((le_abs_self (deriv f (Φ x t))).trans
      (by simpa only [Real.norm_eq_abs] using hSmall _ (hStay t ht))) (3/2))
  simpa only [logWeight, intervalIntegral.integral_const, sub_zero, smul_eq_mul,
    neg_sub, mul_comm] using hI

/-- On a compact set all of the finitely many normal jets of a prescribed
smooth scalar function have a single uniform bound. -/
theorem compact_scalar_jets_bounded {g : ℝ → ℝ} {K : Set ℝ} {N : ℕ}
    (hK : IsCompact K) (hg : ContDiff ℝ (N : ℕ) g) :
    ∃ C ≥ 0, ∀ i ≤ N, ∀ x ∈ K, ‖iteratedDeriv i g x‖ ≤ C := by
  classical
  let P := Fin (N+1)
  have hBound (i : P) : ∃ C ≥ 0, ∀ x ∈ K, ‖iteratedDeriv (i : ℕ) g x‖ ≤ C := by
    obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn
      ((hg.continuous_iteratedDeriv _ (by exact_mod_cast Nat.le_of_lt_succ i.2)).continuousOn)
    exact ⟨max 0 C, le_max_left _ _, fun x hx => (hC x hx).trans (le_max_right _ _)⟩
  choose c hc hcb using hBound
  refine ⟨∑ i : P, c i, Finset.sum_nonneg fun i _ => hc i, ?_⟩
  intro i hi x hx
  let j : P := ⟨i,Nat.lt_succ_of_le hi⟩
  exact (hcb j x hx).trans (Finset.single_le_sum (fun k _ => hc k) (Finset.mem_univ j))

/-- The actual normal log weight on the globally extended flow satisfies
all fixed-order logarithmic jet bounds, with the sharp exponential rate iε. -/
theorem logarithm_closed_jet_bounds
    {f : ℝ → ℝ} {Φ : ℝ → ℝ → ℝ} {left right ε B : ℝ} {N : ℕ} {K : ℝ≥0}
    (hf : ContDiff ℝ ((N+1 : ℕ) : WithTop ENat) f)
    (hLip : LipschitzWith K (fun x => -f x)) (hl : f left ≤ 0) (hr : 0 ≤ f right)
    (h₀ : ∀ x, Φ x 0 = x) (hD : ∀ x u, HasDerivAt (Φ x) (-f (Φ x u)) u)
    (hAdd : ∀ x u v, Φ x (u+v) = Φ (Φ x u) v)
    (hε : 0 ≤ ε) (hB : 1 ≤ B)
    (hGrowth : ∀ i, 1 ≤ i → i ≤ N → ∀ t ∈ Icc left right, ∀ v ≥ 0,
      ‖iteratedDeriv i (fun p => Φ p v) t‖ ≤ (B * Real.exp (ε*v))^i) :
    ∃ A ≥ 1, ∀ i, 1 ≤ i → i ≤ N → ∀ t ∈ Icc left right, ∀ u ≥ 0,
      ‖iteratedDeriv i (logWeight f Φ u) t‖ ≤ A * u * Real.exp ((i : ℝ) * ε * u) := by
  let g := fun x => deriv f x - 3 / 2
  have hdf : ContDiff ℝ (N : ℕ) (deriv f) := by
    rw [← contDiffOn_univ]
    exact hf.contDiffOn.deriv_of_isOpen isOpen_univ (by exact_mod_cast le_rfl)
  have hg : ContDiff ℝ (N : ℕ) g := hdf.sub contDiff_const
  obtain ⟨C,hC,hCG⟩ := compact_scalar_jets_bounded (K := Icc left right) isCompact_Icc hg
  let A := max 1 ((N.factorial : ℝ) * C * B^N)
  refine ⟨A,le_max_left _ _,fun i hi hiN t ht u hu => ?_⟩
  let T : Type := Icc (0 : ℝ) u
  obtain ⟨P,hP,hPEq⟩ := ScalarDriftExtension.global_scalar_flow_finite_path hu hf.neg hLip h₀ hD hAdd
  have hiN' : (i : WithTop ENat) ≤ N := by exact_mod_cast hiN
  have hPN : ContDiff ℝ (N : ℕ) P := hP.of_le (by exact_mod_cast Nat.le_succ N)
  have hΦStay := (CenterOrbit.trapped_center_trajectory hLip (hD t) ((h₀ t).symm ▸ ht)
    (by simpa only [neg_nonneg] using hl) (by simpa only [neg_nonpos] using hr)).1
  have hDirect (v : ℝ) (hv : v ∈ Icc 0 u) :
      ‖iteratedDeriv i (fun x => g (Φ x v)) t‖ ≤ A * Real.exp ((i : ℝ) * ε * u) := by
    let z : T := ⟨v,hv⟩
    let E := ContinuousMap.evalCLM (R := ℝ) (M := ℝ) z
    let ψ := fun x => Φ x v
    have hψ : ContDiff ℝ (N : ℕ) ψ := by
      have he : ψ = E ∘ P := funext fun x => (hPEq x z).symm
      rw [he]
      exact E.contDiff.comp hPN
    have hCom := norm_iteratedFDeriv_comp_le hg hψ hiN' t (C := C) (D := B * Real.exp (ε*v))
      (fun j hj => by
        rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv]
        exact hCG j (hj.trans hiN) _ (hΦStay v hv.1))
      (fun j hj hj' => by
        rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv]
        exact hGrowth j hj (hj'.trans hiN) t ht v hv.1)
    rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, mul_pow, ← Real.exp_natCast_mul] at hCom
    refine hCom.trans ?_
    rw [← mul_assoc]
    have hB₀ : 0 ≤ B := zero_le_one.trans hB
    have hFact : (i.factorial : ℝ) ≤ N.factorial := by exact_mod_cast Nat.factorial_le hiN
    have hExp : Real.exp ((i : ℝ) * (ε*v)) ≤ Real.exp ((i : ℝ) * ε * u) := by
      rw [mul_assoc]
      exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hv.2 hε) (Nat.cast_nonneg i))
    have hAmp : (i.factorial : ℝ) * C * B^i ≤ A := by
      exact (mul_le_mul (mul_le_mul_of_nonneg_right hFact hC) (pow_le_pow_right₀ hB hiN)
        (pow_nonneg hB₀ i) (by positivity)).trans (le_max_right _ _)
    exact mul_le_mul hAmp hExp (Real.exp_pos _).le (zero_le_one.trans (le_max_left _ _))
  have hA := logarithm_jet_bound hu (i := i) (t := t) (C := A * Real.exp ((i : ℝ) * ε * u))
    (mul_nonneg (zero_le_one.trans (le_max_left _ _)) (Real.exp_pos _).le)
    (hPN.of_le hiN') hPEq (hdf.of_le hiN') hDirect
  convert hA using 1; ring

/-- The fixed-order jets of the actual normal weight βʲ retain the factor
`(1 + j*u)^i`, with the contraction exponent `-j*κ`. -/
theorem scaled_exp_jet_bound
    {L : ℝ → ℝ} {t ε κ A u : ℝ} {N j i : ℕ} (hi : i ≤ N)
    (hA : 1 ≤ A) (hu : 0 ≤ u)
    (hL : ContDiff ℝ (N : ℕ) L) (hCut : L t ≤ -κ*u)
    (hJet : ∀ k, 1 ≤ k → k ≤ N →
      ‖iteratedDeriv k L t‖ ≤ A * u * Real.exp ((k : ℝ) * ε * u)) :
    ‖iteratedDeriv i (fun x => Real.exp (L x)^j) t‖ ≤
      (i.factorial : ℝ) * A^i * (1 + (j : ℝ)*u)^i * Real.exp (((i : ℝ)*ε - (j : ℝ)*κ)*u) := by
  let J := (j : ℝ)
  let G := fun x => J * L x
  let d := A * (1 + J*u) * Real.exp (ε*u)
  have hG : ContDiff ℝ (N : ℕ) G := contDiff_const.mul hL
  have hGJ (k : ℕ) (hk : 1 ≤ k) (hki : k ≤ i) : ‖iteratedFDeriv ℝ k G t‖ ≤ d^k := by
    rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv]
    change ‖iteratedDeriv k (fun x => J * L x) t‖ ≤ _
    rw [iteratedDeriv_const_mul_field, norm_mul, Real.norm_eq_abs J, abs_of_nonneg (Nat.cast_nonneg j)]
    have hT : 1 ≤ A * (1 + J*u) := one_le_mul_of_one_le_of_one_le hA (le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg j) hu))
    have hP : A*(J*u) ≤ (A*(1+J*u))^k := by
      have hh : A*(J*u) ≤ A*(1+J*u) := mul_le_mul_of_nonneg_left (by linarith) (zero_le_one.trans hA)
      exact hh.trans (by simpa only [pow_one] using pow_le_pow_right₀ hT hk)
    calc
      _ ≤ J * (A * u * Real.exp ((k : ℝ) * ε * u)) :=
        mul_le_mul_of_nonneg_left (hJet k hk (hki.trans hi)) (Nat.cast_nonneg j)
      _ = A*(J*u) * Real.exp ((k : ℝ) * (ε*u)) := by
        rw [mul_assoc (k : ℝ) ε u]
        ring
      _ ≤ (A*(1+J*u))^k * Real.exp ((k : ℝ) * (ε*u)) :=
        mul_le_mul_of_nonneg_right hP (Real.exp_pos _).le
      _ = d^k := by simp only [d,mul_pow,← Real.exp_natCast_mul]
  have hC : ∀ k ≤ i, ‖iteratedFDeriv ℝ k Real.exp (G t)‖ ≤ Real.exp (G t) := by
    intro k hk
    rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, iteratedDeriv_eq_iterate, Real.iter_deriv_exp,
      Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  have hiN : (i : WithTop ENat) ≤ N := by exact_mod_cast hi
  have hh := norm_iteratedFDeriv_comp_le Real.contDiff_exp hG hiN t hC hGJ
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv] at hh
  have hEq : (fun x => Real.exp (L x)^j) = Real.exp ∘ G := by
    funext x
    exact (Real.exp_natCast_mul j (L x)).symm
  rw [hEq]
  refine hh.trans ?_
  have hE : Real.exp (G t) ≤ Real.exp (-(J*κ)*u) :=
    Real.exp_le_exp.mpr (by dsimp [G]; calc
      J * L t ≤ J * (-κ*u) := mul_le_mul_of_nonneg_left hCut (Nat.cast_nonneg j)
      _ = -(J*κ)*u := by ring)
  calc
    _ ≤ (i.factorial : ℝ) * Real.exp (-(J*κ)*u) * d^i := by gcongr
    _ = _ := by
      dsimp [d]
      rw [mul_pow, mul_pow, ← Real.exp_natCast_mul,
        ← show -(J*κ)*u + (i : ℝ)*(ε*u) = ((i : ℝ)*ε - J*κ)*u by ring, Real.exp_add]
      ring

/-- The triangular flow of the actual globally extended center path. -/
noncomputable def flowMap (f : ℝ → ℝ) (Φ : ℝ → ℝ → ℝ) (u : ℝ) : Plane → Plane :=
  backwardChart (fun t => Real.exp (logWeight f Φ u t)) (fun t => Φ t u)

/-- Global finite-time path representatives for the actual center, its log
contraction, and the resulting two-dimensional map. -/
theorem actual_flow_finite_paths
    {f : ℝ → ℝ} {K : ℝ≥0} {Φ : ℝ → ℝ → ℝ} {N : ℕ} {U : ℝ}
    (hU : 0 ≤ U) (hf : ContDiff ℝ ((N+1 : ℕ) : WithTop ENat) f)
    (hLip : LipschitzWith K (fun x => -f x))
    (h₀ : ∀ x, Φ x 0 = x) (hD : ∀ x u, HasDerivAt (Φ x) (-f (Φ x u)) u)
    (hAdd : ∀ x u v, Φ x (u+v) = Φ (Φ x u) v) :
    ∃ (A L : ℝ → C(Icc (0 : ℝ) U,ℝ)) (P : Plane → C(Icc (0 : ℝ) U,Plane)),
      ContDiff ℝ (N : ℕ) A ∧ ContDiff ℝ (N : ℕ) L ∧ ContDiff ℝ (N : ℕ) P ∧
      (∀ x t, A x t = Φ x t) ∧ (∀ x t, L x t = logWeight f Φ t x) ∧
      ∀ x t, P x t = flowMap f Φ t x := by
  have hdf : ContDiff ℝ (N : ℕ) (deriv f) := by
    rw [← contDiffOn_univ]
    exact hf.contDiffOn.deriv_of_isOpen isOpen_univ (by exact_mod_cast le_rfl)
  obtain ⟨A,hA,hAEq⟩ := ScalarDriftExtension.global_scalar_flow_finite_path hU hf.neg hLip h₀ hD hAdd
  have hAN : ContDiff ℝ (N : ℕ) A := hA.of_le (by exact_mod_cast Nat.le_succ N)
  obtain ⟨L,hL,hLEq⟩ := logarithm_finite_path hU isOpen_univ hAN.contDiffOn (fun x _ => hAEq x) hdf
  obtain ⟨P,hP,hPEq⟩ := triangular_finite_path hU isOpen_univ hAN.contDiffOn (fun x _ => hAEq x) hdf
  refine ⟨A,L,P,hAN,contDiffOn_univ.mp hL,contDiffOn_univ.mp ?_,hAEq,fun x t => hLEq x trivial t,?_⟩
  · simpa only [univ_prod_univ] using hP
  · intro x t
    exact hPEq x ⟨trivial,trivial⟩ t

/-- The actual scalar center and logarithmic factor, and the actual spatial
flow, have continuous finite families of spatial jets for all u≥0. -/
theorem actual_flow_time_spatial_jets
    {f : ℝ → ℝ} {K : ℝ≥0} {Φ : ℝ → ℝ → ℝ} {N : ℕ}
    (hf : ContDiff ℝ ((N+1 : ℕ) : WithTop ENat) f)
    (hLip : LipschitzWith K (fun x => -f x))
    (h₀ : ∀ x, Φ x 0 = x) (hD : ∀ x u, HasDerivAt (Φ x) (-f (Φ x u)) u)
    (hAdd : ∀ x u v, Φ x (u+v) = Φ (Φ x u) v) :
    TimeSpatialJets (univ : Set ℝ) (Ici 0) N (fun u x => Φ x u) ∧
    TimeSpatialJets (univ : Set ℝ) (Ici 0) N (logWeight f Φ) ∧
    TimeSpatialJets (univ : Set Plane) (Ici 0) N (flowMap f Φ) := by
  refine ⟨TimeSpatialJets.of_finite_paths isOpen_univ ?_,
    TimeSpatialJets.of_finite_paths isOpen_univ ?_, TimeSpatialJets.of_finite_paths isOpen_univ ?_⟩ <;>
    intro U hU <;> obtain ⟨A,L,P,hA,hL,hP,hAe,hLe,hPe⟩ :=
      actual_flow_finite_paths hU.le hf hLip h₀ hD hAdd
  · exact ⟨A,hA.contDiffOn,fun x _ => hAe x⟩
  · exact ⟨L,hL.contDiffOn,fun x _ => hLe x⟩
  · exact ⟨P,hP.contDiffOn,fun x _ => hPe x⟩

/-- Polynomial and exponential factors in the real normal weight and the
triangular flow all follow from the actual closed-interval scalar estimates. -/
theorem actual_triangular_spatial_growth
    {f : ℝ → ℝ} {left right b₀ : ℝ} {K : ℝ≥0} {Φ : ℝ → ℝ → ℝ} {N : ℕ} {ε : ℝ}
    (h : left < right) (hb₀ : 0 ≤ b₀) (hε : 0 < ε) (hε' : ε < 3/2)
    (hf : ContDiff ℝ ((N+1 : ℕ) : WithTop ENat) f)
    (hLip : LipschitzWith K (fun x => -f x)) (hl : f left ≤ 0) (hr : 0 ≤ f right)
    (hSmall : ∀ x ∈ Icc left right, ‖deriv f x‖ ≤ ε)
    (h₀ : ∀ x, Φ x 0 = x) (hD : ∀ x u, HasDerivAt (Φ x) (-f (Φ x u)) u)
    (hAdd : ∀ x u v, Φ x (u+v) = Φ (Φ x u) v) :
    ∃ A ≥ 1, ∃ C ≥ 0,
      (∀ i, 1 ≤ i → i ≤ N → ∀ t ∈ Icc left right, ∀ u ≥ 0,
        ‖iteratedDeriv i (logWeight f Φ u) t‖ ≤ A * u * Real.exp ((i : ℝ) * ε * u)) ∧
      (∀ i ≤ N, ∀ j : ℕ, ∀ p ∈ Icc (-b₀,left) (b₀,right), ∀ u ≥ 0,
        ‖iteratedFDeriv ℝ i (fun q : Plane => Real.exp (logWeight f Φ u q.2)^j) p‖ ≤
          C * (1 + (j : ℝ)*u)^N * Real.exp (((N : ℝ)*ε - (j : ℝ)*(3/2-ε))*u)) ∧
      ∀ i, 1 ≤ i → i ≤ N → ∀ p ∈ Icc (-b₀,left) (b₀,right), ∀ u ≥ 0,
        ‖iteratedFDeriv ℝ i (flowMap f Φ u) p‖ ≤
          A^i * Real.exp ((i : ℝ) * (ε+1) * u) := by
  have hfN : ContDiff ℝ (N : ℕ) f := hf.of_le (by exact_mod_cast Nat.le_succ N)
  have hf₁ : ContDiff ℝ 1 f := hf.of_le (by exact_mod_cast Nat.succ_pos N)
  obtain ⟨C,hC,hF⟩ := compact_scalar_jets_bounded (K := Icc left right) isCompact_Icc hfN
  obtain ⟨B,hB,hΦ⟩ := global_phase_closed_jet_bounds h hf hLip hl hr h₀ hD hAdd hε hC hSmall
    (fun i _ => hF i)
  obtain ⟨E,hE,hEJet⟩ := logarithm_closed_jet_bounds hf hLip hl hr h₀ hD hAdd hε.le hB hΦ
  obtain ⟨hsΦ,hsL,hsP⟩ := actual_flow_time_spatial_jets hf hLip h₀ hD hAdd
  let κ := 3/2-ε
  let Cw := (N.factorial : ℝ)*E^N
  let V := max Cw (B^N)
  have hCw : 1 ≤ Cw := one_le_mul_of_one_le_of_one_le (by exact_mod_cast Nat.factorial_pos N)
    (one_le_pow₀ hE)
  have hV : 1 ≤ V := hCw.trans (le_max_left _ _)
  let Cp := ((N : ℝ)+1) * 2^N * (b₀+1) * V
  let A := max E Cp
  have hA : 1 ≤ A := hE.trans (le_max_left _ _)
  have hLog (u : ℝ) (hu : 0 ≤ u) (t : ℝ) (ht : t ∈ Icc left right) :
      logWeight f Φ u t ≤ -κ*u := by
    have hStay := (CenterOrbit.trapped_center_trajectory hLip (hD t) ((h₀ t).symm ▸ ht)
      (by simpa only [neg_nonneg] using hl) (by simpa only [neg_nonpos] using hr)).1
    exact logWeight_le hu hf₁.continuous_deriv_one
      (continuous_iff_continuousAt.mpr fun v => (hD t v).continuousAt)
      (fun v hv => hStay v hv.1) hSmall
  refine ⟨A,hA,Cw,zero_le_one.trans hCw,?_,?_,?_⟩
  · intro i hi hiN t ht u hu
    exact (hEJet i hi hiN t ht u hu).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) hu) (Real.exp_pos _).le)
  · intro i hi j p hp u hu
    have hL := contDiffOn_univ.mp (hsL.spatial u hu)
    have hLExp : ContDiff ℝ (N : ℕ) (fun x => Real.exp (logWeight f Φ u x)^j) :=
      (Real.contDiff_exp.comp hL).pow j
    have hSnd := EulerNonexistence.WeightedJets.snd_iterated_norm_le
      (p := p) (hLExp.of_le (by exact_mod_cast hi))
    refine hSnd.trans ((scaled_exp_jet_bound hi hE hu hL (hLog u hu p.2 ⟨hp.1.2,hp.2.2⟩)
      (fun k hk hkN => hEJet k hk hkN p.2 ⟨hp.1.2,hp.2.2⟩ u hu)).trans ?_)
    have hAmp : (i.factorial : ℝ)*E^i ≤ Cw := mul_le_mul
      (by exact_mod_cast Nat.factorial_le hi) (pow_le_pow_right₀ hE hi) (by positivity) (by positivity)
    have hPoly : (1 + (j : ℝ)*u)^i ≤ (1 + (j : ℝ)*u)^N := pow_le_pow_right₀ (le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg j) hu)) hi
    have hExp : Real.exp (((i : ℝ)*ε-(j : ℝ)*κ)*u) ≤ Real.exp (((N : ℝ)*ε-(j : ℝ)*κ)*u) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right
        (sub_le_sub_right (mul_le_mul_of_nonneg_right (by exact_mod_cast hi) hε.le) _) hu)
    exact mul_le_mul (mul_le_mul hAmp hPoly (by positivity) (by positivity)) hExp
      (Real.exp_pos _).le (by dsimp [Cw]; positivity)
  · intro i hi hiN p hp u hu
    have ht : p.2 ∈ Icc left right := ⟨hp.1.2,hp.2.2⟩
    have hWidth : ‖p.1‖ ≤ b₀ := by rw [Real.norm_eq_abs,abs_le]; exact ⟨hp.1.1,hp.2.1⟩
    have hL := contDiffOn_univ.mp (hsL.spatial u hu)
    have hBeta : ContDiff ℝ (N : ℕ) (fun x => Real.exp (logWeight f Φ u x)) := Real.contDiff_exp.comp hL
    have hPhi := contDiffOn_univ.mp (hsΦ.spatial u hu)
    have hBD (k : ℕ) (hk : k ≤ N) :
        ‖iteratedDeriv k (fun x => Real.exp (logWeight f Φ u x)) p.2‖ ≤
          V * Real.exp ((k : ℝ) * (ε+1) * u) := by
      have hJ := scaled_exp_jet_bound (j := 1) hk hE hu hL (hLog u hu p.2 ht)
        (fun j hj hjN => hEJet j hj hjN p.2 ht u hu)
      simp only [Nat.cast_one,one_mul,pow_one] at hJ
      refine hJ.trans ?_
      have hAmp : (k.factorial : ℝ)*E^k ≤ V := (show (k.factorial : ℝ)*E^k ≤ Cw from
        mul_le_mul (by exact_mod_cast Nat.factorial_le hk) (pow_le_pow_right₀ hE hk)
          (by positivity) (by positivity)).trans (le_max_left _ _)
      have hPoly := pow_le_pow_left₀ (show 0 ≤ 1+u by linarith) (by simpa only [add_comm] using Real.add_one_le_exp u) k
      rw [← Real.exp_natCast_mul] at hPoly
      have hExp : Real.exp ((k : ℝ)*u) * Real.exp (((k : ℝ)*ε-κ)*u) ≤
          Real.exp ((k : ℝ)*(ε+1)*u) := by
        rw [← Real.exp_add]
        exact Real.exp_le_exp.mpr (by dsimp [κ]; nlinarith [mul_nonneg (sub_nonneg.mpr hε'.le) hu])
      calc
        _ = ((k.factorial : ℝ)*E^k) * ((1+u)^k * Real.exp (((k : ℝ)*ε-κ)*u)) := by ring
        _ ≤ _ := mul_le_mul hAmp ((mul_le_mul_of_nonneg_right hPoly (Real.exp_pos _).le).trans hExp)
          (by positivity) (zero_le_one.trans hV)
    have hPD (k : ℕ) (hk : 1 ≤ k) (hkN : k ≤ N) :
        ‖iteratedDeriv k (fun x => Φ x u) p.2‖ ≤ V * Real.exp ((k : ℝ)*(ε+1)*u) := by
      refine (hΦ k hk hkN p.2 ht u hu).trans ?_
      rw [mul_pow,← Real.exp_natCast_mul]
      refine mul_le_mul ((pow_le_pow_right₀ hB hkN).trans (le_max_right _ _))
        (Real.exp_le_exp.mpr ?_) (Real.exp_pos _).le (zero_le_one.trans hV)
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
        (le_add_of_nonneg_right zero_le_one : ε ≤ ε+1) hu) (Nat.cast_nonneg k)
    exact (EulerNonexistence.WeightedJets.triangular_pullback_growth_at_finite_order hV hWidth
      (by linarith) hu hBeta hPhi hBD hPD i hi hiN).trans
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) (le_max_right _ _) i)
        (Real.exp_pos _).le)

/-- Finite-window smooth path representatives give joint time and space
continuity of the true spatial jets on the entire nonnegative half-line. -/
theorem joint_spatial_jets_from_global_paths
    {X Z : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [ProperSpace X]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {r i : ℕ} {G : ℝ → X → Z} (hi : i ≤ r)
    (hPaths : ∀ U > 0, ∃ Λ : X → C(Icc (0 : ℝ) U,Z), ContDiff ℝ (r : ℕ) Λ ∧
      ∀ x t, Λ x t = G t x) :
    ContinuousOn (fun q : X × ℝ => iteratedFDeriv ℝ i (G q.2) q.1)
      ((univ : Set X) ×ˢ Ici 0) := by
  intro p hp
  let U := p.2 + 1
  have hLt : p.2 < U := by dsimp [U]; linarith
  have hU : 0 < U := lt_of_le_of_lt hp.2 hLt
  obtain ⟨Λ,hΛ,hEq⟩ := hPaths U hU
  let T : Type := Icc (0 : ℝ) U
  let H := fun q : X × T => iteratedFDeriv ℝ i (fun x => Λ x q.2) q.1
  have hH : Continuous H := by
    apply continuousOn_univ.mp
    rw [← univ_prod_univ]
    exact joint_continuousOn_time_iteratedFDeriv_of_path isOpen_univ hΛ.contDiffOn hi
  let E (q : X × ℝ) : X × T := (q.1,projIcc 0 U hU.le q.2)
  have hE : Continuous E := continuous_fst.prodMk (continuous_projIcc.comp continuous_snd)
  have hC : Continuous (H ∘ E) := hH.comp hE
  apply hC.continuousWithinAt.congr_of_eventuallyEq_of_mem _ hp
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
    (continuous_snd.continuousAt (Iio_mem_nhds hLt))] with q hq hlt
  have ht : q.2 ∈ Icc 0 U := ⟨hq.2,hlt.le⟩
  change iteratedFDeriv ℝ i (G q.2) q.1 = iteratedFDeriv ℝ i
    (fun x => Λ x (projIcc 0 U hU.le q.2)) q.1
  rw [projIcc_of_mem hU.le ht]
  exact congrArg (fun a : X → Z => iteratedFDeriv ℝ i a q.1) (funext fun x => (hEq x ⟨q.2,ht⟩).symm)

/-- The logarithmic normal factor satisfies the actual backward scalar ODE. -/
theorem actual_normal_factor_ode
    {f : ℝ → ℝ} {Φ : ℝ → ℝ → ℝ} (hf : ContDiff ℝ 1 f)
    (hTime : ∀ x, Continuous (Φ x)) (u x : ℝ) :
    HasDerivAt (fun v => Real.exp (logWeight f Φ v x))
      (-(3 / 2 - deriv f (Φ x u)) * Real.exp (logWeight f Φ u x)) u := by
  have hc : Continuous ((fun z => 3 / 2 - deriv f z) ∘ Φ x) :=
    continuous_const.sub (hf.continuous_deriv_one.comp (hTime x))
  simpa only [logWeight_exp_eq_contraction] using CenterOrbit.normalContraction_hasDerivAt hc u

end EulerNonexistence.ActualBackwardChart
