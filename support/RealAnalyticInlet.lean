import PlaneComplexification
import PhysicalInletConnector

/-! The compact physical inlet needs real analyticity of the plane data. -/

open Complex Filter Function Metric Set
open scoped Topology ContDiff

namespace CriticalEuler.RealAnalyticInlet

open PlaneComplexification HolomorphicFlowContinuation GlobalFlowGerm
open PhysicalInletConnector

noncomputable section

set_option backward.isDefEq.respectTransparency false

private abbrev RPlane := ℝ × ℝ
private abbrev CPlane := ℂ × ℂ

/-- A real-analytic plane inlet trace gives the required complex label germs. -/
theorem sliceGerm_of_real_analytic_trace {Y : RPlane → RPlane} {a b : ℝ}
    (hY : AnalyticAt ℝ (fun z => Y (a,z)) b) :
    HasSliceGerm (realPair ∘ Y) a b := by
  let W : RPlane → RPlane := fun p => Y (a,p.2)
  let L := ContinuousLinearMap.snd ℝ ℝ ℝ
  have hW : AnalyticAt ℝ W (a,b) := by
    change AnalyticAt ℝ ((fun z : ℝ => Y (a,z)) ∘ L) (a,b)
    exact hY.comp (f := L) (L.analyticAt (a,b))
  exact (plane_holomorphic_germ_of_real_analytic hW).slice

/-- On the compact set of physical states, complexification yields one
holomorphic drift and preserves the actual real-time differential equation. -/
theorem complex_drift_for_real_flow {B Y : RPlane → RPlane} {T A : Set ℝ}
    (hODE : ∀ t ∈ T, ∀ b ∈ A, HasDerivAt (fun s => Y (s,b)) (B (Y (t,b))) t)
    {S : Set RPlane} (hS : IsCompact S) (hYS : MapsTo Y (T ×ˢ A) S)
    (hRealB : ∀ p ∈ S, AnalyticAt ℝ B p) :
    ∃ BC : CPlane → CPlane,
      (∀ t ∈ T, ∀ b ∈ A, HasDerivAt (fun s => realPair (Y (s,b)))
        (BC (realPair (Y (t,b)))) t) ∧
      ∀ t ∈ T, ∀ b ∈ A, AnalyticAt ℂ BC (realPair (Y (t,b))) := by
  obtain ⟨BC,r,M,hr,_,hBC⟩ := compact_holomorphic_extension_of_real_analytic_plane hS hRealB
  let L : RPlane →L[ℝ] CPlane := Complex.ofRealCLM.prodMap Complex.ofRealCLM
  have hCenter (t : ℝ) (ht : t ∈ T) (b : ℝ) (hb : b ∈ A) :
      AnalyticAt ℂ BC (realPair (Y (t,b))) ∧ BC (realPair (Y (t,b))) = realPair (B (Y (t,b))) := by
    have h := hBC (Y (t,b)) (hYS ⟨ht,hb⟩)
    exact ⟨h.1 _ (mem_closedBall_self hr.le),h.2.1 (mem_closedBall_self hr.le)⟩
  refine ⟨BC,?_,fun t ht b hb => (hCenter t ht b hb).1⟩
  intro t ht b hb
  rw [(hCenter t ht b hb).2]
  have hd := (L.hasFDerivAt (x := Y (t,b))).comp_hasDerivAt t (hODE t ht b hb)
  exact hd

/-- An actual real ODE with real-analytic plane drift and inlet has a single
bounded holomorphic extension on a uniform neighborhood of any compact collar. -/
theorem global_flow_extension_of_real_analytic_drift {B Y : RPlane → RPlane}
    {T A : Set ℝ} (hT : IsOpen T) (hOrd : OrdConnected T) (hA : IsOpen A)
    (hY : ContinuousOn Y (T ×ˢ A))
    (hODE : ∀ t ∈ T, ∀ b ∈ A, HasDerivAt (fun s => Y (s,b)) (B (Y (t,b))) t)
    {a : ℝ} (ha : a ∈ T) (hEntrance : ∀ b ∈ A, AnalyticAt ℝ (fun z => Y (a,z)) b)
    {S : Set RPlane} (hS : IsCompact S) (hYS : MapsTo Y (T ×ˢ A) S)
    (hRealB : ∀ p ∈ S, AnalyticAt ℝ B p)
    {K : Set RPlane} (hK : IsCompact K) (hKT : K ⊆ T ×ˢ A) :
    ∃ (G : CPlane → CPlane) (r M : ℝ), 0 < r ∧ 0 < M ∧ ∀ p ∈ K,
      AnalyticOnNhd ℂ G (closedBall (realPair p) r) ∧
      EqOn (G ∘ realPair) (realPair ∘ Y) (closedBall p r) ∧
      ∀ z ∈ closedBall (realPair p) r, ‖G z‖ ≤ M := by
  obtain ⟨BC,hCOde,hCD⟩ := complex_drift_for_real_flow hODE hS hYS hRealB
  let L : RPlane →L[ℝ] CPlane := Complex.ofRealCLM.prodMap Complex.ofRealCLM
  have hYC : ContinuousOn (realPair ∘ Y) (T ×ˢ A) := L.continuous.comp_continuousOn hY
  exact global_uniform_joint_extension_along_flow hT hOrd hA hYC hCOde ha hCD
    (fun b hb => sliceGerm_of_real_analytic_trace (hEntrance b hb)) hK hKT

/-- Real analyticity of the physical drift and inlet trace suffices for the
actual tapered correction, including its common factorial bound and support. -/
theorem physical_tapered_correction_from_real_analytic
    {B Y : RPlane → RPlane} (L : CPlane →L[ℂ] ℂ)
    {T A : Set ℝ} (hT : IsOpen T) (hOrd : OrdConnected T) (hA : IsOpen A)
    (hY : ContinuousOn Y (T ×ˢ A))
    (hODE : ∀ t ∈ T, ∀ b ∈ A, HasDerivAt (fun s => Y (s,b)) (B (Y (t,b))) t)
    (h0T : (0 : ℝ) ∈ T) (hEntrance : ∀ b ∈ A, AnalyticAt ℝ (fun z => Y (0,z)) b)
    {U : Set RPlane} (hU : IsCompact U) (hYU : MapsTo Y (T ×ˢ A) U)
    (hRealB : ∀ p ∈ U, AnalyticAt ℝ B p)
    {f : ℝ → ℝ} {ti : ℝ} (hti : 0 < ti) {I J V S : Set ℝ}
    (hI : IsOpen I) (hIJ : I ⊆ J) (hJ : IsCompact J) (hS : IsCompact S) (hJV : J ⊆ V)
    (hCollar : Icc (ti / 3) (2 * ti / 3) ⊆ I)
    (hV : IsOpen V) (hVOrd : OrdConnected V) (hiV : ti ∈ V)
    (hf : ContDiffOn ℝ 4 f V) (hnz : ∀ t ∈ V, f t ≠ 0)
    (hSample : MapsTo (inletSample f ti) (J ×ˢ S) (T ×ˢ A)) :
    let F := physicalCorrection (realPair ∘ Y) L f ti
    (∀ c ∈ S, ∀ t ≤ 2 * ti / 3, ∀ n,
      ContDiffAt ℝ 3 (fun p : ℝ × ℝ => iteratedDeriv n (F p.2) p.1) (c,t)) ∧
    (∃ C > 0, ∀ c ∈ S, ∀ t ≤ 2 * ti / 3, ∀ n i k : ℕ, i + k ≤ 3 →
      ‖iteratedDeriv k (fun s : ℝ => iteratedDeriv (n + i) (F s) c) t‖ ≤
        C ^ (n + 1) * n.factorial) ∧
    tsupport ({p : ℝ × ℝ | p.2 ≤ 2 * ti / 3}.indicator (fun p => F p.2 p.1)) ⊆
      Prod.snd ⁻¹' Icc (ti / 3) (2 * ti / 3) := by
  obtain ⟨BC,hCOde,hCD⟩ := complex_drift_for_real_flow hODE hU hYU hRealB
  let L₀ : RPlane →L[ℝ] CPlane := Complex.ofRealCLM.prodMap Complex.ofRealCLM
  have hYC : ContinuousOn (realPair ∘ Y) (T ×ˢ A) := L₀.continuous.comp_continuousOn hY
  exact physical_tapered_inlet_correction_C3_factorial L hT hOrd hA hYC hCOde h0T hCD
    (fun b hb => sliceGerm_of_real_analytic_trace (hEntrance b hb))
    hti hI hIJ hJ hS hJV hCollar hV hVOrd hiV hf hnz hSample


end

end CriticalEuler.RealAnalyticInlet

#print axioms CriticalEuler.RealAnalyticInlet.sliceGerm_of_real_analytic_trace
#print axioms CriticalEuler.RealAnalyticInlet.complex_drift_for_real_flow
#print axioms CriticalEuler.RealAnalyticInlet.global_flow_extension_of_real_analytic_drift

#print axioms CriticalEuler.RealAnalyticInlet.physical_tapered_correction_from_real_analytic
