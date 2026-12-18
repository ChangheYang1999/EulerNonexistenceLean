import HolomorphicFlowEndpoint
import Mathlib.Topology.Connected.Clopen
import Mathlib.Topology.Order.IntermediateValue

/-! Propagation of a joint holomorphic entrance germ along an actual real trajectory. -/

open Complex Filter Function Metric Set
open scoped Topology Interval

namespace CriticalEuler.HolomorphicFlowContinuation

open HolomorphicFlowEndpoint

noncomputable section

set_option backward.isDefEq.respectTransparency false

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

def realPair (p : ℝ × ℝ) : ℂ × ℂ := ((p.1 : ℂ),(p.2 : ℂ))

/-- A jointly holomorphic germ around a real time and real transverse label,
with actual equality to the real trajectory family on a real neighborhood. -/
def HasJointGerm (Y : ℝ × ℝ → E) (t b : ℝ) : Prop :=
  ∃ H : ℂ × ℂ → E, AnalyticAt ℂ H (realPair (t,b)) ∧
    (H ∘ realPair) =ᶠ[𝓝 (t,b)] Y

/-- A holomorphic germ for the transverse trace at one fixed real time. -/
def HasSliceGerm (Y : ℝ × ℝ → E) (t b : ℝ) : Prop :=
  ∃ F : ℂ → E, AnalyticAt ℂ F (b : ℂ) ∧
    (fun z : ℝ => F (z : ℂ)) =ᶠ[𝓝 b] fun z => Y (t,z)

omit [CompleteSpace E] in
theorem HasJointGerm.slice {Y : ℝ × ℝ → E} {t b : ℝ} (h : HasJointGerm Y t b) :
    HasSliceGerm Y t b := by
  obtain ⟨H,hH,hEq⟩ := h
  let G : ℂ → E := fun z => H ((t : ℂ),z)
  refine ⟨G,hH.comp (f := fun z => ((t : ℂ),z)) (analyticAt_const.prod analyticAt_id),?_⟩
  have h := ((continuous_const.prodMk continuous_id).continuousAt :
    ContinuousAt (fun v : ℝ => (t,v)) b).tendsto.eventually hEq
  exact h

/-- The real trajectory inherits real analyticity from a matching complex germ. -/
theorem HasJointGerm.analyticAt_real {Y : ℝ × ℝ → E} {t b : ℝ} (h : HasJointGerm Y t b) :
    AnalyticAt ℝ Y (t,b) := by
  obtain ⟨H,hH,hEq⟩ := h
  let L : ℝ × ℝ →L[ℝ] ℂ × ℂ := Complex.ofRealCLM.prodMap Complex.ofRealCLM
  have hH' : AnalyticAt ℝ H (L (t,b)) := hH.restrictScalars
  exact (hH'.comp (f := L) (L.analyticAt (t,b))).congr hEq


private theorem pair_ball {X Z : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Z]
    {p q : X × Z} {r : ℝ} : p ∈ ball q r ↔ dist p.1 q.1 < r ∧ dist p.2 q.2 < r := by
  change max (dist p.1 q.1) (dist p.2 q.2) < r ↔ _
  exact max_lt_iff

set_option maxHeartbeats 850000 in
/-- In a common small time interval, a holomorphic transverse trace at any one
time supplies the joint holomorphic germ at every other time in the interval. -/
theorem local_joint_germ_propagation {B : E → E} {Y : ℝ × ℝ → E}
    {T I : Set ℝ} (hT : IsOpen T) (hI : IsOpen I)
    (hY : ContinuousOn Y (T ×ˢ I))
    (hODE : ∀ t ∈ T, ∀ b ∈ I, HasDerivAt (fun u => Y (u,b)) (B (Y (t,b))) t)
    {t b : ℝ} (ht : t ∈ T) (hb : b ∈ I)
    (hB : AnalyticAt ℂ B (Y (t,b))) :
    ∃ δ > 0, ball t δ ⊆ T ∧ ∀ s ∈ ball t δ, ∀ u ∈ ball t δ,
      HasSliceGerm Y s b → HasJointGerm Y u b := by
  let x₀ := Y (t,b)
  obtain ⟨G,r,hr,hG,hG₀,hMatch⟩ := local_joint_holomorphic_flow_matches_real hB
  obtain ⟨ρa,hρa,hAna⟩ := Metric.mem_nhds_iff.mp hG.eventually_analyticAt
  obtain ⟨ρm,hρm,hMatchBall⟩ := Metric.mem_nhds_iff.mp hMatch
  let ρ := min ρa ρm
  have hρ : 0 < ρ := lt_min hρa hρm
  have hYAt : ContinuousAt Y (t,b) := hY.continuousAt
    ((hT.prod hI).mem_nhds (show (t,b) ∈ T ×ˢ I from ⟨ht,hb⟩))
  have hNear : (T ×ˢ I) ∩ Y ⁻¹' ball x₀ (min r ρ) ∈ 𝓝 (t,b) := by
    apply inter_mem ((hT.prod hI).mem_nhds _)
    · exact hYAt.eventually_mem (ball_mem_nhds _ (lt_min hr hρ))
    · exact ⟨ht,hb⟩
  obtain ⟨κ,hκ,hK⟩ := Metric.mem_nhds_iff.mp hNear
  let δ := min (κ / 2) (ρ / 3)
  have hδ : 0 < δ := lt_min (by positivity) (by positivity)
  have hδκ : δ < κ := (min_le_left _ _).trans_lt (by linarith)
  have hδρ : 2 * δ ≤ ρ := by
    have hδ' : δ ≤ ρ / 3 := min_le_right _ _
    linarith
  have hRealPoint {s : ℝ} (hs : s ∈ ball t δ) : (s,b) ∈ ball (t,b) κ :=
    pair_ball.mpr ⟨hs.trans hδκ, by simpa using hκ⟩
  refine ⟨δ,hδ,fun s hs => (hK (hRealPoint hs)).1.1,?_⟩
  intro s hs u hu hSlice
  obtain ⟨F,hF,hFreal⟩ := hSlice
  have hF₀ : F (b : ℂ) = Y (s,b) := hFreal.eq_of_nhds
  have hsNear : dist (Y (s,b)) x₀ < min r ρ := (hK (hRealPoint hs)).2
  have hsTime : dist (u - s) 0 < ρ := by
    change dist u t < δ at hu
    change dist s t < δ at hs
    calc
      _ = dist u s := by simp [Real.dist_eq]
      _ ≤ dist u t + dist s t := by simpa only [dist_comm t s] using dist_triangle u t s
      _ < 2 * δ := by linarith
      _ ≤ _ := hδρ
  let H : ℂ × ℂ → E := fun p => G (p.1 - (s : ℂ),F p.2)
  let L₁ := ContinuousLinearMap.fst ℂ ℂ ℂ
  let L₂ := ContinuousLinearMap.snd ℂ ℂ ℂ
  have hInput : AnalyticAt ℂ (fun p : ℂ × ℂ => (p.1 - (s : ℂ),F p.2)) (realPair (u,b)) := by
    exact ((L₁.analyticAt (realPair (u,b))).sub analyticAt_const).prod
      (hF.comp (f := L₂) (L₂.analyticAt (realPair (u,b))))
  have hsComplex : ((u : ℂ) - (s : ℂ),F (b : ℂ)) ∈ ball (0,x₀) ρa := by
    apply pair_ball.mpr
    constructor
    · rw [dist_zero_right, ← Complex.ofReal_sub, Complex.norm_real]
      have hh := hsTime.trans_le (min_le_left _ _)
      simpa [Real.dist_eq, Real.norm_eq_abs] using hh
    · rw [hF₀]
      exact hsNear.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have han : AnalyticAt ℂ G ((u : ℂ) - (s : ℂ),F (b : ℂ)) := hAna hsComplex
  refine ⟨H,han.comp (f := fun p : ℂ × ℂ => (p.1 - (s : ℂ),F p.2)) hInput,?_⟩
  have hQ : ∀ᶠ q : ℝ × ℝ in 𝓝 (u,b), q ∈ ball (t,b) κ :=
    isOpen_ball.mem_nhds (hRealPoint hu)
  have hTime : ∀ᶠ q : ℝ × ℝ in 𝓝 (u,b), q.1 - s ∈ ball (0 : ℝ) ρ :=
    (continuous_fst.sub continuous_const).continuousAt.eventually_mem (isOpen_ball.mem_nhds hsTime)
  have hFQ := (continuous_snd.continuousAt : ContinuousAt (Prod.snd : ℝ × ℝ → ℝ) (u,b)).tendsto.eventually hFreal
  filter_upwards [hQ,hTime,hFQ] with q hq hTime hFQ
  have hsq : (s,q.2) ∈ ball (t,b) κ := pair_ball.mpr ⟨hs.trans hδκ,(pair_ball.mp hq).2⟩
  have hYsq : dist (Y (s,q.2)) x₀ < min r ρ := (hK hsq).2
  have hMatchP : (q.1-s,Y (s,q.2)) ∈ ball (0,x₀) ρm :=
    pair_ball.mpr ⟨hTime.trans_le (min_le_right _ _),
      hYsq.trans_le ((min_le_right _ _).trans (min_le_right _ _))⟩
  have hShift {v : ℝ} (hv : v ∈ uIcc 0 (q.1-s)) : s + v ∈ uIcc s q.1 := by
    rw [add_comm s v]
    change v ∈ (fun a : ℝ => a + s) ⁻¹' uIcc s q.1
    rw [preimage_add_const_uIcc,sub_self]
    exact hv
  have hInside {v : ℝ} (hv : v ∈ uIcc 0 (q.1-s)) : (s+v,q.2) ∈ ball (t,b) κ := by
    have hJ (z : ℝ) : dist z t < κ ↔ z ∈ Ioo (t-κ) (t+κ) := by
      rw [Real.dist_eq, abs_lt]
      constructor
      · intro h
        exact ⟨by linarith [h.1],by linarith [h.2]⟩
      · intro h
        exact ⟨by linarith [h.1],by linarith [h.2]⟩
    have hin := (ordConnected_Ioo (a := t-κ) (b := t+κ)).uIcc_subset
      ((hJ _).mp (pair_ball.mp hsq).1) ((hJ _).mp (pair_ball.mp hq).1) (hShift hv)
    exact pair_ball.mpr ⟨(hJ _).mpr hin,(pair_ball.mp hq).2⟩
  let y : ℝ → E := fun v => Y (s+v,q.2)
  have hD (v : ℝ) (hv : v ∈ uIcc 0 (q.1-s)) :
      HasDerivAt y (B (y v)) v := by
    have hp := (hK (hInside hv)).1
    have hA : HasDerivAt (fun w : ℝ => s+w) 1 v := (hasDerivAt_id v).const_add s
    simpa only [y,Function.comp_apply,one_smul] using (hODE (s+v) hp.1 q.2 hp.2).scomp v hA
  have hMatchEq := hMatchBall hMatchP y (by simp [y]) hD
    (fun v hv => ((hK (hInside hv)).2).trans_le (min_le_left _ _))
  change G ((q.1 : ℂ) - (s : ℂ),F (q.2 : ℂ)) = Y q
  rw [hFQ, ← Complex.ofReal_sub]
  simpa [y] using hMatchEq

/-- An analytic entrance trace propagates to joint local analytic flow germs at
every time of the connected real trajectory interval. -/
theorem joint_germs_along_real_trajectory {B : E → E} {Y : ℝ × ℝ → E}
    {T I : Set ℝ} (hT : IsOpen T) (hOrd : OrdConnected T) (hI : IsOpen I)
    (hY : ContinuousOn Y (T ×ˢ I))
    (hODE : ∀ t ∈ T, ∀ b ∈ I, HasDerivAt (fun u => Y (u,b)) (B (Y (t,b))) t)
    {a b : ℝ} (ha : a ∈ T) (hb : b ∈ I)
    (hB : ∀ t ∈ T, AnalyticAt ℂ B (Y (t,b)))
    (hEntrance : HasSliceGerm Y a b) :
    ∀ t ∈ T, HasJointGerm Y t b := by
  have hNear (t : ℝ) (ht : t ∈ T) := local_joint_germ_propagation hT hI hY hODE ht hb (hB t ht)
  have hPre : IsPreconnected T := hOrd.isPreconnected
  intro t ht
  have hSlice : HasSliceGerm Y t b := by
    refine hPre.induction₂' (fun x y => HasSliceGerm Y x b → HasSliceGerm Y y b) ?_ ?_ ha ht hEntrance
    · intro s hs
      obtain ⟨δ,hδ,_,hLocal⟩ := hNear s hs
      filter_upwards [(ball_mem_nhds s hδ : ball s δ ∈ 𝓝 s) |> mem_nhdsWithin_of_mem_nhds] with u hu
      have hsδ := mem_ball_self hδ (x := s)
      exact ⟨fun h => (hLocal s hsδ u hu h).slice,fun h => (hLocal u hu s hsδ h).slice⟩
    · exact fun _ _ _ _ _ _ f g => g ∘ f
  obtain ⟨δ,hδ,_,hLocal⟩ := hNear t ht
  exact hLocal t (mem_ball_self hδ) t (mem_ball_self hδ) hSlice

end

end CriticalEuler.HolomorphicFlowContinuation

#print axioms CriticalEuler.HolomorphicFlowContinuation.local_joint_germ_propagation
#print axioms CriticalEuler.HolomorphicFlowContinuation.joint_germs_along_real_trajectory

#print axioms CriticalEuler.HolomorphicFlowContinuation.HasJointGerm.analyticAt_real
