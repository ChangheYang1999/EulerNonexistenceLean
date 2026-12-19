import GlobalFlowGerm
import TaperedInletCertification

/-! Connect the actual physical flow on the compact collar to the tapered inlet estimates. -/

open Complex Filter Function Metric Set
open scoped Topology ContDiff

namespace CriticalEuler.PhysicalInletConnector

open HolomorphicFlowContinuation GlobalFlowGerm InletTimeCoefficients
open TaperedInletCertification InletRepair
open EulerNonexistence.Inlet

noncomputable section

set_option backward.isDefEq.respectTransparency false

/-- Actual real time and conserved inlet label at the chart coordinate (t,b). -/
def inletSample (f : ℝ → ℝ) (ti : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (inletTime f ti p.1, p.2 * inletLabelScale (inletTime f ti) f (f ti) p.1)

private def correctionOfChart (P : ℝ × ℝ → ℂ) (a d : ℝ → ℝ) (t b : ℝ) : ℂ :=
  (a t : ℂ) * deriv (fun s => P (b,s)) t -
    (d t : ℂ) * (b : ℂ) * deriv (fun w => P (w,t)) b

/-- The correction built using the real trajectory family in the actual inlet chart. -/
def physicalCorrection {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (Y : ℝ × ℝ → E) (L : E →L[ℂ] ℂ) (f : ℝ → ℝ) (ti t b : ℝ) : ℂ :=
  let a := fun s : ℝ => (inletTaper ti s - 1) * f s
  correctionOfChart (fun p => L (Y (inletSample f ti (p.2,p.1)))) a (deriv a) t b

private theorem correctionChart_congr_nhds {P Q : ℝ × ℝ → ℂ} {a d : ℝ → ℝ}
    {p : ℝ × ℝ} (he : P =ᶠ[𝓝 p] Q) :
    (fun q : ℝ × ℝ => correctionOfChart P a d q.2 q.1) =ᶠ[𝓝 p]
      (fun q : ℝ × ℝ => correctionOfChart Q a d q.2 q.1) := by
  filter_upwards [he.eventuallyEq_nhds] with q hq
  have hτ : (fun s : ℝ => P (q.1,s)) =ᶠ[𝓝 q.2] fun s => Q (q.1,s) :=
    ((continuous_const.prodMk continuous_id).continuousAt :
      ContinuousAt (fun s : ℝ => (q.1,s)) q.2).tendsto.eventually hq
  have hb : (fun s : ℝ => P (s,q.2)) =ᶠ[𝓝 q.1] fun s => Q (s,q.2) :=
    ((continuous_id.prodMk continuous_const).continuousAt :
      ContinuousAt (fun s : ℝ => (s,q.2)) q.1).tendsto.eventually hq
  simp only [correctionOfChart,hτ.deriv_eq,hb.deriv_eq]

private theorem normalJet_congr_nhds {F G : ℝ → ℝ → ℂ} {p : ℝ × ℝ}
    (he : (fun q : ℝ × ℝ => F q.2 q.1) =ᶠ[𝓝 p] fun q => G q.2 q.1) (n : ℕ) :
    (fun q : ℝ × ℝ => iteratedDeriv n (F q.2) q.1) =ᶠ[𝓝 p]
      fun q => iteratedDeriv n (G q.2) q.1 := by
  filter_upwards [he.eventuallyEq_nhds] with q hq
  have hb : F q.2 =ᶠ[𝓝 q.1] G q.2 :=
    ((continuous_id.prodMk continuous_const).continuousAt :
      ContinuousAt (fun s : ℝ => (s,q.2)) q.1).tendsto.eventually hq
  exact hb.iteratedDeriv_eq n

private theorem physicalCorrection_zero_before_collar {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] {Y : ℝ × ℝ → E} {L : E →L[ℂ] ℂ} {f : ℝ → ℝ} {ti t : ℝ}
    (hti : 0 < ti) (ht : t < ti / 3) (b : ℝ) : physicalCorrection Y L f ti t b = 0 := by
  let a := fun s : ℝ => (inletTaper ti s - 1) * f s
  have hA (s : ℝ) (hs : s < ti / 3) : a s = 0 := by
    unfold a
    rw [(inlet_taper_smooth_and_values hti).2.1 s hs.le,sub_self,zero_mul]
  have he : a =ᶠ[𝓝 t] (fun _ => (0 : ℝ)) := by
    filter_upwards [Iio_mem_nhds ht] with s hs using hA s hs
  have hD : deriv a t = 0 := he.deriv_eq.trans (by simp)
  change correctionOfChart (fun p : ℝ × ℝ => L (Y (inletSample f ti (p.2,p.1)))) a (deriv a) t b = 0
  simp [correctionOfChart,hA t ht,hD]

private theorem physicalCorrection_support {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {Y : ℝ × ℝ → E} {L : E →L[ℂ] ℂ} {f : ℝ → ℝ} {ti : ℝ} (hti : 0 < ti) :
    tsupport ({p : ℝ × ℝ | p.2 ≤ 2 * ti / 3}.indicator
      (fun p => physicalCorrection Y L f ti p.2 p.1)) ⊆
      Prod.snd ⁻¹' Icc (ti / 3) (2 * ti / 3) := by
  classical
  apply closure_minimal
  · intro p hp
    have hb : p ∈ {p : ℝ × ℝ | p.2 ≤ 2 * ti / 3} := by
      by_contra h
      exact hp (indicator_of_notMem h _)
    refine ⟨?_,hb⟩
    by_contra! hc
    exact hp ((indicator_of_mem hb _).trans (physicalCorrection_zero_before_collar hti hc _))
  · exact isClosed_Icc.preimage continuous_snd

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

set_option maxHeartbeats 850000 in
/-- The actual physical trajectory family gives the compact complex collar needed
by the tapered estimate. Its complex representative agrees locally with the
real chart at every real collar point. -/
theorem holomorphic_physical_inlet_collar
    {B : E → E} {Y : ℝ × ℝ → E} (L : E →L[ℂ] ℂ) {T A : Set ℝ}
    (hT : IsOpen T) (hTOrd : OrdConnected T) (hA : IsOpen A)
    (hY : ContinuousOn Y (T ×ˢ A))
    (hODE : ∀ s ∈ T, ∀ b ∈ A, HasDerivAt (fun u => Y (u,b)) (B (Y (s,b))) s)
    (h0T : (0 : ℝ) ∈ T)
    (hDrift : ∀ s ∈ T, ∀ b ∈ A, AnalyticAt ℂ B (Y (s,b)))
    (hEntrance : ∀ b ∈ A, HasSliceGerm Y 0 b)
    {f : ℝ → ℝ} {ti : ℝ} {J V S : Set ℝ}
    (hJ : IsCompact J) (hS : IsCompact S) (hJV : J ⊆ V)
    (hV : IsOpen V) (hVOrd : OrdConnected V) (hiV : ti ∈ V)
    (hf : ContDiffOn ℝ 4 f V) (hnz : ∀ t ∈ V, f t ≠ 0)
    (hSample : MapsTo (inletSample f ti) (J ×ˢ S) (T ×ˢ A)) :
    let h : ℝ → ℝ := inletLabelScale (inletTime f ti) f (f ti)
    ∃ (G : ℂ × ℂ → ℂ) (K : Set ℂ) (r C : ℝ),
      IsCompact K ∧ 0 < r ∧ 0 ≤ C ∧
      (∀ c ∈ S, closedBall (c : ℂ) (2*r) ⊆ K ∧ ‖(c : ℂ)‖ ≤ C) ∧
      (∀ t ∈ J, ∀ b ∈ K, AnalyticAt ℂ G ((inletTime f ti t : ℝ),b * (h t : ℂ))) ∧
      ∀ t ∈ J, ∀ c ∈ S,
        (fun p : ℝ × ℝ => L (Y (inletSample f ti (p.2,p.1)))) =ᶠ[𝓝 (c,t)]
        fun p => G ((inletTime f ti p.2 : ℝ),(p.1 : ℂ) * (h p.2 : ℂ)) := by
  intro h
  obtain ⟨_,hTime,hScale⟩ := inlet_time_and_scale_contDiff hV hVOrd hiV (k := 4) hf hnz
  let P := inletSample f ti
  let Kphys := P '' (J ×ˢ S)
  have hP : ContinuousOn P (J ×ˢ S) := by
    have hF : ContinuousOn (Prod.fst : ℝ × ℝ → ℝ) (J ×ˢ S) := continuous_fst.continuousOn
    have hMap : MapsTo (Prod.fst : ℝ × ℝ → ℝ) (J ×ˢ S) J := fun _ hp => hp.1
    have hTime' := (hTime.continuousOn.mono hJV).comp hF hMap
    have hScale' := (hScale.continuousOn.mono hJV).comp hF hMap
    exact hTime'.prodMk (continuous_snd.continuousOn.mul hScale')
  have hKphys : IsCompact Kphys := (hJ.prod hS).image_of_continuousOn hP
  obtain ⟨H,R,M,hR,hM,hGlob⟩ := global_uniform_joint_extension_along_flow hT hTOrd hA hY
    hODE h0T hDrift hEntrance hKphys (mapsTo_iff_image_subset.mp hSample)
  let G : ℂ × ℂ → ℂ := L ∘ H
  obtain ⟨C₀,hC₀⟩ := hS.bddAbove_image (f := fun x : ℝ => ‖(x : ℂ)‖)
    (Complex.continuous_ofReal.norm.continuousOn)
  let C := max 0 C₀
  have hC : 0 ≤ C := le_max_left _ _
  obtain ⟨D₀,hD₀⟩ := hJ.bddAbove_image (hScale.continuousOn.mono hJV).norm
  let D := max 1 D₀
  have hD : 0 < D := zero_lt_one.trans_le (le_max_left _ _)
  have hDscale (t : ℝ) (ht : t ∈ J) : ‖(h t : ℂ)‖ ≤ D := by
    rw [Complex.norm_real]
    exact (hD₀ (mem_image_of_mem (fun t => ‖h t‖) ht)).trans (le_max_right _ _)
  let r := R / (4*D)
  have hr : 0 < r := div_pos hR (by positivity)
  let K := (fun p : ℝ × ℂ => (p.1 : ℂ) + p.2) '' (S ×ˢ closedBall (0 : ℂ) (2*r))
  have hK : IsCompact K := (hS.prod (isCompact_closedBall _ _)).image
    ((Complex.continuous_ofReal.comp continuous_fst).add continuous_snd)
  have hKdisk (c : ℝ) (hc : c ∈ S) : closedBall (c : ℂ) (2*r) ⊆ K := by
    intro z hz
    refine ⟨(c,z - (c : ℂ)), ⟨hc,?_⟩, by ring⟩
    simpa only [mem_closedBall,dist_zero_right,dist_eq_norm,sub_zero] using hz
  refine ⟨G,K,r,C,hK,hr,hC, fun c hc => ⟨hKdisk c hc,
    (hC₀ (mem_image_of_mem (fun x : ℝ => ‖(x : ℂ)‖) hc)).trans (le_max_right _ _)⟩, ?_, ?_⟩
  · intro t ht b hb
    obtain ⟨⟨c,z⟩,⟨hc,hz⟩,rfl⟩ := hb
    have hp : P (t,c) ∈ Kphys := mem_image_of_mem P ⟨ht,hc⟩
    have hPoint : (((inletTime f ti t : ℝ) : ℂ),((c : ℂ) + z) * (h t : ℂ)) ∈
        closedBall (realPair (P (t,c))) R := by
      change max (dist (inletTime f ti t : ℂ) (inletTime f ti t : ℂ))
        (dist (((c : ℂ)+z) * (h t : ℂ)) ((c * h t : ℝ) : ℂ)) ≤ R
      rw [dist_self,dist_eq_norm,Complex.ofReal_mul,
        show ((c : ℂ)+z) * (h t : ℂ) - (c : ℂ) * (h t : ℂ) = z * (h t : ℂ) by ring,
        norm_mul]
      apply max_le hR.le
      have hz' : ‖z‖ ≤ 2*r := by simpa only [mem_closedBall,dist_zero_right] using hz
      have hscale' := mul_le_mul hz' (hDscale t ht) (norm_nonneg _) (by positivity)
      apply hscale'.trans
      have hhalf : 2*r*D = R/2 := by
        dsimp [r]
        field_simp [hD.ne']
        <;> ring
      rw [hhalf]
      linarith
    exact (L.analyticAt _).comp ((hGlob _ hp).1 _ hPoint)
  · intro t ht c hc
    have htV := hJV ht
    have hp : P (t,c) ∈ Kphys := mem_image_of_mem P ⟨ht,hc⟩
    have hSnd : ContinuousAt (Prod.snd : ℝ × ℝ → ℝ) (c,t) := continuous_snd.continuousAt
    have hTK := (hTime.continuousOn.continuousAt (hV.mem_nhds htV)).comp hSnd
    have hHK := (hScale.continuousOn.continuousAt (hV.mem_nhds htV)).comp hSnd
    have hContinuity : ContinuousAt (fun p : ℝ × ℝ => P (p.2,p.1)) (c,t) :=
      hTK.prodMk (continuous_fst.continuousAt.mul hHK)
    have hN : ∀ᶠ p : ℝ × ℝ in 𝓝 (c,t), P (p.2,p.1) ∈ closedBall (P (t,c)) R :=
      hContinuity.tendsto.eventually (closedBall_mem_nhds _ hR)
    filter_upwards [hN] with p hmem
    have hEq := (hGlob _ hp).2.1 hmem
    change H (realPair (P (p.2,p.1))) = Y (P (p.2,p.1)) at hEq
    simpa only [G, Function.comp_apply,P,inletSample,realPair,Complex.ofReal_mul] using
      congrArg L hEq.symm


set_option maxHeartbeats 900000 in
/-- The correction defined by the actual physical flow has the C³ factorial
bound and closed support needed on the truncated inlet block. -/
theorem physical_tapered_inlet_correction_C3_factorial
    {B : E → E} {Y : ℝ × ℝ → E} (L : E →L[ℂ] ℂ) {T A : Set ℝ}
    (hT : IsOpen T) (hTOrd : OrdConnected T) (hA : IsOpen A)
    (hY : ContinuousOn Y (T ×ˢ A))
    (hODE : ∀ s ∈ T, ∀ b ∈ A, HasDerivAt (fun u => Y (u,b)) (B (Y (s,b))) s)
    (h0T : (0 : ℝ) ∈ T)
    (hDrift : ∀ s ∈ T, ∀ b ∈ A, AnalyticAt ℂ B (Y (s,b)))
    (hEntrance : ∀ b ∈ A, HasSliceGerm Y 0 b)
    {f : ℝ → ℝ} {ti : ℝ} (hti : 0 < ti) {I J V S : Set ℝ}
    (hI : IsOpen I) (hIJ : I ⊆ J) (hJ : IsCompact J) (hS : IsCompact S) (hJV : J ⊆ V)
    (hCollar : Icc (ti / 3) (2 * ti / 3) ⊆ I)
    (hV : IsOpen V) (hVOrd : OrdConnected V) (hiV : ti ∈ V)
    (hf : ContDiffOn ℝ 4 f V) (hnz : ∀ t ∈ V, f t ≠ 0)
    (hSample : MapsTo (inletSample f ti) (J ×ˢ S) (T ×ˢ A)) :
    let F := physicalCorrection Y L f ti
    (∀ c ∈ S, ∀ t ≤ 2 * ti / 3, ∀ n,
      ContDiffAt ℝ 3 (fun p : ℝ × ℝ => iteratedDeriv n (F p.2) p.1) (c,t)) ∧
    (∃ C > 0, ∀ c ∈ S, ∀ t ≤ 2 * ti / 3, ∀ n i k : ℕ, i + k ≤ 3 →
      ‖iteratedDeriv k (fun s : ℝ => iteratedDeriv (n + i) (F s) c) t‖ ≤
        C ^ (n + 1) * n.factorial) ∧
    tsupport ({p : ℝ × ℝ | p.2 ≤ 2 * ti / 3}.indicator (fun p => F p.2 p.1)) ⊆
      Prod.snd ⁻¹' Icc (ti / 3) (2 * ti / 3) := by
  intro F
  obtain ⟨G,K,r,D,hK,hr,hD,hDisk,hFlow,hChart⟩ := holomorphic_physical_inlet_collar
    L hT hTOrd hA hY hODE h0T hDrift hEntrance hJ hS hJV hV hVOrd hiV hf hnz hSample
  let τ : ℝ → ℂ := fun t => inletTime f ti t
  let h : ℝ → ℂ := fun t => inletLabelScale (inletTime f ti) f (f ti) t
  let a : ℝ → ℝ := fun t => (inletTaper ti t - 1) * f t
  let d := deriv a
  let F' := realCorrection G τ h (fun t => a t) (fun t => d t)
  have hF' (c : ℝ) (hc : c ∈ S) (t : ℝ) (ht : t ≤ 2 * ti / 3) :
      (fun p : ℝ × ℝ => F p.2 p.1) =ᶠ[𝓝 (c,t)]
        fun p => F' p.2 p.1 := by
    by_cases ht0 : t < ti / 3
    · have hNear : ∀ᶠ p : ℝ × ℝ in 𝓝 (c,t), p.2 < ti / 3 :=
        continuous_snd.continuousAt.tendsto (Iio_mem_nhds ht0)
      filter_upwards [hNear] with p hp
      have hp0 : F p.2 p.1 = 0 := physicalCorrection_zero_before_collar hti hp p.1
      have hp0' : F' p.2 p.1 = 0 :=
        correction_zero_before_collar G τ h (inletTaper ti) f hp
          (fun s hs => (inlet_taper_smooth_and_values hti).2.1 s hs.le) p.1
      exact hp0.trans hp0'.symm
    · have htJ := hIJ (hCollar ⟨le_of_not_gt ht0,ht⟩)
      have hcongr := correctionChart_congr_nhds (a := a) (d := d) (hChart t htJ c hc)
      refine hcongr.trans (Eventually.of_forall fun q => ?_)
      simp only [F', realCorrection, correctionOfChart, τ, h]
  obtain ⟨hReg,C,hC,hBound⟩ := tapered_inlet_correction_C3_factorial
    (f := f) (G := G) hti hiV hI hIJ hJ hJV hCollar hV hVOrd hK hr hD
    (fun c hc => (hDisk c hc).1) (fun c hc => (hDisk c hc).2) hf hnz hFlow
  refine ⟨?_,⟨C,hC,?_⟩,physicalCorrection_support hti⟩
  · intro c hc t ht n
    have hJet := normalJet_congr_nhds (hF' c hc t ht) n
    exact (hReg c hc t ht n).congr_of_eventuallyEq hJet
  · intro c hc t ht n i k hSum
    have hJet := normalJet_congr_nhds (hF' c hc t ht) (n+i)
    have he : (fun s : ℝ => iteratedDeriv (n+i) (F s) c) =ᶠ[𝓝 t]
        fun s => iteratedDeriv (n+i) (F' s) c :=
      ((continuous_const.prodMk continuous_id).continuousAt :
        ContinuousAt (fun s : ℝ => (c,s)) t).tendsto.eventually hJet
    rw [he.iteratedDeriv_eq]
    exact hBound c hc t ht n i k hSum


end

end CriticalEuler.PhysicalInletConnector

#print axioms CriticalEuler.PhysicalInletConnector.holomorphic_physical_inlet_collar

#print axioms CriticalEuler.PhysicalInletConnector.physical_tapered_inlet_correction_C3_factorial
