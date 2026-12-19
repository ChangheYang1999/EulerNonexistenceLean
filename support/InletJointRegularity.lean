import InletTimeCoefficients
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! Joint C³ regularity of every normal derivative of the actual inlet correction. -/

open Set Filter Complex
open scoped Topology ContDiff

namespace CriticalEuler.InletJointRegularity

open InletCorrection InletRepair InletTimeCoefficients
open EulerNonexistence.Inlet

noncomputable section

set_option backward.isDefEq.respectTransparency false

/-- The n-th complex derivative in the last variable of a jointly defined function. -/
def fiberDeriv {X E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] (n : ℕ)
    (F : X × ℂ → E) (p : X × ℂ) : E :=
  iteratedDeriv n (fun z => F (p.1,z)) p.2

/-- Repeated complex differentiation in one variable preserves joint analyticity. -/
theorem analyticAt_fiberDeriv {X E : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    {F : X × ℂ → E} {p : X × ℂ} (hF : AnalyticAt ℂ F p) (n : ℕ) :
    AnalyticAt ℂ (fiberDeriv n F) p := by
  induction n generalizing p with
  | zero =>
    have heq : fiberDeriv 0 F = F := funext fun q => by simp [fiberDeriv]
    rwa [heq]
  | succ n ih =>
    let D := fun q : X × ℂ => fderiv ℂ (fiberDeriv n F) q (0,1)
    let e : ((X × ℂ) →L[ℂ] E) →L[ℂ] E := ContinuousLinearMap.apply ℂ E (0,1)
    have hD : AnalyticAt ℂ D p := by
      change AnalyticAt ℂ (e ∘ fderiv ℂ (fiberDeriv n F)) p
      exact (e.analyticAt _).comp (ih hF).fderiv
    apply hD.congr
    filter_upwards [hF.eventually_analyticAt] with q hq
    have hlin : HasDerivAt (fun z : ℂ => (q.1,z)) (0,1) q.2 :=
      (hasFDerivAt_prodMk_right (𝕜 := ℂ) q.1 q.2).hasDerivAt
    have hfd : HasFDerivAt (fiberDeriv n F) (fderiv ℂ (fiberDeriv n F) q) q :=
      (ih hq).differentiableAt.hasFDerivAt
    have hd : HasDerivAt (fun z : ℂ => fiberDeriv n F (q.1,z)) (D q) q.2 :=
      by simpa only [Function.comp_def, D] using hfd.comp_hasDerivAt q.2 hlin
    exact hd.deriv.symm.trans (by simp [fiberDeriv, iteratedDeriv_succ])

private abbrev Parameters := Fin 6 → ℂ
private abbrev Domain := Parameters × ℂ

private def sample (q : Domain) : ℂ × ℂ := (q.1 0, q.2 * q.1 1)

private def complexCorrection (G : ℂ × ℂ → ℂ) (q : Domain) : ℂ :=
  q.1 4 * fderiv ℂ G (sample q) (q.1 2, q.2 * q.1 3) -
    q.1 5 * q.2 * fderiv ℂ G (sample q) (0, q.1 1)

private theorem analyticAt_complexCorrection {G : ℂ × ℂ → ℂ} {q : Domain}
    (hG : AnalyticAt ℂ G (sample q)) : AnalyticAt ℂ (complexCorrection G) q := by
  have hc (j : Fin 6) : AnalyticAt ℂ (fun x : Domain => x.1 j) q :=
    ((ContinuousLinearMap.proj j).comp (ContinuousLinearMap.fst ℂ Parameters ℂ)).analyticAt q
  have hz : AnalyticAt ℂ (fun x : Domain => x.2) q :=
    (ContinuousLinearMap.snd ℂ Parameters ℂ).analyticAt q
  have hs : AnalyticAt ℂ sample q := (hc 0).prod (hz.mul (hc 1))
  have hG' : AnalyticAt ℂ (fun x => fderiv ℂ G (sample x)) q := hG.fderiv.comp hs
  let eval := (ContinuousLinearMap.apply ℂ ℂ (E' := ℂ × ℂ)).flip
  have heval {v : Domain → ℂ × ℂ} (hv : AnalyticAt ℂ v q) :
      AnalyticAt ℂ (fun x => fderiv ℂ G (sample x) (v x)) q :=
    (eval.analyticAt_bilinear _).comp (hG'.prod hv)
  exact ((hc 4).mul (heval ((hc 2).prod (hz.mul (hc 3))))).sub
    (((hc 5).mul hz).mul (heval (analyticAt_const.prod (hc 1))))

private def parameters (τ h a d : ℝ → ℂ) (t : ℝ) : Parameters :=
  ![τ t, h t, deriv τ t, deriv h t, a t, d t]

private theorem realCorrection_eq_complexCorrection {G : ℂ × ℂ → ℂ}
    {τ h a d : ℝ → ℂ} {b t : ℝ}
    (hG : AnalyticAt ℂ G (τ t, (b : ℂ) * h t))
    (hτ : DifferentiableAt ℝ τ t) (hh : DifferentiableAt ℝ h t) :
    realCorrection G τ h a d t b = complexCorrection G (parameters τ h a d t, (b : ℂ)) := by
  letI : IsScalarTower ℝ ℂ ℂ :=
    ⟨fun x y z => by simp [Complex.real_smul, smul_eq_mul, mul_assoc]⟩
  letI : IsScalarTower ℝ ℂ (ℂ × ℂ) :=
    ⟨fun x y p => by ext <;> exact smul_assoc x y _⟩
  have hd := hG.differentiableAt.hasFDerivAt.restrictScalars ℝ
  have hdt := hd.comp_hasDerivAt t (hτ.hasDerivAt.prodMk (hh.hasDerivAt.const_mul (b : ℂ)))
  have hOfReal : HasDerivAt ((↑) : ℝ → ℂ) (1 : ℂ) b := Complex.ofRealCLM.hasFDerivAt.hasDerivAt
  have hdb := hd.comp_hasDerivAt b ((hasDerivAt_const b (τ t)).prodMk (hOfReal.mul_const (h t)))
  change a t * deriv (G ∘ fun s : ℝ => (τ s, (b : ℂ) * h s)) t -
    d t * (b : ℂ) * deriv (G ∘ fun w : ℝ => (τ t, (w : ℂ) * h t)) b = _
  rw [hdt.deriv, hdb.deriv]
  simp [complexCorrection, parameters, sample]

private theorem normal_realCorrection_eq_fiberDeriv {G : ℂ × ℂ → ℂ}
    {τ h a d : ℝ → ℂ} {b t : ℝ}
    (hG : AnalyticAt ℂ G (τ t, (b : ℂ) * h t))
    (hτ : DifferentiableAt ℝ τ t) (hh : DifferentiableAt ℝ h t) (n : ℕ) :
    iteratedDeriv n (realCorrection G τ h a d t) b =
      fiberDeriv n (complexCorrection G) (parameters τ h a d t, (b : ℂ)) := by
  letI : IsScalarTower ℝ ℂ ℂ :=
    ⟨fun x y z => by simp [Complex.real_smul, smul_eq_mul, mul_assoc]⟩
  let U : Set ℂ := {z | AnalyticAt ℂ G (τ t, z * h t)}
  have hU : IsOpen U := (isOpen_analyticAt ℂ G).preimage
    (continuous_const.prodMk (continuous_id.mul continuous_const))
  have hb : (b : ℂ) ∈ U := hG
  let F : ℂ → ℂ := fun z => complexCorrection G (parameters τ h a d t,z)
  have hF : AnalyticOnNhd ℂ F U := by
    intro z hz
    exact (analyticAt_complexCorrection (show AnalyticAt ℂ G (sample (parameters τ h a d t,z))
        from by simpa [sample, parameters] using (show AnalyticAt ℂ G (τ t, z * h t) from hz))).comp (analyticAt_const.prod analyticAt_id)
  have heq : realCorrection G τ h a d t =ᶠ[𝓝 b] (fun x : ℝ => F (x : ℂ)) := by
    have hOpen : IsOpen (((↑) : ℝ → ℂ) ⁻¹' U) := hU.preimage Complex.continuous_ofReal
    filter_upwards [hOpen.mem_nhds (show b ∈ ((↑) : ℝ → ℂ) ⁻¹' U from hb)] with x hx
    exact realCorrection_eq_complexCorrection hx hτ hh
  rw [heq.iteratedDeriv_eq]
  exact iteratedDeriv_real_restriction hU hF n hb

/-- The correction's n-th normal derivative is jointly C³ in (b,t). The t-only
input curves need four derivatives for τ and h and three derivatives for a and d. -/
theorem normal_realCorrection_contDiffAt {G : ℂ × ℂ → ℂ} {τ h a d : ℝ → ℂ} {p : ℝ × ℝ}
    (hG : AnalyticAt ℂ G (τ p.2, (p.1 : ℂ) * h p.2))
    (hτ : ContDiffAt ℝ 4 τ p.2) (hh : ContDiffAt ℝ 4 h p.2)
    (ha : ContDiffAt ℝ 3 a p.2) (hd : ContDiffAt ℝ 3 d p.2) (n : ℕ) :
    ContDiffAt ℝ 3 (fun q : ℝ × ℝ => iteratedDeriv n (realCorrection G τ h a d q.2) q.1) p := by
  letI : IsScalarTower ℝ ℂ ℂ :=
    ⟨fun x y z => by simp [Complex.real_smul, smul_eq_mul, mul_assoc]⟩
  letI : IsScalarTower ℝ ℂ Parameters :=
    ⟨fun x y z => by funext i; exact smul_assoc x y (z i)⟩
  letI : IsScalarTower ℝ ℂ Domain :=
    ⟨fun x y p => by ext : 1 <;> exact smul_assoc x y _⟩
  let T := fun q : ℝ × ℝ => (parameters τ h a d q.2, (q.1 : ℂ))
  have hτ' : ContDiffAt ℝ 3 (deriv τ) p.2 :=
    (hτ.fderiv_right (m := 3) (by norm_num)).clm_apply contDiffAt_const
  have hh' : ContDiffAt ℝ 3 (deriv h) p.2 :=
    (hh.fderiv_right (m := 3) (by norm_num)).clm_apply contDiffAt_const
  have hPar : ContDiffAt ℝ 3 (parameters τ h a d) p.2 := by
    apply contDiffAt_pi.mpr
    intro i
    fin_cases i
    · exact hτ.of_le (by norm_num)
    · exact hh.of_le (by norm_num)
    · exact hτ'
    · exact hh'
    · exact ha
    · exact hd
  have hOfReal := Complex.ofRealCLM.contDiff (n := 3)
  have hT : ContDiffAt ℝ 3 T p :=
    (hPar.comp p contDiffAt_snd).prodMk (hOfReal.contDiffAt.comp p contDiffAt_fst)
  have hhol : AnalyticAt ℂ (fiberDeriv n (complexCorrection G)) (T p) :=
    analyticAt_fiberDeriv (analyticAt_complexCorrection (show AnalyticAt ℂ G (sample (T p)) by
      simpa [sample,parameters,T] using hG)) n
  have hSmooth : ContDiffAt ℝ 3 (fiberDeriv n (complexCorrection G) ∘ T) p :=
    (hhol.contDiffAt.restrict_scalars ℝ).comp p hT
  apply hSmooth.congr_of_eventuallyEq
  have heτ := continuous_snd.continuousAt.tendsto.eventually (hτ.eventually (by norm_num))
  have heh := continuous_snd.continuousAt.tendsto.eventually (hh.eventually (by norm_num))
  have hS : ContinuousAt (fun q : ℝ × ℝ => (τ q.2, (q.1 : ℂ) * h q.2)) p :=
    (hτ.continuousAt.comp continuous_snd.continuousAt).prodMk
      ((Complex.continuous_ofReal.comp continuous_fst).continuousAt.mul
        (hh.continuousAt.comp continuous_snd.continuousAt))
  filter_upwards [heτ,heh,hS.tendsto.eventually hG.eventually_analyticAt] with q hqτ hqh hqG
  exact normal_realCorrection_eq_fiberDeriv hqG (hqτ.differentiableAt (by norm_num))
    (hqh.differentiableAt (by norm_num)) n

private theorem correction_section_contDiffAt {G : ℂ × ℂ → ℂ}
    {τ h a d : ℝ → ℂ} {b t : ℝ} {k : WithTop ℕ∞}
    (hG : AnalyticAt ℂ G (τ t, (b : ℂ) * h t))
    (hτ : DifferentiableAt ℝ τ t) (hh : DifferentiableAt ℝ h t) :
    ContDiffAt ℝ k (realCorrection G τ h a d t) b := by
  letI : IsScalarTower ℝ ℂ ℂ :=
    ⟨fun x y z => by simp [Complex.real_smul, smul_eq_mul, mul_assoc]⟩
  let F : ℂ → ℂ := fun z => complexCorrection G (parameters τ h a d t,z)
  have hF : AnalyticAt ℂ F (b : ℂ) :=
    (analyticAt_complexCorrection (show AnalyticAt ℂ G (sample (parameters τ h a d t,(b : ℂ)))
        from by simpa [sample, parameters] using hG)).comp (analyticAt_const.prod analyticAt_id)
  have hReal : ContDiffAt ℝ k (fun x : ℝ => F (x : ℂ)) b :=
    (hF.contDiffAt.restrict_scalars ℝ).comp b Complex.ofRealCLM.contDiff.contDiffAt
  apply hReal.congr_of_eventuallyEq
  have hS : ContinuousAt (fun x : ℝ => (τ t, (x : ℂ) * h t)) b :=
    continuousAt_const.prodMk (Complex.continuous_ofReal.continuousAt.mul continuousAt_const)
  filter_upwards [hS.tendsto.eventually hG.eventually_analyticAt] with x hx
  exact realCorrection_eq_complexCorrection hx hτ hh

/-- Real continuous-linear output projections preserve the genuine normal jets
and hence their joint C³ regularity. -/
theorem projected_normal_realCorrection_contDiffAt {G : ℂ × ℂ → ℂ} {τ h a d : ℝ → ℂ}
    {p : ℝ × ℝ} (Q : ℂ →L[ℝ] ℝ)
    (hG : AnalyticAt ℂ G (τ p.2, (p.1 : ℂ) * h p.2))
    (hτ : ContDiffAt ℝ 4 τ p.2) (hh : ContDiffAt ℝ 4 h p.2)
    (ha : ContDiffAt ℝ 3 a p.2) (hd : ContDiffAt ℝ 3 d p.2) (n : ℕ) :
    ContDiffAt ℝ 3 (fun q : ℝ × ℝ =>
      iteratedDeriv n (fun x => Q (realCorrection G τ h a d q.2 x)) q.1) p := by
  have hMain := Q.contDiff.contDiffAt.comp p (normal_realCorrection_contDiffAt hG hτ hh ha hd n)
  apply hMain.congr_of_eventuallyEq
  have heτ := continuous_snd.continuousAt.tendsto.eventually (hτ.eventually (by norm_num))
  have heh := continuous_snd.continuousAt.tendsto.eventually (hh.eventually (by norm_num))
  have hS : ContinuousAt (fun q : ℝ × ℝ => (τ q.2, (q.1 : ℂ) * h q.2)) p :=
    (hτ.continuousAt.comp continuous_snd.continuousAt).prodMk
      ((Complex.continuous_ofReal.comp continuous_fst).continuousAt.mul
        (hh.continuousAt.comp continuous_snd.continuousAt))
  filter_upwards [heτ,heh,hS.tendsto.eventually hG.eventually_analyticAt] with q hqτ hqh hqG
  have hc : ContDiffAt ℝ (n : ℕ) (realCorrection G τ h a d q.2) q.1 :=
    correction_section_contDiffAt hqG (hqτ.differentiableAt (by norm_num))
      (hqh.differentiableAt (by norm_num))
  change iteratedDeriv n (Q ∘ realCorrection G τ h a d q.2) q.1 =
    Q (iteratedDeriv n (realCorrection G τ h a d q.2) q.1)
  rw [iteratedDeriv_eq_iteratedFDeriv, Q.iteratedFDeriv_comp_left hc le_rfl, iteratedDeriv_eq_iteratedFDeriv]
  rfl


private theorem actual_inlet_coefficients_contDiffAt
    {f : ℝ → ℝ} {V : Set ℝ} (hV : IsOpen V) (hOrd : OrdConnected V) {ti : ℝ} (hti : ti ∈ V)
    (hf : ContDiffOn ℝ 4 f V) (hnz : ∀ t ∈ V, f t ≠ 0) {t : ℝ} (ht : t ∈ V) :
    let τ : ℝ → ℂ := fun t => inletTime f ti t
    let h : ℝ → ℂ := fun t => inletLabelScale (inletTime f ti) f (f ti) t
    let a : ℝ → ℝ := fun t => (inletTaper ti t - 1) * f t
    let d := deriv a
    ContDiffAt ℝ 4 τ t ∧ ContDiffAt ℝ 4 h t ∧
    ContDiffAt ℝ 3 (fun s => (a s : ℂ)) t ∧ ContDiffAt ℝ 3 (fun s => (d s : ℂ)) t := by
  intro τ h a d
  obtain ⟨_, hτ₅, hh₄⟩ := inlet_time_and_scale_contDiff hV hOrd hti (k := 4) hf hnz
  have hτ₄ : ContDiffOn ℝ 4 (inletTime f ti) V := hτ₅.of_le (by norm_num)
  have hχ : ContDiff ℝ 4 (inletTaper ti) := by unfold inletTaper; fun_prop
  have ha₄ : ContDiffOn ℝ 4 a V := (hχ.contDiffOn.sub contDiffOn_const).mul hf
  have hd₃ : ContDiffOn ℝ 3 d V := ha₄.deriv_of_isOpen hV (by norm_num)
  have hCont {w : ℝ → ℝ} {k : WithTop ℕ∞} (hw : ContDiffOn ℝ k w V) :
      ContDiffAt ℝ k (fun t => (w t : ℂ)) t :=
    Complex.ofRealCLM.contDiff.contDiffAt.comp t (hw.contDiffAt (hV.mem_nhds ht))
  exact ⟨hCont hτ₄, hCont hh₄, hCont (ha₄.of_le (by norm_num)), hCont hd₃⟩

/-- The finite inlet time, scale and taper data suffice for joint regularity of
the actual correction in the manuscript. -/
theorem actual_inlet_correction_normal_contDiffAt
    {f : ℝ → ℝ} {G : ℂ × ℂ → ℂ} {V : Set ℝ}
    (hV : IsOpen V) (hOrd : OrdConnected V) {ti : ℝ} (hti : ti ∈ V)
    (hf : ContDiffOn ℝ 4 f V) (hnz : ∀ t ∈ V, f t ≠ 0)
    {p : ℝ × ℝ} (hp : p.2 ∈ V)
    (hFlow : AnalyticAt ℂ G ((inletTime f ti p.2 : ℝ),
      (p.1 : ℂ) * (inletLabelScale (inletTime f ti) f (f ti) p.2 : ℝ))) (n : ℕ) :
    let τ : ℝ → ℂ := fun t => inletTime f ti t
    let h : ℝ → ℂ := fun t => inletLabelScale (inletTime f ti) f (f ti) t
    let a : ℝ → ℝ := fun t => (inletTaper ti t - 1) * f t
    let d := deriv a
    ContDiffAt ℝ 3 (fun q : ℝ × ℝ => iteratedDeriv n
      (realCorrection G τ h (fun x => a x) (fun x => d x) q.2) q.1) p := by
  obtain ⟨hτ,hh,ha,hd⟩ := actual_inlet_coefficients_contDiffAt hV hOrd hti hf hnz hp
  exact normal_realCorrection_contDiffAt hFlow hτ hh ha hd n

/-- The actual real scalar correction, as used in the two div–curl equations,
inherits joint C³ regularity of its genuine normal derivatives. -/
theorem actual_projected_inlet_correction_normal_contDiffAt
    {f : ℝ → ℝ} {G : ℂ × ℂ → ℂ} {V : Set ℝ}
    (Q : ℂ →L[ℝ] ℝ) (hV : IsOpen V) (hOrd : OrdConnected V) {ti : ℝ} (hti : ti ∈ V)
    (hf : ContDiffOn ℝ 4 f V) (hnz : ∀ t ∈ V, f t ≠ 0)
    {p : ℝ × ℝ} (hp : p.2 ∈ V)
    (hFlow : AnalyticAt ℂ G ((inletTime f ti p.2 : ℝ),
      (p.1 : ℂ) * (inletLabelScale (inletTime f ti) f (f ti) p.2 : ℝ))) (n : ℕ) :
    let τ : ℝ → ℂ := fun t => inletTime f ti t
    let h : ℝ → ℂ := fun t => inletLabelScale (inletTime f ti) f (f ti) t
    let a : ℝ → ℝ := fun t => (inletTaper ti t - 1) * f t
    let d := deriv a
    ContDiffAt ℝ 3 (fun q : ℝ × ℝ => iteratedDeriv n
      (fun x => Q (realCorrection G τ h (fun y => a y) (fun y => d y) q.2 x)) q.1) p := by
  obtain ⟨hτ,hh,ha,hd⟩ := actual_inlet_coefficients_contDiffAt hV hOrd hti hf hnz hp
  exact projected_normal_realCorrection_contDiffAt Q hFlow hτ hh ha hd n

end

end CriticalEuler.InletJointRegularity

#print axioms CriticalEuler.InletJointRegularity.analyticAt_fiberDeriv

#print axioms CriticalEuler.InletJointRegularity.normal_realCorrection_contDiffAt

#print axioms CriticalEuler.InletJointRegularity.actual_inlet_correction_normal_contDiffAt

#print axioms CriticalEuler.InletJointRegularity.projected_normal_realCorrection_contDiffAt

#print axioms CriticalEuler.InletJointRegularity.actual_projected_inlet_correction_normal_contDiffAt
