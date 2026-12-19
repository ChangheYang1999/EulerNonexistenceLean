import HolomorphicPath
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.ProjIcc

/-! A local joint complex-time and initial-state flow obtained by a Banach-space inverse. -/

open Complex Filter Metric Set MeasureTheory
open scoped Topology ENNReal Interval

namespace CriticalEuler.JointAnalyticFlow

open HolomorphicPath

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

/-- The real path parameter used for a straight segment of complex time. -/
abbrev UnitTime := Icc (0 : ℝ) 1

abbrev Paths (E : Type*) [TopologicalSpace E] := C(UnitTime,E)

def start : UnitTime := ⟨0,left_mem_Icc.mpr zero_le_one⟩
def finish : UnitTime := ⟨1,right_mem_Icc.mpr zero_le_one⟩

/-- Clamp outside the interval so that all real integration uses a global continuous input. -/
def extendPath (w : Paths E) (t : ℝ) : E := w (projIcc 0 1 zero_le_one t)

omit [NormedSpace ℂ E] [CompleteSpace E] in
theorem continuous_extendPath (w : Paths E) : Continuous (extendPath w) :=
  w.continuous.comp continuous_projIcc

omit [NormedSpace ℂ E] [CompleteSpace E] in
@[simp] theorem extendPath_at (w : Paths E) (t : UnitTime) : extendPath w t = w t := by
  unfold extendPath
  rw [projIcc_val]

private def primitivePath (w : Paths E) : Paths E :=
  ⟨fun t => ∫ u in (0 : ℝ)..t, extendPath w u,
    (intervalIntegral.continuous_primitive
      (fun a b => (continuous_extendPath w).intervalIntegrable a b) 0).comp continuous_subtypeVal⟩

private theorem primitivePath_bound (w : Paths E) : ‖primitivePath w‖ ≤ ‖w‖ := by
  apply (ContinuousMap.norm_le _ (norm_nonneg _)).mpr
  intro t
  change ‖∫ u in (0 : ℝ)..(t : ℝ), extendPath w u‖ ≤ ‖w‖
  have h := intervalIntegral.norm_integral_le_of_norm_le_const
    (f := extendPath w) (a := (0 : ℝ)) (b := (t : ℝ)) (C := ‖w‖)
    (fun u _ => w.norm_coe_le_norm (projIcc 0 1 zero_le_one u))
  rw [sub_zero, abs_of_nonneg t.2.1] at h
  exact h.trans (mul_le_of_le_one_right (norm_nonneg _) t.2.2)

/-- The bounded complex-linear Volterra integration operator on the real parameter interval. -/
def primitive : Paths E →L[ℂ] Paths E :=
  (LinearMap.mk (AddHom.mk primitivePath (by
      intro f g
      ext t
      change (∫ u in (0 : ℝ)..(t : ℝ), extendPath f u + extendPath g u) =
        (∫ u in (0 : ℝ)..(t : ℝ), extendPath f u) + ∫ u in (0 : ℝ)..(t : ℝ), extendPath g u
      exact intervalIntegral.integral_add ((continuous_extendPath f).intervalIntegrable _ _)
        ((continuous_extendPath g).intervalIntegrable _ _))) (by
      intro c f
      ext t
      change (∫ u in (0 : ℝ)..(t : ℝ), c • extendPath f u) =
        c • ∫ u in (0 : ℝ)..(t : ℝ), extendPath f u
      exact intervalIntegral.integral_smul c _)).mkContinuous 1 (fun w => by
        simpa using primitivePath_bound w)

@[simp] theorem primitive_apply (w : Paths E) (t : UnitTime) :
    primitive w t = ∫ u in (0 : ℝ)..(t : ℝ), extendPath w u := rfl

/-- The path integral in a straight segment from zero to complex time z. -/
def IsScaledSolution (B : E → E) (z : ℂ) (x : E) (w : Paths E) : Prop :=
  ∀ t : UnitTime, w t = x + z • ∫ u in (0 : ℝ)..(t : ℝ), B (extendPath w u)

private def residual (B : E → E) (p : ℂ × Paths E) : ℂ × Paths E :=
  (p.1, p.2 - p.1 • primitive (superposition B p.2))

private def correctionShear (g : Paths E) : (ℂ × Paths E) ≃L[ℂ] (ℂ × Paths E) := by
  let a := ContinuousLinearMap.fst ℂ ℂ (Paths E)
  let b := ContinuousLinearMap.snd ℂ ℂ (Paths E)
  let L := a.prod (b - a.smulRight g)
  let M := a.prod (b + a.smulRight g)
  exact {
    toLinearEquiv := { L.toLinearMap with
      invFun := M
      left_inv := fun p => by simp [L,M,a,b]
      right_inv := fun p => by simp [L,M,a,b] },
    continuous_toFun := L.continuous
    continuous_invFun := M.continuous }

private theorem residual_strictDerivative {B : E → E} {x₀ : E}
    (hB : AnalyticAt ℂ B x₀) :
    HasStrictFDerivAt (residual B)
      (correctionShear (primitive (superposition B (ContinuousMap.const UnitTime x₀)))).toContinuousLinearMap
      (0, ContinuousMap.const UnitTime x₀) := by
  let a := ContinuousLinearMap.fst ℂ ℂ (Paths E)
  let b := ContinuousLinearMap.snd ℂ ℂ (Paths E)
  let p : ℂ × Paths E := (0,ContinuousMap.const UnitTime x₀)
  have hS : AnalyticAt ℂ (superposition B) (b p) := analyticAt_superposition (K := UnitTime) hB
  have hB' : AnalyticAt ℂ (fun q : ℂ × Paths E => primitive (superposition B q.2)) p := by
    change AnalyticAt ℂ ((primitive : Paths E →L[ℂ] Paths E) ∘ superposition B ∘ b) p
    exact ((primitive : Paths E →L[ℂ] Paths E).analyticAt _).comp (hS.comp (f := b) (b.analyticAt p))
  have h := (a.hasStrictFDerivAt (x := p)).prodMk
    ((b.hasStrictFDerivAt (x := p)).sub ((a.hasStrictFDerivAt (x := p)).smul hB'.hasStrictFDerivAt))
  have hres : HasStrictFDerivAt (residual B)
      (a.prod
        (b -
          (a p • fderiv ℂ (fun q => primitive (superposition B q.2)) p +
            a.smulRight (primitive (superposition B p.2))))) p :=
    h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun q => by
      change (q.1, q.2 - q.1 • primitive (superposition B q.2)) = _
      rfl)
  rw [show a p = 0 from rfl, zero_smul, zero_add] at hres
  exact hres

private theorem residual_analyticAt {B : E → E} {x₀ : E}
    (hB : AnalyticAt ℂ B x₀) : AnalyticAt ℂ (residual B) (0, ContinuousMap.const UnitTime x₀) := by
  let a := ContinuousLinearMap.fst ℂ ℂ (Paths E)
  let b := ContinuousLinearMap.snd ℂ ℂ (Paths E)
  let p : ℂ × Paths E := (0,ContinuousMap.const UnitTime x₀)
  have ha := a.analyticAt p
  have hb := b.analyticAt p
  have hS : AnalyticAt ℂ (superposition B) (b p) := analyticAt_superposition (K := UnitTime) hB
  have hB' : AnalyticAt ℂ (fun q : ℂ × Paths E => primitive (superposition B q.2)) p := by
    change AnalyticAt ℂ ((primitive : Paths E →L[ℂ] Paths E) ∘ superposition B ∘ b) p
    exact ((primitive : Paths E →L[ℂ] Paths E).analyticAt _).comp (hS.comp (f := b) hb)
  exact ha.prod (hb.sub (ha.smul hB'))

private theorem eventually_continuous_superposition {B : E → E} {x₀ : E}
    (hB : AnalyticAt ℂ B x₀) :
    ∀ᶠ w : Paths E in 𝓝 (ContinuousMap.const UnitTime x₀), Continuous (B ∘ w) := by
  obtain ⟨r,hr,hSub⟩ := Metric.mem_nhds_iff.mp hB.eventually_analyticAt
  let c := ContinuousMap.const UnitTime x₀
  filter_upwards [ball_mem_nhds c hr] with w hw
  apply (show ContinuousOn B (ball x₀ r) from
    fun x hx => (hSub hx).continuousAt.continuousWithinAt).comp_continuous w.continuous
  intro t
  change dist (w t) x₀ < r
  have hwt : ‖(w - c) t‖ ≤ ‖w - c‖ := (w - c).norm_coe_le_norm t
  have hw' : ‖w - c‖ < r := by simpa [mem_ball,dist_eq_norm] using hw
  rw [dist_eq_norm]
  exact (show ‖w t - x₀‖ ≤ ‖w - c‖ from hwt).trans_lt hw'

private theorem residual_eq_iff {B : E → E} {w : Paths E} {z : ℂ} {x : E}
    (hB : Continuous (B ∘ w)) :
    residual B (z,w) = (z,ContinuousMap.const UnitTime x) ↔ IsScaledSolution B z x w := by
  have hInt (t : UnitTime) : primitive (superposition B w) t =
      ∫ u in (0 : ℝ)..(t : ℝ), B (extendPath w u) := by
    rw [primitive_apply]
    apply intervalIntegral.integral_congr
    intro u _
    exact superposition_apply hB _
  constructor
  · intro h t
    have hj := congrArg (fun p : ℂ × Paths E => p.2 t) h
    change w t - z • primitive (superposition B w) t = x at hj
    rw [hInt] at hj
    exact sub_eq_iff_eq_add.mp hj
  · intro h
    refine Prod.ext rfl ?_
    ext t
    change w t - z • primitive (superposition B w) t = x
    rw [hInt]
    exact sub_eq_iff_eq_add.mpr (h t)

private theorem residual_inverse_analyticAt {B : E → E} {x₀ : E}
    (hB : AnalyticAt ℂ B x₀) :
    ∃ R : OpenPartialHomeomorph (ℂ × Paths E) (ℂ × Paths E),
      (⇑R : ℂ × Paths E → ℂ × Paths E) = residual B ∧
      (0,ContinuousMap.const UnitTime x₀) ∈ R.source ∧
      AnalyticAt ℂ R.symm (0,ContinuousMap.const UnitTime x₀) := by
  let c := ContinuousMap.const UnitTime x₀
  let p : ℂ × Paths E := (0,c)
  let L := correctionShear (primitive (superposition B c))
  have hder : HasStrictFDerivAt (residual B) L.toContinuousLinearMap p :=
    residual_strictDerivative hB
  let R := hder.toOpenPartialHomeomorph (residual B)
  have hsource : p ∈ R.source := hder.mem_toOpenPartialHomeomorph_source
  obtain ⟨S,hS⟩ := residual_analyticAt hB
  have hSeries : HasFPowerSeriesAt R S p := hS
  have hCoeff : S 1 = (continuousMultilinearCurryFin1 ℂ (ℂ × Paths E) (ℂ × Paths E)).symm L := by
    apply (continuousMultilinearCurryFin1 ℂ (ℂ × Paths E) (ℂ × Paths E)).injective
    rw [LinearIsometryEquiv.apply_symm_apply]
    exact hS.hasStrictFDerivAt.hasFDerivAt.unique hder.hasFDerivAt
  have hInv := (R.hasFPowerSeriesAt_symm hsource hSeries hCoeff).analyticAt
  have hFixed : R p = p := by change residual B p = p; simp [residual,p]
  rw [hFixed] at hInv
  exact ⟨R,rfl,hsource,hInv⟩

set_option maxHeartbeats 650000 in
/-- A local jointly holomorphic map from complex time and initial state into the
actual integral paths. Nearby solutions of the same integral equation are unique. -/
theorem local_joint_holomorphic_scaled_paths {B : E → E} {x₀ : E} (hB : AnalyticAt ℂ B x₀) :
    ∃ (A : ℂ × E → Paths E) (r : ℝ), 0 < r ∧ AnalyticAt ℂ A (0,x₀) ∧
      A (0,x₀) = ContinuousMap.const UnitTime x₀ ∧
      ∀ᶠ p : ℂ × E in 𝓝 (0,x₀),
        dist (A p) (ContinuousMap.const UnitTime x₀) < r ∧
        Continuous (B ∘ A p) ∧ IsScaledSolution B p.1 p.2 (A p) ∧
        ∀ w : Paths E, dist w (ContinuousMap.const UnitTime x₀) < r →
          IsScaledSolution B p.1 p.2 w → w = A p := by
  obtain ⟨R,hR,hSource,hInv⟩ := residual_inverse_analyticAt hB
  let c := ContinuousMap.const UnitTime x₀
  let p : ℂ × E := (0,x₀)
  let q : ℂ × Paths E := (0,c)
  let L : ℂ × E →L[ℂ] ℂ × Paths E :=
    (ContinuousLinearMap.id ℂ ℂ).prodMap (ContinuousLinearMap.const ℂ UnitTime)
  let A : ℂ × E → Paths E := fun y => (R.symm (L y)).2
  have hFixed : R q = q := by rw [hR]; simp [residual,q]
  have hTarget : q ∈ R.target := by rw [← hFixed]; exact R.map_source hSource
  have hA : AnalyticAt ℂ A p :=
    ((ContinuousLinearMap.snd ℂ ℂ (Paths E)).analyticAt _).comp (hInv.comp (f := L) (L.analyticAt p))
  have hA₀ : A p = c := by
    have h := R.left_inv hSource
    rw [hFixed] at h
    exact congrArg Prod.snd h
  obtain ⟨r₁,hr₁,hs⟩ := Metric.mem_nhds_iff.mp (R.open_source.mem_nhds hSource)
  obtain ⟨r₂,hr₂,hcont⟩ := Metric.mem_nhds_iff.mp (eventually_continuous_superposition hB)
  let r := min r₁ r₂
  have hr : 0 < r := lt_min hr₁ hr₂
  refine ⟨A,r,hr,hA,hA₀,?_⟩
  have hdist : ∀ᶠ y in 𝓝 p, A y ∈ ball c r := hA.continuousAt.eventually_mem
    (by rw [hA₀]; exact ball_mem_nhds c hr)
  have hT : ∀ᶠ y in 𝓝 p, L y ∈ R.target :=
    L.continuous.continuousAt.eventually_mem (R.open_target.mem_nhds hTarget)
  have hz : ∀ᶠ y : ℂ × E in 𝓝 p, y.1 ∈ ball (0 : ℂ) r :=
    continuous_fst.continuousAt.eventually_mem (ball_mem_nhds _ hr)
  filter_upwards [hdist,hT,hz] with y hy hTy hz
  have hAy : Continuous (B ∘ A y) := hcont (ball_subset_ball (min_le_right _ _) hy)
  have hEq : residual B (R.symm (L y)) = L y := by rw [← hR]; exact R.right_inv hTy
  have hFirst : (R.symm (L y)).1 = y.1 := congrArg Prod.fst hEq
  have hPair : R.symm (L y) = (y.1,A y) := Prod.ext hFirst rfl
  rw [hPair] at hEq
  refine ⟨hy,hAy,(residual_eq_iff hAy).mp hEq,?_⟩
  intro w hw hSol
  have hwCont : Continuous (B ∘ w) := hcont (ball_subset_ball (min_le_right _ _) hw)
  have hwSource : (y.1,w) ∈ R.source := by
    apply hs
    change max (dist y.1 0) (dist w c) < r₁
    exact max_lt (hz.trans_le (min_le_left _ _)) (hw.trans_le (min_le_left _ _))
  have hXSource : (y.1,A y) ∈ R.source := hPair ▸ R.map_target hTy
  have h := R.injOn hwSource hXSource (by
    rw [hR]
    exact ((residual_eq_iff hwCont).mpr hSol).trans hEq.symm)
  exact congrArg Prod.snd h

end

end CriticalEuler.JointAnalyticFlow

#print axioms CriticalEuler.JointAnalyticFlow.local_joint_holomorphic_scaled_paths
