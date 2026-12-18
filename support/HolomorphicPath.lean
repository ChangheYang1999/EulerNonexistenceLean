import Mathlib.Analysis.Analytic.Inverse
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Tactic

/-! The analytic superposition operator on the continuous paths of a compact space. -/

open Filter Metric Set
open scoped ENNReal Topology

namespace CriticalEuler.HolomorphicPath

noncomputable section

set_option maxHeartbeats 500000

variable {K E : Type*} [TopologicalSpace K] [CompactSpace K]
  [NormedAddCommGroup E] [NormedSpace ℂ E]

private def pointwiseMultilinear {n : ℕ} (p : E [×n]→L[ℂ] E) :
    MultilinearMap ℂ (fun _ : Fin n => C(K,E)) C(K,E) where
  toFun u := ⟨fun t => p (fun i => u i t), p.cont.comp (continuous_pi fun i => (u i).continuous)⟩
  map_update_add' u i x y := by
    classical
    ext t
    have he (a : C(K,E)) :
        (fun j => Function.update u i a j t) = Function.update (fun j => u j t) i (a t) := by
      funext j
      by_cases hj : j = i
      · subst j
        simp
      · simp [Function.update_of_ne hj]
    change p (fun j => Function.update u i (x + y) j t) =
      p (fun j => Function.update u i x j t) + p (fun j => Function.update u i y j t)
    simp only [he, ContinuousMap.add_apply, p.map_update_add]
  map_update_smul' u i c x := by
    classical
    ext t
    have he (a : C(K,E)) :
        (fun j => Function.update u i a j t) = Function.update (fun j => u j t) i (a t) := by
      funext j
      by_cases hj : j = i
      · subst j
        simp
      · simp [Function.update_of_ne hj]
    change p (fun j => Function.update u i (c • x) j t) =
      c • p (fun j => Function.update u i x j t)
    simp only [he, ContinuousMap.smul_apply, p.map_update_smul]

private theorem pointwiseMultilinear_bound {n : ℕ} (p : E [×n]→L[ℂ] E)
    (u : Fin n → C(K,E)) : ‖pointwiseMultilinear p u‖ ≤ ‖p‖ * ∏ i, ‖u i‖ := by
  apply (ContinuousMap.norm_le _ (by positivity)).mpr
  intro t
  change ‖p (fun i => u i t)‖ ≤ _
  apply (p.le_opNorm _).trans
  gcongr
  exact (u _).norm_coe_le_norm t

/-- A multilinear operator lifts pointwise to continuous maps with its operator norm bound. -/
def pointwiseCLM {n : ℕ} (p : E [×n]→L[ℂ] E) : C(K,E) [×n]→L[ℂ] C(K,E) :=
  (pointwiseMultilinear (K := K) p).mkContinuous ‖p‖ (pointwiseMultilinear_bound p)

@[simp] theorem pointwiseCLM_apply {n : ℕ} (p : E [×n]→L[ℂ] E) (u : Fin n → C(K,E)) (t : K) :
    pointwiseCLM p u t = p (fun i => u i t) := rfl

theorem norm_pointwiseCLM_le {n : ℕ} (p : E [×n]→L[ℂ] E) :
    ‖(pointwiseCLM p : C(K,E) [×n]→L[ℂ] C(K,E))‖ ≤ ‖p‖ :=
  (pointwiseMultilinear (K := K) p).mkContinuous_norm_le (norm_nonneg _) (pointwiseMultilinear_bound p)

/-- Apply a map pointwise to a continuous path whenever the resulting composition is continuous. -/
def superposition (B : E → E) (u : C(K,E)) : C(K,E) := by
  classical
  exact if h : Continuous (B ∘ u) then ⟨_,h⟩ else 0

theorem superposition_apply {B : E → E} {u : C(K,E)} (h : Continuous (B ∘ u)) (t : K) :
    superposition B u t = B (u t) := by simp [superposition,h]

private def pathSeries (p : FormalMultilinearSeries ℂ E E) :
    FormalMultilinearSeries ℂ C(K,E) C(K,E) :=
  fun n => pointwiseCLM (p n)

private theorem radius_le_pathSeries (p : FormalMultilinearSeries ℂ E E) :
    p.radius ≤ (pathSeries (K := K) p).radius := by
  apply ENNReal.le_of_forall_nnreal_lt
  intro r hr
  apply FormalMultilinearSeries.le_radius_of_summable_norm
  refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun n => ?_)
    (p.summable_norm_mul_pow hr)
  exact mul_le_mul_of_nonneg_right (norm_pointwiseCLM_le (K := K) (p n)) (by positivity)

variable [CompleteSpace E]

/-- The same convergent series for B, lifted coefficientwise, is a convergent
series for its superposition on a sup-norm neighborhood of a constant path. -/
theorem hasFPowerSeriesOnBall_superposition {B : E → E} {p : FormalMultilinearSeries ℂ E E}
    {x : E} {r : ℝ≥0∞} (hB : HasFPowerSeriesOnBall B p x r) :
    HasFPowerSeriesOnBall (superposition B) (pathSeries p) (ContinuousMap.const K x) r := by
  refine ⟨hB.r_le.trans (radius_le_pathSeries p), hB.r_pos, ?_⟩
  intro u hu
  let c := ContinuousMap.const K x
  have hu' : (‖u‖₊ : ℝ≥0∞) < r := by
    simpa only [mem_eball, edist_zero_right, enorm_eq_nnnorm] using hu
  have ht (t : K) : u t ∈ Metric.eball (0 : E) r := by
    rw [mem_eball, edist_zero_right, enorm_eq_nnnorm]
    exact lt_of_le_of_lt (ENNReal.coe_le_coe.mpr (by exact_mod_cast u.norm_coe_le_norm t)) hu'
  have hcomp : Continuous (B ∘ (c + u : C(K,E))) := by
    apply hB.continuousOn.comp_continuous (c + u).continuous
    intro t
    simpa [c, Metric.mem_eball, edist_eq_enorm_sub, add_sub_cancel_left] using ht t
  have hs : Summable (fun n : ℕ => (pathSeries p) n fun _ : Fin n => u) := by
    refine (p.summable_norm_mul_pow (hu'.trans_le hB.r_le)).of_norm_bounded (fun n => ?_)
    exact ((pointwiseCLM (K := K) (p n)).le_opNorm (fun _ : Fin n => u)).trans (by
      rw [Finset.prod_const, Finset.card_fin]
      exact mul_le_mul_of_nonneg_right (norm_pointwiseCLM_le (K := K) (p n)) (by positivity))
  convert hs.hasSum using 1
  ext t
  have he := (ContinuousMap.evalCLM (R := ℂ) t).hasSum hs.hasSum
  have he' := hB.hasSum (ht t)
  rw [superposition_apply hcomp]
  exact he'.unique (by simpa [pathSeries, c] using he)

/-- Superposition on continuous paths is analytic at a constant path whenever
the physical vector field is analytic at its constant state. -/
theorem analyticAt_superposition {B : E → E} {x : E} (hB : AnalyticAt ℂ B x) :
    AnalyticAt ℂ (superposition B) (ContinuousMap.const K x) := by
  obtain ⟨p,r,hp⟩ := hB
  exact ⟨pathSeries p,r,hasFPowerSeriesOnBall_superposition hp⟩

end

end CriticalEuler.HolomorphicPath

#print axioms CriticalEuler.HolomorphicPath.analyticAt_superposition
