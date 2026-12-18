import Mathlib
import SmoothPathSuperposition
import OffAxisChartEquations

/-!
# Appendix A: Local Solvability of the Dilation Equation (`lem:dilation-general`)

Formalizes Lemma 13 (`lem:dilation-general`) via the Banach implicit function theorem on
`C(Icc (-1 : ℝ) 1, Plane)` (representing the second derivative `w''` of
`E = {w ∈ C²([-1, 1], ℝ²) : w(0) = w'(0) = 0}` under the isometric isomorphism `w ↦ w''`).

Exports:
- `CurrentEuler.AppendixA.DilationSolution`
- `CurrentEuler.AppendixA.lemma13_dilation_general`
-/

open Filter Set Function MeasureTheory Metric Topology
open scoped ContDiff NNReal Interval

namespace CurrentEuler.AppendixA

open CriticalEuler
open EulerNonexistence.SmoothPathSuperposition

noncomputable section

/-- The closed unit interval `[-1, 1]`. -/
abbrev I1Set : Set ℝ := Icc (-1 : ℝ) 1

/-- The Banach space `C([-1, 1], ℝ²)` equipped with the supremum norm. -/
abbrev Path2 : Type := C(I1Set, Plane)

/-- Scalar continuous paths `C([-1, 1], ℝ)`. -/
abbrev ScalarPath : Type := C(I1Set, ℝ)

/-- Operator continuous paths `C([-1, 1], Plane →L[ℝ] Plane)`. -/
abbrev OpPath : Type := C(I1Set, Plane →L[ℝ] Plane)

lemma zero_mem_I1Set : (0 : ℝ) ∈ I1Set := ⟨by norm_num, by norm_num⟩

lemma one_mem_I1Set : (1 : ℝ) ∈ I1Set := ⟨by norm_num, by norm_num⟩

/-- Clamping `ℝ → [-1, 1]`. -/
def clamp1 (t : ℝ) : I1Set :=
  ⟨max (-1) (min 1 t), le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩

lemma continuous_clamp1 : Continuous clamp1 :=
  Continuous.subtype_mk (continuous_const.max (continuous_const.min continuous_id)) _

@[simp] lemma clamp1_coe (t : ℝ) (ht : t ∈ I1Set) : clamp1 t = ⟨t, ht⟩ := by
  ext
  simp [clamp1, min_eq_right ht.2, max_eq_right ht.1]

/-- Clamping `ℝ → [0, 1]`. -/
def clamp01 (θ : ℝ) : Icc (0 : ℝ) 1 :=
  ⟨max 0 (min 1 θ), le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

lemma continuous_clamp01 : Continuous clamp01 :=
  Continuous.subtype_mk (continuous_const.max (continuous_const.min continuous_id)) _

@[simp] lemma clamp01_coe (θ : ℝ) (hθ : θ ∈ Icc (0 : ℝ) 1) : (clamp01 θ : ℝ) = θ := by
  simp [clamp01, min_eq_right hθ.2, max_eq_right hθ.1]

lemma mul_clamp01_mem_I1Set (θ : ℝ) (t : I1Set) : (clamp01 θ : ℝ) * t.1 ∈ I1Set := by
  have hθ0 : 0 ≤ (clamp01 θ : ℝ) := (clamp01 θ).2.1
  have hθ1 : (clamp01 θ : ℝ) ≤ 1 := (clamp01 θ).2.2
  have ht1 : -1 ≤ t.1 := t.2.1
  have ht2 : t.1 ≤ 1 := t.2.2
  constructor <;> nlinarith

/-- Clamped multiplication `(θ, t) ↦ (clamp01 θ) * t` into `[-1, 1]`. -/
def mulClamp (θ : ℝ) (t : I1Set) : I1Set :=
  ⟨(clamp01 θ : ℝ) * t.1, mul_clamp01_mem_I1Set θ t⟩

lemma continuous_mulClamp : Continuous (fun p : I1Set × ℝ => mulClamp p.2 p.1) :=
  Continuous.subtype_mk
    ((continuous_subtype_val.comp (continuous_clamp01.comp continuous_snd)).mul
      (continuous_subtype_val.comp continuous_fst)) _

/-- First antiderivative operator on `ℝ`, vanishing at `0`, using `clamp1` outside `[-1, 1]`. -/
def w1Ext (f : Path2) (t : ℝ) : Plane :=
  ∫ τ in (0 : ℝ)..t, f (clamp1 τ)

/-- Second antiderivative operator on `ℝ`, vanishing with its derivative at `0`. -/
def w2Ext (f : Path2) (t : ℝ) : Plane :=
  ∫ s in (0 : ℝ)..t, w1Ext f s

@[simp] lemma w1Ext_zero (f : Path2) : w1Ext f 0 = 0 := by simp [w1Ext]

@[simp] lemma w2Ext_zero (f : Path2) : w2Ext f 0 = 0 := by simp [w2Ext]

lemma hasDerivAt_w1Ext (f : Path2) (t : ℝ) :
    HasDerivAt (w1Ext f) (f (clamp1 t)) t := by
  have hc : Continuous (fun τ : ℝ => f (clamp1 τ)) := f.continuous.comp continuous_clamp1
  exact intervalIntegral.integral_hasDerivAt_right
    (hc.intervalIntegrable 0 t) (hc.stronglyMeasurableAtFilter volume (𝓝 t)) hc.continuousAt

lemma deriv_w1Ext (f : Path2) (t : ℝ) :
    deriv (w1Ext f) t = f (clamp1 t) :=
  (hasDerivAt_w1Ext f t).deriv

lemma continuous_w1Ext (f : Path2) : Continuous (w1Ext f) :=
  continuous_iff_continuousAt.mpr fun t => (hasDerivAt_w1Ext f t).continuousAt

lemma hasDerivAt_w2Ext (f : Path2) (t : ℝ) :
    HasDerivAt (w2Ext f) (w1Ext f t) t := by
  have hc : Continuous (w1Ext f) := continuous_w1Ext f
  exact intervalIntegral.integral_hasDerivAt_right
    (hc.intervalIntegrable 0 t) (hc.stronglyMeasurableAtFilter volume (𝓝 t)) hc.continuousAt

lemma deriv_w2Ext (f : Path2) (t : ℝ) :
    deriv (w2Ext f) t = w1Ext f t :=
  (hasDerivAt_w2Ext f t).deriv

@[simp] lemma deriv_w2Ext_zero (f : Path2) : deriv (w2Ext f) 0 = 0 := by
  simp [deriv_w2Ext]

lemma deriv_deriv_w2Ext (f : Path2) (t : ℝ) :
    deriv (deriv (w2Ext f)) t = f (clamp1 t) := by
  have hd : deriv (w2Ext f) = w1Ext f := funext (deriv_w2Ext f)
  rw [hd]
  exact deriv_w1Ext f t

lemma contDiff_w2Ext (f : Path2) : ContDiff ℝ 2 (w2Ext f) := by
  rw [show (2 : WithTop ℕ∞) = ((1 : ℕ) : WithTop ℕ∞) + 1 by norm_num, contDiff_succ_iff_deriv]
  refine ⟨fun t => (hasDerivAt_w2Ext f t).differentiableAt, by simp, ?_⟩
  have hd : deriv (w2Ext f) = w1Ext f := funext (deriv_w2Ext f)
  rw [hd, show ((1 : ℕ) : WithTop ℕ∞) = ((0 : ℕ) : WithTop ℕ∞) + 1 by norm_num,
    contDiff_succ_iff_deriv]
  refine ⟨fun t => (hasDerivAt_w1Ext f t).differentiableAt, by simp, ?_⟩
  have hd2 : deriv (w1Ext f) = fun t => f (clamp1 t) := funext (deriv_w1Ext f)
  rw [hd2]
  exact contDiff_zero.mpr (f.continuous.comp continuous_clamp1)

lemma norm_w1Ext_le (f : Path2) {t : ℝ} (ht : t ∈ I1Set) :
    ‖w1Ext f t‖ ≤ ‖f‖ := by
  have hBound : ∀ τ ∈ uIoc (0 : ℝ) t, ‖f (clamp1 τ)‖ ≤ ‖f‖ := fun τ _ =>
    ContinuousMap.norm_coe_le_norm f (clamp1 τ)
  have hle : ‖w1Ext f t‖ ≤ ‖f‖ * |t - 0| :=
    intervalIntegral.norm_integral_le_of_norm_le_const hBound
  have htabs : |t - 0| ≤ 1 := by
    rw [sub_zero, abs_le]
    exact ht
  calc
    ‖w1Ext f t‖ ≤ ‖f‖ * |t - 0| := hle
    _ ≤ ‖f‖ * 1 := mul_le_mul_of_nonneg_left htabs (norm_nonneg f)
    _ = ‖f‖ := mul_one _

lemma norm_w2Ext_le (f : Path2) {t : ℝ} (ht : t ∈ I1Set) :
    ‖w2Ext f t‖ ≤ ‖f‖ := by
  have hBound : ∀ s ∈ uIoc (0 : ℝ) t, ‖w1Ext f s‖ ≤ ‖f‖ := by
    intro s hs
    have hs_mem : s ∈ I1Set :=
      (convex_Icc (-1 : ℝ) 1).ordConnected.uIcc_subset zero_mem_I1Set ht (uIoc_subset_uIcc hs)
    exact norm_w1Ext_le f hs_mem
  have hle : ‖w2Ext f t‖ ≤ ‖f‖ * |t - 0| :=
    intervalIntegral.norm_integral_le_of_norm_le_const hBound
  have htabs : |t - 0| ≤ 1 := by
    rw [sub_zero, abs_le]
    exact ht
  calc
    ‖w2Ext f t‖ ≤ ‖f‖ * |t - 0| := hle
    _ ≤ ‖f‖ * 1 := mul_le_mul_of_nonneg_left htabs (norm_nonneg f)
    _ = ‖f‖ := mul_one _

/-- Integration operator `I₁ : f ↦ (t ↦ ∫₀^t f)` on `Path2`. -/
def I1 : Path2 →L[ℝ] Path2 := by
  refine LinearMap.mkContinuous
    { toFun := fun f => ⟨fun t => w1Ext f t.1, (continuous_w1Ext f).comp continuous_subtype_val⟩
      map_add' := fun f g => by
        ext t : 1
        dsimp [w1Ext]
        exact intervalIntegral.integral_add
          ((f.continuous.comp continuous_clamp1).intervalIntegrable 0 t.1)
          ((g.continuous.comp continuous_clamp1).intervalIntegrable 0 t.1)
      map_smul' := fun c f => by
        ext t : 1
        dsimp [w1Ext]
        exact intervalIntegral.integral_smul c (fun τ => f (clamp1 τ)) }
    1 (fun f => by
      rw [one_mul]
      apply (ContinuousMap.norm_le _ (norm_nonneg f)).mpr
      intro t
      exact norm_w1Ext_le f t.2)

@[simp] lemma I1_apply (f : Path2) (t : I1Set) : I1 f t = w1Ext f t.1 := rfl

lemma I1_norm_le : ‖I1‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

/-- Double integration operator `I₂ = I₁ ∘ I₁` on `Path2`. -/
def I2 : Path2 →L[ℝ] Path2 := I1.comp I1

@[simp] lemma I2_apply (f : Path2) (t : I1Set) : I2 f t = w2Ext f t.1 := by
  dsimp [I2, I1, w2Ext, w1Ext]
  apply intervalIntegral.integral_congr
  intro s hs
  have hsMem : s ∈ I1Set :=
    (convex_Icc (-1 : ℝ) 1).ordConnected.uIcc_subset zero_mem_I1Set t.2 hs
  simp [clamp1_coe s hsMem]

lemma I2_norm_le : ‖I2‖ ≤ 1 := by
  calc
    ‖I2‖ ≤ ‖I1‖ * ‖I1‖ := ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ 1 * 1 := mul_le_mul I1_norm_le I1_norm_le (norm_nonneg I1) zero_le_one
    _ = 1 := one_mul 1

private def avgRawFun (h : Path2) : Path2 where
  toFun t := ∫ θ in (0 : ℝ)..1, θ • h (mulClamp θ t)
  continuous_toFun := by
    have hCont : Continuous (Function.uncurry fun (t : I1Set) (θ : ℝ) =>
        θ • h (mulClamp θ t)) :=
      continuous_snd.smul (h.continuous.comp continuous_mulClamp)
    exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hCont 0 1

private lemma avgRawFun_bound (h : Path2) : ‖avgRawFun h‖ ≤ (1 / 2 : ℝ) * ‖h‖ := by
  apply (ContinuousMap.norm_le (avgRawFun h) (mul_nonneg (by norm_num) (norm_nonneg h))).mpr
  intro t
  have hBound : ∀ θ ∈ Ioc (0 : ℝ) 1, ‖θ • h (mulClamp θ t)‖ ≤ θ * ‖h‖ := by
    intro θ hθ
    rw [norm_smul, Real.norm_of_nonneg hθ.1.le]
    exact mul_le_mul_of_nonneg_left (ContinuousMap.norm_coe_le_norm h _) hθ.1.le
  have hInt : IntervalIntegrable (fun θ : ℝ => θ * ‖h‖) volume 0 1 :=
    (continuous_id.mul continuous_const).intervalIntegrable 0 1
  have hle := intervalIntegral.norm_integral_le_of_norm_le zero_le_one
    (ae_of_all volume hBound) hInt
  have hEval : ∫ θ in (0 : ℝ)..1, θ * ‖h‖ = (1 / 2 : ℝ) * ‖h‖ := by
    rw [intervalIntegral.integral_mul_const, integral_id]
    norm_num
  exact hle.trans_eq hEval

/-- Dilation averaging operator `(Avg h)(t) = ∫₀¹ θ h(θ t) dθ` on `Path2`. -/
def Avg : Path2 →L[ℝ] Path2 :=
  LinearMap.mkContinuous
    { toFun := avgRawFun
      map_add' := fun h₁ h₂ => by
        ext t : 1
        have hc₁ : Continuous (fun θ : ℝ => θ • h₁ (mulClamp θ t)) :=
          continuous_id.smul
            (h₁.continuous.comp (continuous_mulClamp.comp (continuous_const.prodMk continuous_id)))
        have hc₂ : Continuous (fun θ : ℝ => θ • h₂ (mulClamp θ t)) :=
          continuous_id.smul
            (h₂.continuous.comp (continuous_mulClamp.comp (continuous_const.prodMk continuous_id)))
        simpa [avgRawFun, smul_add] using intervalIntegral.integral_add
          (hc₁.intervalIntegrable 0 1) (hc₂.intervalIntegrable 0 1)
      map_smul' := fun c h => by
        ext t : 1
        have hEq : (fun θ : ℝ => θ • (c • h (mulClamp θ t))) =
            fun θ : ℝ => c • (θ • h (mulClamp θ t)) := by
          funext θ
          exact smul_comm θ c (h (mulClamp θ t))
        change (∫ θ in (0 : ℝ)..1, θ • (c • h (mulClamp θ t))) =
          c • ∫ θ in (0 : ℝ)..1, θ • h (mulClamp θ t)
        rw [hEq]
        exact intervalIntegral.integral_smul c _ }
    (1 / 2) avgRawFun_bound

lemma Avg_apply (h : Path2) (t : I1Set) :
    Avg h t = ∫ θ in (0 : ℝ)..1, θ • h (mulClamp θ t) := rfl

lemma Avg_norm_le : ‖Avg‖ ≤ 1 / 2 :=
  LinearMap.mkContinuous_norm_le _ (by norm_num) avgRawFun_bound

/-- Constant path `a ↦ (t ↦ a)` in `Path2`. -/
def constPathCLM : Plane →L[ℝ] Path2 :=
  LinearMap.mkContinuous
    { toFun := fun a => ContinuousMap.const I1Set a
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
    1 (fun a => by
      rw [one_mul]
      exact (ContinuousMap.norm_le _ (norm_nonneg a)).mpr fun _ => le_rfl)

@[simp] lemma constPathCLM_apply (a : Plane) (t : I1Set) : constPathCLM a t = a := rfl

/-- Linear path `u ↦ (t ↦ t • u)` in `Path2`. -/
def linPathCLM : Plane →L[ℝ] Path2 :=
  LinearMap.mkContinuous
    { toFun := fun u => ⟨fun t => t.1 • u, continuous_subtype_val.smul continuous_const⟩
      map_add' := fun u v => by ext t : 1; simp [smul_add]
      map_smul' := fun c u => by ext t : 1; simp [smul_comm t.1 c u] }
    1 (fun u => by
      rw [one_mul]
      apply (ContinuousMap.norm_le _ (norm_nonneg u)).mpr
      intro t
      change ‖t.1 • u‖ ≤ ‖u‖
      rw [norm_smul, Real.norm_eq_abs]
      have ht : |t.1| ≤ 1 := abs_le.mpr t.2
      calc
        |t.1| * ‖u‖ ≤ 1 * ‖u‖ := mul_le_mul_of_nonneg_right ht (norm_nonneg u)
        _ = ‖u‖ := one_mul _)

@[simp] lemma linPathCLM_apply (u : Plane) (t : I1Set) : linPathCLM u t = t.1 • u := rfl

/-- First coordinate path `Path2 →L[ℝ] C([-1, 1], ℝ)`. -/
def coord1Path : Path2 →L[ℝ] ScalarPath :=
  LinearMap.mkContinuous
    { toFun := fun p => ⟨fun t => (p t).1, continuous_fst.comp p.continuous⟩
      map_add' := fun p q => by ext t : 1; rfl
      map_smul' := fun c p => by ext t : 1; rfl }
    1 (fun p => by
      rw [one_mul]
      apply (ContinuousMap.norm_le _ (norm_nonneg p)).mpr
      intro t
      have h1 : ‖(p t).1‖ ≤ ‖p t‖ := le_max_left |(p t).1| |(p t).2|
      exact h1.trans (ContinuousMap.norm_coe_le_norm p t))

/-- Second coordinate path `Path2 →L[ℝ] C([-1, 1], ℝ)`. -/
def coord2Path : Path2 →L[ℝ] ScalarPath :=
  LinearMap.mkContinuous
    { toFun := fun p => ⟨fun t => (p t).2, continuous_snd.comp p.continuous⟩
      map_add' := fun p q => by ext t : 1; rfl
      map_smul' := fun c p => by ext t : 1; rfl }
    1 (fun p => by
      rw [one_mul]
      apply (ContinuousMap.norm_le _ (norm_nonneg p)).mpr
      intro t
      have h2 : ‖(p t).2‖ ≤ ‖p t‖ := le_max_right |(p t).1| |(p t).2|
      exact h2.trans (ContinuousMap.norm_coe_le_norm p t))

@[simp] lemma coord1Path_apply (p : Path2) (t : I1Set) : coord1Path p t = (p t).1 := rfl
@[simp] lemma coord2Path_apply (p : Path2) (t : I1Set) : coord2Path p t = (p t).2 := rfl

/-- Pointwise operator evaluation `(D, q) ↦ (t ↦ D t (q t))` as a direct bilinear map into `Path2`
(avoiding topological diamonds on `Path2 →L[ℝ] Path2`). -/
def evalPathBilin (p : OpPath × Path2) : Path2 where
  toFun t := p.1 t (p.2 t)
  continuous_toFun := p.1.continuous.clm_apply p.2.continuous

@[simp] lemma evalPathBilin_apply (D : OpPath) (q : Path2) (t : I1Set) :
    evalPathBilin (D, q) t = D t (q t) := rfl

lemma isBoundedBilinearMap_evalPathBilin : IsBoundedBilinearMap ℝ evalPathBilin where
  add_left D₁ D₂ q := by ext t : 1; simp
  smul_left c D q := by ext t : 1; simp
  add_right D q₁ q₂ := by ext t : 1; simp
  smul_right c D q := by ext t : 1; simp
  bound := ⟨1, zero_lt_one, fun D q => by
    rw [one_mul]
    apply (ContinuousMap.norm_le (evalPathBilin (D, q)) (mul_nonneg (norm_nonneg D) (norm_nonneg q))).mpr
    intro t
    exact ((D t).le_opNorm (q t)).trans (mul_le_mul (ContinuousMap.norm_coe_le_norm D t)
      (ContinuousMap.norm_coe_le_norm q t) (norm_nonneg _) (norm_nonneg _))⟩

/-- Pointwise scalar multiplication `(s, p) ↦ (t ↦ s t • p t)` as a bilinear map into `Path2`. -/
def smulPathBilin (p : ScalarPath × Path2) : Path2 where
  toFun t := p.1 t • p.2 t
  continuous_toFun := p.1.continuous.smul p.2.continuous

@[simp] lemma smulPathBilin_apply (s : ScalarPath) (p : Path2) (t : I1Set) :
    smulPathBilin (s, p) t = s t • p t := rfl

lemma isBoundedBilinearMap_smulPathBilin : IsBoundedBilinearMap ℝ smulPathBilin where
  add_left s₁ s₂ p := by ext t : 1; simp [add_smul]
  smul_left c s p := by ext t : 1; simp [smul_smul]
  add_right s p₁ p₂ := by ext t : 1; simp [smul_add]
  smul_right c s p := by ext t : 1; exact (smul_comm c (s t) (p t)).symm
  bound := ⟨1, zero_lt_one, fun s p => by
    rw [one_mul]
    apply (ContinuousMap.norm_le (smulPathBilin (s, p)) (mul_nonneg (norm_nonneg s) (norm_nonneg p))).mpr
    intro t
    change ‖s t • p t‖ ≤ ‖s‖ * ‖p‖
    rw [norm_smul]
    exact mul_le_mul (ContinuousMap.norm_coe_le_norm s t) (ContinuousMap.norm_coe_le_norm p t)
      (norm_nonneg _) (norm_nonneg _)⟩

/-- Second-order Taylor remainder in integral form. -/
lemma taylor2_remainder_integral {h h1 h2 : ℝ → Plane}
    (hh1 : ∀ t : ℝ, HasDerivAt h (h1 t) t)
    (hh2 : ∀ t : ℝ, HasDerivAt h1 (h2 t) t)
    (hc2 : Continuous h2) (t : ℝ) :
    h t - h 0 - t • h1 0 = ∫ u in (0 : ℝ)..t, (t - u) • h2 u := by
  let g₁ : ℝ → Plane := fun s => ∫ u in (0 : ℝ)..s, h2 u
  let g₂ : ℝ → Plane := fun s => ∫ u in (0 : ℝ)..s, u • h2 u
  have hg₁ : ∀ s : ℝ, HasDerivAt g₁ (h2 s) s := fun s =>
    intervalIntegral.integral_hasDerivAt_right
      (hc2.intervalIntegrable 0 s) (hc2.stronglyMeasurableAtFilter volume (𝓝 s)) hc2.continuousAt
  have hg₂ : ∀ s : ℝ, HasDerivAt g₂ (s • h2 s) s := fun s =>
    intervalIntegral.integral_hasDerivAt_right
      ((continuous_id.smul hc2).intervalIntegrable 0 s)
      ((continuous_id.smul hc2).stronglyMeasurableAtFilter volume (𝓝 s))
      (continuous_id.smul hc2).continuousAt
  let φ : ℝ → Plane := fun s => (h s - h 0 - s • h1 0) - (s • g₁ s - g₂ s)
  have hφ : ∀ s : ℝ, HasDerivAt φ 0 s := by
    intro s
    have hL : HasDerivAt (fun τ => h τ - h 0 - τ • h1 0) (h1 s - h1 0) s := by
      convert ((hh1 s).sub_const (h 0)).sub ((hasDerivAt_id s).smul_const (h1 0)) using 1
      simp
    have hR : HasDerivAt (fun τ => τ • g₁ τ - g₂ τ) (g₁ s) s := by
      have hSub := ((hasDerivAt_id s).smul (hg₁ s)).sub (hg₂ s)
      convert hSub using 1
      simp
    have hg₁Eq : g₁ s = h1 s - h1 0 :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => hh2 u)
        (hc2.intervalIntegrable 0 s)
    convert hL.sub hR using 1
    rw [hg₁Eq]
    module
  have hConst := is_const_of_deriv_eq_zero (fun s => (hφ s).differentiableAt)
    (fun s => (hφ s).deriv) t 0
  have hφ0 : φ 0 = 0 := by simp [φ, g₁, g₂]
  have hφt : φ t = 0 := hConst.trans hφ0
  have hf1 : IntervalIntegrable (fun u : ℝ => t • h2 u) volume 0 t :=
    (continuous_const.smul hc2).intervalIntegrable 0 t
  have hf2 : IntervalIntegrable (fun u : ℝ => u • h2 u) volume 0 t :=
    (continuous_id.smul hc2).intervalIntegrable 0 t
  have hSplit : ∫ u in (0 : ℝ)..t, (t - u) • h2 u = t • g₁ t - g₂ t := by
    rw [intervalIntegral.integral_congr fun u _ => sub_smul t u (h2 u)]
    rw [intervalIntegral.integral_sub hf1 hf2, intervalIntegral.integral_smul]
  rw [hSplit]
  exact sub_eq_zero.mp hφt

private lemma scale_cov_integral {h2 : ℝ → Plane} (t : ℝ) (ht : t ≠ 0) :
    t ^ 2 • (∫ θ in (0 : ℝ)..1, θ • h2 (θ * t)) = ∫ u in (0 : ℝ)..t, u • h2 u := by
  let φ : ℝ → Plane := fun u => u • h2 u
  have h1' : ∫ θ in (0 : ℝ)..1, θ • h2 (θ * t) = t⁻¹ • ∫ θ in (0 : ℝ)..1, φ (θ * t) := by
    rw [← intervalIntegral.integral_smul]
    apply intervalIntegral.integral_congr
    intro θ _
    dsimp [φ]
    rw [smul_smul]
    congr 1
    field_simp [ht]
  rw [h1', intervalIntegral.integral_comp_mul_right φ ht]
  simp only [zero_mul, one_mul, smul_smul]
  have hInv : t ^ 2 * (t⁻¹ * t⁻¹) = 1 := by field_simp [ht]
  rw [hInv, one_smul]

private lemma radial_zero_of_scale_deriv_eq_zero {R R' : ℝ → Plane}
    (hR_deriv : ∀ t : ℝ, HasDerivAt R (R' t) t)
    (hR0 : R 0 = 0) (hR'0 : R' 0 = 0)
    (hScale : ∀ t ∈ Ioo (-1 : ℝ) 1, t ≠ 0 → t • R' t - R t = 0) :
    ∀ t ∈ I1Set, R t = 0 := by
  have hR_cont : Continuous R :=
    continuous_iff_continuousAt.mpr fun t => (hR_deriv t).continuousAt
  let ψ : ℝ → Plane := fun τ => τ⁻¹ • R τ
  have hψ_deriv : ∀ τ : ℝ, τ ≠ 0 → HasDerivAt ψ ((τ ^ 2)⁻¹ • (τ • R' τ - R τ)) τ := by
    intro τ hτ
    have hsm := (hasDerivAt_inv hτ).smul (hR_deriv τ)
    convert hsm using 1
    rw [smul_sub, smul_smul, show (τ ^ 2)⁻¹ * τ = τ⁻¹ by field_simp [hτ], neg_smul,
      sub_eq_add_neg, add_comm]
  have hψ_tendsto0 : Tendsto ψ (𝓝[≠] 0) (𝓝 0) := by
    simpa [hR0, hR'0, ψ] using (hR_deriv 0).tendsto_slope_zero
  have hPos0 : ∀ τ ∈ Ioo (0 : ℝ) 1, R τ = 0 := by
    have hConst : ∀ x ∈ Ioo (0 : ℝ) 1, ∀ y ∈ Ioo (0 : ℝ) 1, ψ x = ψ y := by
      intro x hx y hy
      refine (convex_Ioo (0 : ℝ) 1).is_const_of_fderivWithin_eq_zero (𝕜 := ℝ) ?_ ?_ hx hy
      · intro τ hτ
        exact (hψ_deriv τ hτ.1.ne').differentiableAt.differentiableWithinAt
      · intro τ hτ
        rw [fderivWithin_eq_fderiv (isOpen_Ioo.uniqueDiffWithinAt hτ)
          (hψ_deriv τ hτ.1.ne').differentiableAt]
        apply ContinuousLinearMap.ext
        intro s
        simp only [ContinuousLinearMap.zero_apply]
        rw [(hψ_deriv τ hτ.1.ne').hasFDerivAt.fderiv]
        have hz : ((τ ^ 2)⁻¹ • (τ • R' τ - R τ)) = 0 := by
          rw [hScale τ ⟨by linarith [hτ.1], hτ.2⟩ hτ.1.ne', smul_zero]
        simp [hz]
    let p : ℕ → ℝ := fun n => (1 : ℝ) / ↑(n + 2)
    have hp_mem : ∀ n : ℕ, p n ∈ Ioo (0 : ℝ) 1 := fun n => by
      have hpos : (0 : ℝ) < ↑(n + 2) := by positivity
      refine ⟨one_div_pos.mpr hpos, ?_⟩
      rw [div_lt_one hpos]
      push_cast
      linarith [show (0 : ℝ) ≤ n from Nat.cast_nonneg n]
    have hp_tendsto : Tendsto p atTop (𝓝[≠] 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        ((tendsto_const_div_atTop_nhds_zero_nat 1).comp (tendsto_add_atTop_nat 2))
        (Eventually.of_forall fun n => (hp_mem n).1.ne')
    intro τ hτ
    have hEqc : Tendsto (fun n => ψ (p n)) atTop (𝓝 (ψ τ)) :=
      tendsto_const_nhds.congr fun n => hConst τ hτ (p n) (hp_mem n)
    have hZero : ψ τ = 0 := tendsto_nhds_unique hEqc (hψ_tendsto0.comp hp_tendsto)
    calc
      R τ = τ • ψ τ := by simp [ψ, hτ.1.ne']
      _ = 0 := by rw [hZero, smul_zero]
  have hNeg0 : ∀ τ ∈ Ioo (-1 : ℝ) 0, R τ = 0 := by
    have hConst : ∀ x ∈ Ioo (-1 : ℝ) 0, ∀ y ∈ Ioo (-1 : ℝ) 0, ψ x = ψ y := by
      intro x hx y hy
      refine (convex_Ioo (-1 : ℝ) 0).is_const_of_fderivWithin_eq_zero (𝕜 := ℝ) ?_ ?_ hx hy
      · intro τ hτ
        exact (hψ_deriv τ hτ.2.ne).differentiableAt.differentiableWithinAt
      · intro τ hτ
        rw [fderivWithin_eq_fderiv (isOpen_Ioo.uniqueDiffWithinAt hτ)
          (hψ_deriv τ hτ.2.ne).differentiableAt]
        apply ContinuousLinearMap.ext
        intro s
        simp only [ContinuousLinearMap.zero_apply]
        rw [(hψ_deriv τ hτ.2.ne).hasFDerivAt.fderiv]
        have hz : ((τ ^ 2)⁻¹ • (τ • R' τ - R τ)) = 0 := by
          rw [hScale τ ⟨hτ.1, by linarith [hτ.2]⟩ hτ.2.ne, smul_zero]
        simp [hz]
    let p : ℕ → ℝ := fun n => -((1 : ℝ) / ↑(n + 2))
    have hp_mem : ∀ n : ℕ, p n ∈ Ioo (-1 : ℝ) 0 := fun n => by
      have hpos : (0 : ℝ) < ↑(n + 2) := by positivity
      have hlt : (1 : ℝ) / ↑(n + 2) < 1 := by
        rw [div_lt_one hpos]
        push_cast
        linarith [show (0 : ℝ) ≤ n from Nat.cast_nonneg n]
      exact ⟨by dsimp [p]; linarith, by dsimp [p]; linarith [one_div_pos.mpr hpos]⟩
    have hp_tendsto : Tendsto p atTop (𝓝[≠] 0) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_
        (Eventually.of_forall fun n => (hp_mem n).2.ne)
      have hT : Tendsto (fun n : ℕ => -((1 : ℝ) / ↑(n + 2))) atTop (𝓝 (-0)) :=
        ((tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ)).comp (tendsto_add_atTop_nat 2)).neg
      simpa [p, neg_zero] using hT
    intro τ hτ
    have hEqc : Tendsto (fun n => ψ (p n)) atTop (𝓝 (ψ τ)) :=
      tendsto_const_nhds.congr fun n => hConst τ hτ (p n) (hp_mem n)
    have hZero : ψ τ = 0 := tendsto_nhds_unique hEqc (hψ_tendsto0.comp hp_tendsto)
    calc
      R τ = τ • ψ τ := by simp [ψ, hτ.2.ne]
      _ = 0 := by rw [hZero, smul_zero]
  intro t ht
  rcases lt_trichotomy t 0 with htNeg | rfl | htPos
  · by_cases hm1 : t = -1
    · subst hm1
      let p : ℕ → ℝ := fun n => -1 + (1 : ℝ) / ↑(n + 2)
      have hp_mem : ∀ n : ℕ, p n ∈ Ioo (-1 : ℝ) 0 := fun n => by
        have hpos : (0 : ℝ) < ↑(n + 2) := by positivity
        have hlt : (1 : ℝ) / ↑(n + 2) < 1 := by
          rw [div_lt_one hpos]; push_cast; linarith [show (0 : ℝ) ≤ n from Nat.cast_nonneg n]
        exact ⟨by dsimp [p]; linarith [one_div_pos.mpr hpos], by dsimp [p]; linarith⟩
      have hp_t : Tendsto p atTop (𝓝 (-1 : ℝ)) := by
        simpa [p] using (tendsto_const_nhds (x := (-1 : ℝ))).add
          ((tendsto_const_div_atTop_nhds_zero_nat 1).comp (tendsto_add_atTop_nat 2))
      exact tendsto_nhds_unique
        ((hR_cont.continuousAt.tendsto.comp hp_t).congr (fun n => hNeg0 (p n) (hp_mem n)))
        tendsto_const_nhds
    · exact hNeg0 t ⟨lt_of_le_of_ne ht.1 (Ne.symm hm1), htNeg⟩
  · exact hR0
  · by_cases h1 : t = 1
    · subst h1
      let p : ℕ → ℝ := fun n => 1 - (1 : ℝ) / ↑(n + 2)
      have hp_mem : ∀ n : ℕ, p n ∈ Ioo (0 : ℝ) 1 := fun n => by
        have hpos : (0 : ℝ) < ↑(n + 2) := by positivity
        have hlt : (1 : ℝ) / ↑(n + 2) < 1 := by
          rw [div_lt_one hpos]; push_cast; linarith [show (0 : ℝ) ≤ n from Nat.cast_nonneg n]
        exact ⟨by dsimp [p]; linarith, by dsimp [p]; linarith [one_div_pos.mpr hpos]⟩
      have hp_t : Tendsto p atTop (𝓝 (1 : ℝ)) := by
        simpa [p] using (tendsto_const_nhds (x := (1 : ℝ))).sub
          ((tendsto_const_div_atTop_nhds_zero_nat 1).comp (tendsto_add_atTop_nat 2))
      exact tendsto_nhds_unique
        ((hR_cont.continuousAt.tendsto.comp hp_t).congr (fun n => hPos0 (p n) (hp_mem n)))
        tendsto_const_nhds
    · exact hPos0 t ⟨htPos, lt_of_le_of_ne ht.2 h1⟩

/-- Equivalence between the modified dilation ODE on `[-1, 1]` and the second-derivative fixed-point
equation in `Path2`. -/
lemma dilation_ode_iff_second_deriv {κ : ℝ} (_hκ : κ ≠ 0) (a u : Plane)
    {Gtilde : Plane → Plane} (hGtilde : ContDiff ℝ 2 Gtilde) (f : Path2) :
    (∀ t ∈ I1Set,
      let W := fun τ => a + τ • u + w2Ext f τ
      (κ * t) • deriv W t = Gtilde (W t) - Gtilde a + t • (κ • u - fderiv ℝ Gtilde a u))
    ↔
    (∀ t : I1Set,
      let W := fun τ => a + τ • u + w2Ext f τ
      let W' := fun τ => u + w1Ext f τ
      let h2 := fun τ =>
        fderiv ℝ (fderiv ℝ Gtilde) (W τ) (W' τ) (W' τ) +
          fderiv ℝ Gtilde (W τ) (f (clamp1 τ))
      κ • f t = ∫ θ in (0 : ℝ)..1, θ • h2 (θ * t.1)) := by
  let W : ℝ → Plane := fun τ => a + τ • u + w2Ext f τ
  let W' : ℝ → Plane := fun τ => u + w1Ext f τ
  let h : ℝ → Plane := fun τ => Gtilde (W τ)
  let h1 : ℝ → Plane := fun τ => fderiv ℝ Gtilde (W τ) (W' τ)
  let h2 : ℝ → Plane := fun τ =>
    fderiv ℝ (fderiv ℝ Gtilde) (W τ) (W' τ) (W' τ) + fderiv ℝ Gtilde (W τ) (f (clamp1 τ))
  have hW_deriv : ∀ τ : ℝ, HasDerivAt W (W' τ) τ := fun τ => by
    have h1' : HasDerivAt (fun s => a + s • u) u τ := by
      simpa using ((hasDerivAt_id τ).smul_const u).const_add a
    simpa [W, W'] using h1'.add (hasDerivAt_w2Ext f τ)
  have hW'_deriv : ∀ τ : ℝ, HasDerivAt W' (f (clamp1 τ)) τ := fun τ => by
    simpa [W'] using (hasDerivAt_w1Ext f τ).const_add u
  have hG₁ : ContDiff ℝ 1 Gtilde := hGtilde.of_le (by norm_num)
  have hDG : ContDiff ℝ 1 (fderiv ℝ Gtilde) := by
    rw [show (2 : WithTop ℕ∞) = ((1 : ℕ) : WithTop ℕ∞) + 1 by norm_num] at hGtilde
    exact hGtilde.fderiv_right (by simp)
  have hh1 : ∀ τ : ℝ, HasDerivAt h (h1 τ) τ := fun τ =>
    ((hG₁.differentiable (by simp) (W τ)).hasFDerivAt).comp_hasDerivAt τ (hW_deriv τ)
  have hh2 : ∀ τ : ℝ, HasDerivAt h1 (h2 τ) τ := fun τ => by
    have hL : HasDerivAt (fun s => fderiv ℝ Gtilde (W s))
        ((fderiv ℝ (fderiv ℝ Gtilde) (W τ)) (W' τ)) τ :=
      ((hDG.differentiable (by simp) (W τ)).hasFDerivAt).comp_hasDerivAt τ (hW_deriv τ)
    simpa [h1, h2] using hL.clm_apply (hW'_deriv τ)
  have hc2 : Continuous h2 := by
    have hcW : Continuous W := continuous_iff_continuousAt.mpr fun τ => (hW_deriv τ).continuousAt
    have hcW' : Continuous W' := continuous_iff_continuousAt.mpr fun τ => (hW'_deriv τ).continuousAt
    have hcDG : Continuous (fderiv ℝ Gtilde) := hG₁.continuous_fderiv (by simp)
    have hcD2G : Continuous (fderiv ℝ (fderiv ℝ Gtilde)) := hDG.continuous_fderiv (by simp)
    exact ((hcD2G.comp hcW).clm_apply hcW').clm_apply hcW' |>.add
      ((hcDG.comp hcW).clm_apply (f.continuous.comp continuous_clamp1))
  have hW0 : W 0 = a := by simp [W]
  have hW'0 : W' 0 = u := by simp [W']
  let R : ℝ → Plane := fun t => (κ * t) • w1Ext f t - (h t - h 0 - t • h1 0)
  have hR0_pt : R 0 = 0 := by simp [R]
  have hR_eq_ode : ∀ t : ℝ,
      R t = (κ * t) • deriv W t -
        (Gtilde (W t) - Gtilde a + t • (κ • u - fderiv ℝ Gtilde a u)) := by
    intro t
    rw [(hW_deriv t).deriv]
    simp only [R, h, h1, W', hW0, hW'0, smul_add, smul_sub, mul_smul, smul_comm t κ u]
    abel
  have hR_int : ∀ t : ℝ, R t = (κ * t) • w1Ext f t - ∫ u in (0 : ℝ)..t, (t - u) • h2 u :=
    fun t => by dsimp [R]; rw [taylor2_remainder_integral hh1 hh2 hc2 t]
  let R' : ℝ → Plane := fun t => κ • w1Ext f t + (κ * t) • f (clamp1 t) - ∫ u in (0 : ℝ)..t, h2 u
  have hR_deriv : ∀ t : ℝ, HasDerivAt R (R' t) t := fun t => by
    have hkt : HasDerivAt (fun τ => κ * τ) κ t := by simpa using (hasDerivAt_id t).const_mul κ
    have hK := hkt.smul (hasDerivAt_w1Ext f t)
    have hhsub : HasDerivAt (fun τ => h τ - h 0 - τ • h1 0) (h1 t - h1 0) t := by
      convert ((hh1 t).sub_const (h 0)).sub ((hasDerivAt_id t).smul_const (h1 0)) using 1
      simp
    have hg1 : ∫ u in (0 : ℝ)..t, h2 u = h1 t - h1 0 :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => hh2 u)
        (hc2.intervalIntegrable 0 t)
    convert hK.sub hhsub using 1
    dsimp [R']
    rw [hg1]
    abel
  have hR'_0 : R' 0 = 0 := by simp [R']
  have hR_scale : ∀ t : ℝ, t ≠ 0 →
      t • R' t - R t =
        t ^ 2 • (κ • f (clamp1 t) - ∫ θ in (0 : ℝ)..1, θ • h2 (θ * t)) := by
    intro t ht
    rw [hR_int t]
    have hf1 : IntervalIntegrable (fun u : ℝ => t • h2 u) volume 0 t :=
      (continuous_const.smul hc2).intervalIntegrable 0 t
    have hf2 : IntervalIntegrable (fun u : ℝ => u • h2 u) volume 0 t :=
      (continuous_id.smul hc2).intervalIntegrable 0 t
    have hCon : ∫ u in (0 : ℝ)..t, (t - u) • h2 u =
        t • (∫ u in (0 : ℝ)..t, h2 u) - ∫ u in (0 : ℝ)..t, u • h2 u := by
      rw [intervalIntegral.integral_congr fun u _ => sub_smul t u (h2 u)]
      rw [intervalIntegral.integral_sub hf1 hf2, intervalIntegral.integral_smul]
    have hSub : t • R' t - ((κ * t) • w1Ext f t - ∫ u in (0 : ℝ)..t, (t - u) • h2 u) =
        (t ^ 2) • (κ • f (clamp1 t)) - ∫ u in (0 : ℝ)..t, u • h2 u := by
      dsimp [R']
      rw [hCon]
      simp only [smul_add, smul_sub, smul_smul]
      rw [show t * κ = κ * t from mul_comm t κ, show t * (κ * t) = t ^ 2 * κ by ring]
      abel
    rw [hSub, ← scale_cov_integral (h2 := h2) t ht, smul_sub]
  constructor
  · intro hODE t
    have hR0 : ∀ τ ∈ I1Set, R τ = 0 := fun τ hτ => by
      rw [hR_eq_ode τ]
      exact sub_eq_zero.mpr (hODE τ hτ)
    have hIoo : ∀ τ ∈ Ioo (-1 : ℝ) 1, τ ≠ 0 →
        κ • f (clamp1 τ) = ∫ θ in (0 : ℝ)..1, θ • h2 (θ * τ) := by
      intro τ hτ hτ0
      have hDeriv0 : R' τ = 0 := by
        have hEqOn : R =ᶠ[𝓝 τ] fun _ => (0 : Plane) := by
          filter_upwards [Ioo_mem_nhds hτ.1 hτ.2] with s hs
          exact hR0 s (Ioo_subset_Icc_self hs)
        rw [← (hR_deriv τ).deriv]
        simpa using hEqOn.deriv_eq
      have hSc := hR_scale τ hτ0
      rw [hDeriv0, hR0 τ (Ioo_subset_Icc_self hτ), smul_zero, sub_zero] at hSc
      exact sub_eq_zero.mp ((smul_eq_zero.mp hSc.symm).resolve_left (pow_ne_zero 2 hτ0))
    have hContL : Continuous (fun τ : ℝ => κ • f (clamp1 τ)) :=
      continuous_const.smul (f.continuous.comp continuous_clamp1)
    have hContR : Continuous (fun τ : ℝ => ∫ θ in (0 : ℝ)..1, θ • h2 (θ * τ)) := by
      have hU : Continuous (Function.uncurry fun (τ : ℝ) (θ : ℝ) => θ • h2 (θ * τ)) :=
        continuous_snd.smul (hc2.comp (continuous_snd.mul continuous_fst))
      exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hU 0 1
    let seq : ℕ → ℝ := fun n =>
      if t.1 = 0 then (1 : ℝ) / ↑(n + 2) else (1 - (1 : ℝ) / ↑(n + 2)) * t.1
    have hseq_tendsto : Tendsto seq atTop (𝓝 t.1) := by
      have h0 : Tendsto (fun n : ℕ => (1 : ℝ) / ↑(n + 2)) atTop (𝓝 0) :=
        (tendsto_const_div_atTop_nhds_zero_nat 1).comp (tendsto_add_atTop_nat 2)
      by_cases ht0 : t.1 = 0
      · simp only [seq, ht0, ↓reduceIte]
        exact h0
      · simp only [seq, ht0, ↓reduceIte]
        simpa using (tendsto_const_nhds (x := (1 : ℝ)) |>.sub h0).mul_const t.1
    have hseq_mem : ∀ n : ℕ, seq n ∈ Ioo (-1 : ℝ) 1 ∧ seq n ≠ 0 := fun n => by
      have hpos : (0 : ℝ) < ↑(n + 2) := by positivity
      have hinv_pos : (0 : ℝ) < (1 : ℝ) / ↑(n + 2) := one_div_pos.mpr hpos
      have hinv_lt : (1 : ℝ) / ↑(n + 2) < 1 := by
        rw [div_lt_one hpos]
        push_cast
        linarith [show (0 : ℝ) ≤ n from Nat.cast_nonneg n]
      by_cases ht0 : t.1 = 0
      · simp only [seq, if_pos ht0]
        exact ⟨⟨by linarith, hinv_lt⟩, hinv_pos.ne'⟩
      · simp only [seq, if_neg ht0]
        have hfac0 : (0 : ℝ) < 1 - (1 : ℝ) / ↑(n + 2) := sub_pos.mpr hinv_lt
        have hfac1 : (1 : ℝ) - (1 : ℝ) / ↑(n + 2) < 1 := sub_lt_self 1 hinv_pos
        have ht1 := t.2.1
        have ht2 := t.2.2
        refine ⟨⟨?_, ?_⟩, mul_ne_zero hfac0.ne' ht0⟩ <;> nlinarith
    have hLim := tendsto_nhds_unique
      ((hContL.continuousAt.tendsto.comp hseq_tendsto).congr
        fun n => hIoo (seq n) (hseq_mem n).1 (hseq_mem n).2)
      (hContR.continuousAt.tendsto.comp hseq_tendsto)
    simpa only [clamp1_coe t.1 t.2, h2, W, W'] using hLim
  · intro hInt
    have hScale : ∀ τ ∈ Ioo (-1 : ℝ) 1, τ ≠ 0 → τ • R' τ - R τ = 0 := by
      intro τ hτ hτ0
      rw [hR_scale τ hτ0]
      have hEqInt := hInt ⟨τ, Ioo_subset_Icc_self hτ⟩
      dsimp at hEqInt
      have hEqInt' : κ • f (clamp1 τ) = ∫ θ in (0 : ℝ)..1, θ • h2 (θ * τ) := by
        simpa only [clamp1_coe τ (Ioo_subset_Icc_self hτ), h2, W, W'] using hEqInt
      rw [hEqInt', sub_self, smul_zero]
    have hRZ := radial_zero_of_scale_deriv_eq_zero hR_deriv hR0_pt hR'_0 hScale
    intro t ht
    have hZ := hRZ t ht
    rw [hR_eq_ode t] at hZ
    exact sub_eq_zero.mp hZ

/-- Smooth bump truncation `b • G` agreeing with `G` on `ball e r₀` when `G` is `C^∞` on `U_G ∈ 𝓝 e`. -/
lemma smooth_cutoff_near {G : Plane → Plane} {e : Plane} {U_G : Set Plane}
    (hU_G : U_G ∈ 𝓝 e) (hG : ContDiffOn ℝ ∞ G U_G) :
    ∃ (r₀ : ℝ) (Gtilde : Plane → Plane),
      0 < r₀ ∧ ContDiff ℝ ∞ Gtilde ∧ EqOn Gtilde G (ball e r₀) := by
  rcases Metric.mem_nhds_iff.mp hU_G with ⟨R, hR_pos, hR_sub⟩
  let r₀ := R / 4
  have hr₀ : 0 < r₀ := by positivity
  let bump : ContDiffBump e := ⟨r₀, 2 * r₀, hr₀, by linarith⟩
  let Gtilde : Plane → Plane := fun x => bump x • G x
  have hGtilde_ball : ContDiffOn ℝ ∞ Gtilde (ball e (4 * r₀)) := by
    have hBall_eq : ball e (4 * r₀) = ball e R := by congr 1; dsimp [r₀]; ring
    exact (bump.contDiff (n := (⊤ : ℕ∞))).contDiffOn.smul (hG.mono (hBall_eq ▸ hR_sub))
  have hGtilde_ext : ContDiffOn ℝ ∞ Gtilde (closedBall e (2 * r₀))ᶜ := by
    have hZero : EqOn Gtilde (fun _ => (0 : Plane)) (closedBall e (2 * r₀))ᶜ := by
      intro x hx
      rw [mem_compl_iff, mem_closedBall, not_le] at hx
      simp [Gtilde, bump.zero_of_le_dist hx.le]
    exact (contDiffOn_const (c := (0 : Plane))).congr hZero
  have hAll : ContDiff ℝ ∞ Gtilde := by
    rw [contDiff_iff_contDiffAt]
    intro x
    by_cases hx : dist x e < 4 * r₀
    · exact hGtilde_ball.contDiffAt (isOpen_ball.mem_nhds hx)
    · have hlt : 2 * r₀ < dist x e := by linarith [hr₀, not_lt.mp hx]
      exact hGtilde_ext.contDiffAt (isClosed_closedBall.isOpen_compl.mem_nhds
        (by simpa only [mem_compl_iff, mem_closedBall, not_le] using hlt))
  refine ⟨r₀, Gtilde, hr₀, hAll, fun x hx => ?_⟩
  simp [Gtilde, bump.one_of_mem_closedBall (mem_ball.mp hx).le]

/-- Reusable Banach local-inverse regularity upgrade: if `Φ : E → E` is globally `ContDiff ℝ ∞`
with invertible derivative `Φ'` at `x₀`, then there is an open ball `ball (Φ x₀) δS` on which the
local inverse `Ψ = (hΦ_strict.toOpenPartialHomeomorph Φ).symm` is `ContDiffOn ℝ ∞`. -/
lemma localInverse_contDiffOn_of_contDiff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {Φ : E → E} {x₀ : E} {Φ' : E ≃L[ℝ] E}
    (hΦ_smooth : ContDiff ℝ ∞ Φ) (hΦ_fderiv : HasFDerivAt Φ (Φ' : E →L[ℝ] E) x₀) :
    ∃ (δL δS : ℝ) (Ψ : E → E),
      0 < δL ∧ 0 < δS ∧
      (∀ x ∈ ball x₀ δL, Ψ (Φ x) = x) ∧
      (∀ z ∈ ball (Φ x₀) δS, Φ (Ψ z) = z) ∧
      ContDiffOn ℝ ∞ Ψ (ball (Φ x₀) δS) ∧
      Ψ (Φ x₀) = x₀ := by
  have hΦ_strict : HasStrictFDerivAt Φ (Φ' : E →L[ℝ] E) x₀ := by
    have hS := (hΦ_smooth.contDiffAt (x := x₀)).hasStrictFDerivAt (n := ∞) (by simp)
    rw [hΦ_fderiv.fderiv] at hS
    exact hS
  let homeo := hΦ_strict.toOpenPartialHomeomorph Φ
  let Ψ : E → E := homeo.symm
  have hPsi_eq : Ψ = hΦ_strict.localInverse Φ Φ' x₀ := rfl
  have hLeft := hΦ_strict.eventually_left_inverse
  have hRight := hΦ_strict.eventually_right_inverse
  rcases Metric.mem_nhds_iff.mp hLeft with ⟨δL, hδL_pos, hδL_ball⟩
  rcases Metric.mem_nhds_iff.mp hRight with ⟨δR, hδR_pos, hδR_ball⟩
  have hFderiv_cont : ContinuousAt (fun x =>
      ContinuousLinearMap.id ℝ E - (Φ'.symm : E →L[ℝ] E).comp (fderiv ℝ Φ x)) x₀ := by
    have hcd : Continuous (fderiv ℝ Φ) := hΦ_smooth.continuous_fderiv (by simp)
    have hComp : Continuous (fun L : E →L[ℝ] E => (Φ'.symm : E →L[ℝ] E).comp L) :=
      (ContinuousLinearMap.compL ℝ E E E (Φ'.symm : E →L[ℝ] E)).continuous
    exact (continuous_const.sub (hComp.comp hcd)).continuousAt
  have hId_sub_zero :
      ContinuousLinearMap.id ℝ E - (Φ'.symm : E →L[ℝ] E).comp (fderiv ℝ Φ x₀) = 0 := by
    ext v
    simp [hΦ_fderiv.fderiv]
  have hSmall_deriv : {x : E |
      ‖ContinuousLinearMap.id ℝ E - (Φ'.symm : E →L[ℝ] E).comp (fderiv ℝ Φ x)‖ < 1} ∈ 𝓝 x₀ := by
    have hBall : ball (ContinuousLinearMap.id ℝ E - (Φ'.symm : E →L[ℝ] E).comp (fderiv ℝ Φ x₀)) 1 ∈
        𝓝 (ContinuousLinearMap.id ℝ E - (Φ'.symm : E →L[ℝ] E).comp (fderiv ℝ Φ x₀)) :=
      ball_mem_nhds _ zero_lt_one
    refine Filter.mem_of_superset (hFderiv_cont.preimage_mem_nhds hBall) ?_
    intro x hx
    rw [mem_setOf_eq]
    rw [mem_preimage, mem_ball, dist_eq_norm, hId_sub_zero, sub_zero] at hx
    exact hx
  rcases Metric.mem_nhds_iff.mp hSmall_deriv with ⟨δ_inv, hδ_inv_pos, hδ_inv_ball⟩
  have hTarget_mem : Φ x₀ ∈ homeo.target := hΦ_strict.image_mem_toOpenPartialHomeomorph_target
  have hTarget_nhds : homeo.target ∈ 𝓝 (Φ x₀) := homeo.open_target.mem_nhds hTarget_mem
  have hPsi_cont0 : ContinuousAt Ψ (Φ x₀) :=
    (homeo.continuousOn_symm (Φ x₀) hTarget_mem).continuousAt hTarget_nhds
  have hPsi0 : Ψ (Φ x₀) = x₀ := hΦ_strict.localInverse_apply_image
  have hPsi_pre : Ψ ⁻¹' ball x₀ δ_inv ∈ 𝓝 (Φ x₀) :=
    hPsi_cont0.preimage_mem_nhds (hPsi0.symm ▸ ball_mem_nhds x₀ hδ_inv_pos)
  rcases Metric.mem_nhds_iff.mp (Filter.inter_mem hTarget_nhds (Filter.inter_mem hRight hPsi_pre)) with
    ⟨δS, hδS_pos, hδS_sub⟩
  refine ⟨δL, δS, Ψ, hδL_pos, hδS_pos, ?_, ?_, ?_, hPsi0⟩
  · exact fun x hx => hδL_ball hx
  · exact fun z hz => (hδS_sub hz).2.1
  · intro z hz
    have hz_target : z ∈ homeo.target := (hδS_sub hz).1
    let y : E := Ψ z
    have hy_inv : y ∈ ball x₀ δ_inv := (hδS_sub hz).2.2
    have hΦy_eq : Φ y = z := (hδS_sub hz).2.1
    have hNorm_lt :
        ‖ContinuousLinearMap.id ℝ E - (Φ'.symm : E →L[ℝ] E).comp (fderiv ℝ Φ y)‖ < 1 :=
      hδ_inv_ball hy_inv
    let u_y : (E →L[ℝ] E)ˣ := Units.oneSub _ hNorm_lt
    let eq_sub : E ≃L[ℝ] E := ContinuousLinearEquiv.ofUnit u_y
    let Φ'_y : E ≃L[ℝ] E := eq_sub.trans Φ'
    have hΦ'_y_coe : (Φ'_y : E →L[ℝ] E) = fderiv ℝ Φ y := by
      ext v
      have h1 : (eq_sub : E →L[ℝ] E) = (Φ'.symm : E →L[ℝ] E).comp (fderiv ℝ Φ y) := by
        change (u_y : E →L[ℝ] E) = _
        have hu : (u_y : E →L[ℝ] E) =
            1 - (ContinuousLinearMap.id ℝ E - (Φ'.symm : E →L[ℝ] E).comp (fderiv ℝ Φ y)) := rfl
        rw [hu]
        ext w
        simp
      change Φ' (eq_sub v) = fderiv ℝ Φ y v
      rw [show eq_sub v = (eq_sub : E →L[ℝ] E) v from rfl, h1]
      simp
    have hΦ_at_y : ContDiffAt ℝ ∞ Φ y := hΦ_smooth.contDiffAt
    have hΦ_fd_y : HasFDerivAt Φ (Φ'_y : E →L[ℝ] E) y := by
      rw [hΦ'_y_coe]
      exact (hΦ_at_y.differentiableAt (by simp)).hasFDerivAt
    have hΦ_st_y : HasStrictFDerivAt Φ (Φ'_y : E →L[ℝ] E) y := by
      have hS := hΦ_at_y.hasStrictFDerivAt (n := ∞) (by simp)
      rw [hΦ_fd_y.fderiv] at hS
      exact hS
    let Ψ_y := hΦ_at_y.localInverse hΦ_fd_y (by simp)
    have hΨ_y_cd : ContDiffAt ℝ ∞ Ψ_y z := by
      simpa [hΦy_eq] using hΦ_at_y.to_localInverse hΦ_fd_y (by simp)
    have hΨ_y_left : ∀ᶠ w in 𝓝 y, Ψ_y (Φ w) = w := hΦ_st_y.eventually_left_inverse
    have hPsi_cont_z : ContinuousAt Ψ z :=
      (homeo.continuousOn_symm z hz_target).continuousAt (homeo.open_target.mem_nhds hz_target)
    have hEq_near_z : Ψ_y =ᶠ[𝓝 z] Ψ := by
      have hPull : ∀ᶠ z' in 𝓝 z, Ψ_y (Φ (Ψ z')) = Ψ z' := hPsi_cont_z.tendsto.eventually hΨ_y_left
      have hRight_z : ∀ᶠ z' in 𝓝 z, Φ (Ψ z') = z' :=
        Filter.eventually_of_mem (isOpen_ball.mem_nhds hz) fun z' hz' => (hδS_sub hz').2.1
      filter_upwards [hPull, hRight_z] with z' hp hr
      rw [← hp, hr]
    exact (hΨ_y_cd.congr_of_eventuallyEq hEq_near_z.symm).contDiffWithinAt

/-- Solution data returned by Lemma 13 (`lem:dilation-general`). -/
structure DilationSolution (G : Plane → Plane) (e : Plane) (κ : ℝ) where
  r_a : ℝ
  r_u : ℝ
  r_w : ℝ
  hr_a : 0 < r_a
  hr_u : 0 < r_u
  hr_w : 0 < r_w
  w : Plane → Plane → ℝ → Plane
  f_path : Plane × Plane → Path2
  w_path : Plane × Plane → Path2
  smooth_f : ContDiffOn ℝ ∞ f_path (ball e r_a ×ˢ ball 0 r_u)
  smooth_w_path : ContDiffOn ℝ ∞ w_path (ball e r_a ×ˢ ball 0 r_u)
  smooth_eval_one : ContDiffOn ℝ ∞ (fun p : Plane × Plane => w p.1 p.2 1) (ball e r_a ×ˢ ball 0 r_u)
  contDiff_t : ∀ a ∈ ball e r_a, ∀ u ∈ ball 0 r_u, ContDiff ℝ 2 (w a u)
  init_zero : ∀ a ∈ ball e r_a, ∀ u ∈ ball 0 r_u, w a u 0 = 0
  init_deriv : ∀ a ∈ ball e r_a, ∀ u ∈ ball 0 r_u, deriv (w a u) 0 = 0
  eq_w_path : ∀ a ∈ ball e r_a, ∀ u ∈ ball 0 r_u, ∀ t : I1Set, w a u t.1 = w_path (a, u) t
  eq_f_path : ∀ a ∈ ball e r_a, ∀ u ∈ ball 0 r_u, ∀ t : I1Set,
    deriv (deriv (w a u)) t.1 = f_path (a, u) t
  solves_ode : ∀ a ∈ ball e r_a, ∀ u ∈ ball 0 r_u, ∀ t ∈ I1Set,
    let W := fun τ => a + τ • u + w a u τ
    (κ * t) • deriv W t = G (W t) - G a + t • (κ • u - fderiv ℝ G a u)
  unique : ∀ a ∈ ball e r_a, ∀ u ∈ ball 0 r_u, ∀ wTilde : ℝ → Plane,
    ContDiff ℝ 2 wTilde → wTilde 0 = 0 → deriv wTilde 0 = 0 →
    (∀ t ∈ I1Set, ‖deriv (deriv wTilde) t‖ < r_w) →
    (∀ t ∈ I1Set,
      let WTilde := fun τ => a + τ • u + wTilde τ
      (κ * t) • deriv WTilde t = G (WTilde t) - G a + t • (κ • u - fderiv ℝ G a u)) →
    ∀ t ∈ I1Set, wTilde t = w a u t
  dilation_symm : ∀ a ∈ ball e r_a, ∀ u ∈ ball 0 r_u, ∀ l ∈ I1Set, ∀ t ∈ I1Set,
    w a (l • u) t = w a u (l * t)

private lemma smooth_quad_piece {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {Bij : C(Plane, Plane)} (hBij : ContDiff ℝ ∞ (Bij : Plane → Plane))
    (WMap W'Map : X →L[ℝ] Path2) (c₁ c₂ : Path2 →L[ℝ] ScalarPath) :
    ContDiff ℝ ∞ (fun x : X =>
      smulPathBilin (c₁ (W'Map x), smulPathBilin (c₂ (W'Map x), Bij.comp (WMap x)))) := by
  rw [contDiff_infty]
  intro n
  have hB : ContDiff ℝ n (fun x : X => Bij.comp (WMap x)) :=
    (contDiff_postcomp (g := Bij) (hBij.of_le (by exact_mod_cast le_top))).comp WMap.contDiff
  have hInner : ContDiff ℝ n (fun x : X => smulPathBilin (c₂ (W'Map x), Bij.comp (WMap x))) :=
    (isBoundedBilinearMap_smulPathBilin.contDiff (n := (n : WithTop ℕ∞))).comp
      ((c₂.comp W'Map).contDiff.prodMk hB)
  exact (isBoundedBilinearMap_smulPathBilin.contDiff (n := (n : WithTop ℕ∞))).comp
    ((c₁.comp W'Map).contDiff.prodMk hInner)

private lemma fderiv_quad_piece_zero {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {Bij : C(Plane, Plane)} (hBij : ContDiff ℝ ∞ (Bij : Plane → Plane))
    (WMap W'Map : X →L[ℝ] Path2) (c₁ c₂ : Path2 →L[ℝ] ScalarPath)
    {x₀ : X} (hx₀ : W'Map x₀ = 0) :
    HasFDerivAt (fun x : X =>
      smulPathBilin (c₁ (W'Map x), smulPathBilin (c₂ (W'Map x), Bij.comp (WMap x))))
      (0 : X →L[ℝ] Path2) x₀ := by
  have hB : ContDiff ℝ 1 (fun x : X => Bij.comp (WMap x)) :=
    (contDiff_postcomp (g := Bij) (hBij.of_le (by decide))).comp WMap.contDiff
  have hInner : ContDiff ℝ 1 (fun x : X => smulPathBilin (c₂ (W'Map x), Bij.comp (WMap x))) :=
    (isBoundedBilinearMap_smulPathBilin.contDiff (n := 1)).comp
      ((c₂.comp W'Map).contDiff.prodMk hB)
  have hInner_fd := (hInner.differentiable (by decide) x₀).hasFDerivAt
  have hPair_fd := (c₁.comp W'Map).hasFDerivAt.prodMk hInner_fd
  have hOuter := (isBoundedBilinearMap_smulPathBilin.hasFDerivAt
    (c₁ (W'Map x₀), smulPathBilin (c₂ (W'Map x₀), Bij.comp (WMap x₀)))).comp x₀ hPair_fd
  convert hOuter using 1
  ext v t : 2
  have hc1 : c₁ (W'Map x₀) = 0 := by simp [hx₀]
  have hc2 : c₂ (W'Map x₀) = 0 := by simp [hx₀]
  simp [hc1, hc2, isBoundedBilinearMap_smulPathBilin.deriv_apply]

private lemma dilation_linear_equiv {κ : ℝ} (hκ : 0 < κ) (L₀ : Plane →L[ℝ] Plane)
    (hL₀_norm : ‖L₀‖ ≤ κ) :
    ∃ L_eq : Path2 ≃L[ℝ] Path2,
      (L_eq : Path2 →L[ℝ] Path2) =
        κ • ContinuousLinearMap.id ℝ Path2 -
          Avg.comp (pathOperator (T := I1Set) (E := Plane) (F := Plane)
            (ContinuousMap.const I1Set L₀)) := by
  let constL₀ : OpPath := ContinuousMap.const I1Set L₀
  let opL₀ : Path2 →L[ℝ] Path2 := pathOperator (T := I1Set) (E := Plane) (F := Plane) constL₀
  let K : Path2 →L[ℝ] Path2 := κ⁻¹ • Avg.comp opL₀
  have hK_norm : ‖K‖ < 1 := by
    have hAvg_op : ‖Avg.comp opL₀‖ ≤ (1 / 2 : ℝ) * κ := by
      calc
        ‖Avg.comp opL₀‖ ≤ ‖Avg‖ * ‖opL₀‖ := ContinuousLinearMap.opNorm_comp_le _ _
        _ ≤ (1 / 2 : ℝ) * ‖constL₀‖ :=
            mul_le_mul Avg_norm_le (pathOperator_norm_le constL₀) (norm_nonneg opL₀) (by norm_num)
        _ ≤ (1 / 2 : ℝ) * ‖L₀‖ := by
            gcongr
            exact (ContinuousMap.norm_le _ (norm_nonneg L₀)).mpr fun _ => le_rfl
        _ ≤ (1 / 2 : ℝ) * κ := by gcongr
    have hK_le : ‖K‖ ≤ 1 / 2 := by
      apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
      intro f
      change ‖κ⁻¹ • (Avg.comp opL₀) f‖ ≤ (1 / 2) * ‖f‖
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hκ.le)]
      calc
        κ⁻¹ * ‖(Avg.comp opL₀) f‖ ≤ κ⁻¹ * (‖Avg.comp opL₀‖ * ‖f‖) :=
          mul_le_mul_of_nonneg_left ((Avg.comp opL₀).le_opNorm f) (inv_nonneg.mpr hκ.le)
        _ ≤ κ⁻¹ * (((1 / 2 : ℝ) * κ) * ‖f‖) := by gcongr
        _ = (1 / 2) * ‖f‖ := by field_simp [hκ.ne']
    linarith
  let unit1K : (Path2 →L[ℝ] Path2)ˣ := Units.oneSub K hK_norm
  let L_sub : Path2 ≃L[ℝ] Path2 := ContinuousLinearEquiv.ofUnit unit1K
  refine ⟨
    { toFun := fun f => κ • L_sub f
      invFun := fun f => κ⁻¹ • L_sub.symm f
      map_add' := fun f g => by simp [smul_add]
      map_smul' := fun c f => by simp [smul_comm κ c]
      left_inv := fun f => by simp [smul_smul, hκ.ne']
      right_inv := fun f => by simp [smul_smul, hκ.ne']
      continuous_toFun := continuous_const.smul L_sub.continuous
      continuous_invFun := continuous_const.smul L_sub.symm.continuous }, ?_⟩
  ext f t : 2
  have hunit : (unit1K : Path2 →L[ℝ] Path2) f = f - K f := by
    change (1 - K) f = f - K f
    simp
  have hLsub_coe : L_sub f = (unit1K : Path2 →L[ℝ] Path2) f := rfl
  change (κ • L_sub f) t = (κ • f - Avg (opL₀ f)) t
  rw [hLsub_coe, hunit]
  simp only [ContinuousMap.sub_apply, ContinuousMap.smul_apply, smul_sub, K,
    ContinuousLinearMap.smul_apply, ContinuousLinearMap.comp_apply]
  rw [smul_smul, mul_inv_cancel₀ hκ.ne', one_smul]

private lemma fderiv_eval_piece {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {A : X → OpPath} {pF : X →L[ℝ] Path2} {x₀ : X}
    (hA_cont : ContinuousAt A x₀) (hp0 : pF x₀ = 0) (opL₀ : Path2 →L[ℝ] Path2)
    (hOp : ∀ v, evalPathBilin (A x₀, pF v) = opL₀ (pF v)) :
    HasFDerivAt (fun x : X => evalPathBilin (A x, pF x)) (opL₀.comp pF) x₀ := by
  rw [hasFDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro c hc
  have hBall : {x : X | ‖A x - A x₀‖ * ‖pF‖ ≤ c} ∈ 𝓝 x₀ := by
    by_cases hpf : ‖pF‖ = 0
    · filter_upwards with x; simp [hpf, hc.le]
    · have hp_pos : 0 < ‖pF‖ := lt_of_le_of_ne (norm_nonneg pF) (Ne.symm hpf)
      have hT : Tendsto (fun x => dist (A x) (A x₀)) (𝓝 x₀) (𝓝 0) :=
        tendsto_iff_dist_tendsto_zero.mp hA_cont
      filter_upwards [hT (Iio_mem_nhds (div_pos hc hp_pos))] with x hx
      have hx' : ‖A x - A x₀‖ < c / ‖pF‖ := by
        change dist (A x) (A x₀) < c / ‖pF‖ at hx
        exact (dist_eq_norm (A x) (A x₀)) ▸ hx
      calc
        ‖A x - A x₀‖ * ‖pF‖ ≤ (c / ‖pF‖) * ‖pF‖ :=
          mul_le_mul_of_nonneg_right hx'.le (norm_nonneg pF)
        _ = c := div_mul_cancel₀ _ hpf
  filter_upwards [hBall] with x hx
  have hSub : evalPathBilin (A x, pF x) - evalPathBilin (A x₀, pF x₀) - (opL₀.comp pF) (x - x₀) =
      evalPathBilin (A x - A x₀, pF x) := by
    ext t : 1
    have hpx : pF (x - x₀) = pF x := by simp [map_sub, hp0]
    have ht := congrArg (fun p : Path2 => p t) (hOp x)
    simp only [evalPathBilin_apply] at ht
    simp only [ContinuousMap.sub_apply, evalPathBilin_apply, ContinuousLinearMap.comp_apply,
      hp0, ContinuousMap.zero_apply, ContinuousLinearMap.map_zero, sub_zero, hpx]
    rw [← ht]
    simp
  rw [hSub]
  have hBound : ‖evalPathBilin (A x - A x₀, pF x)‖ ≤ ‖A x - A x₀‖ * ‖pF x‖ := by
    refine (ContinuousMap.norm_le (evalPathBilin (A x - A x₀, pF x))
      (mul_nonneg (norm_nonneg (A x - A x₀)) (norm_nonneg (pF x)))).mpr fun t => ?_
    exact (((A x - A x₀) t).le_opNorm (pF x t)).trans
      (mul_le_mul (ContinuousMap.norm_coe_le_norm (A x - A x₀) t)
        (ContinuousMap.norm_coe_le_norm (pF x) t) (norm_nonneg (pF x t))
        (norm_nonneg (A x - A x₀)))
  have hPfx : ‖pF x‖ = ‖pF (x - x₀)‖ := by simp [map_sub, hp0]
  calc
    ‖evalPathBilin (A x - A x₀, pF x)‖ ≤ ‖A x - A x₀‖ * ‖pF x‖ := hBound
    _ = ‖A x - A x₀‖ * ‖pF (x - x₀)‖ := by rw [hPfx]
    _ ≤ ‖A x - A x₀‖ * (‖pF‖ * ‖x - x₀‖) :=
      mul_le_mul_of_nonneg_left (pF.le_opNorm (x - x₀)) (norm_nonneg (A x - A x₀))
    _ = (‖A x - A x₀‖ * ‖pF‖) * ‖x - x₀‖ := by ring
    _ ≤ c * ‖x - x₀‖ := mul_le_mul_of_nonneg_right hx (norm_nonneg (x - x₀))

set_option maxHeartbeats 800000 in
/-- Diagonalized case of Lemma 13, where `DG(e)(x₁, x₂) = (κ x₁, 0)`. -/
lemma lemma13_dilation_diagonal {G : Plane → Plane} {e : Plane} {κ : ℝ}
    (hκ : 0 < κ) {U_G : Set Plane} (hU_G : U_G ∈ 𝓝 e) (hG : ContDiffOn ℝ ∞ G U_G)
    (hDG_diag : fderiv ℝ G e = ContinuousLinearMap.prod (κ • ContinuousLinearMap.fst ℝ ℝ ℝ) 0) :
    Nonempty (DilationSolution G e κ) := by
  obtain ⟨r₀, Gtilde, hr₀, hGtilde, hGtilde_eq⟩ := smooth_cutoff_near hU_G hG
  have hDG_cd : ContDiff ℝ ∞ (fderiv ℝ Gtilde) :=
    hGtilde.fderiv_right (m := ∞) (by simp)
  have hD2G_cd : ContDiff ℝ ∞ (fderiv ℝ (fderiv ℝ Gtilde)) :=
    hDG_cd.fderiv_right (m := ∞) (by simp)
  have hBij_cd : ∀ v w : Plane, ContDiff ℝ ∞ (fun x => fderiv ℝ (fderiv ℝ Gtilde) x v w) :=
    fun v w => (hD2G_cd.clm_apply contDiff_const).clm_apply contDiff_const
  let e₁ : Plane := (1, 0)
  let e₂ : Plane := (0, 1)
  let B₁₁ : C(Plane, Plane) := ⟨fun x => fderiv ℝ (fderiv ℝ Gtilde) x e₁ e₁, (hBij_cd e₁ e₁).continuous⟩
  let B₁₂ : C(Plane, Plane) := ⟨fun x => fderiv ℝ (fderiv ℝ Gtilde) x e₁ e₂, (hBij_cd e₁ e₂).continuous⟩
  let B₂₁ : C(Plane, Plane) := ⟨fun x => fderiv ℝ (fderiv ℝ Gtilde) x e₂ e₁, (hBij_cd e₂ e₁).continuous⟩
  let B₂₂ : C(Plane, Plane) := ⟨fun x => fderiv ℝ (fderiv ℝ Gtilde) x e₂ e₂, (hBij_cd e₂ e₂).continuous⟩
  let A : C(Plane, Plane →L[ℝ] Plane) := ⟨fderiv ℝ Gtilde, hDG_cd.continuous⟩
  let pParam : ((Plane × Plane) × Path2) →L[ℝ] (Plane × Plane) :=
    ContinuousLinearMap.fst ℝ (Plane × Plane) Path2
  let pA : ((Plane × Plane) × Path2) →L[ℝ] Plane :=
    (ContinuousLinearMap.fst ℝ Plane Plane).comp pParam
  let pU : ((Plane × Plane) × Path2) →L[ℝ] Plane :=
    (ContinuousLinearMap.snd ℝ Plane Plane).comp pParam
  let pF : ((Plane × Plane) × Path2) →L[ℝ] Path2 :=
    ContinuousLinearMap.snd ℝ (Plane × Plane) Path2
  let WMap : ((Plane × Plane) × Path2) →L[ℝ] Path2 :=
    constPathCLM.comp pA + linPathCLM.comp pU + I2.comp pF
  let W'Map : ((Plane × Plane) × Path2) →L[ℝ] Path2 :=
    constPathCLM.comp pU + I1.comp pF
  let q₁₁ : ((Plane × Plane) × Path2) → Path2 := fun x =>
    smulPathBilin (coord1Path (W'Map x), smulPathBilin (coord1Path (W'Map x), B₁₁.comp (WMap x)))
  let q₁₂ : ((Plane × Plane) × Path2) → Path2 := fun x =>
    smulPathBilin (coord1Path (W'Map x), smulPathBilin (coord2Path (W'Map x), B₁₂.comp (WMap x)))
  let q₂₁ : ((Plane × Plane) × Path2) → Path2 := fun x =>
    smulPathBilin (coord2Path (W'Map x), smulPathBilin (coord1Path (W'Map x), B₂₁.comp (WMap x)))
  let q₂₂ : ((Plane × Plane) × Path2) → Path2 := fun x =>
    smulPathBilin (coord2Path (W'Map x), smulPathBilin (coord2Path (W'Map x), B₂₂.comp (WMap x)))
  let term1 : ((Plane × Plane) × Path2) → Path2 := fun x => q₁₁ x + q₁₂ x + q₂₁ x + q₂₂ x
  let term2 : ((Plane × Plane) × Path2) → Path2 := fun x =>
    evalPathBilin (A.comp (WMap x), pF x)
  let calG : ((Plane × Plane) × Path2) → Path2 := fun x =>
    κ • pF x - Avg (term1 x + term2 x)
  let Φ : ((Plane × Plane) × Path2) → ((Plane × Plane) × Path2) := fun x => (x.1, calG x)
  have hTerm1_eval : ∀ x t, (term1 x) t =
      fderiv ℝ (fderiv ℝ Gtilde) (WMap x t) (W'Map x t) (W'Map x t) := by
    intro x t
    let L := fderiv ℝ (fderiv ℝ Gtilde) (WMap x t)
    let w := W'Map x t
    have hw : w = w.1 • e₁ + w.2 • e₂ := by ext <;> simp [e₁, e₂, w]
    change w.1 • (w.1 • L e₁ e₁) + w.1 • (w.2 • L e₁ e₂) +
        w.2 • (w.1 • L e₂ e₁) + w.2 • (w.2 • L e₂ e₂) = L w w
    rw [hw]
    simp only [map_add, map_smul, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply]
    ext <;> simp [smul_eq_mul] <;> ring
  have hB₁₁_cd : ContDiff ℝ ∞ q₁₁ := smooth_quad_piece (hBij_cd e₁ e₁) WMap W'Map coord1Path coord1Path
  have hB₁₂_cd : ContDiff ℝ ∞ q₁₂ := smooth_quad_piece (hBij_cd e₁ e₂) WMap W'Map coord1Path coord2Path
  have hB₂₁_cd : ContDiff ℝ ∞ q₂₁ := smooth_quad_piece (hBij_cd e₂ e₁) WMap W'Map coord2Path coord1Path
  have hB₂₂_cd : ContDiff ℝ ∞ q₂₂ := smooth_quad_piece (hBij_cd e₂ e₂) WMap W'Map coord2Path coord2Path
  have hTerm1_smooth : ContDiff ℝ ∞ term1 :=
    ((hB₁₁_cd.add hB₁₂_cd).add hB₂₁_cd).add hB₂₂_cd
  have hAcomp_smooth : ContDiff ℝ ∞ (fun x => A.comp (WMap x)) := by
    rw [contDiff_infty]
    intro n
    exact (contDiff_postcomp (g := A) (hDG_cd.of_le (by exact_mod_cast le_top))).comp WMap.contDiff
  have hTerm2_smooth : ContDiff ℝ ∞ term2 := by
    rw [contDiff_infty]
    intro n
    exact (isBoundedBilinearMap_evalPathBilin.contDiff (n := (n : WithTop ℕ∞))).comp
      ((hAcomp_smooth.of_le (by exact_mod_cast le_top)).prodMk pF.contDiff)
  have hCalG_smooth : ContDiff ℝ ∞ calG :=
    (pF.contDiff.const_smul κ).sub (Avg.contDiff.comp (hTerm1_smooth.add hTerm2_smooth))
  have hΦ_smooth : ContDiff ℝ ∞ Φ :=
    pParam.contDiff.prodMk hCalG_smooth
  let x₀ : (Plane × Plane) × Path2 := ((e, 0), 0)
  have hx₀_W : WMap x₀ = constPathCLM e := by
    ext t : 1
    simp [WMap, pA, pU, pF, pParam, x₀]
  have hx₀_W' : W'Map x₀ = 0 := by
    ext t : 1
    simp [W'Map, pU, pF, pParam, x₀]
  have hΦ_x₀ : Φ x₀ = x₀ := by
    simp only [Φ, calG]
    have ht1 : term1 x₀ = 0 := by
      ext t : 1
      rw [hTerm1_eval x₀ t]
      simp [hx₀_W']
    have ht2 : term2 x₀ = 0 := by
      ext t : 1
      change (A.comp (WMap x₀)) t (pF x₀ t) = 0
      have hp0 : pF x₀ = 0 := rfl
      simp [hp0]
    have hp0 : pF x₀ = 0 := rfl
    simp [hp0, ht1, ht2]
    rfl
  have hA_eq_G : fderiv ℝ Gtilde e = fderiv ℝ G e :=
    (Filter.EventuallyEq.fderiv_eq (by
      filter_upwards [isOpen_ball.mem_nhds (mem_ball_self hr₀)] with y hy
      exact hGtilde_eq hy))
  let L₀ : Plane →L[ℝ] Plane := fderiv ℝ G e
  have hL₀_norm : ‖L₀‖ ≤ κ := by
    apply ContinuousLinearMap.opNorm_le_bound _ hκ.le
    intro v
    have hv : L₀ v = (κ * v.1, (0 : ℝ)) := by simp [L₀, hDG_diag]
    rw [hv, Prod.norm_def, Real.norm_eq_abs, norm_zero, max_eq_left (abs_nonneg _),
      abs_mul, abs_of_pos hκ]
    exact mul_le_mul_of_nonneg_left (le_max_left |v.1| |v.2|) hκ.le
  let constL₀ : OpPath := ContinuousMap.const I1Set L₀
  let opL₀ : Path2 →L[ℝ] Path2 := pathOperator (T := I1Set) (E := Plane) (F := Plane) constL₀
  obtain ⟨L_eq, hL_eq_coe⟩ := dilation_linear_equiv hκ L₀ hL₀_norm
  have hTerm1_fderiv : HasFDerivAt term1 (0 : ((Plane × Plane) × Path2) →L[ℝ] Path2) x₀ := by
    have h1 := fderiv_quad_piece_zero (Bij := B₁₁) (hBij_cd e₁ e₁) WMap W'Map coord1Path coord1Path hx₀_W'
    have h2 := fderiv_quad_piece_zero (Bij := B₁₂) (hBij_cd e₁ e₂) WMap W'Map coord1Path coord2Path hx₀_W'
    have h3 := fderiv_quad_piece_zero (Bij := B₂₁) (hBij_cd e₂ e₁) WMap W'Map coord2Path coord1Path hx₀_W'
    have h4 := fderiv_quad_piece_zero (Bij := B₂₂) (hBij_cd e₂ e₂) WMap W'Map coord2Path coord2Path hx₀_W'
    refine (((h1.add h2).add h3).add h4).congr_fderiv ?_
    simp
  have hTerm2_fderiv : HasFDerivAt term2 (opL₀.comp pF) x₀ := by
    have hA_cont : ContinuousAt (fun x => A.comp (WMap x)) x₀ :=
      (hAcomp_smooth.continuous).continuousAt
    have hAcomp0 : A.comp (WMap x₀) = constL₀ := by
      ext τ : 1
      change fderiv ℝ Gtilde (WMap x₀ τ) = L₀
      rw [hx₀_W, constPathCLM_apply]
      exact hA_eq_G
    exact fderiv_eval_piece hA_cont rfl opL₀ (fun v => by ext t : 1; rw [hAcomp0]; rfl)
  have hCalG_fderiv : HasFDerivAt calG ((L_eq : Path2 →L[ℝ] Path2).comp pF) x₀ := by
    have hAvg := Avg.hasFDerivAt.comp x₀ (hTerm1_fderiv.add hTerm2_fderiv)
    have hSub := (pF.hasFDerivAt.const_smul κ).sub hAvg
    refine hSub.congr_fderiv ?_
    apply ContinuousLinearMap.ext
    intro v
    rw [ContinuousLinearMap.comp_apply, hL_eq_coe]
    simp [opL₀, constL₀]
  let Φ' : ((Plane × Plane) × Path2) ≃L[ℝ] ((Plane × Plane) × Path2) :=
    ContinuousLinearEquiv.prodCongr (ContinuousLinearEquiv.refl ℝ (Plane × Plane)) L_eq
  have hΦ_fderiv : HasFDerivAt Φ (Φ' : _ →L[ℝ] _) x₀ := by
    refine (pParam.hasFDerivAt.prodMk hCalG_fderiv).congr_fderiv ?_
    apply ContinuousLinearMap.ext
    intro v
    rfl
  obtain ⟨δL, δS, Ψ, hδL_pos, hδS_pos, hΨ_left_ball, hΨ_right_ball, hΨ_cd_on, hΨ0⟩ :=
    localInverse_contDiffOn_of_contDiff hΦ_smooth hΦ_fderiv
  rw [hΦ_x₀] at hΨ_right_ball hΨ_cd_on hΨ0
  let r_w := min (δL / 2) (r₀ / 4)
  have hr_w : 0 < r_w := lt_min (by positivity) (by positivity)
  have hΨ_cont : ContinuousAt Ψ x₀ :=
    (hΨ_cd_on x₀ (mem_ball_self hδS_pos)).continuousWithinAt.continuousAt
      (isOpen_ball.mem_nhds (mem_ball_self hδS_pos))
  rcases Metric.mem_nhds_iff.mp
      (hΨ_cont.preimage_mem_nhds
        (by rw [hΨ0]; exact ball_mem_nhds x₀ (lt_min (half_pos hδL_pos) hr_w))) with
    ⟨δC, hδC_pos, hδC_ball⟩
  let r := min (min δL δS) (min δC (r₀ / 4))
  have hr : 0 < r := lt_min (lt_min hδL_pos hδS_pos) (lt_min hδC_pos (by positivity))
  let fSol : Plane × Plane → Path2 := fun p => (Ψ (p, 0)).2
  let wSol : Plane → Plane → ℝ → Plane := fun a u t => w2Ext (fSol (a, u)) t
  have hr_lt_S : r ≤ δS := (min_le_left _ _).trans (min_le_right _ _)
  have hr_lt_C : r ≤ δC := (min_le_right _ _).trans (min_le_left _ _)
  have hr_lt_r0 : r ≤ r₀ / 4 := (min_le_right _ _).trans (min_le_right _ _)
  have hDist_param : ∀ a ∈ ball e r, ∀ u ∈ ball 0 r, ∀ δ : ℝ, r ≤ δ →
      dist ((a, u), (0 : Path2)) x₀ < δ := by
    intro a ha u hu δ hrδ
    change max (max (dist a e) (dist u 0)) (dist (0 : Path2) 0) < δ
    rw [dist_self]
    exact max_lt
      (max_lt (lt_of_lt_of_le (mem_ball.mp ha) hrδ) (lt_of_lt_of_le (mem_ball.mp hu) hrδ))
      (lt_of_lt_of_le hr hrδ)
  have hΨ_right_eq : ∀ a ∈ ball e r, ∀ u ∈ ball 0 r,
      Φ ((a, u), fSol (a, u)) = ((a, u), 0) := by
    intro a ha u hu
    have hInv := hΨ_right_ball _ (hDist_param a ha u hu δS hr_lt_S)
    have hFst : (Ψ ((a, u), (0 : Path2))).1 = (a, u) := congrArg Prod.fst hInv
    have hEqPsi : Ψ ((a, u), (0 : Path2)) = ((a, u), fSol (a, u)) := by
      ext <;> simp [fSol, hFst]
    rw [← hEqPsi]
    exact hInv
  have hCalG_sol : ∀ a ∈ ball e r, ∀ u ∈ ball 0 r,
      calG ((a, u), fSol (a, u)) = 0 := fun a ha u hu =>
    congrArg Prod.snd (hΨ_right_eq a ha u hu)
  have hf_norm : ∀ a ∈ ball e r, ∀ u ∈ ball 0 r, ‖fSol (a, u)‖ < r_w := by
    intro a ha u hu
    have hB : Ψ ((a, u), (0 : Path2)) ∈ ball x₀ (min (δL / 2) r_w) :=
      hδC_ball (hDist_param a ha u hu δC hr_lt_C)
    rw [mem_ball, Prod.dist_eq, dist_zero_right] at hB
    exact lt_of_lt_of_le (lt_of_le_of_lt (le_max_right _ _) hB) (min_le_right _ _)
  have hW_ball : ∀ a ∈ ball e r, ∀ u ∈ ball 0 r, ∀ f : Path2, ‖f‖ < r_w →
      ∀ t ∈ I1Set, a + t • u + w2Ext f t ∈ ball e r₀ := by
    intro a ha u hu f hf t ht
    rw [mem_ball, dist_eq_norm]
    have hsub : (a + t • u + w2Ext f t) - e = (a - e) + t • u + w2Ext f t := by abel
    rw [hsub]
    have h1 : ‖a - e‖ < r := mem_ball_iff_norm.mp ha
    have h2 : ‖t • u‖ < r := by
      rw [norm_smul, Real.norm_eq_abs]
      have ht1 : |t| ≤ 1 := abs_le.mpr ht
      have hu1 : ‖u‖ < r := by simpa [dist_zero_right] using mem_ball.mp hu
      nlinarith [norm_nonneg u]
    have h3 : ‖w2Ext f t‖ < r₀ / 4 :=
      lt_of_le_of_lt (norm_w2Ext_le f ht) (lt_of_lt_of_le hf (min_le_right _ _))
    have hSum : r + r + r₀ / 4 ≤ r₀ / 4 + r₀ / 4 + r₀ / 4 :=
      add_le_add (add_le_add hr_lt_r0 hr_lt_r0) le_rfl
    have hQuarter : r₀ / 4 + r₀ / 4 + r₀ / 4 < r₀ := by linarith
    have h12 : ‖(a - e) + t • u‖ ≤ ‖a - e‖ + ‖t • u‖ := norm_add_le (a - e) (t • u)
    calc
      ‖(a - e) + t • u + w2Ext f t‖ ≤ ‖(a - e) + t • u‖ + ‖w2Ext f t‖ :=
        norm_add_le ((a - e) + t • u) (w2Ext f t)
      _ ≤ (‖a - e‖ + ‖t • u‖) + ‖w2Ext f t‖ := add_le_add h12 le_rfl
      _ < r + r + r₀ / 4 := add_lt_add (add_lt_add h1 h2) h3
      _ ≤ r₀ / 4 + r₀ / 4 + r₀ / 4 := hSum
      _ < r₀ := hQuarter
  have hf_unique : ∀ a ∈ ball e r, ∀ u ∈ ball 0 r, ∀ f : Path2,
      ‖f‖ < r_w → calG ((a, u), f) = 0 → f = fSol (a, u) := by
    intro a ha u hu f hf hcal
    have hDist : dist ((a, u), f) x₀ < δL := by
      change max (max (dist a e) (dist u 0)) (dist f 0) < δL
      have hr_lt_L : r ≤ δL := (min_le_left _ _).trans (min_le_left _ _)
      have hp : max (dist a e) (dist u 0) < δL :=
        max_lt (lt_of_lt_of_le (mem_ball.mp ha) hr_lt_L)
          (lt_of_lt_of_le (mem_ball.mp hu) hr_lt_L)
      have hfL : dist f 0 < δL := by
        rw [dist_zero_right]
        exact lt_of_lt_of_le hf ((min_le_left _ _).trans (by linarith))
      exact max_lt hp hfL
    have hLeft := hΨ_left_ball _ hDist
    have hPhi : Φ ((a, u), f) = ((a, u), 0) := by
      ext <;> simp [Φ, hcal]
    rw [hPhi] at hLeft
    exact congrArg Prod.snd hLeft.symm
  have hCalG_zero_iff : ∀ a ∈ ball e r, ∀ u ∈ ball 0 r, ∀ f : Path2, ‖f‖ < r_w →
      (calG ((a, u), f) = 0 ↔
        ∀ t ∈ I1Set,
          let W := fun τ => a + τ • u + w2Ext f τ
          (κ * t) • deriv W t = G (W t) - G a + t • (κ • u - fderiv ℝ G a u)) := by
    intro a ha u hu f hf
    have hG_W : ∀ τ ∈ I1Set, Gtilde (a + τ • u + w2Ext f τ) = G (a + τ • u + w2Ext f τ) :=
      fun τ hτ => hGtilde_eq (hW_ball a ha u hu f hf τ hτ)
    have hG_a : Gtilde a = G a :=
      hGtilde_eq (mem_ball.mp ha |>.trans_le (hr_lt_r0.trans (by linarith)))
    have hDG_a : fderiv ℝ Gtilde a = fderiv ℝ G a :=
      Filter.EventuallyEq.fderiv_eq (by
        have ha_mem : a ∈ ball e r₀ := mem_ball.mp ha |>.trans_le (hr_lt_r0.trans (by linarith))
        filter_upwards [isOpen_ball.mem_nhds ha_mem] with y hy
        exact hGtilde_eq hy)
    have hIff := dilation_ode_iff_second_deriv hκ.ne' a u (hGtilde.of_le (by decide)) f
    have hIff_G :
        (∀ t ∈ I1Set,
          let W := fun τ => a + τ • u + w2Ext f τ
          (κ * t) • deriv W t = Gtilde (W t) - Gtilde a + t • (κ • u - fderiv ℝ Gtilde a u)) ↔
        (∀ t ∈ I1Set,
          let W := fun τ => a + τ • u + w2Ext f τ
          (κ * t) • deriv W t = G (W t) - G a + t • (κ • u - fderiv ℝ G a u)) := by
      constructor <;> intro H t ht
      · have Ht := H t ht
        dsimp only at Ht ⊢
        rw [hG_W t ht, hG_a, hDG_a] at Ht
        exact Ht
      · have Ht := H t ht
        dsimp only at Ht ⊢
        rw [hG_W t ht, hG_a, hDG_a]
        exact Ht
    rw [← hIff_G, hIff]
    constructor
    · intro hcal t
      have ht0 : calG ((a, u), f) t = 0 := by rw [hcal]; rfl
      have hSub : κ • f t = Avg (term1 ((a, u), f) + term2 ((a, u), f)) t :=
        sub_eq_zero.mp ht0
      rw [hSub, Avg_apply]
      apply intervalIntegral.integral_congr
      intro θ hθ
      have hθ_mem : θ ∈ Icc (0 : ℝ) 1 := by simpa [uIcc_of_le zero_le_one] using hθ
      have hmul : (mulClamp θ t).1 = θ * t.1 := by simp [mulClamp, clamp01_coe θ hθ_mem]
      have hW_eq : WMap ((a, u), f) (mulClamp θ t) = a + (θ * t.1) • u + w2Ext f (θ * t.1) := by
        simp [WMap, pA, pU, pF, pParam, hmul]
      have hW'_eq : W'Map ((a, u), f) (mulClamp θ t) = u + w1Ext f (θ * t.1) := by
        simp [W'Map, pU, pF, pParam, hmul]
      have hT1 := hTerm1_eval ((a, u), f) (mulClamp θ t)
      have hT2 : term2 ((a, u), f) (mulClamp θ t) =
          fderiv ℝ Gtilde (WMap ((a, u), f) (mulClamp θ t)) (f (mulClamp θ t)) := rfl
      have hClamp : mulClamp θ t = clamp1 (θ * t.1) := by
        rw [clamp1_coe _ (by
          have hm := mul_clamp01_mem_I1Set θ t
          simpa [clamp01_coe θ hθ_mem] using hm)]
        ext; exact hmul
      change θ • (term1 ((a, u), f) (mulClamp θ t) + term2 ((a, u), f) (mulClamp θ t)) = _
      rw [hT1, hT2, hW_eq, hW'_eq, hClamp]
    · intro hInt
      ext t : 1
      have hEq : κ • f t = Avg (term1 ((a, u), f) + term2 ((a, u), f)) t := by
        rw [hInt t, Avg_apply]
        apply intervalIntegral.integral_congr
        intro θ hθ
        have hθ_mem : θ ∈ Icc (0 : ℝ) 1 := by simpa [uIcc_of_le zero_le_one] using hθ
        have hmul : (mulClamp θ t).1 = θ * t.1 := by simp [mulClamp, clamp01_coe θ hθ_mem]
        have hW_eq : WMap ((a, u), f) (mulClamp θ t) = a + (θ * t.1) • u + w2Ext f (θ * t.1) := by
          simp [WMap, pA, pU, pF, pParam, hmul]
        have hW'_eq : W'Map ((a, u), f) (mulClamp θ t) = u + w1Ext f (θ * t.1) := by
          simp [W'Map, pU, pF, pParam, hmul]
        have hT1 := hTerm1_eval ((a, u), f) (mulClamp θ t)
        have hT2 : term2 ((a, u), f) (mulClamp θ t) =
            fderiv ℝ Gtilde (WMap ((a, u), f) (mulClamp θ t)) (f (mulClamp θ t)) := rfl
        have hClamp : mulClamp θ t = clamp1 (θ * t.1) := by
          rw [clamp1_coe _ (by
            have hm := mul_clamp01_mem_I1Set θ t
            simpa [clamp01_coe θ hθ_mem] using hm)]
          ext; exact hmul
        change _ = θ • (term1 ((a, u), f) (mulClamp θ t) + term2 ((a, u), f) (mulClamp θ t))
        rw [hT1, hT2, hW_eq, hW'_eq, hClamp]
      exact sub_eq_zero.mpr hEq
  let emb : Plane × Plane →L[ℝ] ((Plane × Plane) × Path2) :=
    ContinuousLinearMap.inl ℝ (Plane × Plane) Path2
  have hEmb : MapsTo emb (ball e r ×ˢ ball 0 r) (ball x₀ δS) := fun p hp =>
    hDist_param p.1 hp.1 p.2 hp.2 δS hr_lt_S
  have hf_cd : ContDiffOn ℝ ∞ fSol (ball e r ×ˢ ball 0 r) :=
    (ContinuousLinearMap.snd ℝ (Plane × Plane) Path2).contDiff.comp_contDiffOn
      (hΨ_cd_on.comp emb.contDiff.contDiffOn hEmb)
  refine ⟨⟨r, r, r_w, hr, hr, hr_w, wSol, fSol, fun p => I2 (fSol p), hf_cd,
    I2.contDiff.comp_contDiffOn hf_cd, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · have hEval := (ContinuousMap.evalCLM ℝ (⟨1, one_mem_I1Set⟩ : I1Set) :
        Path2 →L[ℝ] Plane).contDiff.comp_contDiffOn (I2.contDiff.comp_contDiffOn hf_cd)
    exact hEval.congr fun p _ => (I2_apply (fSol p) ⟨1, one_mem_I1Set⟩).symm
  · intro a _ u _; exact contDiff_w2Ext _
  · intro a _ u _; exact w2Ext_zero _
  · intro a _ u _; exact deriv_w2Ext_zero _
  · intro a _ u _ t; exact (I2_apply (fSol (a, u)) t).symm
  · intro a _ u _ t
    rw [deriv_deriv_w2Ext, clamp1_coe t.1 t.2]
  · intro a ha u hu t ht
    exact (hCalG_zero_iff a ha u hu (fSol (a, u)) (hf_norm a ha u hu)).mp
      (hCalG_sol a ha u hu) t ht
  · intro a ha u hu wTilde hwTilde_cd hwTilde0 hwTilde'0 hwTilde_norm hwTilde_ode t ht
    have hC1 : ContDiff ℝ 1 (deriv wTilde) := by
      rw [show (2 : WithTop ℕ∞) = ((1 : ℕ) : WithTop ℕ∞) + 1 by norm_num] at hwTilde_cd
      exact (contDiff_succ_iff_deriv.mp hwTilde_cd).2.2
    let fTilde : Path2 :=
      ⟨fun τ => deriv (deriv wTilde) τ.1,
        (hC1.continuous_deriv (by simp)).comp continuous_subtype_val⟩
    have hf_lt : ‖fTilde‖ < r_w := by
      obtain ⟨t0, _, ht0⟩ := (isCompact_univ : IsCompact (univ : Set I1Set)).exists_isMaxOn
        ⟨⟨0, zero_mem_I1Set⟩, mem_univ _⟩ (continuous_norm.comp fTilde.continuous).continuousOn
      have hEq : ‖fTilde‖ ≤ ‖fTilde t0‖ :=
        (ContinuousMap.norm_le _ (norm_nonneg _)).mpr fun s => ht0 (mem_univ s)
      exact lt_of_le_of_lt hEq (hwTilde_norm t0.1 t0.2)
    have h1 : ∀ τ ∈ I1Set, w1Ext fTilde τ = deriv wTilde τ := by
      intro τ hτ
      have hEqD : ∀ s ∈ uIcc (0 : ℝ) τ, HasDerivAt (deriv wTilde) (fTilde (clamp1 s)) s := by
        intro s hs
        have hs_mem : s ∈ I1Set :=
          (convex_Icc (-1 : ℝ) 1).ordConnected.uIcc_subset zero_mem_I1Set hτ hs
        rw [clamp1_coe s hs_mem]
        exact (hC1.differentiable (by simp) s).hasDerivAt
      have hInt : IntervalIntegrable (fun s => fTilde (clamp1 s)) volume 0 τ :=
        (fTilde.continuous.comp continuous_clamp1).intervalIntegrable 0 τ
      have hFT := intervalIntegral.integral_eq_sub_of_hasDerivAt hEqD hInt
      simpa [w1Ext, hwTilde'0] using hFT
    have hw_eq : ∀ τ ∈ I1Set, w2Ext fTilde τ = wTilde τ := by
      intro τ hτ
      have hEqD2 : ∀ s ∈ uIcc (0 : ℝ) τ, HasDerivAt wTilde (w1Ext fTilde s) s := by
        intro s hs
        have hs_mem : s ∈ I1Set :=
          (convex_Icc (-1 : ℝ) 1).ordConnected.uIcc_subset zero_mem_I1Set hτ hs
        rw [h1 s hs_mem]
        exact ((hwTilde_cd.of_le (m := 1) (by decide)).differentiable (by decide) s).hasDerivAt
      have hInt2 : IntervalIntegrable (w1Ext fTilde) volume 0 τ :=
        (continuous_w1Ext fTilde).intervalIntegrable 0 τ
      have hFT2 := intervalIntegral.integral_eq_sub_of_hasDerivAt hEqD2 hInt2
      simpa [w2Ext, hwTilde0] using hFT2
    have hODE_f : ∀ τ ∈ I1Set,
        let W := fun s => a + s • u + w2Ext fTilde s
        (κ * τ) • deriv W τ = G (W τ) - G a + τ • (κ • u - fderiv ℝ G a u) := by
      intro τ hτ
      have hd1 : HasDerivAt (fun r => a + r • u + w2Ext fTilde r) (u + w1Ext fTilde τ) τ := by
        simpa using (((hasDerivAt_id τ).smul_const u).const_add a).add (hasDerivAt_w2Ext fTilde τ)
      have hd2 : HasDerivAt (fun r => a + r • u + wTilde r) (u + deriv wTilde τ) τ := by
        simpa using (((hasDerivAt_id τ).smul_const u).const_add a).add
          ((hwTilde_cd.of_le (m := 1) (by decide)).differentiable (by decide) τ).hasDerivAt
      dsimp only
      rw [hw_eq τ hτ, hd1.deriv, h1 τ hτ, ← hd2.deriv]
      exact hwTilde_ode τ hτ
    have hCal0 : calG ((a, u), fTilde) = 0 :=
      (hCalG_zero_iff a ha u hu fTilde hf_lt).mpr hODE_f
    have hfeq := hf_unique a ha u hu fTilde hf_lt hCal0
    rw [← hw_eq t ht, hfeq]
  · intro a ha u hu l hl t ht
    let w_scaled : ℝ → Plane := fun τ => wSol a u (l * τ)
    have hws_cd : ContDiff ℝ 2 w_scaled :=
      (contDiff_w2Ext (fSol (a, u))).comp (contDiff_const.mul contDiff_id)
    have hws0 : w_scaled 0 = 0 := by simp [w_scaled, wSol]
    have hws_deriv : ∀ τ : ℝ, deriv w_scaled τ = l • deriv (wSol a u) (l * τ) := by
      intro τ
      have hd := (hasDerivAt_w2Ext (fSol (a, u)) (l * τ)).scomp τ
        (by simpa using (hasDerivAt_id τ).const_mul l)
      simpa [w_scaled, wSol, deriv_w2Ext, smul_comm l] using hd.deriv
    have hws'0 : deriv w_scaled 0 = 0 := by
      rw [hws_deriv 0, mul_zero]
      simp [wSol]
    have hws_d2 : ∀ τ : ℝ, deriv (deriv w_scaled) τ = (l ^ 2) • fSol (a, u) (clamp1 (l * τ)) := by
      intro τ
      have hd1 : deriv w_scaled = fun s => l • w1Ext (fSol (a, u)) (l * s) := funext fun s => by
        rw [hws_deriv s]
        dsimp [wSol]
        rw [deriv_w2Ext]
      rw [hd1]
      have hd2 := ((hasDerivAt_w1Ext (fSol (a, u)) (l * τ)).scomp τ
        (by simpa using (hasDerivAt_id τ).const_mul l)).const_smul l
      convert hd2.deriv using 1
      rw [smul_smul, pow_two]
    have hws_norm : ∀ τ ∈ I1Set, ‖deriv (deriv w_scaled) τ‖ < r_w := by
      intro τ _
      rw [hws_d2 τ, norm_smul, Real.norm_of_nonneg (sq_nonneg l)]
      have hl2 : l ^ 2 ≤ 1 := by nlinarith [hl.1, hl.2]
      calc
        l ^ 2 * ‖fSol (a, u) (clamp1 (l * τ))‖ ≤ 1 * ‖fSol (a, u)‖ :=
          mul_le_mul hl2 (ContinuousMap.norm_coe_le_norm _ _) (norm_nonneg _) zero_le_one
        _ = ‖fSol (a, u)‖ := one_mul _
        _ < r_w := hf_norm a ha u hu
    have hlu_ball : l • u ∈ ball 0 r := by
      rw [mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs]
      have hl1 : |l| ≤ 1 := abs_le.mpr hl
      have hu1 : ‖u‖ < r := by simpa [dist_zero_right] using mem_ball.mp hu
      calc
        |l| * ‖u‖ ≤ 1 * ‖u‖ := mul_le_mul_of_nonneg_right hl1 (norm_nonneg u)
        _ = ‖u‖ := one_mul _
        _ < r := hu1
    have hws_ode : ∀ τ ∈ I1Set,
        let WTilde := fun s => a + s • (l • u) + w_scaled s
        (κ * τ) • deriv WTilde τ =
          G (WTilde τ) - G a + τ • (κ • (l • u) - fderiv ℝ G a (l • u)) := by
      intro τ hτ
      have hlt_mem : l * τ ∈ I1Set := by
        have h1 := abs_le.mpr hl
        have h2 := abs_le.mpr hτ
        exact abs_le.mp (by rw [abs_mul]; nlinarith [abs_nonneg l, abs_nonneg τ])
      have hOrig := (hCalG_zero_iff a ha u hu (fSol (a, u)) (hf_norm a ha u hu)).mp
        (hCalG_sol a ha u hu) (l * τ) hlt_mem
      have hW_eq : a + τ • (l • u) + w_scaled τ = a + (l * τ) • u + wSol a u (l * τ) := by
        simp [w_scaled, wSol, smul_smul, mul_comm τ l]
      have hD_eq : deriv (fun s => a + s • (l • u) + w_scaled s) τ =
          l • deriv (fun s => a + s • u + wSol a u s) (l * τ) := by
        have hdA : HasDerivAt (fun s => a + s • (l • u) + w_scaled s)
            (l • u + deriv w_scaled τ) τ := by
          simpa using (((hasDerivAt_id τ).smul_const (l • u)).const_add a).add
            ((hws_cd.of_le (m := 1) (by decide)).differentiable (by decide) τ).hasDerivAt
        have hdB : HasDerivAt (fun s => a + s • u + wSol a u s)
            (u + deriv (wSol a u) (l * τ)) (l * τ) := by
          simpa [wSol, deriv_w2Ext] using (((hasDerivAt_id (l * τ)).smul_const u).const_add a).add
            (hasDerivAt_w2Ext (fSol (a, u)) (l * τ))
        rw [hdA.deriv, hdB.deriv, hws_deriv τ, smul_add]
      change (κ * τ) • deriv (fun s => a + s • (l • u) + w_scaled s) τ =
        G (a + τ • (l • u) + w_scaled τ) - G a + τ • (κ • (l • u) - fderiv ℝ G a (l • u))
      rw [hW_eq, hD_eq, smul_smul, show (κ * τ) * l = κ * (l * τ) by ring, hOrig]
      dsimp [wSol]
      simp only [map_smul, smul_sub, smul_smul]
      module
    have hC1 : ContDiff ℝ 1 (deriv w_scaled) := by
      rw [show (2 : WithTop ℕ∞) = ((1 : ℕ) : WithTop ℕ∞) + 1 by norm_num] at hws_cd
      exact (contDiff_succ_iff_deriv.mp hws_cd).2.2
    let f_scaled : Path2 :=
      ⟨fun τ => deriv (deriv w_scaled) τ.1,
        (hC1.continuous_deriv (by simp)).comp continuous_subtype_val⟩
    have hf_sc_norm : ‖f_scaled‖ < r_w := by
      obtain ⟨t0, _, ht0⟩ := (isCompact_univ : IsCompact (univ : Set I1Set)).exists_isMaxOn
        ⟨⟨0, zero_mem_I1Set⟩, mem_univ _⟩ (continuous_norm.comp f_scaled.continuous).continuousOn
      have hEq : ‖f_scaled‖ ≤ ‖f_scaled t0‖ :=
        (ContinuousMap.norm_le _ (norm_nonneg _)).mpr fun s => ht0 (mem_univ s)
      exact lt_of_le_of_lt hEq (hws_norm t0.1 t0.2)
    have h1_sc : ∀ τ ∈ I1Set, w1Ext f_scaled τ = deriv w_scaled τ := by
      intro τ hτ
      have hEqD : ∀ s ∈ uIcc (0 : ℝ) τ, HasDerivAt (deriv w_scaled) (f_scaled (clamp1 s)) s := by
        intro s hs
        have hs_mem : s ∈ I1Set :=
          (convex_Icc (-1 : ℝ) 1).ordConnected.uIcc_subset zero_mem_I1Set hτ hs
        rw [clamp1_coe s hs_mem]
        exact (hC1.differentiable (by simp) s).hasDerivAt
      have hFT := intervalIntegral.integral_eq_sub_of_hasDerivAt hEqD
        ((f_scaled.continuous.comp continuous_clamp1).intervalIntegrable 0 τ)
      simpa [w1Ext, hws'0] using hFT
    have hw_sc_eq : ∀ τ ∈ I1Set, w2Ext f_scaled τ = w_scaled τ := by
      intro τ hτ
      have hEqD2 : ∀ s ∈ uIcc (0 : ℝ) τ, HasDerivAt w_scaled (w1Ext f_scaled s) s := by
        intro s hs
        have hs_mem : s ∈ I1Set :=
          (convex_Icc (-1 : ℝ) 1).ordConnected.uIcc_subset zero_mem_I1Set hτ hs
        rw [h1_sc s hs_mem]
        exact ((hws_cd.of_le (m := 1) (by decide)).differentiable (by decide) s).hasDerivAt
      have hFT2 := intervalIntegral.integral_eq_sub_of_hasDerivAt hEqD2
        ((continuous_w1Ext f_scaled).intervalIntegrable 0 τ)
      simpa [w2Ext, hws0] using hFT2
    have hODE_fsc : ∀ τ ∈ I1Set,
        let W := fun s => a + s • (l • u) + w2Ext f_scaled s
        (κ * τ) • deriv W τ =
          G (W τ) - G a + τ • (κ • (l • u) - fderiv ℝ G a (l • u)) := by
      intro τ hτ
      have hd1 : HasDerivAt (fun r => a + r • (l • u) + w2Ext f_scaled r)
          (l • u + w1Ext f_scaled τ) τ := by
        simpa using (((hasDerivAt_id τ).smul_const (l • u)).const_add a).add
          (hasDerivAt_w2Ext f_scaled τ)
      have hd2 : HasDerivAt (fun r => a + r • (l • u) + w_scaled r)
          (l • u + deriv w_scaled τ) τ := by
        simpa using (((hasDerivAt_id τ).smul_const (l • u)).const_add a).add
          ((hws_cd.of_le (m := 1) (by decide)).differentiable (by decide) τ).hasDerivAt
      dsimp only
      rw [hw_sc_eq τ hτ, hd1.deriv, h1_sc τ hτ, ← hd2.deriv]
      exact hws_ode τ hτ
    have hCal0 : calG ((a, l • u), f_scaled) = 0 :=
      (hCalG_zero_iff a ha (l • u) hlu_ball f_scaled hf_sc_norm).mpr hODE_fsc
    have hfeq := hf_unique a ha (l • u) hlu_ball f_scaled hf_sc_norm hCal0
    show wSol a (l • u) t = wSol a u (l * t)
    dsimp [wSol]
    rw [← hfeq, hw_sc_eq t ht]

/-- **Lemma 13 (`lem:dilation-general`)**: Local solvability, uniqueness among small `C²`
remainders, smooth parameter dependence, and dilation symmetry for the modified dilation equation
near a stationary point with spectrum `{0, κ}` (`κ > 0`). -/
theorem lemma13_dilation_general {G : Plane → Plane} {e : Plane} {κ : ℝ}
    (hκ : 0 < κ) {U_G : Set Plane} (hU_G : U_G ∈ 𝓝 e) (hG : ContDiffOn ℝ ∞ G U_G)
    {c₀ v₀ : Plane} (hdet : c₀.1 * v₀.2 - c₀.2 * v₀.1 ≠ 0)
    (hc₀ : fderiv ℝ G e c₀ = 0) (hv₀ : fderiv ℝ G e v₀ = κ • v₀) :
    Nonempty (DilationSolution G e κ) := by
  let D : ℝ := v₀.1 * c₀.2 - v₀.2 * c₀.1
  have hD : D ≠ 0 := by
    intro h0
    apply hdet
    dsimp [D] at h0
    linarith
  let T : Plane ≃L[ℝ] Plane :=
    { toFun := fun x => x.1 • v₀ + x.2 • c₀
      invFun := fun y => ((y.1 * c₀.2 - y.2 * c₀.1) / D, (v₀.1 * y.2 - v₀.2 * y.1) / D)
      map_add' := fun x y => by
        simp only [Prod.fst_add, Prod.snd_add, add_smul]
        abel
      map_smul' := fun c x => by
        simp only [Prod.smul_fst, Prod.smul_snd, RingHom.id_apply, smul_eq_mul, smul_add, smul_smul]
      left_inv := fun x => by
        ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;>
          field_simp [hD] <;> dsimp [D] <;> ring
      right_inv := fun y => by
        ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;>
          field_simp [hD] <;> dsimp [D] <;> ring
      continuous_toFun := ((continuous_fst.smul continuous_const).add
        (continuous_snd.smul continuous_const))
      continuous_invFun := (((continuous_fst.mul continuous_const).sub
        (continuous_snd.mul continuous_const)).div_const D).prodMk
        (((continuous_const.mul continuous_snd).sub
          (continuous_const.mul continuous_fst)).div_const D) }
  let Ghat : Plane → Plane := fun x => T.symm (G (T x))
  let ehat : Plane := T.symm e
  have hTe : T ehat = e := T.apply_symm_apply e
  let U_Ghat : Set Plane := T ⁻¹' U_G
  have hU_Ghat_nhds : U_Ghat ∈ 𝓝 ehat := by
    have hTe_mem : T ehat ∈ U_G := by rw [hTe]; exact mem_of_mem_nhds hU_G
    exact T.continuous.continuousAt.preimage_mem_nhds (by rwa [hTe])
  have hGhat_cd : ContDiffOn ℝ ∞ Ghat U_Ghat :=
    (T.symm : Plane →L[ℝ] Plane).contDiff.comp_contDiffOn
      (hG.comp (T : Plane →L[ℝ] Plane).contDiff.contDiffOn (mapsTo_preimage _ _))
  have hGe_at : ContDiffAt ℝ ∞ G e := hG.contDiffAt hU_G
  have hGhat_fderiv : HasFDerivAt Ghat
      ((T.symm : Plane →L[ℝ] Plane).comp ((fderiv ℝ G e).comp (T : Plane →L[ℝ] Plane))) ehat := by
    have hGe : HasFDerivAt G (fderiv ℝ G e) (T ehat) := by
      rw [hTe]
      exact (hGe_at.differentiableAt (by simp)).hasFDerivAt
    exact (T.symm : Plane →L[ℝ] Plane).hasFDerivAt.comp ehat
      (hGe.comp ehat (T : Plane →L[ℝ] Plane).hasFDerivAt)
  have hGhat_diag :
      fderiv ℝ Ghat ehat = ContinuousLinearMap.prod (κ • ContinuousLinearMap.fst ℝ ℝ ℝ) 0 := by
    rw [hGhat_fderiv.fderiv]
    apply ContinuousLinearMap.ext
    intro x
    ext
    · change (T.symm (fderiv ℝ G e (x.1 • v₀ + x.2 • c₀))).1 = κ * x.1
      rw [map_add, map_smul, map_smul, hv₀, hc₀, smul_zero, add_zero, map_smul, map_smul]
      have hTv : T (1, 0) = v₀ := by simp [T]
      have hTSv : T.symm v₀ = (1, 0) := by rw [← hTv, T.symm_apply_apply]
      rw [hTSv]
      simp [mul_comm]
    · change (T.symm (fderiv ℝ G e (x.1 • v₀ + x.2 • c₀))).2 = 0
      rw [map_add, map_smul, map_smul, hv₀, hc₀, smul_zero, add_zero, map_smul, map_smul]
      have hTv : T (1, 0) = v₀ := by simp [T]
      have hTSv : T.symm v₀ = (1, 0) := by rw [← hTv, T.symm_apply_apply]
      rw [hTSv]
      simp
  obtain ⟨solHat⟩ := lemma13_dilation_diagonal hκ hU_Ghat_nhds hGhat_cd hGhat_diag
  rcases Metric.mem_nhds_iff.mp hU_G with ⟨R₀, hR₀_pos, hR₀_ball⟩
  let Cinv : ℝ := ‖(T.symm : Plane →L[ℝ] Plane)‖ + 1
  have hCinv_pos : 0 < Cinv := by positivity
  let r_a := min (solHat.r_a / Cinv) R₀
  let r_u := solHat.r_u / Cinv
  let r_w := solHat.r_w / Cinv
  have hr_a : 0 < r_a := lt_min (div_pos solHat.hr_a hCinv_pos) hR₀_pos
  have hr_u : 0 < r_u := div_pos solHat.hr_u hCinv_pos
  have hr_w : 0 < r_w := div_pos solHat.hr_w hCinv_pos
  have hMap_a : ∀ a ∈ ball e r_a, T.symm a ∈ ball ehat solHat.r_a := fun a ha => by
    rw [mem_ball, dist_eq_norm, show T.symm a - ehat = T.symm (a - e) from (map_sub T.symm a e).symm]
    have ha' : ‖a - e‖ < solHat.r_a / Cinv :=
      lt_of_lt_of_le (mem_ball_iff_norm.mp ha) (min_le_left _ _)
    calc
      ‖T.symm (a - e)‖ ≤ ‖(T.symm : Plane →L[ℝ] Plane)‖ * ‖a - e‖ :=
        (T.symm : Plane →L[ℝ] Plane).le_opNorm _
      _ ≤ Cinv * ‖a - e‖ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
      _ < Cinv * (solHat.r_a / Cinv) := mul_lt_mul_of_pos_left ha' hCinv_pos
      _ = solHat.r_a := mul_div_cancel₀ _ hCinv_pos.ne'
  have hG_at_a : ∀ a ∈ ball e r_a, ContDiffAt ℝ ∞ G a := fun a ha =>
    hG.contDiffAt (Filter.mem_of_superset
      (isOpen_ball.mem_nhds ((mem_ball.mp ha).trans_le (min_le_right _ _))) hR₀_ball)
  have hMap_u : ∀ u ∈ ball 0 r_u, T.symm u ∈ ball 0 solHat.r_u := fun u hu => by
    rw [mem_ball, dist_zero_right]
    calc
      ‖T.symm u‖ ≤ ‖(T.symm : Plane →L[ℝ] Plane)‖ * ‖u‖ :=
        (T.symm : Plane →L[ℝ] Plane).le_opNorm _
      _ ≤ Cinv * ‖u‖ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
      _ < Cinv * r_u := mul_lt_mul_of_pos_left
          (by simpa [dist_zero_right] using mem_ball.mp hu) hCinv_pos
      _ = solHat.r_u := mul_div_cancel₀ _ hCinv_pos.ne'
  let postT : Path2 →L[ℝ] Path2 :=
    pathOperator (T := I1Set) (E := Plane) (F := Plane)
      (ContinuousMap.const I1Set (T : Plane →L[ℝ] Plane))
  let SMap : Plane × Plane →L[ℝ] Plane × Plane :=
    ContinuousLinearMap.prodMap (T.symm : Plane →L[ℝ] Plane) (T.symm : Plane →L[ℝ] Plane)
  have hMaps : MapsTo SMap (ball e r_a ×ˢ ball 0 r_u) (ball ehat solHat.r_a ×ˢ ball 0 solHat.r_u) :=
    fun p hp => ⟨hMap_a p.1 hp.1, hMap_u p.2 hp.2⟩
  refine ⟨⟨r_a, r_u, r_w, hr_a, hr_u, hr_w,
    fun a u t => T (solHat.w (T.symm a) (T.symm u) t),
    fun p => postT (solHat.f_path (SMap p)),
    fun p => postT (solHat.w_path (SMap p)),
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · exact postT.contDiff.comp_contDiffOn (solHat.smooth_f.comp SMap.contDiff.contDiffOn hMaps)
  · exact postT.contDiff.comp_contDiffOn (solHat.smooth_w_path.comp SMap.contDiff.contDiffOn hMaps)
  · exact (T : Plane →L[ℝ] Plane).contDiff.comp_contDiffOn
      (solHat.smooth_eval_one.comp SMap.contDiff.contDiffOn hMaps)
  · intro a ha u hu
    exact (T : Plane →L[ℝ] Plane).contDiff.comp (solHat.contDiff_t _ (hMap_a a ha) _ (hMap_u u hu))
  · intro a ha u hu
    dsimp
    rw [solHat.init_zero _ (hMap_a a ha) _ (hMap_u u hu), map_zero]
  · intro a ha u hu
    have hcd1 : ContDiff ℝ 1 (solHat.w (T.symm a) (T.symm u)) :=
      (solHat.contDiff_t _ (hMap_a a ha) _ (hMap_u u hu)).of_le (by decide)
    have hd : HasDerivAt (fun τ => T (solHat.w (T.symm a) (T.symm u) τ))
        (T (deriv (solHat.w (T.symm a) (T.symm u)) 0)) 0 :=
      (T : Plane →L[ℝ] Plane).hasFDerivAt.comp_hasDerivAt 0
        (hcd1.differentiable (by decide) 0).hasDerivAt
    rw [hd.deriv, solHat.init_deriv _ (hMap_a a ha) _ (hMap_u u hu), map_zero]
  · intro a ha u hu t
    change T (solHat.w (T.symm a) (T.symm u) t.1) = T (solHat.w_path (T.symm a, T.symm u) t)
    rw [solHat.eq_w_path _ (hMap_a a ha) _ (hMap_u u hu) t]
  · intro a ha u hu t
    have hcd := solHat.contDiff_t _ (hMap_a a ha) _ (hMap_u u hu)
    have hcd1 : ContDiff ℝ 1 (solHat.w (T.symm a) (T.symm u)) := hcd.of_le (by decide)
    have hd1 : deriv (fun τ => T (solHat.w (T.symm a) (T.symm u) τ)) =
        fun τ => T (deriv (solHat.w (T.symm a) (T.symm u)) τ) := by
      funext τ
      exact ((T : Plane →L[ℝ] Plane).hasFDerivAt.comp_hasDerivAt τ
        (hcd1.differentiable (by decide) τ).hasDerivAt).deriv
    have hC1 : ContDiff ℝ 1 (deriv (solHat.w (T.symm a) (T.symm u))) := by
      rw [show (2 : WithTop ℕ∞) = ((1 : ℕ) : WithTop ℕ∞) + 1 by norm_num] at hcd
      exact (contDiff_succ_iff_deriv.mp hcd).2.2
    have hd2 : HasDerivAt (fun τ => T (deriv (solHat.w (T.symm a) (T.symm u)) τ))
        (T (deriv (deriv (solHat.w (T.symm a) (T.symm u))) t.1)) t.1 :=
      (T : Plane →L[ℝ] Plane).hasFDerivAt.comp_hasDerivAt t.1
        ((hC1.differentiable (by decide) t.1).hasDerivAt)
    rw [hd1, hd2.deriv, solHat.eq_f_path _ (hMap_a a ha) _ (hMap_u u hu) t]
    rfl
  · -- solves_ode
    intro a ha u hu t ht
    have hSol := solHat.solves_ode _ (hMap_a a ha) _ (hMap_u u hu) t ht
    have hcd := solHat.contDiff_t _ (hMap_a a ha) _ (hMap_u u hu)
    let W := fun τ => a + τ • u + T (solHat.w (T.symm a) (T.symm u) τ)
    let What := fun τ => T.symm a + τ • T.symm u + solHat.w (T.symm a) (T.symm u) τ
    have hW_eq : W = fun τ => T (What τ) := by
      funext τ
      dsimp [W, What]
      rw [map_add, map_add, map_smul, T.apply_symm_apply, T.apply_symm_apply]
    have hWhat_cd1 : ContDiff ℝ 1 What :=
      (contDiff_const.add (contDiff_id.smul contDiff_const)).add (hcd.of_le (by decide))
    have hW_deriv : deriv W t = T (deriv What t) := by
      rw [hW_eq]
      exact ((T : Plane →L[ℝ] Plane).hasFDerivAt.comp_hasDerivAt t
        (hWhat_cd1.differentiable (by decide) t).hasDerivAt).deriv
    have hDG_hat : fderiv ℝ Ghat (T.symm a) (T.symm u) = T.symm (fderiv ℝ G a u) := by
      have hGa : HasFDerivAt G (fderiv ℝ G a) (T (T.symm a)) := by
        rw [T.apply_symm_apply]
        exact ((hG_at_a a ha).differentiableAt (by simp)).hasFDerivAt
      have hD : HasFDerivAt Ghat
          ((T.symm : Plane →L[ℝ] Plane).comp ((fderiv ℝ G a).comp (T : Plane →L[ℝ] Plane)))
          (T.symm a) :=
        (T.symm : Plane →L[ℝ] Plane).hasFDerivAt.comp (T.symm a)
          (hGa.comp (T.symm a) (T : Plane →L[ℝ] Plane).hasFDerivAt)
      rw [hD.fderiv]
      simp [T.apply_symm_apply]
    have hSol_T := congrArg T hSol
    dsimp at hSol_T
    change (κ * t) • deriv W t = G (W t) - G a + t • (κ • u - fderiv ℝ G a u)
    rw [hW_deriv, ← map_smul T (κ * t) (deriv What t), hSol_T]
    simp only [map_add, map_sub, map_smul, hDG_hat, Ghat, T.apply_symm_apply]
    rfl
  · -- unique
    intro a ha u hu wTilde hwTilde_cd hwTilde0 hwTilde'0 hwTilde_norm hwTilde_ode t ht
    let wHat : ℝ → Plane := fun τ => T.symm (wTilde τ)
    have hwHat_cd : ContDiff ℝ 2 wHat :=
      (T.symm : Plane →L[ℝ] Plane).contDiff.comp hwTilde_cd
    have hwHat0 : wHat 0 = 0 := by simp [wHat, hwTilde0]
    have hwt1 : ContDiff ℝ 1 wTilde := hwTilde_cd.of_le (by decide)
    have hwHat_d1 : ∀ τ : ℝ, deriv wHat τ = T.symm (deriv wTilde τ) := fun τ =>
      ((T.symm : Plane →L[ℝ] Plane).hasFDerivAt.comp_hasDerivAt τ
        (hwt1.differentiable (by decide) τ).hasDerivAt).deriv
    have hwHat'0 : deriv wHat 0 = 0 := by simp [hwHat_d1 0, hwTilde'0]
    have hwTilde_c1 : ContDiff ℝ 1 (deriv wTilde) := by
      rw [show (2 : WithTop ℕ∞) = ((1 : ℕ) : WithTop ℕ∞) + 1 by norm_num] at hwTilde_cd
      exact (contDiff_succ_iff_deriv.mp hwTilde_cd).2.2
    have hwHat_d2 : ∀ τ : ℝ, deriv (deriv wHat) τ = T.symm (deriv (deriv wTilde) τ) := by
      intro τ
      have hFun : deriv wHat = fun s => T.symm (deriv wTilde s) := funext hwHat_d1
      rw [hFun]
      exact ((T.symm : Plane →L[ℝ] Plane).hasFDerivAt.comp_hasDerivAt τ
        (hwTilde_c1.differentiable (by decide) τ).hasDerivAt).deriv
    have hwHat_norm : ∀ τ ∈ I1Set, ‖deriv (deriv wHat) τ‖ < solHat.r_w := fun τ hτ => by
      rw [hwHat_d2 τ]
      calc
        ‖T.symm (deriv (deriv wTilde) τ)‖
          ≤ ‖(T.symm : Plane →L[ℝ] Plane)‖ * ‖deriv (deriv wTilde) τ‖ :=
            (T.symm : Plane →L[ℝ] Plane).le_opNorm _
        _ ≤ Cinv * ‖deriv (deriv wTilde) τ‖ :=
            mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
        _ < Cinv * r_w := mul_lt_mul_of_pos_left (hwTilde_norm τ hτ) hCinv_pos
        _ = solHat.r_w := mul_div_cancel₀ _ hCinv_pos.ne'
    have hDG_hat : fderiv ℝ Ghat (T.symm a) (T.symm u) = T.symm (fderiv ℝ G a u) := by
      have hGa : HasFDerivAt G (fderiv ℝ G a) (T (T.symm a)) := by
        rw [T.apply_symm_apply]
        exact ((hG_at_a a ha).differentiableAt (by simp)).hasFDerivAt
      have hD : HasFDerivAt Ghat
          ((T.symm : Plane →L[ℝ] Plane).comp ((fderiv ℝ G a).comp (T : Plane →L[ℝ] Plane)))
          (T.symm a) :=
        (T.symm : Plane →L[ℝ] Plane).hasFDerivAt.comp (T.symm a)
          (hGa.comp (T.symm a) (T : Plane →L[ℝ] Plane).hasFDerivAt)
      rw [hD.fderiv]
      simp [T.apply_symm_apply]
    have hwHat_ode : ∀ τ ∈ I1Set,
        let WHat := fun s => T.symm a + s • T.symm u + wHat s
        (κ * τ) • deriv WHat τ =
          Ghat (WHat τ) - Ghat (T.symm a) + τ • (κ • T.symm u - fderiv ℝ Ghat (T.symm a) (T.symm u)) := by
      intro τ hτ
      have hOrig := hwTilde_ode τ hτ
      let WTilde := fun s => a + s • u + wTilde s
      let WHat := fun s => T.symm a + s • T.symm u + wHat s
      have hWHat_eq : WHat = fun s => T.symm (WTilde s) := by
        funext s
        dsimp [WHat, WTilde, wHat]
        rw [map_add, map_add, map_smul]
      have hWT1 : ContDiff ℝ 1 WTilde :=
        (contDiff_const.add (contDiff_id.smul contDiff_const)).add hwt1
      have hD : deriv WHat τ = T.symm (deriv WTilde τ) := by
        rw [hWHat_eq]
        exact ((T.symm : Plane →L[ℝ] Plane).hasFDerivAt.comp_hasDerivAt τ
          (hWT1.differentiable (by decide) τ).hasDerivAt).deriv
      have hOrig_Ts := congrArg T.symm hOrig
      dsimp at hOrig_Ts
      change (κ * τ) • deriv WHat τ =
        Ghat (WHat τ) - Ghat (T.symm a) + τ • (κ • T.symm u - fderiv ℝ Ghat (T.symm a) (T.symm u))
      rw [hD, ← map_smul T.symm (κ * τ) (deriv WTilde τ), hOrig_Ts]
      simp only [map_add, map_sub, map_smul, hDG_hat, Ghat]
      rw [show T (WHat τ) = WTilde τ by rw [congrFun hWHat_eq τ, T.apply_symm_apply],
        T.apply_symm_apply]
    have hEq := solHat.unique _ (hMap_a a ha) _ (hMap_u u hu) wHat hwHat_cd hwHat0 hwHat'0
      hwHat_norm hwHat_ode t ht
    have hT := congrArg T hEq
    simpa [wHat, T.apply_symm_apply] using hT
  · -- dilation_symm
    intro a ha u hu l hl t ht
    have hSymm := solHat.dilation_symm _ (hMap_a a ha) _ (hMap_u u hu) l hl t ht
    dsimp
    rw [map_smul, hSymm]

end

end CurrentEuler.AppendixA
