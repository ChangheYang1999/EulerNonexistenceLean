import RectangleNorms
import FactorialAnalytic
import Inset
import InsetElliptic

/-! Actual inset Sobolev norms, the previous-order cutoff bound and factorial closure. -/

open Set Filter MeasureTheory
open scoped Topology ContDiff BigOperators

namespace CriticalEuler.AnalyticClosure

open InteriorElliptic ChartElliptic RectangleAlgebra RectangleNorms TransverseRecurrence
open EulerNonexistence.Majorant EulerNonexistence.Inset EulerNonexistence.FactorialAnalytic

noncomputable section

def lowerInset (l : Plane) (σ : ℝ) : Plane := l + (σ, σ)
def upperInset (r : Plane) (σ : ℝ) : Plane := r - (σ, σ)
def slab (l r : Plane) (σ : ℝ) : Set Plane := Icc (lowerInset l σ) (upperInset r σ)

theorem slab_subset {l r : Plane} {σ : ℝ} (hσ : 0 ≤ σ) : slab l r σ ⊆ Icc l r := by
  intro p hp
  have h₁ : l.1 + σ ≤ p.1 := hp.1.1
  have h₂ : l.2 + σ ≤ p.2 := hp.1.2
  have h₃ : p.1 ≤ r.1 - σ := hp.2.1
  have h₄ : p.2 ≤ r.2 - σ := hp.2.2
  exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

private theorem slab_mono {l r : Plane} {σ τ : ℝ} (hστ : σ ≤ τ) : slab l r τ ⊆ slab l r σ := by
  intro p hp
  have h₁ : l.1 + τ ≤ p.1 := hp.1.1
  have h₂ : l.2 + τ ≤ p.2 := hp.1.2
  have h₃ : p.1 ≤ r.1 - τ := hp.2.1
  have h₄ : p.2 ≤ r.2 - τ := hp.2.2
  exact ⟨⟨(by change l.1 + σ ≤ p.1; linarith), (by change l.2 + σ ≤ p.2; linarith)⟩,
    ⟨(by change p.1 ≤ r.1 - σ; linarith), (by change p.2 ≤ r.2 - σ; linarith)⟩⟩

/-- Ordinary normal derivatives, without a factorial or spatial weight. -/
def rawNormal (n : ℕ) (u : Scalar) (p : Plane) : ℝ :=
  iteratedDeriv n (fun x => u (x,p.2)) p.1

def weightFactor (σ : ℝ) (n : ℕ) : ℝ := σ ^ n / (n.factorial : ℝ)

theorem weighted_eq (σ : ℝ) (n : ℕ) (u : Scalar) :
    normalJet σ n u = fun p => weightFactor σ n * rawNormal n u p := rfl

private theorem weightFactor_nonneg {σ : ℝ} (hσ : 0 ≤ σ) (n : ℕ) : 0 ≤ weightFactor σ n := by
  unfold weightFactor
  positivity

private theorem weighted_scale {σ s : ℝ} (hs : s ≠ 0) (n : ℕ) (u : Scalar) :
    normalJet σ n u = fun p => (σ / s) ^ n * normalJet s n u p := by
  funext p
  unfold normalJet normalWeight
  rw [div_pow]
  have hfact : 0 < (n.factorial : ℝ) := by positivity
  field_simp [pow_ne_zero n hs, hfact.ne']

private theorem rawNormal_first {n : ℕ} {u : Scalar} {p : Plane}
    (h : DifferentiableAt ℝ (rawNormal n u) p) :
    D false (rawNormal n u) p = rawNormal (n + 1) u p := by
  rw [rawNormal, iteratedDeriv_succ]
  exact (hasDerivAt_first h).deriv.symm

/-- The cutoff term is the preceding-order normal jet after one Cartesian derivative. -/
theorem next_normal_under_inset {σ s : ℝ} (hs : s ≠ 0) (k : ℕ) {u : Scalar} {p : Plane}
    (h : DifferentiableAt ℝ (rawNormal k u) p) :
    normalJet σ (k + 1) u p = (σ / ((k : ℝ) + 1) * (σ / s) ^ k) * D false (normalJet s k u) p := by
  rw [weighted_eq s, D_const_mul false]
  change _ = _ * (weightFactor s k * D false (rawNormal k u) p)
  rw [rawNormal_first h, weighted_eq σ]
  unfold weightFactor
  have hfact : 0 < (k.factorial : ℝ) := by positivity
  have hk : 0 < (k : ℝ) + 1 := by positivity
  rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ, pow_succ σ, div_pow]
  field_simp [pow_ne_zero k hs, hfact.ne', hk.ne']

/-- The actual normalized supremum of the rectangular H³ norms. The fixed factor three accounts
for the comparison of each H² first derivative with the Euclidean H³ energy. -/
def M (l r : Plane) (σ₀ : ℝ) (u v : Scalar) (n : ℕ) : ℝ :=
  sSup ((fun σ => 3 * H3 (lowerInset l σ) (upperInset r σ) (normalJet σ n u) (normalJet σ n v)) '' Ioc 0 σ₀)

private theorem M_bddAbove {l r : Plane} {σ₀ : ℝ} {u v : Scalar} {n : ℕ}
    (hu : ClassicalH3 l r (rawNormal n u)) (hv : ClassicalH3 l r (rawNormal n v)) :
    BddAbove ((fun σ => 3 * H3 (lowerInset l σ) (upperInset r σ) (normalJet σ n u) (normalJet σ n v)) '' Ioc 0 σ₀) := by
  refine ⟨3 * (weightFactor σ₀ n * H3 l r (rawNormal n u) (rawNormal n v)), ?_⟩
  rintro _ ⟨σ, hσ, rfl⟩
  have hwt : weightFactor σ n ≤ weightFactor σ₀ n := by
    unfold weightFactor
    exact div_le_div_of_nonneg_right (pow_le_pow_left₀ hσ.1.le hσ.2 n) (by positivity)
  change 3 * H3 (lowerInset l σ) (upperInset r σ) (normalJet σ n u) (normalJet σ n v) ≤ _
  rw [weighted_eq σ n u, weighted_eq σ n v, H3_const_mul, abs_of_nonneg (weightFactor_nonneg hσ.1.le n)]
  exact mul_le_mul_of_nonneg_left (mul_le_mul hwt
    (H3_mono (slab_subset hσ.1.le) hu hv) (H3_nonnegative _ _ _ _)
    (weightFactor_nonneg (hσ.1.le.trans hσ.2) n)) (by norm_num)

/-- Each localized weighted H³ norm is bounded by the actual supremum. -/
theorem le_M {l r : Plane} {σ σ₀ : ℝ} {u v : Scalar} {n : ℕ} (hσ : σ ∈ Ioc 0 σ₀)
    (hu : ClassicalH3 l r (rawNormal n u)) (hv : ClassicalH3 l r (rawNormal n v)) :
    3 * H3 (lowerInset l σ) (upperInset r σ) (normalJet σ n u) (normalJet σ n v) ≤ M l r σ₀ u v n :=
  le_csSup (M_bddAbove hu hv) (mem_image_of_mem _ hσ)

theorem M_nonnegative {l r : Plane} {σ₀ : ℝ} {u v : Scalar} {n : ℕ} (hσ₀ : 0 < σ₀)
    (hu : ClassicalH3 l r (rawNormal n u)) (hv : ClassicalH3 l r (rawNormal n v)) :
    0 ≤ M l r σ₀ u v n :=
  (mul_nonneg (by norm_num) (H3_nonnegative _ _ _ _)).trans (le_M ⟨hσ₀, le_rfl⟩ hu hv)

theorem weighted_H3_at_inset {l r : Plane} {σ : ℝ} {u : Scalar} {n : ℕ}
    (hσ : 0 ≤ σ) (hu : ClassicalH3 l r (rawNormal n u)) :
    ClassicalH3 (lowerInset l σ) (upperInset r σ) (normalJet σ n u) := by
  intro p hp
  rw [weighted_eq]
  exact contDiffAt_const.mul (hu p (slab_subset hσ hp))

/-- Workhorse for the cutoff: one weighted H² normal jet uses one derivative of the preceding H³ jet. -/
theorem cutoff_jet_pair {l r : Plane} {σ s σ₀ : ℝ} {u v : Scalar} {k : ℕ}
    (hσ : 0 < σ) (hs : s ∈ Ioc 0 σ₀)
    (hu : ClassicalH3 l r (rawNormal k u)) (hv : ClassicalH3 l r (rawNormal k v)) :
    H2 (lowerInset l s) (upperInset r s) (normalJet σ (k + 1) u) +
      H2 (lowerInset l s) (upperInset r s) (normalJet σ (k + 1) v) ≤
    2 * (σ / ((k : ℝ) + 1) * (σ / s) ^ k) * M l r σ₀ u v k := by
  let K := σ / ((k : ℝ) + 1) * (σ / s) ^ k
  have hs₀ : 0 < s := hs.1
  have hK : 0 ≤ K := by dsimp only [K]; positivity
  have hqu (p : Plane) (hp : p ∈ slab l r s) :
      normalJet σ (k + 1) u p = K * D false (normalJet s k u) p :=
    next_normal_under_inset hs₀.ne' k
      ((hu p (slab_subset hs₀.le hp)).differentiableAt (by norm_num))
  have hqv (p : Plane) (hp : p ∈ slab l r s) :
      normalJet σ (k + 1) v p = K * D false (normalJet s k v) p :=
    next_normal_under_inset hs₀.ne' k
      ((hv p (slab_subset hs₀.le hp)).differentiableAt (by norm_num))
  rw [H2_congrOn hqu, H2_congrOn hqv, H2_const_mul, H2_const_mul, abs_of_nonneg hK]
  have hsu := weighted_H3_at_inset hs₀.le hu
  have hsv := weighted_H3_at_inset hs₀.le hv
  have hmu := (H2_D_le_H3 false hsu hsv).trans (le_M hs hu hv)
  have hmv := H2_D_le_H3 false hsv hsu
  rw [← H3_swap (lowerInset l s) (upperInset r s) (normalJet s k u) (normalJet s k v)] at hmv
  have hMv := hmv.trans (le_M hs hu hv)
  have hU := mul_le_mul_of_nonneg_left hmu hK
  have hV := mul_le_mul_of_nonneg_left hMv hK
  linarith only [hU, hV]

private theorem operator_scale (Y : Plane → Plane) (c : ℝ) (u v : Scalar) :
    chartDivergence Y (fun p => c * u p) (fun p => c * v p) =
        (fun p => c * chartDivergence Y u v p) ∧
    chartCurl Y (fun p => c * u p) (fun p => c * v p) =
        (fun p => c * chartCurl Y u v p) := by
  have d₁ (f : Scalar) (p : Plane) := congrFun (D_const_mul false c f) p
  have d₂ (f : Scalar) (p : Plane) := congrFun (D_const_mul true c f) p
  constructor <;> funext p
  · unfold chartDivergence pullFirst pullSecond
    simp only [show ∀ f : Scalar, first (fun p => c * f p) p = c * first f p from fun f => d₁ f p,
      show ∀ f : Scalar, second (fun p => c * f p) p = c * second f p from fun f => d₂ f p]
    ring
  · unfold chartCurl pullFirst pullSecond
    simp only [show ∀ f : Scalar, first (fun p => c * f p) p = c * first f p from fun f => d₁ f p,
      show ∀ f : Scalar, second (fun p => c * f p) p = c * second f p from fun f => d₂ f p]
    ring

/-- Both scalar row norms at the same spatial inset scale by the exact factorial ratio. -/
theorem operator_H2_normal_scaling (Y : Plane → Plane) (l r : Plane) {σ s : ℝ}
    (hσ : 0 ≤ σ) (hs : 0 < s) (n : ℕ) (u v : Scalar) :
    H2 l r (chartDivergence Y (normalJet σ n u) (normalJet σ n v)) +
      H2 l r (chartCurl Y (normalJet σ n u) (normalJet σ n v)) =
      (σ / s) ^ n * (H2 l r (chartDivergence Y (normalJet s n u) (normalJet s n v)) +
        H2 l r (chartCurl Y (normalJet s n u) (normalJet s n v))) := by
  have he₁ := weighted_scale hs.ne' n u (σ := σ)
  have he₂ := weighted_scale hs.ne' n v (σ := σ)
  rw [he₁, he₂]
  obtain ⟨hd,hc⟩ := operator_scale Y ((σ / s) ^ n) (normalJet s n u) (normalJet s n v)
  rw [hd, hc, H2_const_mul, H2_const_mul, abs_of_nonneg (by positivity : 0 ≤ (σ / s) ^ n)]
  ring

/-- The coefficient `1 + G/(σ-s)` from a single cutoff is absorbed by one preceding-order jet.
This use of the actual H²/H³ norms makes the loss uniformly independent of `n` and `σ`. -/
theorem cutoff_loss_at_next {l r : Plane} {σ σ₀ G : ℝ} {u v : Scalar} {k : ℕ}
    (hσ : σ ∈ Ioc 0 σ₀) (hG : 0 ≤ G) (hk : 1 ≤ k)
    (hu : ClassicalH3 l r (rawNormal k u)) (hv : ClassicalH3 l r (rawNormal k v)) :
    let s := (1 - 1 / ((k : ℝ) + 1)) * σ
    (1 + G / (σ - s)) *
      (H2 (lowerInset l s) (upperInset r s) (normalJet σ (k + 1) u) +
       H2 (lowerInset l s) (upperInset r s) (normalJet σ (k + 1) v)) ≤
      2 * Real.exp 1 * (σ₀ + G) * M l r σ₀ u v k := by
  intro s
  obtain ⟨hs₀, hsσ, hratio, _⟩ := inset_ratio hσ.1 hk
  change 0 < s at hs₀
  change s < σ at hsσ
  change (σ / s) ^ k ≤ Real.exp 1 at hratio
  have hs : s ∈ Ioc 0 σ₀ := ⟨hs₀, hsσ.le.trans hσ.2⟩
  have hgap : σ - s = σ / ((k : ℝ) + 1) := by dsimp [s]; ring
  have hgp : 0 < σ - s := sub_pos.mpr hsσ
  have hCoef : 0 ≤ 1 + G / (σ - s) := add_nonneg zero_le_one (div_nonneg hG hgp.le)
  have hMn := M_nonnegative (hσ.1.trans_le hσ.2) hu hv
  have h0 : σ - s ≤ σ₀ := by linarith [hσ.2, hs₀]
  have hCut := cutoff_jet_pair hσ.1 hs hu hv
  rw [← hgap] at hCut
  calc
    _ ≤ (1 + G / (σ - s)) * (2 * ((σ - s) * (σ / s) ^ k) * M l r σ₀ u v k) :=
      mul_le_mul_of_nonneg_left hCut hCoef
    _ = 2 * (σ / s) ^ k * ((σ - s) + G) * M l r σ₀ u v k := by
      field_simp [hgp.ne']
    _ ≤ 2 * (Real.exp 1 * (σ₀ + G)) * M l r σ₀ u v k := by
      have hsum := add_le_add h0 (le_refl G)
      have hR := mul_le_mul hratio hsum (add_nonneg hgp.le hG) (Real.exp_pos _).le
      have hR2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hR (by norm_num : (0:ℝ) ≤ 2)) hMn
      linarith only [hR2]
    _ = _ := by ring

/-- Sum of the two scalar H² norms of the actual chart div–curl operator. -/
def operatorH2 (Y : Plane → Plane) (l r : Plane) (u v : Scalar) : ℝ :=
  H2 l r (chartDivergence Y u v) + H2 l r (chartCurl Y u v)

/-- Sum of the two scalar H² norms of the field. -/
def fieldH2 (l r : Plane) (u v : Scalar) : ℝ := H2 l r u + H2 l r v

/-- Combine the actual local Sobolev estimates with the numerical convolution theorem. Unlike a
bare recurrence assumption, `hInterior` is an H³-to-H² norm inequality for the concrete chart,
and `hRows` bounds the actual differentiated div–curl norm at the larger inset. -/
theorem actual_M_growth_from_operator {l r : Plane} {σ₀ : ℝ} {Y : Plane → Plane} {u v : Scalar}
    (hσ₀ : 0 < σ₀)
    (hu : ∀ n, ClassicalH3 l r (rawNormal n u)) (hv : ∀ n, ClassicalH3 l r (rawNormal n v))
    {J G B E D₀ C₀ L : ℝ} {N : ℕ} {A Cc V : ℕ → ℝ}
    (hJ : 0 ≤ J) (hG : 0 ≤ G) (hB : 0 ≤ B)
    (hD : 0 ≤ D₀) (hC : 0 ≤ C₀) (hL : 0 ≤ L)
    (hA : ∀ n, 0 ≤ A n) (hCc : ∀ n, 0 ≤ Cc n) (hV : ∀ n, 0 ≤ V n)
    (hVhigh : ∀ n, 1 ≤ n → V n ≤ M l r σ₀ u v n + A n)
    (hCoef : ∀ n, 1 ≤ n → Cc n ≤ C₀ * (M l r σ₀ u v n / (n : ℝ) +
      conv (envelope (M l r σ₀ u v) A) (envelope (M l r σ₀ u v) A) n))
    (hKnown : ∀ n, 1 ≤ n → A n ≤ D₀ * L ^ n)
    (hInterior : ∀ σ s n, σ ∈ Ioc 0 σ₀ → s ∈ Ioc 0 σ → s < σ →
      H3 (lowerInset l σ) (upperInset r σ) (normalJet σ n u) (normalJet σ n v) ≤
        J * (operatorH2 Y (lowerInset l s) (upperInset r s) (normalJet σ n u) (normalJet σ n v) +
          (1 + G / (σ - s)) * fieldH2 (lowerInset l s) (upperInset r s) (normalJet σ n u) (normalJet σ n v)))
    (hRows : ∀ n s, N ≤ n → 2 ≤ n → s ∈ Ioc 0 σ₀ →
      operatorH2 Y (lowerInset l s) (upperInset r s) (normalJet s n u) (normalJet s n v) ≤
        B * conv (positivePart Cc) V n + E * (M l r σ₀ u v n / (n : ℝ)) + D₀ * L ^ n) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ n, 1 ≤ n → M l r σ₀ u v n ≤ c * C ^ n * weight n := by
  let m := M l r σ₀ u v
  have hm (n : ℕ) : 0 ≤ m n := M_nonnegative hσ₀ (hu n) (hv n)
  let Q := 6 * J * Real.exp 1
  have hQ : 0 ≤ Q := by dsimp only [Q]; positivity
  let Dnext := (1 + Q) * D₀
  let Pnext := Q * (B + σ₀ + G)
  have hP : 0 ≤ Pnext := by dsimp only [Pnext]; positivity
  have hDn : 0 ≤ Dnext := by dsimp only [Dnext]; positivity
  have hKnown' (n : ℕ) (hn : 1 ≤ n) : A n ≤ Dnext * L ^ n := by
    apply (hKnown n hn).trans
    apply mul_le_mul_of_nonneg_right _ (pow_nonneg hL n)
    dsimp only [Dnext]
    nlinarith only [mul_nonneg hQ hD]
  apply close_factored_recurrence (K := C₀) (P := Pnext) (E₀ := Q * E) (D₀ := Dnext)
    (L := L) (N := N) hC hP hDn hL hm hA hCc hV hVhigh hCoef hKnown'
  intro n hnN hn₂
  rcases n with _ | k
  · omega
  have hk : 1 ≤ k := by omega
  let f := fun σ => 3 * H3 (lowerInset l σ) (upperInset r σ)
    (normalJet σ (k + 1) u) (normalJet σ (k + 1) v)
  change sSup (f '' Ioc 0 σ₀) ≤ _
  have hNon : (f '' Ioc 0 σ₀).Nonempty := ⟨f σ₀, mem_image_of_mem f ⟨hσ₀, le_rfl⟩⟩
  apply csSup_le hNon
  rintro _ ⟨σ, hσ, rfl⟩
  change 3 * H3 (lowerInset l σ) (upperInset r σ) (normalJet σ (k + 1) u) (normalJet σ (k + 1) v) ≤ _
  let s := (1 - 1 / ((k : ℝ) + 1)) * σ
  obtain ⟨hs₀, hsσ, _, hratio⟩ := inset_ratio hσ.1 hk
  change 0 < s at hs₀
  change s < σ at hsσ
  change (σ / s) ^ (k + 1) ≤ 2 * Real.exp 1 at hratio
  have hs : s ∈ Ioc 0 σ₀ := ⟨hs₀, hsσ.le.trans hσ.2⟩
  have hCut := cutoff_loss_at_next hσ hG hk (hu k) (hv k)
  change (1 + G / (σ - s)) * fieldH2 (lowerInset l s) (upperInset r s)
    (normalJet σ (k + 1) u) (normalJet σ (k + 1) v) ≤ 2 * Real.exp 1 * (σ₀ + G) * m k at hCut
  have hSc := operator_H2_normal_scaling Y (lowerInset l s) (upperInset r s) hσ.1.le hs₀ (k + 1) u v
  change operatorH2 Y (lowerInset l s) (upperInset r s) (normalJet σ (k + 1) u) (normalJet σ (k + 1) v) =
    (σ / s) ^ (k + 1) * operatorH2 Y (lowerInset l s) (upperInset r s)
      (normalJet s (k + 1) u) (normalJet s (k + 1) v) at hSc
  let w := conv (positivePart Cc) V (k + 1)
  have hw : 0 ≤ w := conv_nonneg (fun i => by unfold positivePart; split <;> simp [hCc]) hV (k + 1)
  have hRow := hRows (k + 1) s hnN hn₂ hs
  change _ ≤ B * w + E * (m (k + 1) / ((k + 1 : ℕ) : ℝ)) + D₀ * L ^ (k + 1) at hRow
  have hOp : 0 ≤ operatorH2 Y (lowerInset l s) (upperInset r s)
      (normalJet s (k + 1) u) (normalJet s (k + 1) v) :=
    add_nonneg (H2_nonnegative _ _ _) (H2_nonnegative _ _ _)
  have hR := (mul_le_mul_of_nonneg_right hratio hOp).trans
    (mul_le_mul_of_nonneg_left hRow (by positivity : 0 ≤ 2 * Real.exp 1))
  have hInt := hInterior σ s (k + 1) hσ ⟨hs₀, hsσ.le⟩ hsσ
  rw [hSc] at hInt
  have hStep := (mul_le_mul_of_nonneg_left
    (hInt.trans (mul_le_mul_of_nonneg_left (add_le_add hR hCut) hJ)) (by norm_num : (0:ℝ) ≤ 3))
  have hprev : Q * (σ₀ + G) * m k ≤ Pnext * m k := by
    have hp := mul_nonneg (mul_nonneg hQ hB) (hm k)
    dsimp only [Pnext]
    nlinarith only [hp]
  have hcomm : Q * B * w ≤ Pnext * w := by
    have hp := mul_nonneg (mul_nonneg hQ (add_nonneg hσ₀.le hG)) hw
    dsimp only [Pnext]
    nlinarith only [hp]
  have hd : Q * D₀ * L ^ (k + 1) ≤ Dnext * L ^ (k + 1) := by
    have hDpow := mul_nonneg hD (pow_nonneg hL (k + 1))
    dsimp only [Dnext]
    nlinarith only [hDpow]
  rw [show k + 1 - 1 = k by omega]
  change _ ≤ Pnext * (m k + w) + Q * E * (m (k + 1) / ((k + 1 : ℕ) : ℝ)) + Dnext * L ^ (k + 1)
  dsimp only [Q] at hStep hprev hcomm hd ⊢
  linarith only [hStep,hprev,hcomm,hd]

private theorem weight_le_one (n : ℕ) : weight n ≤ 1 := by
  have hn : (1 : ℝ) ≤ (n : ℝ) + 1 := le_add_of_nonneg_left (Nat.cast_nonneg n)
  have hp : 0 < ((n : ℝ) + 1) ^ 2 := by positivity
  unfold weight
  apply (div_le_iff₀ hp).2
  simpa only [one_mul, one_pow] using pow_le_pow_left₀ (show (0:ℝ) ≤ 1 by norm_num) hn 2

/-- On a fixed inset, the H² embedding turns the actual H³ majorant into derivative factorial
bounds with constants uniform in the tangential label. -/
theorem factorial_from_M {l r : Plane} {σ₀ : ℝ} {u v : Scalar}
    (hσ₀ : 0 < σ₀)
    (h₁ : (lowerInset l σ₀).1 < (upperInset r σ₀).1)
    (h₂ : (lowerInset l σ₀).2 < (upperInset r σ₀).2)
    (hu : ∀ n, ClassicalH3 l r (rawNormal n u)) (hv : ∀ n, ClassicalH3 l r (rawNormal n v))
    {c C : ℝ} (hc : 0 < c) (hC : 0 < C)
    (hBound : ∀ n, 1 ≤ n → M l r σ₀ u v n ≤ c * C ^ n * weight n) :
    ∃ B C' : ℝ, 0 ≤ B ∧ 0 < C' ∧ ∀ (n : ℕ) (p : Plane), p ∈ slab l r σ₀ →
      |rawNormal n u p| ≤ B * C' ^ n * (n.factorial : ℝ) ∧
      |rawNormal n v p| ≤ B * C' ^ n * (n.factorial : ℝ) := by
  let ll := lowerInset l σ₀
  let rr := upperInset r σ₀
  let K := Real.sqrt (4 * rectangleFactor ll rr)
  let m := M l r σ₀ u v
  let b₀ := max (m 0) c
  have hK : 0 ≤ K := Real.sqrt_nonneg _
  have hB0 : 0 ≤ b₀ := hc.le.trans (le_max_right _ _)
  have hF : 0 ≤ 4 * rectangleFactor ll rr := by
    have hx : 0 ≤ 1 + 1 / (rr.1 - ll.1) := add_nonneg zero_le_one (div_nonneg zero_le_one (sub_nonneg.mpr h₁.le))
    have hy : 0 ≤ 1 + 1 / (rr.2 - ll.2) := add_nonneg zero_le_one (div_nonneg zero_le_one (sub_nonneg.mpr h₂.le))
    exact mul_nonneg (by norm_num) (mul_nonneg hx hy)
  have hM (n : ℕ) : m n ≤ b₀ * C ^ n := by
    by_cases hz : n = 0
    · subst n
      rw [pow_zero, mul_one]
      exact le_max_left (m 0) c
    have h := hBound n (by omega)
    exact (h.trans (by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left (weight_le_one n)
        (mul_nonneg hc.le (pow_nonneg hC.le n)))).trans
      (mul_le_mul_of_nonneg_right (le_max_right (m 0) c) (pow_nonneg hC.le n))
  refine ⟨K * b₀, C / σ₀, mul_nonneg hK hB0, div_pos hC hσ₀, ?_⟩
  intro n p hp
  have hU3 := weighted_H3_at_inset hσ₀.le (hu n)
  have hV3 := weighted_H3_at_inset hσ₀.le (hv n)
  have hU2 : ClassicalH2 ll rr (normalJet σ₀ n u) := fun p hp => (hU3 p hp).of_le (by norm_num)
  have hV2 : ClassicalH2 ll rr (normalJet σ₀ n v) := fun p hp => (hV3 p hp).of_le (by norm_num)
  have hU := (H2_le_H3 hU3 hV3).trans (le_M ⟨hσ₀, le_rfl⟩ (hu n) (hv n))
  have hV := H2_le_H3 hV3 hU3
  rw [← H3_swap ll rr (normalJet σ₀ n u) (normalJet σ₀ n v)] at hV
  have hComp (w : Scalar) (h2 : ClassicalH2 ll rr (normalJet σ₀ n w))
      (hNorm : H2 ll rr (normalJet σ₀ n w) ≤ m n) :
      |rawNormal n w p| ≤ (K * b₀) * (C / σ₀) ^ n * (n.factorial : ℝ) := by
    have hS := Real.sqrt_le_sqrt (scalarH2_sup_squared h₁ h₂ hp h2)
    rw [Real.sqrt_sq_eq_abs, Real.sqrt_mul hF, ← H2] at hS
    change |normalJet σ₀ n w p| ≤ K * H2 ll rr (normalJet σ₀ n w) at hS
    have hPos : 0 < weightFactor σ₀ n := by unfold weightFactor; positivity
    have hT := hS.trans (mul_le_mul_of_nonneg_left (hNorm.trans (hM n)) hK)
    rw [weighted_eq, abs_mul, abs_of_pos hPos] at hT
    have heq : weightFactor σ₀ n * ((K * b₀) * (C / σ₀) ^ n * (n.factorial : ℝ)) =
        K * (b₀ * C ^ n) := by
      unfold weightFactor
      rw [div_pow]
      have hfact : 0 < (n.factorial : ℝ) := by positivity
      field_simp [pow_ne_zero n hσ₀.ne', hfact.ne']
    exact le_of_mul_le_mul_left (hT.trans_eq heq.symm) hPos
  exact ⟨hComp u hU2 hU, hComp v hV2 (hV.trans (le_M ⟨hσ₀, le_rfl⟩ (hu n) (hv n)))⟩

/-- Conclude genuine real analyticity of the two normal sections from the actual inset majorant. -/
theorem normal_analytic_from_M {l r : Plane} {σ₀ : ℝ} {u v : Scalar} {p : Plane}
    (hσ₀ : 0 < σ₀) (hp : p.1 ∈ Ioo (lowerInset l σ₀).1 (upperInset r σ₀).1)
    (ht : p.2 ∈ Icc (lowerInset l σ₀).2 (upperInset r σ₀).2)
    (h₂ : (lowerInset l σ₀).2 < (upperInset r σ₀).2)
    (hu : ∀ n, ClassicalH3 l r (rawNormal n u)) (hv : ∀ n, ClassicalH3 l r (rawNormal n v))
    (huN : ContDiffOn ℝ ∞ (fun b => u (b,p.2)) (Ioo (lowerInset l σ₀).1 (upperInset r σ₀).1))
    (hvN : ContDiffOn ℝ ∞ (fun b => v (b,p.2)) (Ioo (lowerInset l σ₀).1 (upperInset r σ₀).1))
    (hBound : ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ n, 1 ≤ n → M l r σ₀ u v n ≤ c * C ^ n * weight n) :
    AnalyticAt ℝ (fun b => u (b,p.2)) p.1 ∧ AnalyticAt ℝ (fun b => v (b,p.2)) p.1 := by
  obtain ⟨c,C,hc,hC,hM⟩ := hBound
  obtain ⟨B,C',hB,hC',hF⟩ := factorial_from_M hσ₀ (hp.1.trans hp.2) h₂ hu hv hc hC hM
  have hIn (b : ℝ) (hb : b ∈ Ioo (lowerInset l σ₀).1 (upperInset r σ₀).1) :
      (b,p.2) ∈ slab l r σ₀ := ⟨⟨hb.1.le, ht.1⟩, ⟨hb.2.le, ht.2⟩⟩
  refine ⟨analyticAt_of_factorial_bound isOpen_Ioo huN hB hC' (fun n b hb => ?_) hp,
    analyticAt_of_factorial_bound isOpen_Ioo hvN hB hC' (fun n b hb => ?_) hp⟩
  · rw [Real.norm_eq_abs]
    exact (hF n (b,p.2) (hIn b hb)).1
  · rw [Real.norm_eq_abs]
    exact (hF n (b,p.2) (hIn b hb)).2

private theorem operator_classical2_at {Y : Plane → Plane} {f g : Scalar} {p : Plane}
    (hY : ContDiffAt ℝ 3 Y p) (hf : ContDiffAt ℝ 3 f p) (hg : ContDiffAt ℝ 3 g p) :
    ContDiffAt ℝ 2 (chartDivergence Y f g) p ∧ ContDiffAt ℝ 2 (chartCurl Y f g) p := by
  have col (e : Plane) : ContDiffAt ℝ 2 (fun x => fderiv ℝ Y x e) p :=
    (hY.fderiv_right (by norm_num : 2 + 1 ≤ (3 : WithTop ℕ∞))).clm_apply contDiffAt_const
  have derivCols (u : Scalar) (h : ContDiffAt ℝ 3 u p) :
      ContDiffAt ℝ 2 (first u) p ∧ ContDiffAt ℝ 2 (second u) p := by
    exact ⟨(h.fderiv_right (by norm_num : 2 + 1 ≤ (3:WithTop ℕ∞))).clm_apply contDiffAt_const,
      (h.fderiv_right (by norm_num : 2 + 1 ≤ (3:WithTop ℕ∞))).clm_apply contDiffAt_const⟩
  have ph (u : Scalar) (h : ContDiffAt ℝ 3 u p) :
      ContDiffAt ℝ 2 (pullFirst Y u) p ∧ ContDiffAt ℝ 2 (pullSecond Y u) p := by
    obtain ⟨hu₁, hu₂⟩ := derivCols u h
    exact ⟨((contDiffAt_snd.comp p (col (0,1))).mul hu₁).sub
        ((contDiffAt_snd.comp p (col (1,0))).mul hu₂),
      ((contDiffAt_fst.comp p (col (0,1))).neg.mul hu₁).add
        ((contDiffAt_fst.comp p (col (1,0))).mul hu₂)⟩
  have hS : ContDiffAt ℝ 2 (fun x => (Y x).1) p := contDiffAt_fst.comp p (hY.of_le (by norm_num))
  exact ⟨(ph f hf).1.add (ph g hg).2,
    (ph f hf).2.sub ((contDiffAt_const.mul hS).mul (ph g hg).1)⟩

/-- The actual constructed cutoff and chart zero extensions supply the analytic iteration's
local Sobolev norm estimate, with a single uniform constant. -/
theorem uniform_inset_norm_estimate {Y : Plane → Plane} {l r a b : Plane}
    (chart : AreaChart Y l r) (hab : a ≤ b) {δ : ℝ} (hδ : 0 < δ)
    (hpad : Y '' Icc l r ⊆ Icc (a + (δ, δ)) (b - (δ, δ)))
    (hY : ∀ p ∈ Icc l r, ContDiffAt ℝ 3 Y p)
    {m K C : ℝ} (hm : 0 < m) (hma : m ≤ a.1)
    (hK : ∀ p ∈ Icc l r, ‖fderiv ℝ Y p‖ ≤ K)
    (hC₁ : ∀ p ∈ Icc l r, ∀ (k : Bool) ij,
      |D k (divRow Y ij) p| ≤ C ∧ |D k (curlRow Y ij) p| ≤ C)
    (hC₂ : ∀ p ∈ Icc l r, ∀ (k j : Bool) ij,
      |D k (D j (divRow Y ij)) p| ≤ C ∧ |D k (D j (curlRow Y ij)) p| ≤ C) :
    ∃ J > 0, ∀ {σ s : ℝ}, 0 ≤ s → s < σ → ∀ {f g : Scalar},
      ClassicalH3 (lowerInset l s) (upperInset r s) f →
      ClassicalH3 (lowerInset l s) (upperInset r s) g →
      H3 (lowerInset l σ) (upperInset r σ) f g ≤
        J * (operatorH2 Y (lowerInset l s) (upperInset r s) f g +
          (1 + 1 / (σ - s)) * fieldH2 (lowerInset l s) (upperInset r s) f g) := by
  obtain ⟨A, hA, hBound⟩ := InsetElliptic.uniform_inset_divCurl_H3 chart hab hδ hpad hY hm hma hK hC₁ hC₂
  refine ⟨Real.sqrt ((A + A) / 1), by apply Real.sqrt_pos.2; positivity, ?_⟩
  intro σ s hs hsσ f g hf hg
  have hA1 := hBound hs hsσ hf hg
  have hg0 : 0 < σ - s := sub_pos.mpr hsσ
  have hG : 0 ≤ 1 / (σ - s) := div_nonneg zero_le_one hg0.le
  have he : 1 + ((σ - s) ^ 2)⁻¹ ≤ (1 + 1 / (σ - s)) ^ 2 := by
    rw [← inv_pow, ← one_div]
    nlinarith only [hG]
  have hf₂ : ClassicalH2 (lowerInset l s) (upperInset r s) f := fun p hp => (hf p hp).of_le (by norm_num)
  have hg₂ : ClassicalH2 (lowerInset l s) (upperInset r s) g := fun p hp => (hg p hp).of_le (by norm_num)
  have hRows p hp := operator_classical2_at (hY p (slab_subset hs hp)) (hf p hp) (hg p hp)
  have hU : 0 ≤ ∫ p in slab l r s, H2Squares f g p := by
    apply integral_nonneg
    intro p
    unfold H2Squares pairSquares
    exact Finset.sum_nonneg (fun _ _ => add_nonneg (sq_nonneg _) (sq_nonneg _))
  change (∫ p in slab l r σ, H3Squares f g p) ≤
    A * ((∫ p in slab l r s, H2Squares (chartDivergence Y f g) (chartCurl Y f g) p) +
         (1 + ((σ - s) ^ 2)⁻¹) * (∫ p in slab l r s, H2Squares f g p)) at hA1
  have hA2 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right he hU) hA.le
  have hEnergy : (1 : ℝ) * (∫ p in slab l r σ, H3Squares f g p) ≤
      A * (∫ p in slab l r s, H2Squares (chartDivergence Y f g) (chartCurl Y f g) p) +
      A * (1 + 1 / (σ - s)) ^ 2 * (∫ p in slab l r s, H2Squares f g p) := by
    linarith only [hA1, hA2]
  exact H3_from_squared zero_lt_one hA.le hA.le hG hf₂ hg₂
    (fun p hp => (hRows p hp).1) (fun p hp => (hRows p hp).2) hEnergy

def openRectangle (l r : Plane) : Set Plane := Ioo l.1 r.1 ×ˢ Ioo l.2 r.2

theorem openRectangle_in_box (l r : Plane) : openRectangle l r ⊆ Icc l r := by
  intro p hp
  exact ⟨⟨hp.1.1.le, hp.2.1.le⟩, ⟨hp.1.2.le, hp.2.2.le⟩⟩

theorem inset_in_openRectangle {l r : Plane} {σ : ℝ} (hσ : 0 < σ) :
    slab l r σ ⊆ openRectangle l r := by
  intro p hp
  have h₁ : l.1 + σ ≤ p.1 := hp.1.1
  have h₂ : l.2 + σ ≤ p.2 := hp.1.2
  have h₃ : p.1 ≤ r.1 - σ := hp.2.1
  have h₄ : p.2 ≤ r.2 - σ := hp.2.2
  exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

theorem D_local_eq {f g : Scalar} {p : Plane} (i : Bool)
    (h : f =ᶠ[𝓝 p] g) : D i f p = D i g p := by
  cases i
  · change fderiv ℝ f p (1,0) = _
    rw [h.fderiv_eq]
    rfl
  · change fderiv ℝ f p (0,1) = _
    rw [h.fderiv_eq]
    rfl

/-- Strong mixed regularity of every univariate normal derivative gives the actual mixed
commutation required in the operator differentiation. This does not assume joint C∞ regularity. -/
theorem rawNormal_mixed_commutation {l r : Plane} {u : Scalar}
    (hu : ∀ n, ClassicalH3 l r (rawNormal n u)) (i : Bool) (n : ℕ) :
    EqOn (rawNormal n (D i u)) (D i (rawNormal n u)) (openRectangle l r) := by
  have hopen : IsOpen (openRectangle l r) := isOpen_Ioo.prod isOpen_Ioo
  induction n with
  | zero =>
    have he (f : Scalar) : rawNormal 0 f = f := by ext p; simp [rawNormal]
    rw [he,he]
    exact fun _ _ => rfl
  | succ n ih =>
    intro p hp
    have hsect : (fun x => rawNormal n (D i u) (x,p.2)) =ᶠ[𝓝 p.1]
        (fun x => D i (rawNormal n u) (x,p.2)) :=
      Filter.mem_of_superset (isOpen_Ioo.mem_nhds (show p.1 ∈ Ioo l.1 r.1 from hp.1))
        (fun x hx => ih (show (x,p.2) ∈ openRectangle l r from ⟨hx,hp.2⟩))
    have hpB := openRectangle_in_box l r hp
    have h2 : ContDiffAt ℝ 2 (rawNormal n u) p := (hu n p hpB).of_le (by norm_num)
    have hD : DifferentiableAt ℝ (D i (rawNormal n u)) p := by
      cases i
      · exact (first_smooth h2).differentiableAt one_ne_zero
      · exact (second_smooth h2).differentiableAt one_ne_zero
    have hSchwarz : D false (D i (rawNormal n u)) p = D i (D false (rawNormal n u)) p := by
      cases i
      · rfl
      · exact first_second h2
    have hger : D false (rawNormal n u) =ᶠ[𝓝 p] rawNormal (n+1) u :=
      Filter.mem_of_superset (hopen.mem_nhds hp) (fun q hq =>
        rawNormal_first ((hu n q (openRectangle_in_box l r hq)).differentiableAt (by norm_num)))
    calc
      _ = deriv (fun x => rawNormal n (D i u) (x,p.2)) p.1 := by
        change iteratedDeriv (n+1) (fun x => D i u (x,p.2)) p.1 = _
        rw [iteratedDeriv_succ]
        rfl
      _ = deriv (fun x => D i (rawNormal n u) (x,p.2)) p.1 := hsect.deriv_eq
      _ = D false (D i (rawNormal n u)) p := (hasDerivAt_first hD).deriv
      _ = _ := hSchwarz.trans (D_local_eq i hger)

/-- The actual normalized normal derivative satisfies the same mixed commutation. -/
theorem mixedJet_from_raw {l r : Plane} {u : Scalar}
    (hu : ∀ n, ClassicalH3 l r (rawNormal n u)) (σ : ℝ) (n : ℕ) {p : Plane}
    (hp : p ∈ openRectangle l r) : MixedJet σ n u p := by
  intro j hj i
  rw [weighted_eq σ j u, weighted_eq σ j (D i u), D_const_mul i]
  exact congrArg (fun x : ℝ => weightFactor σ j * x) (rawNormal_mixed_commutation hu i j hp).symm

/-- Smoothness along a normal section follows from C³ regularity of each univariate raw derivative. -/
theorem normal_section_contDiffOn {l r : Plane} {u : Scalar}
    (hu : ∀ n, ClassicalH3 l r (rawNormal n u)) {t : ℝ} (ht : t ∈ Icc l.2 r.2) :
    ContDiffOn ℝ ∞ (fun x => u (x,t)) (Ioo l.1 r.1) := by
  apply contDiffOn_of_differentiableOn_deriv
  intro n _
  have hd : DifferentiableOn ℝ (iteratedDeriv n (fun x => u (x,t))) (Ioo l.1 r.1) := by
    intro b hb
    have hbBox : (b,t) ∈ Icc l r := ⟨⟨hb.1.le,ht.1⟩,⟨hb.2.le,ht.2⟩⟩
    exact ((hasDerivAt_first ((hu n (b,t) hbBox).differentiableAt (by norm_num))).differentiableAt).differentiableWithinAt
  exact hd.congr (iteratedDerivWithin_of_isOpen isOpen_Ioo)

#print axioms M_nonnegative
#print axioms cutoff_jet_pair
#print axioms cutoff_loss_at_next
#print axioms operator_H2_normal_scaling
#print axioms actual_M_growth_from_operator
#print axioms factorial_from_M
#print axioms normal_analytic_from_M
#print axioms uniform_inset_norm_estimate
#print axioms rawNormal_mixed_commutation
#print axioms mixedJet_from_raw
#print axioms normal_section_contDiffOn

end
end CriticalEuler.AnalyticClosure
