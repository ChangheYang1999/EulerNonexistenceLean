import InteriorElliptic
import Inset
import Majorant

/-! Exact normalized Leibniz identities and the coefficient commutator majorant. -/

open Set Filter
open scoped Topology ContDiff BigOperators

namespace CriticalEuler.TransverseRecurrence

open InteriorElliptic ChartElliptic
open EulerNonexistence.Majorant

noncomputable section

/-- The weighted normal derivative on a scalar normal section. -/
def normalWeight (σ : ℝ) (n : ℕ) (f : ℝ → ℝ) (b : ℝ) : ℝ :=
  (σ ^ n / (n.factorial : ℝ)) * iteratedDeriv n f b

/-- The same weight on a chart scalar, taking derivatives at fixed tangential coordinate. -/
def normalJet (σ : ℝ) (n : ℕ) (f : Scalar) (p : Plane) : ℝ :=
  normalWeight σ n (fun x => f (x, p.2)) p.1

/-- Normalization cancels each binomial coefficient of the actual Leibniz formula. -/
theorem normalWeight_mul (σ : ℝ) (n : ℕ) {f g : ℝ → ℝ} {b : ℝ}
    (hf : ContDiffAt ℝ n f b) (hg : ContDiffAt ℝ n g b) :
    normalWeight σ n (fun x => f x * g x) b =
      ∑ i ∈ Finset.range (n + 1), normalWeight σ i f b * normalWeight σ (n - i) g b := by
  unfold normalWeight
  rw [iteratedDeriv_fun_mul hf hg, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  have hle : i ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
  have hsum : i + (n - i) = n := Nat.add_sub_of_le hle
  simpa only [hsum] using (EulerNonexistence.Inset.leibniz_normalization σ
    (iteratedDeriv i f b) (iteratedDeriv (n - i) g b) i (n - i))

/-- Iterating the formula gives the exact three-factor normalized convolution. -/
theorem normalWeight_three (σ : ℝ) (n : ℕ) {f g h : ℝ → ℝ} {b : ℝ}
    (hf : ContDiffAt ℝ n f b) (hg : ContDiffAt ℝ n g b) (hh : ContDiffAt ℝ n h b) :
    normalWeight σ n (fun x => f x * (g x * h x)) b =
      ∑ i ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (n - i + 1),
        normalWeight σ i f b * (normalWeight σ j g b * normalWeight σ (n - i - j) h b) := by
  rw [normalWeight_mul σ n hf (hg.mul hh)]
  apply Finset.sum_congr rfl
  intro i _
  rw [normalWeight_mul σ (n - i) (hg.of_le (by exact_mod_cast Nat.sub_le n i))
    (hh.of_le (by exact_mod_cast Nat.sub_le n i)), Finset.mul_sum]

def part (u v : Scalar) (i : Bool) : Scalar := if i then v else u

private theorem part_row (A : Coefficients) (u v : Scalar) (p : Plane) :
    applyRow A u v p = ∑ ij : Bool × Bool, A ij p * D ij.2 (part u v ij.1) p := rfl

private theorem part_normal (σ : ℝ) (n : ℕ) (u v : Scalar) (i : Bool) :
    part (normalJet σ n u) (normalJet σ n v) i = normalJet σ n (part u v i) := by
  cases i <;> rfl

/-- Finite-order mixed commutation needed for applying a row to the normalized field.
It only concerns the first coordinate derivatives of each normal jet. -/
def MixedJet (σ : ℝ) (n : ℕ) (u : Scalar) (p : Plane) : Prop :=
  ∀ j ≤ n, ∀ k : Bool, D k (normalJet σ j u) p = normalJet σ j (D k u) p

/-- All terms of the normalized differentiated first-order row, in coefficient order. -/
theorem normalJet_row (σ : ℝ) (n : ℕ) {A : Coefficients} {u v : Scalar} {p : Plane}
    (hA : ∀ ij, ContDiffAt ℝ n (fun x => A ij (x, p.2)) p.1)
    (hW : ∀ ij : Bool × Bool, ContDiffAt ℝ n (fun x => D ij.2 (part u v ij.1) (x, p.2)) p.1)
    (hu : MixedJet σ n u p) (hv : MixedJet σ n v p) :
    normalJet σ n (applyRow A u v) p = ∑ j ∈ Finset.range (n + 1),
      applyRow (fun ij => normalJet σ j (A ij)) (normalJet σ (n - j) u) (normalJet σ (n - j) v) p := by
  simp only [normalJet, normalWeight, part_row]
  rw [iteratedDeriv_fun_sum (f := fun ij x => A ij (x, p.2) * D ij.2 (part u v ij.1) (x, p.2))
    (fun ij _ => (hA ij).mul (hW ij)), Finset.mul_sum, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro ij hij
  change normalWeight σ n (fun x => A ij (x, p.2) * D ij.2 (part u v ij.1) (x, p.2)) p.1 = _
  rw [normalWeight_mul σ n (hA ij) (hW ij)]
  apply Finset.sum_congr rfl
  intro j _
  have hcomm : D ij.2 (part (normalJet σ (n - j) u) (normalJet σ (n - j) v) ij.1) p =
      normalJet σ (n - j) (D ij.2 (part u v ij.1)) p := by
    rw [part_normal]
    by_cases hi : ij.1
    · simpa [part, hi] using hv (n - j) (Nat.sub_le n j) ij.2
    · simpa [part, hi] using hu (n - j) (Nat.sub_le n j) ij.2
  rw [hcomm]
  rfl

/-- The exact commuted PDE row. The right-hand side is the weighted source minus the
positive-order coefficient commutators. The PDE need hold only as a germ in the normal line. -/
theorem normalJet_commuted_row (σ : ℝ) (n : ℕ) {A : Coefficients} {u v R : Scalar} {p : Plane}
    (hA : ∀ ij, ContDiffAt ℝ n (fun x => A ij (x, p.2)) p.1)
    (hW : ∀ ij : Bool × Bool, ContDiffAt ℝ n (fun x => D ij.2 (part u v ij.1) (x, p.2)) p.1)
    (hu : MixedJet σ n u p) (hv : MixedJet σ n v p)
    (hPDE : (fun x => applyRow A u v (x, p.2)) =ᶠ[𝓝 p.1] (fun x => R (x, p.2))) :
    applyRow A (normalJet σ n u) (normalJet σ n v) p = normalJet σ n R p -
      ∑ j ∈ Finset.range n,
        applyRow (fun ij => normalJet σ (j + 1) (A ij))
          (normalJet σ (n - (j + 1)) u) (normalJet σ (n - (j + 1)) v) p := by
  have hdiff : normalJet σ n (applyRow A u v) p = normalJet σ n R p := by
    unfold normalJet normalWeight
    rw [hPDE.iteratedDeriv_eq n]
  rw [normalJet_row σ n hA hW hu hv, Finset.sum_range_succ'] at hdiff
  simp only [Nat.sub_zero, show ∀ f : Scalar, normalJet σ 0 f = f by
    intro f; ext q; simp [normalJet, normalWeight]] at hdiff
  linarith only [hdiff]

/-- Positive-order envelope for the unknown field and the analytic correction. -/
def envelope (M A : ℕ → ℝ) : ℕ → ℝ := positivePart (fun i => M i + A i)

private theorem convolution_split {C V : ℕ → ℝ} (n : ℕ) :
    conv C V n = C n * V 0 + conv C (positivePart V) n := by
  unfold conv
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Nat.sub_self]
  have heq : (∑ i ∈ Finset.range n, C i * V (n - i)) =
      ∑ i ∈ Finset.range n, C i * positivePart V (n - i) := by
    apply Finset.sum_congr rfl
    intro i hi
    have hn : n - i ≠ 0 := by
      have := Finset.mem_range.mp hi
      omega
    simp [positivePart, hn]
  rw [heq, show positivePart V 0 = 0 by simp [positivePart]]
  ring

/-- The coefficient model for the PDE commutator produces one absorbable highest-order
term and positive-index quadratic and cubic convolutions. `Cc` bounds the normalized
coefficient derivatives and `V` bounds the first derivatives of the corrected field. -/
theorem commutator_majorant {M A Cc V : ℕ → ℝ} {K : ℝ}
    (hK : 0 ≤ K) (hM : ∀ i, 0 ≤ M i) (hA : ∀ i, 0 ≤ A i)
    (hCc : ∀ i, 0 ≤ Cc i) (hV : ∀ i, 0 ≤ V i)
    (hVhigh : ∀ i, 1 ≤ i → V i ≤ M i + A i)
    (hCoef : ∀ i, 1 ≤ i → Cc i ≤ K * (M i / (i : ℝ) + conv (envelope M A) (envelope M A) i))
    (n : ℕ) (hn : 1 ≤ n) :
    let H := envelope M A
    conv (positivePart Cc) V n ≤
      V 0 * K * (M n / (n : ℝ) + conv H H n) + K * (conv H H n + conv (conv H H) H n) := by
  intro H
  have hH (i : ℕ) : 0 ≤ H i := by
    unfold H envelope positivePart
    split
    · exact le_rfl
    · exact add_nonneg (hM i) (hA i)
  have hHpos (i : ℕ) (hi : 1 ≤ i) : H i = M i + A i := by
    have hne : i ≠ 0 := by omega
    simp [H, envelope, positivePart, hne]
  have hHi (i : ℕ) : positivePart V i ≤ H i := by
    by_cases hi : i = 0
    · simp [hi, H, envelope, positivePart]
    · simpa only [positivePart, ite_eq_right hi, hHpos i (by omega)] using hVhigh i (by omega)
  have hpCc (i : ℕ) : 0 ≤ positivePart Cc i := by
    unfold positivePart
    split
    · exact le_rfl
    · exact hCc i
  have hloose (i : ℕ) : positivePart Cc i ≤ K * (H i + conv H H i) := by
    by_cases hi : i = 0
    · have h := mul_nonneg hK (add_nonneg (hH i) (conv_nonneg hH hH i))
      simpa only [positivePart, ite_eq_left hi] using h
    · have h1 : 1 ≤ i := by omega
      have hiR : 1 ≤ (i : ℝ) := by exact_mod_cast h1
      have hdiv : M i / (i : ℝ) ≤ M i := by
        simpa using div_le_div_of_nonneg_left (hM i) (show (0 : ℝ) < 1 by norm_num) hiR
      have hcut : M i / (i : ℝ) ≤ H i := hdiv.trans (by rw [hHpos i h1]; exact le_add_of_nonneg_right (hA i))
      simp only [positivePart, ite_eq_right hi]
      exact (hCoef i h1).trans (mul_le_mul_of_nonneg_left (add_le_add hcut le_rfl) hK)
  have hConv : conv (positivePart Cc) (positivePart V) n ≤ K * (conv H H n + conv (conv H H) H n) := by
    calc
      _ ≤ ∑ i ∈ Finset.range (n + 1), (K * (H i + conv H H i)) * H (n - i) := by
        apply Finset.sum_le_sum
        intro i _
        exact (mul_le_mul_of_nonneg_left (hHi (n - i)) (hpCc i)).trans
          (mul_le_mul_of_nonneg_right (hloose i) (hH (n - i)))
      _ = ∑ i ∈ Finset.range (n + 1), K * (H i * H (n - i) + conv H H i * H (n - i)) := by
        apply Finset.sum_congr rfl
        intro i _
        ring
      _ = _ := by
        rw [← Finset.mul_sum, Finset.sum_add_distrib]
        rfl
  have hTop : positivePart Cc n * V 0 ≤ V 0 * K * (M n / (n : ℝ) + conv H H n) := by
    have hne : n ≠ 0 := by omega
    simp only [positivePart, ite_eq_right hne]
    exact (mul_le_mul_of_nonneg_right (hCoef n hn) (hV 0)).trans_eq (by ring)
  rw [convolution_split]
  exact add_le_add hTop hConv

/-- Closure of the optimization in the normalized PDE estimate. The operator/source gains
and the Sobolev algebra estimate enter as separate quantitative hypotheses. -/
theorem close_factored_recurrence {M A Cc V : ℕ → ℝ} {K P E₀ D₀ L : ℝ} {N : ℕ}
    (hK : 0 ≤ K) (hP : 0 ≤ P) (hD : 0 ≤ D₀) (hL : 0 ≤ L)
    (hM : ∀ i, 0 ≤ M i) (hA : ∀ i, 0 ≤ A i)
    (hCc : ∀ i, 0 ≤ Cc i) (hV : ∀ i, 0 ≤ V i)
    (hVhigh : ∀ i, 1 ≤ i → V i ≤ M i + A i)
    (hCoef : ∀ i, 1 ≤ i → Cc i ≤ K * (M i / (i : ℝ) + conv (envelope M A) (envelope M A) i))
    (known : ∀ i, 1 ≤ i → A i ≤ D₀ * L ^ i)
    (hLoc : ∀ n, N ≤ n → 2 ≤ n → M n ≤ P * (M (n - 1) + conv (positivePart Cc) V n) +
      E₀ * (M n / (n : ℝ)) + D₀ * L ^ n) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ n, 1 ≤ n → M n ≤ c * C ^ n * weight n := by
  let Knext := P * (1 + K * (V 0 + 1))
  let Enext := P * V 0 * K + E₀
  have hV0 := hV 0
  have hH : ∀ i, 0 ≤ envelope M A i := by
    intro i
    unfold envelope positivePart
    split
    · exact le_rfl
    · exact add_nonneg (hM i) (hA i)
  apply recurrence_majorant_after_absorption (K := Knext) (D := D₀) (L := L) (E := Enext) (N := N)
    (by dsimp only [Knext]; positivity) hD hL hM hA known
  intro n hnN hn₂
  let H := envelope M A
  have hTop := commutator_majorant hK hM hA hCc hV hVhigh hCoef n (by omega)
  change conv (positivePart Cc) V n ≤ V 0 * K * (M n / (n : ℝ) + conv H H n) +
    K * (conv H H n + conv (conv H H) H n) at hTop
  change M n ≤ Knext * (M (n - 1) + conv H H n + conv (conv H H) H n) +
    D₀ * L ^ n + (Enext / (n : ℝ)) * M n
  have hQ := conv_nonneg hH hH n
  have hT := conv_nonneg (conv_nonneg hH hH) hH n
  have hprev : P * M (n - 1) ≤ Knext * M (n - 1) := by
    have h := mul_nonneg (mul_nonneg hK (by positivity : 0 ≤ V 0 + 1)) (mul_nonneg hP (hM (n - 1)))
    dsimp only [Knext]
    nlinarith only [h]
  have hquad : P * (V 0 * K + K) * conv H H n ≤ Knext * conv H H n := by
    change 0 ≤ conv H H n at hQ
    dsimp only [Knext]
    nlinarith only [mul_nonneg hP hQ]
  have hcub : P * K * conv (conv H H) H n ≤ Knext * conv (conv H H) H n := by
    change 0 ≤ conv (conv H H) H n at hT
    dsimp only [Knext]
    nlinarith only [mul_nonneg (mul_nonneg hP hK) (mul_nonneg hV0 hT), mul_nonneg hP hT]
  have hMul := mul_le_mul_of_nonneg_left hTop hP
  have hstep := hLoc n hnN hn₂
  dsimp only [Enext]
  simp only [div_eq_mul_inv] at hstep hMul ⊢
  linarith only [hstep, hMul, hprev, hquad, hcub]

/-- The exact properties used of a local Sobolev algebra norm, stated separately from
the coefficient and convolution estimates. -/
structure LocalAlgebraNorm (region : Set Plane) (N : Scalar → ℝ) (K : ℝ) where
  admissible : Scalar → Prop
  nonneg : ∀ f, 0 ≤ N f
  congrOn : ∀ {f g : Scalar}, EqOn f g region → N f = N g
  zero : N (fun _ => 0) = 0
  zero_mem : admissible (fun _ => 0)
  add_mem : ∀ {f g}, admissible f → admissible g → admissible (fun p => f p + g p)
  const_mul_mem : ∀ c {f}, admissible f → admissible (fun p => c * f p)
  mul_mem : ∀ {f g}, admissible f → admissible g → admissible (fun p => f p * g p)
  add_le : ∀ {f g}, admissible f → admissible g → N (fun p => f p + g p) ≤ N f + N g
  const_mul : ∀ c f, N (fun p => c * f p) = |c| * N f
  mul_le : ∀ {f g}, admissible f → admissible g → N (fun p => f p * g p) ≤ K * (N f * N g)

private theorem localNorm_sum_mem {ι : Type*} {region : Set Plane} {N : Scalar → ℝ} {K : ℝ}
    (hN : LocalAlgebraNorm region N K) (s : Finset ι) (f : ι → Scalar)
    (hF : ∀ i ∈ s, hN.admissible (f i)) : hN.admissible (fun p => ∑ i ∈ s, f i p) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hN.zero_mem
  | insert i s hnot ih =>
    simp only [Finset.sum_insert hnot]
    exact hN.add_mem (hF i (Finset.mem_insert_self _ _))
      (ih fun j hj => hF j (Finset.mem_insert_of_mem hj))

private theorem localNorm_sum_le {ι : Type*} {region : Set Plane} {N : Scalar → ℝ} {K : ℝ}
    (hN : LocalAlgebraNorm region N K) (s : Finset ι) (f : ι → Scalar)
    (hF : ∀ i ∈ s, hN.admissible (f i)) :
    N (fun p => ∑ i ∈ s, f i p) ≤ ∑ i ∈ s, N (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [hN.zero]
  | insert i s hnot ih =>
    simp only [Finset.sum_insert hnot]
    have htail (j : ι) (hj : j ∈ s) := hF j (Finset.mem_insert_of_mem hj)
    exact (hN.add_le (hF i (Finset.mem_insert_self _ _)) (localNorm_sum_mem hN s f htail)).trans
      (add_le_add le_rfl (ih htail))

/-- The Sobolev product estimate after exact normalization of Leibniz's rule. -/
theorem normalized_product_norm {region : Set Plane} {N : Scalar → ℝ} {K : ℝ}
    (hN : LocalAlgebraNorm region N K) (σ : ℝ) (n : ℕ) {f g : Scalar}
    (hf : ∀ p ∈ region, ContDiffAt ℝ n (fun x => f (x, p.2)) p.1)
    (hg : ∀ p ∈ region, ContDiffAt ℝ n (fun x => g (x, p.2)) p.1)
    (hfMem : ∀ i ≤ n, hN.admissible (normalJet σ i f))
    (hgMem : ∀ i ≤ n, hN.admissible (normalJet σ i g)) :
    N (normalJet σ n (fun p => f p * g p)) ≤ K *
      conv (fun i => N (normalJet σ i f)) (fun i => N (normalJet σ i g)) n := by
  have heq : EqOn (normalJet σ n (fun p => f p * g p))
      (fun p => ∑ i ∈ Finset.range (n + 1), normalJet σ i f p * normalJet σ (n - i) g p) region := by
    intro p hp
    exact normalWeight_mul σ n (hf p hp) (hg p hp)
  rw [hN.congrOn heq]
  have hMem (i : ℕ) (hi : i ∈ Finset.range (n + 1)) :
      hN.admissible (fun p => normalJet σ i f p * normalJet σ (n - i) g p) :=
    hN.mul_mem (hfMem i (Nat.le_of_lt_succ (Finset.mem_range.mp hi))) (hgMem _ (Nat.sub_le _ _))
  apply (localNorm_sum_le hN (Finset.range (n + 1))
    (fun i p => normalJet σ i f p * normalJet σ (n - i) g p) hMem).trans
  unfold conv
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun i hi => hN.mul_le
    (hfMem i (Nat.le_of_lt_succ (Finset.mem_range.mp hi))) (hgMem _ (Nat.sub_le _ _))

private theorem convolution_comm (U V : ℕ → ℝ) (n : ℕ) : conv U V n = conv V U n := by
  unfold conv
  calc
    _ = ∑ i ∈ Finset.range (n + 1), U (n - i) * V (n - (n - i)) := by
      simpa only [Nat.add_sub_cancel] using
        (Finset.sum_range_reflect (fun i => U i * V (n - i)) (n + 1)).symm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro i hi
      have hie : n - (n - i) = i := by have := Finset.mem_range.mp hi; omega
      rw [hie, mul_comm]

private theorem convolution_two_ends (U V : ℕ → ℝ) (n : ℕ) (hn : 1 ≤ n) :
    conv U V n = U 0 * V n + U n * V 0 + conv (positivePart U) (positivePart V) n := by
  have hne : n ≠ 0 := by omega
  calc
    _ = U n * V 0 + conv U (positivePart V) n := convolution_split n
    _ = U n * V 0 + conv (positivePart V) U n := by rw [convolution_comm U (positivePart V)]
    _ = _ := by
      rw [convolution_split (C := positivePart V) (V := U),
        convolution_comm (positivePart V) (positivePart U), positivePart, ite_eq_right hne]
      ring

/-- Quantitative top-order versus positive-index decomposition for two coefficient factors. -/
theorem product_gain_model {U V M A : ℕ → ℝ} {L G : ℝ}
    (hL : 0 ≤ L) (hG : 0 ≤ G) (hM : ∀ i, 0 ≤ M i) (hA : ∀ i, 0 ≤ A i)
    (hV : ∀ i, 0 ≤ V i)
    (hU₀ : U 0 ≤ L) (hV₀ : V 0 ≤ L)
    (hUg : ∀ i, 1 ≤ i → U i ≤ G * (M i / (i : ℝ)))
    (hVg : ∀ i, 1 ≤ i → V i ≤ G * (M i / (i : ℝ)))
    (n : ℕ) (hn : 1 ≤ n) :
    conv U V n ≤ 2 * L * G * (M n / (n : ℝ)) + G ^ 2 * conv (envelope M A) (envelope M A) n := by
  let H := envelope M A
  have hH (i : ℕ) : 0 ≤ H i := by
    unfold H envelope positivePart
    split
    · exact le_rfl
    · exact add_nonneg (hM i) (hA i)
  have hpos (W : ℕ → ℝ) (hW : ∀ i, 1 ≤ i → W i ≤ G * (M i / (i : ℝ))) (i : ℕ) :
      positivePart W i ≤ G * H i := by
    by_cases hi : i = 0
    · simpa only [positivePart, ite_eq_left hi] using mul_nonneg hG (hH i)
    have h1 : 1 ≤ i := by omega
    have h1R : 1 ≤ (i : ℝ) := by exact_mod_cast h1
    have hDiv : M i / (i : ℝ) ≤ M i := by
      simpa using div_le_div_of_nonneg_left (hM i) (show (0 : ℝ) < 1 by norm_num) h1R
    have hCut : M i / (i : ℝ) ≤ H i := hDiv.trans (by
      simpa only [H, envelope, positivePart, ite_eq_right hi] using le_add_of_nonneg_right (hA i))
    simp only [positivePart, ite_eq_right hi]
    exact (hW i h1).trans (mul_le_mul_of_nonneg_left hCut hG)
  have hVpos : ∀ i, 0 ≤ positivePart V i := by
    intro i; unfold positivePart; split
    · exact le_rfl
    · exact hV i
  have hConv : conv (positivePart U) (positivePart V) n ≤ G ^ 2 * conv H H n := by
    calc
      _ ≤ ∑ i ∈ Finset.range (n + 1), (G * H i) * (G * H (n - i)) := by
        apply Finset.sum_le_sum
        intro i _
        exact mul_le_mul (hpos U hUg i) (hpos V hVg (n - i)) (hVpos _) (mul_nonneg hG (hH i))
      _ = ∑ i ∈ Finset.range (n + 1), G ^ 2 * (H i * H (n - i)) := by
        apply Finset.sum_congr rfl
        intro i _
        ring
      _ = _ := by rw [← Finset.mul_sum]; rfl
  have hZ := mul_le_mul hU₀ (hVg n hn) (hV n) hL
  have hT := mul_le_mul (hUg n hn) hV₀ (hV 0) (mul_nonneg hG (div_nonneg (hM n) (Nat.cast_nonneg n)))
  rw [convolution_two_ends U V n hn]
  linarith only [hZ, hT, hConv]

/-- The factors from which every actual chart div/curl coefficient is built. The first
index in `some (i,j)` selects the column of `DY`, the second selects its component. -/
def chartFactor (Y : Plane → Plane) (F : Option (Bool × Bool)) (p : Plane) : ℝ :=
  match F with
  | none => (Y p).1
  | some (false, false) => (fderiv ℝ Y p (1,0)).1
  | some (false, true) => (fderiv ℝ Y p (1,0)).2
  | some (true, false) => (fderiv ℝ Y p (0,1)).1
  | some (true, true) => (fderiv ℝ Y p (0,1)).2

private theorem normalJet_const_mul (σ c : ℝ) (n : ℕ) (f : Scalar) :
    normalJet σ n (fun p => c * f p) = fun p => c * normalJet σ n f p := by
  funext p
  unfold normalJet normalWeight
  rw [iteratedDeriv_const_mul_field]
  ring

/-- All eight actual chart coefficients satisfy the coefficient model used by the recurrence.
The only PDE-specific analytic input is the backward-normal gain for the five chart factors. -/
theorem chart_coefficient_model {region : Set Plane} {N : Scalar → ℝ} {Aalg L G : ℝ}
    {Y : Plane → Plane} {M A : ℕ → ℝ}
    (hN : LocalAlgebraNorm region N Aalg) (hAlg : 0 ≤ Aalg) (hL : 0 ≤ L) (hG : 0 ≤ G)
    (hM : ∀ i, 0 ≤ M i) (hA : ∀ i, 0 ≤ A i) (σ : ℝ) (n : ℕ) (hn : 1 ≤ n)
    (hSmooth : ∀ F p, p ∈ region → ContDiffAt ℝ n (fun x => chartFactor Y F (x,p.2)) p.1)
    (hMem : ∀ F i, i ≤ n → hN.admissible (normalJet σ i (chartFactor Y F)))
    (hZero : ∀ F, N (normalJet σ 0 (chartFactor Y F)) ≤ L)
    (hGain : ∀ F i, 1 ≤ i → N (normalJet σ i (chartFactor Y F)) ≤ G * (M i / (i : ℝ)))
    (ij : Bool × Bool) :
    let K := G + 4 * Aalg * L * G + 2 * Aalg * G ^ 2
    let B := K * (M n / (n : ℝ) + conv (envelope M A) (envelope M A) n)
    N (normalJet σ n (divRow Y ij)) ≤ B ∧ N (normalJet σ n (curlRow Y ij)) ≤ B := by
  intro K B
  have hD : 0 ≤ M n / (n : ℝ) := div_nonneg (hM n) (Nat.cast_nonneg n)
  have hH (i : ℕ) : 0 ≤ envelope M A i := by
    unfold envelope positivePart
    split
    · exact le_rfl
    · exact add_nonneg (hM i) (hA i)
  have hQ := conv_nonneg hH hH n
  have hbSingle : G * (M n / (n : ℝ)) ≤ B := by
    dsimp only [B, K]
    nlinarith only [mul_nonneg hG hQ, mul_nonneg (mul_nonneg (mul_nonneg hAlg hL) hG) hD,
      mul_nonneg (mul_nonneg (mul_nonneg hAlg hL) hG) hQ,
      mul_nonneg (mul_nonneg hAlg (sq_nonneg G)) hD, mul_nonneg (mul_nonneg hAlg (sq_nonneg G)) hQ]
  have hsingle (c : ℝ) (hc : |c| ≤ 1) (F : Option (Bool × Bool)) :
      N (normalJet σ n (fun p => c * chartFactor Y F p)) ≤ B := by
    rw [normalJet_const_mul, hN.const_mul]
    exact ((mul_le_mul_of_nonneg_right hc (hN.nonneg _)).trans_eq (one_mul _)).trans
      ((hGain F n hn).trans hbSingle)
  have hpos (F : Option (Bool × Bool)) : N (normalJet σ n (chartFactor Y F)) ≤ B :=
    (hGain F n hn).trans hbSingle
  have hProd (c : ℝ) (hc : |c| ≤ 2) (F : Option (Bool × Bool)) :
      N (normalJet σ n (fun p => c * (chartFactor Y none p * chartFactor Y F p))) ≤ B := by
    let g := chartFactor Y F
    have hgains := product_gain_model hL hG hM hA
      (fun i => hN.nonneg (normalJet σ i g)) (hZero none) (hZero F) (hGain none) (hGain F) n hn
    have hNorm := normalized_product_norm hN σ n (hSmooth none) (hSmooth F) (hMem none) (hMem F)
    rw [normalJet_const_mul, hN.const_mul]
    calc
      _ ≤ 2 * N (normalJet σ n (fun p => chartFactor Y none p * chartFactor Y F p)) :=
        mul_le_mul_of_nonneg_right hc (hN.nonneg _)
      _ ≤ 2 * (Aalg * (2 * L * G * (M n / (n : ℝ)) + G ^ 2 * conv (envelope M A) (envelope M A) n)) :=
        mul_le_mul_of_nonneg_left (hNorm.trans (mul_le_mul_of_nonneg_left hgains hAlg)) (by norm_num)
      _ ≤ _ := by
        dsimp only [B, K]
        nlinarith only [mul_nonneg hG hD, mul_nonneg hG hQ,
          mul_nonneg (mul_nonneg (mul_nonneg hAlg hL) hG) hQ,
          mul_nonneg (mul_nonneg hAlg (sq_nonneg G)) hD]
  rcases ij with ⟨i,j⟩
  cases i <;> cases j
  · refine ⟨hpos (some (true,true)), ?_⟩
    convert hsingle (-1) (by norm_num) (some (true,false)) using 3
    funext p; simp only [curlRow, chartFactor]; ring
  · refine ⟨?_, hpos (some (false,false))⟩
    convert hsingle (-1) (by norm_num) (some (false,true)) using 3
    funext p; simp only [divRow, chartFactor]; ring
  · refine ⟨?_, ?_⟩
    · convert hsingle (-1) (by norm_num) (some (true,false)) using 3
      funext p; simp only [divRow, chartFactor]; ring
    · convert hProd (-2) (by norm_num) (some (true,true)) using 3
      funext p
      simp only [curlRow, chartFactor]
      ring
  · refine ⟨hpos (some (false,false)), ?_⟩
    convert hProd 2 (by norm_num) (some (false,true)) using 3
    funext p
    simp only [curlRow, chartFactor]
    ring

/-- The row norm estimate obtained directly by applying the Sobolev product law to the
exact normalized PDE commutator. It is the local convolution term in `close_factored_recurrence`. -/
theorem normalized_commuted_row_norm {region : Set Plane} {N : Scalar → ℝ} {K : ℝ}
    (hN : LocalAlgebraNorm region N K) (hK : 0 ≤ K) (σ : ℝ) (n : ℕ)
    {A : Coefficients} {u v R : Scalar} {Cc V : ℕ → ℝ}
    (hA : ∀ p ∈ region, ∀ ij, ContDiffAt ℝ n (fun x => A ij (x, p.2)) p.1)
    (hW : ∀ p ∈ region, ∀ ij : Bool × Bool,
      ContDiffAt ℝ n (fun x => D ij.2 (part u v ij.1) (x, p.2)) p.1)
    (hu : ∀ p ∈ region, MixedJet σ n u p) (hv : ∀ p ∈ region, MixedJet σ n v p)
    (hPDE : ∀ p ∈ region,
      (fun x => applyRow A u v (x, p.2)) =ᶠ[𝓝 p.1] (fun x => R (x, p.2)))
    (hCoeff : ∀ i, 1 ≤ i → i ≤ n → ∀ ij, N (normalJet σ i (A ij)) ≤ Cc i)
    (hField : ∀ j ≤ n, ∀ k : Bool,
      N (D k (normalJet σ j u)) ≤ V j ∧ N (D k (normalJet σ j v)) ≤ V j)
    (hCMem : ∀ i, 1 ≤ i → i ≤ n → ∀ ij, hN.admissible (normalJet σ i (A ij)))
    (hFMem : ∀ j ≤ n, ∀ k : Bool,
      hN.admissible (D k (normalJet σ j u)) ∧ hN.admissible (D k (normalJet σ j v)))
    (hRMem : hN.admissible (normalJet σ n R)) :
    N (applyRow A (normalJet σ n u) (normalJet σ n v)) ≤
      N (normalJet σ n R) + 4 * K * conv (positivePart Cc) V n := by
  let term (i : ℕ) : Scalar := applyRow (fun ij => normalJet σ i (A ij))
    (normalJet σ (n - i) u) (normalJet σ (n - i) v)
  let atom (i : ℕ) (ij : Bool × Bool) : Scalar := fun p => normalJet σ i (A ij) p *
    D ij.2 (part (normalJet σ (n - i) u) (normalJet σ (n - i) v) ij.1) p
  have hDmem (i : ℕ) (ij : Bool × Bool) :
      hN.admissible (D ij.2 (part (normalJet σ (n - i) u) (normalJet σ (n - i) v) ij.1)) := by
    by_cases hi' : ij.1
    · simpa [part, hi'] using (hFMem (n - i) (Nat.sub_le n i) ij.2).2
    · simpa [part, hi'] using (hFMem (n - i) (Nat.sub_le n i) ij.2).1
  have hAtom (i : ℕ) (hi : 1 ≤ i) (hin : i ≤ n) (ij : Bool × Bool) : hN.admissible (atom i ij) :=
    hN.mul_mem (hCMem i hi hin ij) (hDmem i ij)
  have hTerm (i : ℕ) (hi : 1 ≤ i) (hin : i ≤ n) : hN.admissible (term i) :=
    localNorm_sum_mem hN Finset.univ (atom i) (fun ij _ => hAtom i hi hin ij)
  have hTerm' (j : ℕ) (hj : j ∈ Finset.range n) : hN.admissible (term (j + 1)) :=
    hTerm (j + 1) (by omega) (by have := Finset.mem_range.mp hj; omega)
  have hrow (i : ℕ) (hi : 1 ≤ i) (hin : i ≤ n) : N (term i) ≤ 4 * K * (Cc i * V (n - i)) := by
    have hCc : 0 ≤ Cc i := (hN.nonneg _).trans (hCoeff i hi hin (false,false))
    have hDer (ij : Bool × Bool) :
        N (D ij.2 (part (normalJet σ (n - i) u) (normalJet σ (n - i) v) ij.1)) ≤ V (n - i) := by
      by_cases hi' : ij.1
      · simpa [part, hi'] using (hField (n - i) (Nat.sub_le n i) ij.2).2
      · simpa [part, hi'] using (hField (n - i) (Nat.sub_le n i) ij.2).1
    change N (fun p => ∑ ij : Bool × Bool, atom i ij p) ≤ _
    calc
      _ ≤ ∑ ij : Bool × Bool, N (atom i ij) :=
        localNorm_sum_le hN Finset.univ (atom i) (fun ij _ => hAtom i hi hin ij)
      _ ≤ ∑ _ij : Bool × Bool, K * (Cc i * V (n - i)) := by
        apply Finset.sum_le_sum
        intro ij _
        exact (hN.mul_le (hCMem i hi hin ij) (hDmem i ij)).trans (mul_le_mul_of_nonneg_left
          (mul_le_mul (hCoeff i hi hin ij) (hDer ij) (hN.nonneg _) hCc) hK)
      _ = _ := by simp; ring
  have hsum : N (fun p => ∑ j ∈ Finset.range n, term (j + 1) p) ≤
      4 * K * conv (positivePart Cc) V n := by
    calc
      _ ≤ ∑ j ∈ Finset.range n, N (term (j + 1)) := localNorm_sum_le hN _ _ hTerm'
      _ ≤ ∑ j ∈ Finset.range n, 4 * K * (Cc (j + 1) * V (n - (j + 1))) := by
        apply Finset.sum_le_sum
        intro j hj
        exact hrow (j + 1) (by omega) (by have := Finset.mem_range.mp hj; omega)
      _ = _ := by
        unfold conv
        rw [Finset.sum_range_succ']
        simp [positivePart, ← Finset.mul_sum]
  have hEq : EqOn (applyRow A (normalJet σ n u) (normalJet σ n v))
      (fun p => normalJet σ n R p + (-1 : ℝ) * (∑ j ∈ Finset.range n, term (j + 1) p)) region := by
    intro p hp
    rw [normalJet_commuted_row σ n (hA p hp) (hW p hp) (hu p hp) (hv p hp) (hPDE p hp)]
    dsimp only [term]
    ring
  rw [hN.congrOn hEq]
  apply (hN.add_le hRMem (hN.const_mul_mem (-1) (localNorm_sum_mem hN _ _ hTerm'))).trans
  rw [hN.const_mul]
  simp only [abs_neg, abs_one, one_mul]
  exact add_le_add le_rfl hsum

#print axioms normalWeight_mul
#print axioms normalWeight_three
#print axioms normalJet_row
#print axioms normalJet_commuted_row
#print axioms commutator_majorant
#print axioms close_factored_recurrence
#print axioms normalized_product_norm
#print axioms product_gain_model
#print axioms chart_coefficient_model
#print axioms normalized_commuted_row_norm

end
end CriticalEuler.TransverseRecurrence
