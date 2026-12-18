import ChartElliptic

/-! Integer-order interior div–curl estimates in the smooth area chart. -/

open Set MeasureTheory Filter
open scoped Topology ContDiff BigOperators

namespace CriticalEuler.InteriorElliptic

open EllipticEnergy ChartElliptic

noncomputable section

/-- The two Cartesian coordinate derivatives. -/
def D (i : Bool) (u : Scalar) : Scalar := if i then second u else first u

private theorem D_add (i : Bool) {u v : Scalar} {p : Plane}
    (hu : DifferentiableAt ℝ u p) (hv : DifferentiableAt ℝ v p) :
    D i (fun x => u x + v x) p = D i u p + D i v p := by
  cases i
  · exact (hasDerivAt_first (hu.add hv)).unique ((hasDerivAt_first hu).add (hasDerivAt_first hv))
  · exact (hasDerivAt_second (hu.add hv)).unique ((hasDerivAt_second hu).add (hasDerivAt_second hv))

private theorem D_mul (i : Bool) {u v : Scalar} {p : Plane}
    (hu : DifferentiableAt ℝ u p) (hv : DifferentiableAt ℝ v p) :
    D i (fun x => u x * v x) p = D i u p * v p + u p * D i v p := by
  cases i
  · exact (hasDerivAt_first (hu.mul hv)).unique ((hasDerivAt_first hu).mul (hasDerivAt_first hv))
  · exact (hasDerivAt_second (hu.mul hv)).unique ((hasDerivAt_second hu).mul (hasDerivAt_second hv))

private theorem D_smooth {n : ℕ} (i : Bool) {u : Scalar} {p : Plane}
    (hu : ContDiffAt ℝ ((n : WithTop ℕ∞) + 1) u p) : ContDiffAt ℝ n (D i u) p := by
  cases i
  · exact (hu.fderiv_right le_rfl).clm_apply contDiffAt_const
  · exact (hu.fderiv_right le_rfl).clm_apply contDiffAt_const

private theorem D_comm (i j : Bool) {u : Scalar} {p : Plane} (hu : ContDiffAt ℝ 2 u p) :
    D i (D j u) p = D j (D i u) p := by
  cases i <;> cases j
  · rfl
  · exact first_second hu
  · exact (first_second hu).symm
  · rfl

/-- The coefficients of one row of the chart div–curl operator. -/
abbrev Coefficients := (Bool × Bool) → Scalar

private def field (u v : Scalar) (i : Bool) : Scalar := if i then v else u

/-- Apply a first-order row to two scalar components. The first index selects the component
and the second index selects its coordinate derivative. -/
def applyRow (A : Coefficients) (u v : Scalar) (p : Plane) : ℝ :=
  ∑ ij : Bool × Bool, A ij p * D ij.2 (field u v ij.1) p

/-- The divergence row obtained from the inverse Jacobian of the area chart. -/
def divRow (Y : Plane → Plane) : Coefficients := fun (i,j) p =>
  match i, j with
  | false, false => (fderiv ℝ Y p (0,1)).2
  | false, true => -(fderiv ℝ Y p (1,0)).2
  | true, false => -(fderiv ℝ Y p (0,1)).1
  | true, true => (fderiv ℝ Y p (1,0)).1

/-- The curl row obtained from the same inverse Jacobian and the physical coefficient `2S`. -/
def curlRow (Y : Plane → Plane) : Coefficients := fun (i,j) p =>
  match i, j with
  | false, false => -(fderiv ℝ Y p (0,1)).1
  | false, true => (fderiv ℝ Y p (1,0)).1
  | true, false => -2 * (Y p).1 * (fderiv ℝ Y p (0,1)).2
  | true, true => 2 * (Y p).1 * (fderiv ℝ Y p (1,0)).2

private theorem row_div (Y : Plane → Plane) (u v : Scalar) : applyRow (divRow Y) u v = chartDivergence Y u v := by
  funext p
  simp [applyRow, Fintype.sum_prod_type, field, D, divRow, chartDivergence, pullFirst, pullSecond]
  ring

private theorem row_curl (Y : Plane → Plane) (u v : Scalar) : applyRow (curlRow Y) u v = chartCurl Y u v := by
  funext p
  simp [applyRow, Fintype.sum_prod_type, field, D, curlRow, chartCurl, pullFirst, pullSecond]
  ring

private theorem col_smooth {Y : Plane → Plane} {p e : Plane} (hY : ContDiffAt ℝ 3 Y p) :
    ContDiffAt ℝ 2 (fun x => fderiv ℝ Y x e) p :=
  (hY.fderiv_right (by norm_num : 2 + 1 ≤ (3 : WithTop ℕ∞))).clm_apply contDiffAt_const

private theorem divRow_smooth {Y : Plane → Plane} {p : Plane} (hY : ContDiffAt ℝ 3 Y p) (ij : Bool × Bool) :
    ContDiffAt ℝ 2 (divRow Y ij) p := by
  rcases ij with ⟨i,j⟩
  cases i <;> cases j
  · exact contDiffAt_snd.comp p (col_smooth hY)
  · exact (contDiffAt_snd.comp p (col_smooth hY)).neg
  · exact (contDiffAt_fst.comp p (col_smooth hY)).neg
  · exact contDiffAt_fst.comp p (col_smooth hY)

private theorem curlRow_smooth {Y : Plane → Plane} {p : Plane} (hY : ContDiffAt ℝ 3 Y p) (ij : Bool × Bool) :
    ContDiffAt ℝ 2 (curlRow Y ij) p := by
  rcases ij with ⟨i,j⟩
  have hS := contDiffAt_fst.comp p (hY.of_le (by norm_num : (2 : WithTop ℕ∞) ≤ 3))
  cases i <;> cases j
  · exact (contDiffAt_fst.comp p (col_smooth hY)).neg
  · exact contDiffAt_fst.comp p (col_smooth hY)
  · exact (contDiffAt_const.mul hS).mul (contDiffAt_snd.comp p (col_smooth hY))
  · exact (contDiffAt_const.mul hS).mul (contDiffAt_snd.comp p (col_smooth hY))

private theorem D_sum {ι : Type*} [Fintype ι] (i : Bool) {u : ι → Scalar} {p : Plane}
    (hu : ∀ j, DifferentiableAt ℝ (u j) p) :
    D i (fun x => ∑ j, u j x) p = ∑ j, D i (u j) p := by
  cases i <;> simp [D, first, second, fderiv_fun_sum (fun j _ => hu j)]

private theorem field_D (i j : Bool) (u v : Scalar) : field (D j u) (D j v) i = D j (field u v i) := by
  cases i <;> rfl

private theorem applyRow_smooth {n : ℕ} {A : Coefficients} {u v : Scalar} {p : Plane}
    (hA : ∀ ij, ContDiffAt ℝ n (A ij) p)
    (hu : ContDiffAt ℝ ((n : WithTop ℕ∞) + 1) u p)
    (hv : ContDiffAt ℝ ((n : WithTop ℕ∞) + 1) v p) : ContDiffAt ℝ n (applyRow A u v) p := by
  change ContDiffAt ℝ n (fun x => ∑ ij, A ij x * D ij.2 (field u v ij.1) x) p
  apply ContDiffAt.sum (f := fun ij x => A ij x * D ij.2 (field u v ij.1) x)
  intro ij hij
  apply (hA ij).mul
  apply D_smooth
  by_cases hi : ij.1
  · simpa [field, hi] using hv
  · simpa [field, hi] using hu

/-- First-order commutator, with the coefficient derivative kept explicitly. -/
theorem D_applyRow (i : Bool) {A : Coefficients} {u v : Scalar} {p : Plane}
    (hA : ∀ ij, DifferentiableAt ℝ (A ij) p) (hu : ContDiffAt ℝ 2 u p) (hv : ContDiffAt ℝ 2 v p) :
    D i (applyRow A u v) p = applyRow A (D i u) (D i v) p + applyRow (fun ij => D i (A ij)) u v p := by
  have hfield (j : Bool) : ContDiffAt ℝ 2 (field u v j) p := by cases j <;> assumption
  unfold applyRow
  rw [D_sum (u := fun ij x => A ij x * D ij.2 (field u v ij.1) x) i
    (fun ij => (hA ij).mul ((D_smooth (n := 1) ij.2 (hfield ij.1)).differentiableAt one_ne_zero))]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro ij _
  rw [D_mul (u := A ij) (v := D ij.2 (field u v ij.1)) i (hA ij) ((D_smooth (n := 1) ij.2 (hfield ij.1)).differentiableAt one_ne_zero),
    field_D, D_comm i ij.2 (hfield ij.1)]
  ring

/-- The second-order commutator, using only first and second coefficient derivatives. -/
theorem D_D_applyRow (i j : Bool) {A : Coefficients} {u v : Scalar} {p : Plane}
    (hA : ∀ ij, ContDiffAt ℝ 2 (A ij) p) (hu : ContDiffAt ℝ 3 u p) (hv : ContDiffAt ℝ 3 v p) :
    D i (D j (applyRow A u v)) p =
      applyRow A (D i (D j u)) (D i (D j v)) p +
      applyRow (fun ij => D i (A ij)) (D j u) (D j v) p +
      applyRow (fun ij => D j (A ij)) (D i u) (D i v) p +
      applyRow (fun ij => D i (D j (A ij))) u v p := by
  have hAv : ∀ ij, DifferentiableAt ℝ (A ij) p := fun ij => (hA ij).differentiableAt (by norm_num)
  have hA₁ : ∀ ij, ContDiffAt ℝ 1 (A ij) p := fun ij => (hA ij).of_le (by norm_num)
  have hu₂ : ContDiffAt ℝ 2 u p := hu.of_le (by norm_num)
  have hv₂ : ContDiffAt ℝ 2 v p := hv.of_le (by norm_num)
  have hud : ContDiffAt ℝ 2 (D j u) p := D_smooth j hu
  have hvd : ContDiffAt ℝ 2 (D j v) p := D_smooth j hv
  have hAd : ∀ ij, ContDiffAt ℝ 1 (D j (A ij)) p := fun ij => D_smooth j (hA ij)
  have hAu : ContDiffAt ℝ 1 (applyRow A (D j u) (D j v)) p :=
    applyRow_smooth hA₁ hud hvd
  have hAdW : ContDiffAt ℝ 1 (applyRow (fun ij => D j (A ij)) u v) p :=
    applyRow_smooth hAd hu₂ hv₂
  have hEq : D j (applyRow A u v) =ᶠ[𝓝 p]
      (fun x => applyRow A (D j u) (D j v) x + applyRow (fun ij => D j (A ij)) u v x) := by
    have hneighA (ij : Bool × Bool) : ∀ᶠ x in 𝓝 p, DifferentiableAt ℝ (A ij) x :=
      ((hA₁ ij).eventually (by norm_num)).mono fun _ h => h.differentiableAt one_ne_zero
    have hneighU : ∀ᶠ x in 𝓝 p, ContDiffAt ℝ 2 u x := hu₂.eventually (by norm_num)
    have hneighV : ∀ᶠ x in 𝓝 p, ContDiffAt ℝ 2 v x := hv₂.eventually (by norm_num)
    have hneighA' : ∀ᶠ x in 𝓝 p, ∀ ij, DifferentiableAt ℝ (A ij) x := eventually_all.2 hneighA
    filter_upwards [hneighA', hneighU, hneighV] with x hxA hxU hxV
    exact D_applyRow j hxA hxU hxV
  have hLeft : D i (D j (applyRow A u v)) p = D i
      (fun x => applyRow A (D j u) (D j v) x + applyRow (fun ij => D j (A ij)) u v x) p := by
    cases i
    · change fderiv ℝ (D j (applyRow A u v)) p (1,0) = _
      rw [hEq.fderiv_eq]
      rfl
    · change fderiv ℝ (D j (applyRow A u v)) p (0,1) = _
      rw [hEq.fderiv_eq]
      rfl
  rw [hLeft, D_add i (hAu.differentiableAt one_ne_zero) (hAdW.differentiableAt one_ne_zero),
    D_applyRow i hAv hud hvd, D_applyRow i (fun ij => (hAd ij).differentiableAt one_ne_zero) hu₂ hv₂]
  ring

/-- The ordered Cartesian derivatives of orders zero, one, and two. Ordered mixed
partials are retained with multiplicity, giving an equivalent integer-order norm. -/
abbrev JetIndex := Option (Bool ⊕ (Bool × Bool))

def jet : JetIndex → Scalar → Scalar
  | none, f => f
  | some (.inl i), f => D i f
  | some (.inr (i,j)), f => D i (D j f)

def pairSquares (u v : Scalar) (p : Plane) : ℝ := u p ^ 2 + v p ^ 2

def H2Squares (u v : Scalar) (p : Plane) : ℝ :=
  ∑ J : JetIndex, pairSquares (jet J u) (jet J v) p

def H3Squares (u v : Scalar) (p : Plane) : ℝ :=
  pairSquares u v p + ∑ J : JetIndex, gradientSquares (jet J u) (jet J v) p

private theorem jet_smooth (J : JetIndex) {u : Scalar} {p : Plane} (hu : ContDiffAt ℝ 4 u p) :
    ContDiffAt ℝ 2 (jet J u) p := by
  rcases J with _ | J
  · exact hu.of_le (by norm_num)
  · rcases J with i | ⟨i,j⟩
    · exact D_smooth i (hu.of_le (by norm_num))
    · exact D_smooth i (D_smooth (n := 3) j hu)

private theorem jet_mass_le (J : JetIndex) (u v : Scalar) (p : Plane) :
    pairSquares (jet J u) (jet J v) p ≤ H2Squares u v p :=
  Finset.single_le_sum (f := fun I => pairSquares (jet I u) (jet I v) p)
    (fun _ _ => add_nonneg (sq_nonneg _) (sq_nonneg _)) (Finset.mem_univ J)

private theorem H2Squares_nonneg (u v : Scalar) (p : Plane) : 0 ≤ H2Squares u v p :=
  Finset.sum_nonneg fun _ _ => add_nonneg (sq_nonneg _) (sq_nonneg _)

private theorem gradient_as_pairJets (u v : Scalar) (p : Plane) :
    gradientSquares u v p = pairSquares (D false u) (D false v) p +
      pairSquares (D true u) (D true v) p := by
  simp only [gradientSquares, pairSquares, D, Bool.false_eq_true, ↓reduceIte]
  ring

private theorem grad_le_H2 (u v : Scalar) (p : Plane) :
    gradientSquares u v p ≤ 2 * H2Squares u v p := by
  rw [gradient_as_pairJets]
  have h₀ := jet_mass_le (some (.inl false)) u v p
  have h₁ := jet_mass_le (some (.inl true)) u v p
  unfold jet at h₀ h₁
  linarith

private theorem grad_D_le_H2 (i : Bool) (u v : Scalar) (p : Plane) :
    gradientSquares (D i u) (D i v) p ≤ 2 * H2Squares u v p := by
  rw [gradient_as_pairJets]
  have h₀ := jet_mass_le (some (.inr (false,i))) u v p
  have h₁ := jet_mass_le (some (.inr (true,i))) u v p
  unfold jet at h₀ h₁
  linarith

private theorem coefficient_square_bound {A : Coefficients} {u v : Scalar} {p : Plane} {C : ℝ}
    (hA : ∀ ij, |A ij p| ≤ C) : (applyRow A u v p) ^ 2 ≤ 4 * C ^ 2 * gradientSquares u v p := by
  have hCoef : (∑ ij : Bool × Bool, (A ij p) ^ 2) ≤ 4 * C ^ 2 := by
    calc
      _ ≤ ∑ _ij : Bool × Bool, C ^ 2 := Finset.sum_le_sum fun ij _ => by
        simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hA ij) 2
      _ = _ := by simp
  have hgrad : (∑ ij : Bool × Bool, D ij.2 (field u v ij.1) p ^ 2) = gradientSquares u v p := by
    simp [Fintype.sum_prod_type, Fintype.univ_bool, D, field, gradientSquares]
    ring
  unfold applyRow
  exact (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun ij : Bool × Bool => A ij p)
      (fun ij : Bool × Bool => D ij.2 (field u v ij.1) p)).trans (by
    rw [hgrad]
    exact mul_le_mul_of_nonneg_right hCoef (by unfold gradientSquares; positivity))

private theorem sq_sub_three_le (a b c d : ℝ) :
    (a - b - c - d) ^ 2 ≤ 4 * (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) := by
  nlinarith only [sq_nonneg (a + b), sq_nonneg (a + c), sq_nonneg (a + d),
    sq_nonneg (b - c), sq_nonneg (b - d), sq_nonneg (c - d)]

private theorem jet_row_square_bound (J : JetIndex) {A : Coefficients} {u v : Scalar}
    {p : Plane} {C : ℝ} {L M : Scalar}
    (hL : L = applyRow A u v) (hA : ∀ ij, ContDiffAt ℝ 2 (A ij) p)
    (hu : ContDiffAt ℝ 3 u p) (hv : ContDiffAt ℝ 3 v p)
    (hC₁ : ∀ k ij, |D k (A ij) p| ≤ C)
    (hC₂ : ∀ k l ij, |D k (D l (A ij)) p| ≤ C) :
    (applyRow A (jet J u) (jet J v) p) ^ 2 ≤
      4 * H2Squares L M p + 96 * C ^ 2 * H2Squares u v p := by
  have hbase : (jet J L p) ^ 2 ≤ H2Squares L M p := by
    have h := jet_mass_le J L M p
    unfold pairSquares at h
    linarith [sq_nonneg (jet J M p)]
  have hLnon := H2Squares_nonneg L M p
  have hWnon := H2Squares_nonneg u v p
  have hCoeff (A' : Coefficients) (U V : Scalar) (hA' : ∀ ij, |A' ij p| ≤ C)
      (hG : gradientSquares U V p ≤ 2 * H2Squares u v p) :
      (applyRow A' U V p) ^ 2 ≤ 8 * C ^ 2 * H2Squares u v p := by
    have h := (coefficient_square_bound hA').trans
      (mul_le_mul_of_nonneg_left hG (show 0 ≤ 4 * C ^ 2 by positivity))
    convert h using 1
    ring
  rcases J with _ | J
  · change (applyRow A u v p) ^ 2 ≤ _
    change L p ^ 2 ≤ H2Squares L M p at hbase
    rw [← hL]
    linarith [show 0 ≤ C ^ 2 * H2Squares u v p by positivity]
  · rcases J with i | ⟨i,j⟩
    · have hID := D_applyRow i (fun ij => (hA ij).differentiableAt (by norm_num))
        (hu.of_le (by norm_num)) (hv.of_le (by norm_num))
      have heq : applyRow A (D i u) (D i v) p =
          jet (some (.inl i)) L p - applyRow (fun ij => D i (A ij)) u v p := by
        rw [hL]
        change _ = D i (applyRow A u v) p - _
        linarith only [hID]
      have hE := hCoeff (fun ij => D i (A ij)) u v (hC₁ i) (grad_le_H2 u v p)
      change (applyRow A (D i u) (D i v) p) ^ 2 ≤ _
      rw [heq]
      have hSq := sq_sub_three_le (jet (some (.inl i)) L p)
        (applyRow (fun ij => D i (A ij)) u v p) 0 0
      norm_num at hSq
      linarith [show 0 ≤ C ^ 2 * H2Squares u v p by positivity]
    · have hID := D_D_applyRow i j hA hu hv
      let e₁ := applyRow (fun ij => D i (A ij)) (D j u) (D j v) p
      let e₂ := applyRow (fun ij => D j (A ij)) (D i u) (D i v) p
      let e₃ := applyRow (fun ij => D i (D j (A ij))) u v p
      have heq : applyRow A (D i (D j u)) (D i (D j v)) p =
          jet (some (.inr (i,j))) L p - e₁ - e₂ - e₃ := by
        rw [hL]
        change _ = D i (D j (applyRow A u v)) p - e₁ - e₂ - e₃
        dsimp only [e₁, e₂, e₃]
        linarith only [hID]
      have hE₁ : e₁ ^ 2 ≤ 8 * C ^ 2 * H2Squares u v p :=
        hCoeff _ _ _ (hC₁ i) (grad_D_le_H2 j u v p)
      have hE₂ : e₂ ^ 2 ≤ 8 * C ^ 2 * H2Squares u v p :=
        hCoeff _ _ _ (hC₁ j) (grad_D_le_H2 i u v p)
      have hE₃ : e₃ ^ 2 ≤ 8 * C ^ 2 * H2Squares u v p :=
        hCoeff _ _ _ (hC₂ i j) (grad_le_H2 u v p)
      change (applyRow A (D i (D j u)) (D i (D j v)) p) ^ 2 ≤ _
      rw [heq]
      exact (sq_sub_three_le _ _ _ _).trans (by linarith only [hbase, hE₁, hE₂, hE₃])

/-- The actual operator on each differentiated field is controlled by derivatives of its
right-hand side through order two and lower-order field derivatives. -/
theorem jet_operator_square_bound (J : JetIndex) {Y : Plane → Plane} {u v : Scalar}
    {p : Plane} {C : ℝ} (hY : ContDiffAt ℝ 3 Y p)
    (hu : ContDiffAt ℝ 3 u p) (hv : ContDiffAt ℝ 3 v p)
    (hC₁ : ∀ (k : Bool) ij, |D k (divRow Y ij) p| ≤ C ∧ |D k (curlRow Y ij) p| ≤ C)
    (hC₂ : ∀ (k l : Bool) ij, |D k (D l (divRow Y ij)) p| ≤ C ∧ |D k (D l (curlRow Y ij)) p| ≤ C) :
    chartOperatorSquares Y (jet J u) (jet J v) p ≤
      8 * H2Squares (chartDivergence Y u v) (chartCurl Y u v) p + 192 * C ^ 2 * H2Squares u v p := by
  have hDiv := jet_row_square_bound (M := chartCurl Y u v) J (row_div Y u v).symm
    (divRow_smooth hY) hu hv (fun k ij => (hC₁ k ij).1) (fun k l ij => (hC₂ k l ij).1)
  have hCurl := jet_row_square_bound (M := chartDivergence Y u v) J (row_curl Y u v).symm
    (curlRow_smooth hY) hu hv (fun k ij => (hC₁ k ij).2) (fun k l ij => (hC₂ k l ij).2)
  have hSwap : H2Squares (chartCurl Y u v) (chartDivergence Y u v) p =
      H2Squares (chartDivergence Y u v) (chartCurl Y u v) p := by
    unfold H2Squares pairSquares
    apply Finset.sum_congr rfl
    intro k _
    ring
  rw [hSwap] at hCurl
  rw [row_div Y (jet J u) (jet J v)] at hDiv
  rw [row_curl Y (jet J u) (jet J v)] at hCurl
  unfold chartOperatorSquares
  linarith only [hDiv, hCurl]

private theorem jet_continuousAt (J : JetIndex) {u : Scalar} {p : Plane}
    (hu : ContDiffAt ℝ 2 u p) : ContinuousAt (jet J u) p := by
  rcases J with _ | J
  · exact hu.continuousAt
  · rcases J with i | ⟨i,j⟩
    · exact (D_smooth (n := 1) i hu).continuousAt
    · exact (D_smooth (n := 0) i (D_smooth (n := 1) j hu)).continuousAt

private theorem H2Squares_integrable {u v : Scalar} {l r : Plane}
    (hu : ∀ p ∈ Icc l r, ContDiffAt ℝ 2 u p) (hv : ∀ p ∈ Icc l r, ContDiffAt ℝ 2 v p) :
    IntegrableOn (H2Squares u v) (Icc l r) := by
  unfold IntegrableOn H2Squares
  apply integrable_finset_sum
  intro J _
  apply ContinuousOn.integrableOn_compact isCompact_Icc
  intro p hp
  exact (((jet_continuousAt J (hu p hp)).pow 2).add
    ((jet_continuousAt J (hv p hp)).pow 2)).continuousWithinAt

private theorem jet_gradient_continuousAt (J : JetIndex) {u v : Scalar} {p : Plane}
    (hu : ContDiffAt ℝ 4 u p) (hv : ContDiffAt ℝ 4 v p) :
    ContinuousAt (gradientSquares (jet J u) (jet J v)) p := by
  have hu' := jet_smooth J hu
  have hv' := jet_smooth J hv
  exact ((((first_smooth hu').continuousAt.pow 2).add
    ((second_smooth hu').continuousAt.pow 2)).add ((first_smooth hv').continuousAt.pow 2)).add
    ((second_smooth hv').continuousAt.pow 2)

private theorem mul_gradient_continuousAt {χ u v : Scalar} {p : Plane}
    (hχ : ContDiffAt ℝ 2 χ p) (hu : ContDiffAt ℝ 2 u p) (hv : ContDiffAt ℝ 2 v p) :
    ContinuousAt (gradientSquares (fun x => χ x * u x) (fun x => χ x * v x)) p := by
  have hu' := hχ.mul hu
  have hv' := hχ.mul hv
  exact ((((first_smooth hu').continuousAt.pow 2).add
    ((second_smooth hu').continuousAt.pow 2)).add ((first_smooth hv').continuousAt.pow 2)).add
    ((second_smooth hv').continuousAt.pow 2)

/-- A smooth physical zero extension of a chart test field. The chart identities are germs so
that the equalities also identify derivatives along the rectangle edges. -/
structure SmoothExtension (Y : Plane → Plane) (a b l r : Plane) (u v : Scalar) where
  uPhysical : Scalar
  vPhysical : Scalar
  uSmooth : ContDiff ℝ 2 uPhysical
  vSmooth : ContDiff ℝ 2 vPhysical
  zeroTrace : ZeroTrace uPhysical a b
  uZero : ∀ q ∉ Y '' Icc l r, uPhysical q = 0
  vZero : ∀ q ∉ Y '' Icc l r, vPhysical q = 0
  uPull : ∀ p ∈ Icc l r, (uPhysical ∘ Y) =ᶠ[𝓝 p] u
  vPull : ∀ p ∈ Icc l r, (vPhysical ∘ Y) =ᶠ[𝓝 p] v

private theorem rect_mono {a b : Plane} {f g : Scalar}
    (hf : IntegrableOn f (Icc a b)) (hg : IntegrableOn g (Icc a b))
    (hle : ∀ p ∈ Icc a b, f p ≤ g p) : (∫ p in Icc a b, f p) ≤ ∫ p in Icc a b, g p :=
  integral_mono_ae hf hg ((ae_restrict_iff' measurableSet_Icc).mpr (Eventually.of_forall hle))

private theorem rect_restrict {a b l r : Plane} {f : Scalar}
    (hf : IntegrableOn f (Icc l r)) (hn : ∀ p, 0 ≤ f p) (hsub : Icc a b ⊆ Icc l r) :
    (∫ p in Icc a b, f p) ≤ ∫ p in Icc l r, f p :=
  setIntegral_mono_set hf (Eventually.of_forall hn) (Eventually.of_forall hsub)

private theorem coefficient_row_contDiffAt {Y : Plane → Plane} {u v : Scalar} {p : Plane}
    (hY : ContDiffAt ℝ 3 Y p) (hu : ContDiffAt ℝ 3 u p) (hv : ContDiffAt ℝ 3 v p) :
    ContDiffAt ℝ 2 (chartDivergence Y u v) p ∧ ContDiffAt ℝ 2 (chartCurl Y u v) p := by
  rw [← row_div Y u v, ← row_curl Y u v]
  exact ⟨applyRow_smooth (divRow_smooth hY) hu hv, applyRow_smooth (curlRow_smooth hY) hu hv⟩

private theorem chartOperator_continuousAt {Y : Plane → Plane} {u v : Scalar} {p : Plane}
    (hY : ContDiffAt ℝ 3 Y p) (hu : ContDiffAt ℝ 2 u p) (hv : ContDiffAt ℝ 2 v p) :
    ContinuousAt (chartOperatorSquares Y u v) p := by
  have hd : ContDiffAt ℝ 1 (chartDivergence Y u v) p := by
    rw [← row_div]
    exact applyRow_smooth (fun ij => (divRow_smooth hY ij).of_le (by norm_num)) hu hv
  have hc : ContDiffAt ℝ 1 (chartCurl Y u v) p := by
    rw [← row_curl]
    exact applyRow_smooth (fun ij => (curlRow_smooth hY ij).of_le (by norm_num)) hu hv
  exact (hd.continuousAt.pow 2).add (hc.continuousAt.pow 2)

private theorem cutoffError_continuousAt {Y : Plane → Plane} {χ u v : Scalar} {p : Plane}
    (hY : ContDiffAt ℝ 3 Y p) (hχ : ContDiffAt ℝ 2 χ p)
    (hu : ContinuousAt u p) (hv : ContinuousAt v p) :
    ContinuousAt (cutoffErrorSquares Y χ u v) p := by
  have hS : ContinuousAt (pullFirst Y χ) p := by
    unfold pullFirst
    exact (((col_smooth hY).continuousAt.snd).mul (first_smooth hχ).continuousAt).sub
      (((col_smooth hY).continuousAt.snd).mul (second_smooth hχ).continuousAt)
  have hZ : ContinuousAt (pullSecond Y χ) p := by
    unfold pullSecond
    exact (((col_smooth hY).continuousAt.fst).neg.mul (first_smooth hχ).continuousAt).add
      (((col_smooth hY).continuousAt.fst).mul (second_smooth hχ).continuousAt)
  have hd : ContinuousAt (cutoffDivError Y χ u v) p := (hS.mul hu).add (hZ.mul hv)
  have hc : ContinuousAt (cutoffCurlError Y χ u v) p :=
    (hZ.mul hu).sub (((continuousAt_const.mul hY.continuousAt.fst).mul hS).mul hv)
  exact (hd.pow 2).add (hc.pow 2)

/-- Local squared `H³` div–curl estimate in the area chart. `C` bounds the first and second
coefficient derivatives, `G` bounds the first cutoff derivative, and `K` bounds `DY`. The
`extensions` are the smooth physical zero extensions of the cutoff fields through order two.
The only cutoff loss is quadratic in `G`, hence linear in `G` in the norm estimate. -/
theorem interior_H3_squared {Y : Plane → Plane} {l r a b l' r' : Plane} {χ u v : Scalar}
    (h : AreaChart Y l r) (hab : a ≤ b) (hbox : Y '' Icc l r ⊆ Icc a b)
    (hsub : Icc l' r' ⊆ Icc l r)
    (hY₃ : ∀ p ∈ Icc l r, ContDiffAt ℝ 3 Y p)
    (hχ : ∀ p ∈ Icc l r, ContDiffAt ℝ 2 χ p)
    (hu : ∀ p ∈ Icc l r, ContDiffAt ℝ 4 u p) (hv : ∀ p ∈ Icc l r, ContDiffAt ℝ 4 v p)
    (hOne : ∀ p ∈ Icc l' r', χ =ᶠ[𝓝 p] (fun _ => 1))
    (hχAbs : ∀ p ∈ Icc l r, |χ p| ≤ 1)
    (extensions : ∀ J : JetIndex, SmoothExtension Y a b l r
      (fun p => χ p * jet J u p) (fun p => χ p * jet J v p))
    {m K C G : ℝ} (hm : 0 < m) (hma : m ≤ a.1)
    (hK : ∀ p ∈ Icc l r, ‖fderiv ℝ Y p‖ ≤ K)
    (hG : ∀ p ∈ Icc l r, first χ p ^ 2 + second χ p ^ 2 ≤ G ^ 2)
    (hC₁ : ∀ p ∈ Icc l r, ∀ (k : Bool) ij,
      |D k (divRow Y ij) p| ≤ C ∧ |D k (curlRow Y ij) p| ≤ C)
    (hC₂ : ∀ p ∈ Icc l r, ∀ (k j : Bool) ij,
      |D k (D j (divRow Y ij)) p| ≤ C ∧ |D k (D j (curlRow Y ij)) p| ≤ C) :
    let c := min 1 (min (4 * m ^ 2) m)
    let A := max (2 * b.1) 1
    let E := 4 * K ^ 2 * (2 + 4 * b.1 ^ 2)
    c * (∫ p in Icc l' r', H3Squares u v p) ≤
      c * (∫ p in Icc l r, H2Squares u v p) +
      28 * K ^ 2 * (A * (16 * (∫ p in Icc l r, H2Squares (chartDivergence Y u v) (chartCurl Y u v) p) +
        (384 * C ^ 2 + 2 * E * G ^ 2) * (∫ p in Icc l r, H2Squares u v p)) +
        (4 / m) * (∫ p in Icc l r, H2Squares u v p)) := by
  intro c A E
  let UW := ∫ p in Icc l r, H2Squares u v p
  let UL := ∫ p in Icc l r, H2Squares (chartDivergence Y u v) (chartCurl Y u v) p
  let RHS := 4 * K ^ 2 * (A * (16 * UL + (384 * C ^ 2 + 2 * E * G ^ 2) * UW) + (4 / m) * UW)
  have hc : 0 ≤ c := le_of_lt (lt_min zero_lt_one (lt_min (by positivity) hm))
  have hA : 0 ≤ A := zero_le_one.trans (le_max_right _ _)
  have hE : 0 ≤ E := by dsimp only [E]; positivity
  have hu₂ (p : Plane) (hp : p ∈ Icc l r) : ContDiffAt ℝ 2 u p := (hu p hp).of_le (by norm_num)
  have hv₂ (p : Plane) (hp : p ∈ Icc l r) : ContDiffAt ℝ 2 v p := (hv p hp).of_le (by norm_num)
  have hu₃ (p : Plane) (hp : p ∈ Icc l r) : ContDiffAt ℝ 3 u p := (hu p hp).of_le (by norm_num)
  have hv₃ (p : Plane) (hp : p ∈ Icc l r) : ContDiffAt ℝ 3 v p := (hv p hp).of_le (by norm_num)
  have hOp p hp := coefficient_row_contDiffAt (hY₃ p hp) (hu₃ p hp) (hv₃ p hp)
  have hIW := H2Squares_integrable hu₂ hv₂
  have hIL := H2Squares_integrable (fun p hp => (hOp p hp).1) (fun p hp => (hOp p hp).2)
  have hGrad (J : JetIndex) : IntegrableOn (gradientSquares (jet J u) (jet J v)) (Icc l' r') := by
    apply ContinuousOn.integrableOn_compact isCompact_Icc
    intro p hp
    exact (jet_gradient_continuousAt J (hu p (hsub hp)) (hv p (hsub hp))).continuousWithinAt
  have hMass : IntegrableOn (pairSquares u v) (Icc l r) := by
    apply ContinuousOn.integrableOn_compact isCompact_Icc
    intro p hp
    exact (((hu p hp).continuousAt.pow 2).add ((hv p hp).continuousAt.pow 2)).continuousWithinAt
  have perJet (J : JetIndex) : c * (∫ p in Icc l' r', gradientSquares (jet J u) (jet J v) p) ≤ RHS := by
    let U := jet J u
    let V := jet J v
    let X := extensions J
    have hU (p : Plane) (hp : p ∈ Icc l r) : ContDiffAt ℝ 2 U p := jet_smooth J (hu p hp)
    have hV (p : Plane) (hp : p ∈ Icc l r) : ContDiffAt ℝ 2 V p := jet_smooth J (hv p hp)
    have hχsq (p : Plane) (hp : p ∈ Icc l r) : χ p ^ 2 ≤ 1 := by
      simpa only [sq_abs, one_pow] using pow_le_pow_left₀ (abs_nonneg _) (hχAbs p hp) 2
    have hBulkInt : IntegrableOn (fun p => χ p ^ 2 * chartOperatorSquares Y U V p) (Icc l r) := by
      apply ContinuousOn.integrableOn_compact isCompact_Icc
      intro p hp
      exact (((hχ p hp).continuousAt.pow 2).mul
        (chartOperator_continuousAt (hY₃ p hp) (hU p hp) (hV p hp))).continuousWithinAt
    have hErrInt : IntegrableOn (cutoffErrorSquares Y χ U V) (Icc l r) := by
      apply ContinuousOn.integrableOn_compact isCompact_Icc
      intro p hp
      exact (cutoffError_continuousAt (hY₃ p hp) (hχ p hp)
        (hU p hp).continuousAt (hV p hp).continuousAt).continuousWithinAt
    have hLowInt : IntegrableOn (fun p => (χ p * U p) ^ 2) (Icc l r) := by
      apply ContinuousOn.integrableOn_compact isCompact_Icc
      intro p hp
      exact (((hχ p hp).continuousAt.mul (hU p hp).continuousAt).pow 2).continuousWithinAt
    have hCutGrad : IntegrableOn (gradientSquares (fun p => χ p * U p) (fun p => χ p * V p)) (Icc l r) := by
      apply ContinuousOn.integrableOn_compact isCompact_Icc
      intro p hp
      exact (mul_gradient_continuousAt (hχ p hp) (hU p hp) (hV p hp)).continuousWithinAt
    have hbulk := rect_mono hBulkInt ((hIL.const_mul 8).add (hIW.const_mul (192 * C ^ 2))) (fun p hp => by
      change χ p ^ 2 * chartOperatorSquares Y U V p ≤
        8 * H2Squares (chartDivergence Y u v) (chartCurl Y u v) p + 192 * C ^ 2 * H2Squares u v p
      have hn : 0 ≤ chartOperatorSquares Y U V p := by unfold chartOperatorSquares; positivity
      have hmul := mul_le_mul_of_nonneg_right (hχsq p hp) hn
      exact (by simpa only [one_mul] using hmul : _ ≤ chartOperatorSquares Y U V p).trans
        (jet_operator_square_bound J (hY₃ p hp) (hu₃ p hp) (hv₃ p hp) (hC₁ p hp) (hC₂ p hp)))
    change (∫ p in Icc l r, χ p ^ 2 * chartOperatorSquares Y U V p) ≤
      (∫ p in Icc l r, 8 * H2Squares (chartDivergence Y u v) (chartCurl Y u v) p +
        192 * C ^ 2 * H2Squares u v p) at hbulk
    rw [integral_add (hIL.const_mul 8) (hIW.const_mul (192 * C ^ 2)), integral_const_mul, integral_const_mul]
      at hbulk
    have herr := rect_mono hErrInt (hIW.const_mul (E * G ^ 2)) (fun p hp => by
      have hs := hbox (mem_image_of_mem Y hp)
      have hsAbs : |(Y p).1| ≤ b.1 := by
        rw [abs_of_pos (hm.trans_le (hma.trans hs.1.1))]
        exact hs.2.1
      calc
        _ ≤ E * (first χ p ^ 2 + second χ p ^ 2) * pairSquares U V p := cutoff_error_derivative_bound (hK p hp) hsAbs
        _ ≤ (E * G ^ 2) * pairSquares U V p :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hG p hp) hE)
            (by unfold pairSquares; positivity)
        _ ≤ _ := mul_le_mul_of_nonneg_left (jet_mass_le J u v p) (by positivity))
    change (∫ p in Icc l r, cutoffErrorSquares Y χ U V p) ≤
      (∫ p in Icc l r, (E * G ^ 2) * H2Squares u v p) at herr
    rw [integral_const_mul] at herr
    have hlow := rect_mono hLowInt hIW (fun p hp => by
      have hmul := mul_le_mul_of_nonneg_right (hχsq p hp) (sq_nonneg (U p))
      have hmass := jet_mass_le J u v p
      change pairSquares U V p ≤ H2Squares u v p at hmass
      unfold pairSquares at hmass
      rw [mul_pow]
      linarith only [hmul, hmass, sq_nonneg (V p)])
    have hgradEq : (∫ p in Icc l' r', gradientSquares U V p) =
        ∫ p in Icc l' r', gradientSquares (fun x => χ x * U x) (fun x => χ x * V x) p := by
      apply setIntegral_congr_fun measurableSet_Icc
      intro p hp
      have hEq₁ : (fun x => χ x * U x) =ᶠ[𝓝 p] U := by
        filter_upwards [hOne p hp] with x hx
        simp [hx]
      have hEq₂ : (fun x => χ x * V x) =ᶠ[𝓝 p] V := by
        filter_upwards [hOne p hp] with x hx
        simp [hx]
      simp only [gradientSquares, first, second, hEq₁.fderiv_eq, hEq₂.fderiv_eq]
    have hgradLarger := rect_restrict hCutGrad (fun p => by unfold gradientSquares; positivity) hsub
    have hcut := chart_cutoff_elliptic_energy h hab hbox X.uSmooth X.vSmooth X.zeroTrace X.uZero X.vZero
      hχ hU hV X.uPull X.vPull hm hma hK
    rw [hgradEq]
    apply (mul_le_mul_of_nonneg_left hgradLarger hc).trans
    apply hcut.trans
    have hb' : (∫ p in Icc l r, χ p ^ 2 * chartOperatorSquares Y U V p) ≤ 8 * UL + 192 * C ^ 2 * UW := hbulk
    have he' : (∫ p in Icc l r, cutoffErrorSquares Y χ U V p) ≤ (E * G ^ 2) * UW := herr
    have hl' : (∫ p in Icc l r, (χ p * U p) ^ 2) ≤ UW := hlow
    have htotalA := mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left hb' (by norm_num : (0:ℝ) ≤ 2))
      (mul_le_mul_of_nonneg_left he' (by norm_num : (0:ℝ) ≤ 2))) hA
    have htotalB := mul_le_mul_of_nonneg_left hl' (show 0 ≤ 4 / m by positivity)
    exact mul_le_mul_of_nonneg_left ((add_le_add htotalA htotalB).trans_eq (by ring)) (by positivity)
  have hSum : (∑ J : JetIndex, c * (∫ p in Icc l' r', gradientSquares (jet J u) (jet J v) p)) ≤ 7 * RHS := by
    calc
      _ ≤ ∑ _J : JetIndex, RHS := Finset.sum_le_sum fun J _ => perJet J
      _ = _ := by simp [JetIndex]
  rw [← Finset.mul_sum, ← integral_finset_sum Finset.univ (fun J _ => hGrad J)] at hSum
  have hMassL := rect_restrict hMass (fun p => by unfold pairSquares; positivity) hsub
  have hMassH2 := rect_mono hMass hIW (fun p _ => jet_mass_le none u v p)
  have hMassC := mul_le_mul_of_nonneg_left (hMassL.trans hMassH2) hc
  unfold H3Squares
  rw [integral_add (hMass.mono_set hsub) (integrable_finset_sum Finset.univ (fun J _ => hGrad J)), mul_add]
  change _ ≤ c * UW + _
  exact (add_le_add hMassC hSum).trans_eq (by dsimp only [RHS, UL, UW]; ring)

#print axioms D_applyRow
#print axioms D_D_applyRow
#print axioms jet_operator_square_bound
#print axioms interior_H3_squared

end
end CriticalEuler.InteriorElliptic
