import AnalyticClosure

/-! The corrected chart PDE produces the actual local row norm bound in the factorial iteration. -/

open Set Filter MeasureTheory
open scoped Topology ContDiff BigOperators

namespace CriticalEuler.PDEAnalyticClosure

open InteriorElliptic ChartElliptic RectangleAlgebra RectangleNorms TransverseRecurrence AnalyticClosure
open EulerNonexistence.Majorant EulerNonexistence.FactorialAnalytic

noncomputable section

def scalarAdd (u v : Scalar) : Scalar := fun p => u p + v p

private theorem D_smooth {n : ℕ} (i : Bool) {f : Scalar} {p : Plane}
    (h : ContDiffAt ℝ ((n : WithTop ℕ∞) + 1) f p) : ContDiffAt ℝ n (D i f) p := by
  cases i <;> exact (h.fderiv_right le_rfl).clm_apply contDiffAt_const

private theorem D_add {f g : Scalar} {p : Plane} (i : Bool)
    (hf : DifferentiableAt ℝ f p) (hg : DifferentiableAt ℝ g p) :
    D i (scalarAdd f g) p = D i f p + D i g p := by
  cases i
  · exact (hasDerivAt_first (hf.add hg)).unique ((hasDerivAt_first hf).add (hasDerivAt_first hg))
  · exact (hasDerivAt_second (hf.add hg)).unique ((hasDerivAt_second hf).add (hasDerivAt_second hg))

private theorem normalOrder_le_infty (n : ℕ) : (n : WithTop ℕ∞) ≤ ∞ := by
  rw [← WithTop.coe_natCast, WithTop.coe_le_coe]
  exact le_top

private theorem normal_line_smooth_at {l r : Plane} {f : Scalar} {p : Plane}
    (h : ∀ n, ClassicalH3 l r (rawNormal n f)) (hp : p ∈ openRectangle l r) (n : ℕ) :
    ContDiffAt ℝ n (fun b => f (b,p.2)) p.1 :=
  (normal_section_contDiffOn h ⟨hp.2.1.le, hp.2.2.le⟩).contDiffAt
    (isOpen_Ioo.mem_nhds (show p.1 ∈ Ioo l.1 r.1 from hp.1)) |>.of_le (normalOrder_le_infty n)

private theorem chart_jet_add {l r : Plane} {f g : Scalar} (σ : ℝ) (n : ℕ)
    (hf : ∀ n, ClassicalH3 l r (rawNormal n f)) (hg : ∀ n, ClassicalH3 l r (rawNormal n g)) :
    EqOn (normalJet σ n (scalarAdd f g)) (scalarAdd (normalJet σ n f) (normalJet σ n g)) (openRectangle l r) := by
  intro p hp
  unfold normalJet normalWeight scalarAdd
  rw [iteratedDeriv_fun_add (normal_line_smooth_at hf hp n) (normal_line_smooth_at hg hp n)]
  ring

private theorem D_jet_add_at {l r : Plane} {f g : Scalar} {p : Plane} (σ : ℝ) (n : ℕ) (i : Bool)
    (hf : ∀ n, ClassicalH3 l r (rawNormal n f)) (hg : ∀ n, ClassicalH3 l r (rawNormal n g))
    (hp : p ∈ openRectangle l r) :
    D i (normalJet σ n (scalarAdd f g)) p = D i (normalJet σ n f) p + D i (normalJet σ n g) p := by
  have hnb : openRectangle l r ∈ 𝓝 p := (isOpen_Ioo.prod isOpen_Ioo).mem_nhds hp
  have he := (chart_jet_add σ n hf hg).eventuallyEq_of_mem hnb
  apply (D_local_eq i he).trans
  rw [weighted_eq σ n f, weighted_eq σ n g]
  exact D_add i (((hf n p (openRectangle_in_box l r hp)).differentiableAt (by norm_num)).const_mul (weightFactor σ n))
    (((hg n p (openRectangle_in_box l r hp)).differentiableAt (by norm_num)).const_mul (weightFactor σ n))

private theorem corrected_D_norm {l r : Plane} {σ : ℝ} {u f : Scalar} {n : ℕ} (i : Bool)
    (hσ : 0 < σ) (hu : ∀ n, ClassicalH3 l r (rawNormal n u)) (hf : ∀ n, ClassicalH3 l r (rawNormal n f))
    (hSum : ClassicalH3 l r (rawNormal n (scalarAdd u f))) {A V : ℝ}
    (hFull : H2 (lowerInset l σ) (upperInset r σ) (D i (normalJet σ n (scalarAdd u f))) ≤ V)
    (hF : H2 (lowerInset l σ) (upperInset r σ) (D i (normalJet σ n f)) ≤ A) :
    H2 (lowerInset l σ) (upperInset r σ) (D i (normalJet σ n u)) ≤ V + A := by
  let Pn := D i (normalJet σ n (scalarAdd u f))
  let Fn := D i (normalJet σ n f)
  let lo := lowerInset l σ
  let hi := upperInset r σ
  have hp : ClassicalH2 lo hi Pn := fun p hp => D_smooth i (weighted_H3_at_inset hσ.le hSum p hp)
  have hf₂ : ClassicalH2 lo hi Fn := fun p hp => D_smooth i (weighted_H3_at_inset hσ.le (hf n) p hp)
  have hfneg : ClassicalH2 lo hi (fun p => (-1 : ℝ) * Fn p) := fun p hp => contDiffAt_const.mul (hf₂ p hp)
  have he : EqOn (D i (normalJet σ n u)) (scalarAdd Pn (fun p => (-1 : ℝ) * Fn p)) (slab l r σ) := by
    intro p hp
    have he := D_jet_add_at σ n i hu hf (inset_in_openRectangle hσ hp)
    change D i (normalJet σ n u) p = Pn p + -1 * Fn p
    linarith only [he]
  rw [H2_congrOn he]
  apply (H2_triangle hp hfneg).trans
  rw [H2_const_mul, abs_neg, abs_one, one_mul]
  exact add_le_add hFull hF

private theorem row_representation (A : Coefficients) (u v : Scalar) :
    applyRow A u v = fun p => ∑ ij : Bool × Bool, A ij p * D ij.2 (part u v ij.1) p := rfl

private theorem apply_divRow (Y : Plane → Plane) (u v : Scalar) :
    applyRow (divRow Y) u v = chartDivergence Y u v := by
  funext p
  rw [row_representation]
  simp [Fintype.sum_prod_type, part, D, divRow, chartDivergence, pullFirst, pullSecond]
  ring

private theorem apply_curlRow (Y : Plane → Plane) (u v : Scalar) :
    applyRow (curlRow Y) u v = chartCurl Y u v := by
  funext p
  rw [row_representation]
  simp [Fintype.sum_prod_type, part, D, curlRow, chartCurl, pullFirst, pullSecond]
  ring

private theorem applyRow_classical2 {l r : Plane} {A : Coefficients} {u v : Scalar}
    (hA : ∀ ij, ClassicalH2 l r (A ij)) (hu : ClassicalH3 l r u) (hv : ClassicalH3 l r v) :
    ClassicalH2 l r (applyRow A u v) := by
  intro p hp
  rw [row_representation]
  apply ContDiffAt.sum (f := fun ij p => A ij p * D ij.2 (part u v ij.1) p)
  intro ij _
  apply (hA ij p hp).mul
  apply D_smooth
  by_cases hj : ij.1
  · simpa [part,hj] using (hv p hp).of_le (by norm_num)
  · simpa [part,hj] using (hu p hp).of_le (by norm_num)

private theorem H2_sum {ι : Type*} {l r : Plane} (s : Finset ι) (f : ι → Scalar)
    (hf : ∀ i ∈ s, ClassicalH2 l r (f i)) :
    H2 l r (fun p => ∑ i ∈ s, f i p) ≤ ∑ i ∈ s, H2 l r (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have h := H2_const_mul l r 0 (fun _ => 0)
    simpa only [Finset.sum_empty, zero_mul, abs_zero] using h.le
  | insert i s hnot ih =>
    simp only [Finset.sum_insert hnot]
    have htail (j : ι) (hj : j ∈ s) := hf j (Finset.mem_insert_of_mem hj)
    have hsum : ClassicalH2 l r (fun p => ∑ j ∈ s, f j p) :=
      fun p hp => ContDiffAt.sum (f := f) (fun j hj => htail j hj p hp)
    exact (H2_triangle (hf i (Finset.mem_insert_self _ _)) hsum).trans (add_le_add le_rfl (ih htail))

/-- Low-order coefficient norm times the correction jet bounds the direct operator forcing. -/
theorem correction_row_bound {l r : Plane} {A : Coefficients} {u v : Scalar} {L W : ℝ}
    (h₁ : l.1 < r.1) (h₂ : l.2 < r.2) (hL : 0 ≤ L)
    (hA : ∀ ij, ClassicalH2 l r (A ij)) (hu : ClassicalH3 l r u) (hv : ClassicalH3 l r v)
    (hLow : ∀ ij, H2 l r (A ij) ≤ L)
    (hF : ∀ i : Bool, H2 l r (D i u) ≤ W ∧ H2 l r (D i v) ≤ W) :
    H2 l r (applyRow A u v) ≤ 4 * Real.sqrt (448 * rectangleFactor l r) * (L * W) := by
  let K := Real.sqrt (448 * rectangleFactor l r)
  let f (ij : Bool × Bool) : Scalar := fun p => A ij p * D ij.2 (part u v ij.1) p
  have hD (ij : Bool × Bool) : ClassicalH2 l r (D ij.2 (part u v ij.1)) := by
    intro p hp
    apply D_smooth
    by_cases hj : ij.1
    · simpa [part,hj] using (hv p hp).of_le (by norm_num)
    · simpa [part,hj] using (hu p hp).of_le (by norm_num)
  have hFD (ij : Bool × Bool) : H2 l r (D ij.2 (part u v ij.1)) ≤ W := by
    by_cases hj : ij.1
    · simpa [part,hj] using (hF ij.2).2
    · simpa [part,hj] using (hF ij.2).1
  have hAd (ij : Bool × Bool) : ClassicalH2 l r (f ij) := fun p hp => (hA ij p hp).mul (hD ij p hp)
  have hTerm (ij : Bool × Bool) : H2 l r (f ij) ≤ K * (L * W) := by
    have h := (classicalLocalNorm h₁ h₂).mul_le (hA ij) (hD ij)
    exact h.trans (mul_le_mul_of_nonneg_left (mul_le_mul (hLow ij) (hFD ij) (H2_nonnegative _ _ _) hL)
      (Real.sqrt_nonneg _))
  change H2 l r (fun p => ∑ ij : Bool × Bool, f ij p) ≤ _
  calc
    _ ≤ ∑ ij : Bool × Bool, H2 l r (f ij) := H2_sum Finset.univ f (fun ij _ => hAd ij)
    _ ≤ ∑ _ij : Bool × Bool, K * (L * W) := Finset.sum_le_sum (fun ij _ => hTerm ij)
    _ = _ := by simp [K]; ring

private theorem weighted_classical2 {l r : Plane} {f : Scalar} {σ : ℝ} (n : ℕ)
    (hσ : 0 ≤ σ) (h : ClassicalH2 l r (rawNormal n f)) :
    ClassicalH2 (lowerInset l σ) (upperInset r σ) (normalJet σ n f) := by
  intro p hp
  rw [weighted_eq]
  exact contDiffAt_const.mul (h p (slab_subset hσ hp))

private theorem normal_section_h2 {l r : Plane} {f : Scalar} {t : ℝ}
    (h : ∀ n, ClassicalH2 l r (rawNormal n f)) (ht : t ∈ Icc l.2 r.2) :
    ContDiffOn ℝ ∞ (fun x => f (x,t)) (Ioo l.1 r.1) := by
  let I := Ioo l.1 r.1
  apply contDiffOn_of_differentiableOn_deriv
  intro j _
  have hd : DifferentiableOn ℝ (iteratedDeriv j (fun x => f (x,t))) I := by
    intro b hb
    have hBox : (b,t) ∈ Icc l r := ⟨⟨hb.1.le,ht.1⟩,⟨hb.2.le,ht.2⟩⟩
    exact ((hasDerivAt_first ((h j _ hBox).differentiableAt (by norm_num))).differentiableAt).differentiableWithinAt
  exact hd.congr (iteratedDerivWithin_of_isOpen isOpen_Ioo)

private theorem normal_line_at_classical2 {l r : Plane} {f : Scalar} {p : Plane}
    (h : ∀ n, ClassicalH2 l r (rawNormal n f)) (hp : p ∈ openRectangle l r) (n : ℕ) :
    ContDiffAt ℝ n (fun b => f (b,p.2)) p.1 :=
  ((normal_section_h2 h ⟨hp.2.1.le,hp.2.2.le⟩).contDiffAt
    (isOpen_Ioo.mem_nhds (show p.1 ∈ Ioo l.1 r.1 from hp.1))).of_le (normalOrder_le_infty n)

private theorem direction_line_smooth_at {l r : Plane} {f : Scalar} {p : Plane}
    (h : ∀ n, ClassicalH3 l r (rawNormal n f)) (hp : p ∈ openRectangle l r) (i : Bool) (n : ℕ) :
    ContDiffAt ℝ n (fun b => D i f (b,p.2)) p.1 := by
  let I := Ioo l.1 r.1
  have hs : ContDiffOn ℝ ∞ (fun x => D i f (x,p.2)) I := by
    apply contDiffOn_of_differentiableOn_deriv
    intro j _
    have hd : DifferentiableOn ℝ (fun x => D i (rawNormal j f) (x,p.2)) I := by
      intro b hb
      have hBox : (b,p.2) ∈ Icc l r := openRectangle_in_box l r (show (b,p.2) ∈ openRectangle l r from ⟨hb,hp.2⟩)
      exact ((hasDerivAt_first ((D_smooth (n := 2) i (h j _ hBox)).differentiableAt (by norm_num))).differentiableAt).differentiableWithinAt
    apply hd.congr
    intro b hb
    have hOpen : (b,p.2) ∈ openRectangle l r := ⟨hb,hp.2⟩
    rw [iteratedDerivWithin_of_isOpen (n := j) isOpen_Ioo hb]
    exact rawNormal_mixed_commutation h i j hOpen
  exact (hs.contDiffAt (isOpen_Ioo.mem_nhds (show p.1 ∈ I from hp.1))).of_le (normalOrder_le_infty n)

private theorem normalized_row_add_at {l r : Plane} {A : Coefficients} {u v f g : Scalar} {p : Plane}
    (hp : p ∈ openRectangle l r) (σ : ℝ) (n : ℕ)
    (hu : ∀ j, ClassicalH3 l r (rawNormal j u)) (hv : ∀ j, ClassicalH3 l r (rawNormal j v))
    (hf : ∀ j, ClassicalH3 l r (rawNormal j f)) (hg : ∀ j, ClassicalH3 l r (rawNormal j g)) :
    applyRow A (normalJet σ n (scalarAdd u f)) (normalJet σ n (scalarAdd v g)) p =
      applyRow A (normalJet σ n u) (normalJet σ n v) p +
      applyRow A (normalJet σ n f) (normalJet σ n g) p := by
  simp only [row_representation]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro ij _
  have hd : D ij.2 (part (normalJet σ n (scalarAdd u f)) (normalJet σ n (scalarAdd v g)) ij.1) p =
    D ij.2 (part (normalJet σ n u) (normalJet σ n v) ij.1) p +
      D ij.2 (part (normalJet σ n f) (normalJet σ n g) ij.1) p := by
    by_cases hi : ij.1
    · simpa [part,hi] using D_jet_add_at σ n ij.2 hv hg hp
    · simpa [part,hi] using D_jet_add_at σ n ij.2 hu hf hp
  rw [hd, mul_add]

/-- The actual corrected PDE yields the normalized H² row bound. The convolution comes from
normal differentiation of the physical field row. The direct analytic correction uses only
zeroth-order coefficients. -/
theorem actual_corrected_row_H2 {l r : Plane} {σ : ℝ} {A : Coefficients}
    {u v f g R : Scalar} {L F : ℝ} {Cc V : ℕ → ℝ} (n : ℕ)
    (hσ : 0 < σ) (h₁ : (lowerInset l σ).1 < (upperInset r σ).1)
    (h₂ : (lowerInset l σ).2 < (upperInset r σ).2) (hL : 0 ≤ L)
    (hu : ∀ j, ClassicalH3 l r (rawNormal j u)) (hv : ∀ j, ClassicalH3 l r (rawNormal j v))
    (hf : ∀ j, ClassicalH3 l r (rawNormal j f)) (hg : ∀ j, ClassicalH3 l r (rawNormal j g))
    (hA : ∀ j ij, ClassicalH2 l r (rawNormal j (A ij)))
    (hR : ClassicalH2 l r (rawNormal n R))
    (hPDE : EqOn (applyRow A u v) R (Icc l r))
    (hLow : ∀ ij, H2 (lowerInset l σ) (upperInset r σ) (A ij) ≤ L)
    (hHigh : ∀ i, 1 ≤ i → i ≤ n → ∀ ij,
      H2 (lowerInset l σ) (upperInset r σ) (normalJet σ i (A ij)) ≤ Cc i)
    (hV : ∀ j ≤ n, ∀ k : Bool,
      H2 (lowerInset l σ) (upperInset r σ) (D k (normalJet σ j u)) ≤ V j ∧
      H2 (lowerInset l σ) (upperInset r σ) (D k (normalJet σ j v)) ≤ V j)
    (hF : ∀ k : Bool, H2 (lowerInset l σ) (upperInset r σ) (D k (normalJet σ n f)) ≤ F ∧
      H2 (lowerInset l σ) (upperInset r σ) (D k (normalJet σ n g)) ≤ F) :
    let K := Real.sqrt (448 * rectangleFactor (lowerInset l σ) (upperInset r σ))
    H2 (lowerInset l σ) (upperInset r σ)
      (applyRow A (normalJet σ n (scalarAdd u f)) (normalJet σ n (scalarAdd v g))) ≤
      H2 (lowerInset l σ) (upperInset r σ) (normalJet σ n R) +
      4 * K * conv (positivePart Cc) V n + 4 * K * (L * F) := by
  intro K
  let lo := lowerInset l σ
  let hi := upperInset r σ
  let D := classicalLocalNorm h₁ h₂
  have hK : 0 ≤ K := Real.sqrt_nonneg _
  have hWline (p : Plane) (hp : p ∈ slab l r σ) (ij : Bool × Bool) :
      ContDiffAt ℝ n (fun x => InteriorElliptic.D ij.2 (part u v ij.1) (x,p.2)) p.1 := by
    by_cases hi' : ij.1
    · simpa [part,hi'] using direction_line_smooth_at hv (inset_in_openRectangle hσ hp) ij.2 n
    · simpa [part,hi'] using direction_line_smooth_at hu (inset_in_openRectangle hσ hp) ij.2 n
  have hPg (p : Plane) (hp : p ∈ slab l r σ) :
      (fun x => applyRow A u v (x,p.2)) =ᶠ[𝓝 p.1] (fun x => R (x,p.2)) := by
    have hpO := inset_in_openRectangle hσ hp
    exact Filter.mem_of_superset (isOpen_Ioo.mem_nhds (show p.1 ∈ Ioo l.1 r.1 from hpO.1))
      (fun x hx => hPDE (openRectangle_in_box l r (show (x,p.2) ∈ openRectangle l r from ⟨hx,hpO.2⟩)))
  have hVmem (j : ℕ) (_ : j ≤ n) (k : Bool) :
      D.admissible (InteriorElliptic.D k (normalJet σ j u)) ∧ D.admissible (InteriorElliptic.D k (normalJet σ j v)) :=
    ⟨fun p hp => D_smooth k (weighted_H3_at_inset hσ.le (hu j) p hp),
     fun p hp => D_smooth k (weighted_H3_at_inset hσ.le (hv j) p hp)⟩
  have hPhys := normalized_commuted_row_norm D hK σ n
    (fun p hp ij => normal_line_at_classical2 (fun j => hA j ij) (inset_in_openRectangle hσ hp) n)
    hWline (fun p hp => mixedJet_from_raw hu σ n (inset_in_openRectangle hσ hp))
    (fun p hp => mixedJet_from_raw hv σ n (inset_in_openRectangle hσ hp)) hPg hHigh hV
    (fun j _ _ ij => weighted_classical2 j hσ.le (hA j ij)) hVmem (weighted_classical2 n hσ.le hR)
  have hBase (ij : Bool × Bool) : ClassicalH2 lo hi (A ij) := by
    have hz : rawNormal 0 (A ij) = A ij := by funext p; simp [rawNormal]
    rw [← hz]
    exact fun p hp => hA 0 ij p (slab_subset hσ.le hp)
  have hForce := correction_row_bound h₁ h₂ hL hBase (weighted_H3_at_inset hσ.le (hf n))
    (weighted_H3_at_inset hσ.le (hg n)) hLow hF
  have hEq : EqOn (applyRow A (normalJet σ n (scalarAdd u f)) (normalJet σ n (scalarAdd v g)))
      (scalarAdd (applyRow A (normalJet σ n u) (normalJet σ n v))
        (applyRow A (normalJet σ n f) (normalJet σ n g))) (slab l r σ) := by
    intro p hp
    exact normalized_row_add_at (inset_in_openRectangle hσ hp) σ n hu hv hf hg
  rw [H2_congrOn hEq]
  apply (H2_triangle (applyRow_classical2 hBase (weighted_H3_at_inset hσ.le (hu n))
      (weighted_H3_at_inset hσ.le (hv n)))
    (applyRow_classical2 hBase (weighted_H3_at_inset hσ.le (hf n))
      (weighted_H3_at_inset hσ.le (hg n)))).trans
  exact add_le_add hPhys hForce

/-- Classical mixed regularity and the exact corrected PDE on the base rectangle.
`u,v` are the physical pulled-back field, while `f,g` are the correction. -/
structure CorrectedRegularity (l r : Plane) (Y : Plane → Plane)
    (u v f g R S : Scalar) : Prop where
  physical₁ : ∀ n, ClassicalH3 l r (rawNormal n u)
  physical₂ : ∀ n, ClassicalH3 l r (rawNormal n v)
  correction₁ : ∀ n, ClassicalH3 l r (rawNormal n f)
  correction₂ : ∀ n, ClassicalH3 l r (rawNormal n g)
  total₁ : ∀ n, ClassicalH3 l r (rawNormal n (scalarAdd u f))
  total₂ : ∀ n, ClassicalH3 l r (rawNormal n (scalarAdd v g))
  divCoefficients : ∀ n ij, ClassicalH2 l r (rawNormal n (divRow Y ij))
  curlCoefficients : ∀ n ij, ClassicalH2 l r (rawNormal n (curlRow Y ij))
  factors : ∀ F n, ClassicalH2 l r (rawNormal n (chartFactor Y F))
  source₁ : ∀ n, ClassicalH2 l r (rawNormal n R)
  source₂ : ∀ n, ClassicalH2 l r (rawNormal n S)
  divergenceEq : EqOn (chartDivergence Y u v) R (Icc l r)
  curlEq : EqOn (chartCurl Y u v) S (Icc l r)

/-- Quantitative inputs left by the normalized corrected PDE. `factorGain` is the normal `1/n`
characteristic gain for the five chart factors, and `sourceGain` the normalized source bound. -/
structure CorrectedGains (l r : Plane) (σ₀ : ℝ) (Y : Plane → Plane) (u v f g R S : Scalar)
    (d Lfactor Lrow G E Q L : ℝ) (N : ℕ) : Prop where
  minWidth : ∀ s ∈ Ioc 0 σ₀,
    d ≤ (upperInset r s).1 - (lowerInset l s).1 ∧ d ≤ (upperInset r s).2 - (lowerInset l s).2
  factorZero : ∀ s ∈ Ioc 0 σ₀, ∀ F,
    H2 (lowerInset l s) (upperInset r s) (normalJet s 0 (chartFactor Y F)) ≤ Lfactor
  rowZero : ∀ s ∈ Ioc 0 σ₀, ∀ ij,
    H2 (lowerInset l s) (upperInset r s) (divRow Y ij) ≤ Lrow ∧
    H2 (lowerInset l s) (upperInset r s) (curlRow Y ij) ≤ Lrow
  factorGain : ∀ s ∈ Ioc 0 σ₀, ∀ F n, 1 ≤ n →
    H2 (lowerInset l s) (upperInset r s) (normalJet s n (chartFactor Y F)) ≤
      G * (M l r σ₀ (scalarAdd u f) (scalarAdd v g) n / (n : ℝ))
  sourceGain : ∀ s ∈ Ioc 0 σ₀, ∀ n, N ≤ n → 2 ≤ n →
    H2 (lowerInset l s) (upperInset r s) (normalJet s n R) +
    H2 (lowerInset l s) (upperInset r s) (normalJet s n S) ≤
      E * (M l r σ₀ (scalarAdd u f) (scalarAdd v g) n / (n : ℝ))
  correctionGain : ∀ s ∈ Ioc 0 σ₀, ∀ n (k : Bool),
    H2 (lowerInset l s) (upperInset r s) (D k (normalJet s n f)) ≤ Q * L ^ n ∧
    H2 (lowerInset l s) (upperInset r s) (D k (normalJet s n g)) ≤ Q * L ^ n

/-- Factorial growth for an actual corrected chart PDE. The only quantitative inputs after the
classical interior estimate are the chart-factor gain, source gain, and analytic correction bound.
The operator H² estimate and the normalized recurrence are conclusions of the proof. -/
theorem corrected_M_growth {l r : Plane} {σ₀ : ℝ} {Y : Plane → Plane} {u v f g R S : Scalar}
    (hσ₀ : 0 < σ₀) (hReg : CorrectedRegularity l r Y u v f g R S)
    {d Lfactor Lrow G E Q L J : ℝ} {N : ℕ}
    (hd : 0 < d) (hLf : 0 ≤ Lfactor) (hLr : 0 ≤ Lrow) (hG : 0 ≤ G)
    (hQ : 0 ≤ Q) (hL : 0 ≤ L) (hJ : 0 ≤ J)
    (hGain : CorrectedGains l r σ₀ Y u v f g R S d Lfactor Lrow G E Q L N)
    (hInterior : ∀ {σ s : ℝ}, 0 ≤ s → s < σ → ∀ {w z : Scalar},
      ClassicalH3 (lowerInset l s) (upperInset r s) w →
      ClassicalH3 (lowerInset l s) (upperInset r s) z →
      H3 (lowerInset l σ) (upperInset r σ) w z ≤
        J * (operatorH2 Y (lowerInset l s) (upperInset r s) w z +
          (1 + 1 / (σ - s)) * fieldH2 (lowerInset l s) (upperInset r s) w z)) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ n, 1 ≤ n →
      M l r σ₀ (scalarAdd u f) (scalarAdd v g) n ≤ c * C ^ n * weight n := by
  let U := scalarAdd u f
  let V := scalarAdd v g
  let m := M l r σ₀ U V
  let K := Real.sqrt (448 * (1 + 1 / d) ^ 2)
  have hK : 0 ≤ K := Real.sqrt_nonneg _
  let A := fun n : ℕ => Q * L ^ n
  let Ccoef := G + 4 * K * Lfactor * G + 2 * K * G ^ 2
  let Cc := fun n : ℕ => Ccoef * (m n / (n : ℝ) + conv (envelope m A) (envelope m A) n)
  let W := fun n : ℕ => m n + A n
  let Dbound := (1 + 8 * K * Lrow) * Q
  have hm (n : ℕ) : 0 ≤ m n := M_nonnegative hσ₀ (hReg.total₁ n) (hReg.total₂ n)
  have hA (n : ℕ) : 0 ≤ A n := mul_nonneg hQ (pow_nonneg hL _)
  have hEnv (n : ℕ) : 0 ≤ envelope m A n := by
    unfold envelope positivePart
    split
    · exact le_rfl
    · exact add_nonneg (hm n) (hA n)
  have hcoef : 0 ≤ Ccoef := by dsimp only [Ccoef]; positivity
  have hCc (n : ℕ) : 0 ≤ Cc n := mul_nonneg hcoef
    (add_nonneg (div_nonneg (hm n) (Nat.cast_nonneg n)) (conv_nonneg hEnv hEnv n))
  have hW (n : ℕ) : 0 ≤ W n := add_nonneg (hm n) (hA n)
  have hD : 0 ≤ Dbound := by dsimp only [Dbound]; positivity
  have hKnown (n : ℕ) (_ : 1 ≤ n) : A n ≤ Dbound * L ^ n := by
    have hh := mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 8) hK) hLr) hQ)
      (pow_nonneg hL n)
    dsimp only [A, Dbound]
    nlinarith only [hh]
  apply actual_M_growth_from_operator (Y := Y) hσ₀ hReg.total₁ hReg.total₂
    (J := J) (G := 1) (B := 8 * K) (E := E) (D₀ := Dbound) (C₀ := Ccoef) (L := L) (N := N)
    (A := A) (Cc := Cc) (V := W)
    hJ (by norm_num) (by positivity) hD hcoef hL hA hCc hW (fun _ _ => le_rfl) (fun _ _ => le_rfl) hKnown
  · intro σ s n _ hs hlt
    apply hInterior hs.1.le hlt
    · intro p hp
      rw [weighted_eq σ]
      exact contDiffAt_const.mul (hReg.total₁ n p (slab_subset hs.1.le hp))
    · intro p hp
      rw [weighted_eq σ]
      exact contDiffAt_const.mul (hReg.total₂ n p (slab_subset hs.1.le hp))
  intro n s hn hn₂ hs
  let lo := lowerInset l s
  let hi := upperInset r s
  let Ks := Real.sqrt (448 * rectangleFactor lo hi)
  have hKs : 0 ≤ Ks := Real.sqrt_nonneg _
  obtain ⟨hdx,hdy⟩ := hGain.minWidth s hs
  have hsx : lo.1 < hi.1 := sub_pos.mp (hd.trans_le hdx)
  have hsy : lo.2 < hi.2 := sub_pos.mp (hd.trans_le hdy)
  have hKsK : Ks ≤ K := Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left
    (rectangleFactor_uniform hd hdx hdy) (by norm_num))
  have hCcoef_s : G + 4 * Ks * Lfactor * G + 2 * Ks * G ^ 2 ≤ Ccoef := by
    dsimp only [Ccoef]
    have h₁ := mul_le_mul_of_nonneg_right hKsK (mul_nonneg hLf hG)
    have h₂ := mul_le_mul_of_nonneg_right hKsK (sq_nonneg G)
    nlinarith only [h₁,h₂]
  have hHigh (i : ℕ) (hi₁ : 1 ≤ i) (_ : i ≤ n) (ij : Bool × Bool) :
      H2 lo hi (normalJet s i (divRow Y ij)) ≤ Cc i ∧
      H2 lo hi (normalJet s i (curlRow Y ij)) ≤ Cc i := by
    let hNorm := classicalLocalNorm hsx hsy
    obtain ⟨hal,hbl⟩ := chart_coefficient_model hNorm hKs hLf hG hm hA s i hi₁
      (fun F p hp => normal_line_at_classical2 (hReg.factors F) (inset_in_openRectangle hs.1 hp) i)
      (fun F j _ => by
        change ClassicalH2 lo hi (normalJet s j (chartFactor Y F))
        exact weighted_classical2 j hs.1.le (hReg.factors F j))
      (hGain.factorZero s hs) (hGain.factorGain s hs) ij
    have hsBound := mul_le_mul_of_nonneg_right hCcoef_s
      (add_nonneg (div_nonneg (hm i) (Nat.cast_nonneg i)) (conv_nonneg hEnv hEnv i))
    exact ⟨hal.trans hsBound, hbl.trans hsBound⟩
  have hField (j : ℕ) (_ : j ≤ n) (k : Bool) :
      H2 lo hi (D k (normalJet s j u)) ≤ W j ∧ H2 lo hi (D k (normalJet s j v)) ≤ W j := by
    have hu := weighted_H3_at_inset hs.1.le (hReg.total₁ j)
    have hv := weighted_H3_at_inset hs.1.le (hReg.total₂ j)
    have hpreU := H2_D_le_H3 k hu hv
    have hpreV := H2_D_le_H3 k hv hu
    rw [← H3_swap lo hi (normalJet s j U) (normalJet s j V)] at hpreV
    have hM := le_M hs (hReg.total₁ j) (hReg.total₂ j)
    exact ⟨corrected_D_norm k hs.1 hReg.physical₁ hReg.correction₁ (hReg.total₁ j)
      (hpreU.trans hM) (hGain.correctionGain s hs j k).1,
      corrected_D_norm k hs.1 hReg.physical₂ hReg.correction₂ (hReg.total₂ j)
      (hpreV.trans hM) (hGain.correctionGain s hs j k).2⟩
  have hDiv := actual_corrected_row_H2 n hs.1 hsx hsy hLr
    hReg.physical₁ hReg.physical₂ hReg.correction₁ hReg.correction₂ hReg.divCoefficients (hReg.source₁ n)
    (by rw [apply_divRow]; exact hReg.divergenceEq)
    (fun ij => (hGain.rowZero s hs ij).1) (fun i ih hn ij => (hHigh i ih hn ij).1)
    hField (hGain.correctionGain s hs n)
  have hCurl := actual_corrected_row_H2 n hs.1 hsx hsy hLr
    hReg.physical₁ hReg.physical₂ hReg.correction₁ hReg.correction₂ hReg.curlCoefficients (hReg.source₂ n)
    (by rw [apply_curlRow]; exact hReg.curlEq)
    (fun ij => (hGain.rowZero s hs ij).2) (fun i ih hn ij => (hHigh i ih hn ij).2)
    hField (hGain.correctionGain s hs n)
  dsimp only at hDiv hCurl
  rw [apply_divRow] at hDiv
  rw [apply_curlRow] at hCurl
  have hSource := hGain.sourceGain s hs n hn hn₂
  have hCW : 0 ≤ conv (positivePart Cc) W n :=
    conv_nonneg (fun j => by unfold positivePart; split <;> simp [hCc]) hW n
  have hCscaled := mul_le_mul_of_nonneg_right hKsK hCW
  have hFscaled := mul_le_mul_of_nonneg_right hKsK (mul_nonneg hLr (hA n))
  have hForce : 8 * K * (Lrow * (Q * L ^ n)) ≤ Dbound * L ^ n := by
    have hQpow := mul_nonneg hQ (pow_nonneg hL n)
    dsimp only [Dbound]
    nlinarith only [hQpow]
  unfold operatorH2
  linarith only [hDiv,hCurl,hSource,hCscaled,hFscaled,hForce]

/-- The corrected transverse PDE has analytic normal sections after the verified local
elliptic estimate and the quantitative gain hypotheses. In particular this does not assume
an operator-norm recurrence or a factorial estimate for the transported field. -/
theorem corrected_normal_analytic_from_chart {l r a b : Plane} {σ₀ : ℝ} {Y : Plane → Plane}
    {u v f g R S : Scalar} {p : Plane}
    (chart : AreaChart Y l r) (hab : a ≤ b) {δ : ℝ} (hδ : 0 < δ)
    (hpad : Y '' Icc l r ⊆ Icc (a + (δ, δ)) (b - (δ, δ)))
    (hY : ∀ p ∈ Icc l r, ContDiffAt ℝ 3 Y p)
    {m K C : ℝ} (hm : 0 < m) (hma : m ≤ a.1)
    (hK : ∀ p ∈ Icc l r, ‖fderiv ℝ Y p‖ ≤ K)
    (hC₁ : ∀ p ∈ Icc l r, ∀ (k : Bool) ij,
      |D k (divRow Y ij) p| ≤ C ∧ |D k (curlRow Y ij) p| ≤ C)
    (hC₂ : ∀ p ∈ Icc l r, ∀ (k j : Bool) ij,
      |D k (D j (divRow Y ij)) p| ≤ C ∧ |D k (D j (curlRow Y ij)) p| ≤ C)
    (hσ₀ : 0 < σ₀) (hReg : CorrectedRegularity l r Y u v f g R S)
    {d Lfactor Lrow G E Q L : ℝ} {N : ℕ}
    (hd : 0 < d) (hLf : 0 ≤ Lfactor) (hLr : 0 ≤ Lrow) (hG : 0 ≤ G)
    (hQ : 0 ≤ Q) (hL : 0 ≤ L)
    (hGain : CorrectedGains l r σ₀ Y u v f g R S d Lfactor Lrow G E Q L N)
    (hp : p.1 ∈ Ioo (lowerInset l σ₀).1 (upperInset r σ₀).1)
    (ht : p.2 ∈ Icc (lowerInset l σ₀).2 (upperInset r σ₀).2) :
    AnalyticAt ℝ (fun x => (scalarAdd u f (x,p.2), scalarAdd v g (x,p.2))) p.1 := by
  obtain ⟨J, hJ, hInterior⟩ := uniform_inset_norm_estimate chart hab hδ hpad hY hm hma hK hC₁ hC₂
  have hM := corrected_M_growth hσ₀ hReg hd hLf hLr hG hQ hL hJ.le hGain hInterior
  have ht₀ : p.2 ∈ Icc l.2 r.2 := by
    have hl : l.2 + σ₀ ≤ p.2 := ht.1
    have hr : p.2 ≤ r.2 - σ₀ := ht.2
    exact ⟨by linarith, by linarith⟩
  have hI : Ioo (lowerInset l σ₀).1 (upperInset r σ₀).1 ⊆ Ioo l.1 r.1 := by
    intro x hx
    have hl : l.1 + σ₀ < x := hx.1
    have hr : x < r.1 - σ₀ := hx.2
    exact ⟨by linarith, by linarith⟩
  have hV : (lowerInset l σ₀).2 < (upperInset r σ₀).2 :=
    sub_pos.mp (hd.trans_le (hGain.minWidth σ₀ ⟨hσ₀, le_rfl⟩).2)
  obtain ⟨h₁,h₂⟩ := normal_analytic_from_M hσ₀ hp ht hV hReg.total₁ hReg.total₂
    ((normal_section_contDiffOn hReg.total₁ ht₀).mono hI)
    ((normal_section_contDiffOn hReg.total₂ ht₀).mono hI) hM
  exact h₁.prod h₂

/-- If the correction has analytic normal sections, so does the physical field. -/
theorem physical_analytic_of_corrected {u v f g : Scalar} {p : Plane}
    (h : AnalyticAt ℝ (fun x => (scalarAdd u f (x,p.2), scalarAdd v g (x,p.2))) p.1)
    (hf : AnalyticAt ℝ (fun x => (f (x,p.2),g (x,p.2))) p.1) :
    AnalyticAt ℝ (fun x => (u (x,p.2),v (x,p.2))) p.1 := by
  have hsub := h.fun_sub hf
  convert hsub using 1
  funext x
  ext <;> simp [scalarAdd]

private theorem weight_le_unit (n : ℕ) : weight n ≤ 1 := by
  have h : (1 : ℝ) ≤ (n : ℝ) + 1 := le_add_of_nonneg_left (Nat.cast_nonneg n)
  unfold weight
  apply (div_le_iff₀ (by positivity : 0 < ((n : ℝ)+1)^2)).2
  simpa only [one_mul, one_pow] using pow_le_pow_left₀ (show (0 : ℝ) ≤ 1 by norm_num) h 2

/-- The five actual chart factors have uniform normal factorial bounds once the corrected
transported field has its H³ majorant. -/
theorem chart_factor_factorial {l r : Plane} {σ₀ : ℝ} {Y : Plane → Plane} {u v f g R S : Scalar}
    (hσ₀ : 0 < σ₀) (hReg : CorrectedRegularity l r Y u v f g R S)
    {d Lfactor Lrow G E Q L : ℝ} {N : ℕ} {c C : ℝ}
    (hd : 0 < d) (hLf : 0 ≤ Lfactor) (hG : 0 ≤ G) (hc : 0 < c) (hC : 0 < C)
    (hGain : CorrectedGains l r σ₀ Y u v f g R S d Lfactor Lrow G E Q L N)
    (hM : ∀ n, 1 ≤ n → M l r σ₀ (scalarAdd u f) (scalarAdd v g) n ≤ c * C ^ n * weight n) :
    ∃ B C' : ℝ, 0 ≤ B ∧ 0 < C' ∧ ∀ F n p, p ∈ slab l r σ₀ →
      |rawNormal n (chartFactor Y F) p| ≤ B * C' ^ n * (n.factorial : ℝ) := by
  let lo := lowerInset l σ₀
  let hi := upperInset r σ₀
  let K := Real.sqrt (4 * rectangleFactor lo hi)
  let B := max Lfactor (G * c)
  let m := M l r σ₀ (scalarAdd u f) (scalarAdd v g)
  have hσ : σ₀ ∈ Ioc 0 σ₀ := ⟨hσ₀,le_rfl⟩
  have hLo : lo.1 < hi.1 := sub_pos.mp (hd.trans_le (hGain.minWidth σ₀ hσ).1)
  have hHi : lo.2 < hi.2 := sub_pos.mp (hd.trans_le (hGain.minWidth σ₀ hσ).2)
  have hrf : 0 ≤ 4 * rectangleFactor lo hi := by
    have h1 := sub_nonneg.mpr hLo.le
    have h2 := sub_nonneg.mpr hHi.le
    unfold rectangleFactor
    positivity
  have hK : 0 ≤ K := Real.sqrt_nonneg _
  have hB : 0 ≤ B := hLf.trans (le_max_left _ _)
  refine ⟨K * B, C / σ₀, mul_nonneg hK hB, div_pos hC hσ₀, ?_⟩
  intro F n p hp
  let w := chartFactor Y F
  have hAdvance : H2 lo hi (normalJet σ₀ n w) ≤ B * C ^ n := by
    by_cases hn : n = 0
    · subst n
      rw [pow_zero, mul_one]
      exact (hGain.factorZero σ₀ hσ F).trans (le_max_left _ _)
    have h₁ : 1 ≤ n := by omega
    have hmr : 0 ≤ m n := M_nonnegative hσ₀ (hReg.total₁ n) (hReg.total₂ n)
    have hnR : (1 : ℝ) ≤ n := by exact_mod_cast h₁
    have hdiv : m n / (n : ℝ) ≤ m n := by
      simpa using div_le_div_of_nonneg_left hmr (show (0 : ℝ) < 1 by norm_num) hnR
    have hm0 := (hM n h₁).trans (by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left (weight_le_unit n) (mul_nonneg hc.le (pow_nonneg hC.le n)))
    calc
      _ ≤ G * (m n / (n : ℝ)) := hGain.factorGain σ₀ hσ F n h₁
      _ ≤ G * (c * C ^ n) := mul_le_mul_of_nonneg_left (hdiv.trans hm0) hG
      _ = (G * c) * C ^ n := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (pow_nonneg hC.le n)
  have hSup := Real.sqrt_le_sqrt (scalarH2_sup_squared hLo hHi hp
    (weighted_classical2 n hσ₀.le (hReg.factors F n)))
  rw [Real.sqrt_sq_eq_abs, Real.sqrt_mul hrf, ← H2] at hSup
  change |normalJet σ₀ n w p| ≤ K * H2 lo hi (normalJet σ₀ n w) at hSup
  have hW : 0 < weightFactor σ₀ n := by unfold weightFactor; positivity
  have heq : weightFactor σ₀ n * ((K * B) * (C / σ₀) ^ n * (n.factorial : ℝ)) = K * (B * C ^ n) := by
    unfold weightFactor
    rw [div_pow]
    have hf : 0 < (n.factorial : ℝ) := by positivity
    field_simp [pow_ne_zero n hσ₀.ne', hf.ne']
  have hAll := hSup.trans (mul_le_mul_of_nonneg_left hAdvance hK)
  rw [weighted_eq, abs_mul, abs_of_pos hW] at hAll
  exact le_of_mul_le_mul_left (hAll.trans_eq heq.symm) hW

/-- A local primitive of a function with factorial derivative bounds is analytic. -/
theorem primitive_analytic_of_factorial {l r b : ℝ} {f g : ℝ → ℝ}
    (hb : b ∈ Ioo l r) (hDer : ∀ x ∈ Ioo l r, HasDerivAt f (g x) x)
    (hG : ContDiffOn ℝ ∞ g (Ioo l r)) {B C B₀ : ℝ} (hB : 0 ≤ B) (hC : 0 < C)
    (hF : ∀ x ∈ Ioo l r, |f x| ≤ B₀)
    (hFac : ∀ n x, x ∈ Ioo l r → |iteratedDeriv n g x| ≤ B * C ^ n * (n.factorial : ℝ)) :
    AnalyticAt ℝ f b := by
  have he : EqOn (deriv f) g (Ioo l r) := fun x hx => (hDer x hx).deriv
  have hSmooth : ContDiffOn ℝ ∞ f (Ioo l r) :=
    (contDiffOn_infty_iff_deriv_of_isOpen isOpen_Ioo).2
      ⟨fun x hx => (hDer x hx).differentiableAt.differentiableWithinAt, hG.congr he⟩
  let B' := max B₀ B
  let C' := max 1 C
  have hB' : 0 ≤ B' := hB.trans (le_max_right _ _)
  have hC' : 0 < C' := zero_lt_one.trans_le (le_max_left _ _)
  refine analyticAt_of_factorial_bound isOpen_Ioo hSmooth hB' hC' ?_ hb
  intro n x hx
  rw [Real.norm_eq_abs]
  rcases n with _ | n
  · simp only [iteratedDeriv_zero, pow_zero, mul_one, Nat.factorial_zero, Nat.cast_one]
    exact (hF x hx).trans (le_max_left B₀ B)
  have hgerm : deriv f =ᶠ[𝓝 x] g := he.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds hx)
  rw [iteratedDeriv_succ', hgerm.iteratedDeriv_eq n]
  have hp : C ^ n ≤ C' ^ (n + 1) := (pow_le_pow_left₀ hC.le (le_max_right _ _) _).trans
    (pow_le_pow_right₀ (le_max_left 1 C) (Nat.le_succ _))
  have hfact : (n.factorial : ℝ) ≤ ((n + 1).factorial : ℝ) := by
    exact_mod_cast Nat.factorial_le (Nat.le_succ n)
  exact (hFac n x hx).trans (mul_le_mul
    (mul_le_mul (le_max_right B₀ B) hp (pow_nonneg hC.le n) hB') hfact (by positivity)
    (mul_nonneg hB' (pow_nonneg hC'.le _)))

/-- The actual chart has analytic normal sections. The gain already controls its first
coordinate and the normal derivative of its second coordinate. -/
theorem chart_normal_analytic_from_M {l r : Plane} {σ₀ : ℝ} {Y : Plane → Plane}
    {u v f g R S : Scalar} {p : Plane}
    (hY : ∀ q ∈ Icc l r, ContDiffAt ℝ 1 Y q)
    (hσ₀ : 0 < σ₀) (hReg : CorrectedRegularity l r Y u v f g R S)
    {d Lfactor Lrow G E Q L : ℝ} {N : ℕ}
    (hd : 0 < d) (hLf : 0 ≤ Lfactor) (hG : 0 ≤ G)
    (hGain : CorrectedGains l r σ₀ Y u v f g R S d Lfactor Lrow G E Q L N)
    (hM : ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ n, 1 ≤ n →
      M l r σ₀ (scalarAdd u f) (scalarAdd v g) n ≤ c * C ^ n * weight n)
    (hp : p.1 ∈ Ioo (lowerInset l σ₀).1 (upperInset r σ₀).1)
    (ht : p.2 ∈ Icc (lowerInset l σ₀).2 (upperInset r σ₀).2) :
    AnalyticAt ℝ (fun b => Y (b,p.2)) p.1 := by
  obtain ⟨c,C,hc,hC,hM⟩ := hM
  obtain ⟨B,C',hB,hC',hFac⟩ := chart_factor_factorial hσ₀ hReg hd hLf hG hc hC hGain hM
  let I := Ioo (lowerInset l σ₀).1 (upperInset r σ₀).1
  have hIn (b : ℝ) (hb : b ∈ I) : (b,p.2) ∈ slab l r σ₀ := ⟨⟨hb.1.le,ht.1⟩,⟨hb.2.le,ht.2⟩⟩
  have htBase : p.2 ∈ Icc l.2 r.2 := by
    have h := slab_subset hσ₀.le (hIn p.1 hp)
    exact ⟨h.1.2,h.2.2⟩
  have hI : I ⊆ Ioo l.1 r.1 := fun b hb => (inset_in_openRectangle hσ₀ (hIn b hb)).1
  have hRegFactor (F : Option (Bool × Bool)) :
      ContDiffOn ℝ ∞ (fun b => chartFactor Y F (b,p.2)) I :=
    (normal_section_h2 (hReg.factors F) htBase).mono hI
  have hYa : AnalyticAt ℝ (fun b => (Y (b,p.2)).1) p.1 := by
    refine analyticAt_of_factorial_bound isOpen_Ioo (hRegFactor none) hB hC' ?_ hp
    intro n x hx
    rw [Real.norm_eq_abs]
    exact hFac none n (x,p.2) (hIn x hx)
  let Z := fun q : Plane => (Y q).2
  let Db := chartFactor Y (some (false,true))
  have hDer (b : ℝ) (hb : b ∈ I) : HasDerivAt (fun x => Z (x,p.2)) (Db (b,p.2)) b := by
    have hD : DifferentiableAt ℝ Y (b,p.2) :=
      (hY _ (slab_subset hσ₀.le (hIn b hb))).differentiableAt one_ne_zero
    have hD₂ : DifferentiableAt ℝ Prod.snd (Y (b,p.2)) := hasFDerivAt_snd.differentiableAt
    have hfirst : first Z (b,p.2) = Db (b,p.2) := by
      change fderiv ℝ (Prod.snd ∘ Y) (b,p.2) (1,0) = _
      rw [fderiv_comp (b,p.2) hD₂ hD, fderiv_snd, ContinuousLinearMap.comp_apply]
      rfl
    rw [← hfirst]
    exact hasDerivAt_first (hD₂.comp (b,p.2) hD)
  have hCont : ContinuousOn (fun q : Plane => |Z q|) (slab l r σ₀) := fun q hq =>
    ((hY q (slab_subset hσ₀.le hq)).continuousAt.snd.abs).continuousWithinAt
  have hne : (slab l r σ₀).Nonempty := ⟨(p.1,p.2), hIn p.1 hp⟩
  obtain ⟨q,hq,hqMax⟩ := isCompact_Icc.exists_isMaxOn hne hCont
  have hYb : AnalyticAt ℝ (fun b => Z (b,p.2)) p.1 := by
    apply primitive_analytic_of_factorial hp hDer (hRegFactor (some (false,true))) hB hC'
      (fun b hb => hqMax (hIn b hb))
    intro n x hx
    exact hFac (some (false,true)) n (x,p.2) (hIn x hx)
  exact hYa.prod hYb

#print axioms corrected_D_norm
#print axioms correction_row_bound
#print axioms actual_corrected_row_H2
#print axioms corrected_M_growth
#print axioms corrected_normal_analytic_from_chart
#print axioms physical_analytic_of_corrected
#print axioms chart_factor_factorial
#print axioms primitive_analytic_of_factorial
#print axioms chart_normal_analytic_from_M

end
end CriticalEuler.PDEAnalyticClosure
