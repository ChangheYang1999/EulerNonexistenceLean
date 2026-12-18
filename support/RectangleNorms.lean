import RectangleAlgebra
import TransverseRecurrence

/-! Genuine scalar H² norm on a rectangle and its local-algebra interface. -/

open Set Filter MeasureTheory
open scoped Topology ContDiff BigOperators ENNReal

namespace CriticalEuler.RectangleNorms

open InteriorElliptic EllipticEnergy RectangleAlgebra TransverseRecurrence

noncomputable section

def H2 (l r : Plane) (f : Scalar) : ℝ := Real.sqrt (scalarH2Squared l r f)
def H3 (l r : Plane) (u v : Scalar) : ℝ := Real.sqrt (∫ p in Icc l r, H3Squares u v p)

theorem H2_nonnegative (l r : Plane) (f : Scalar) : 0 ≤ H2 l r f := Real.sqrt_nonneg _
theorem H3_nonnegative (l r : Plane) (u v : Scalar) : 0 ≤ H3 l r u v := Real.sqrt_nonneg _

/-- A closed rectangle with twice continuously differentiable germs at all its points. -/
def ClassicalH2 (l r : Plane) (f : Scalar) : Prop := ∀ p ∈ Icc l r, ContDiffAt ℝ 2 f p

private theorem D_smooth {n : ℕ} (i : Bool) {f : Scalar} {p : Plane}
    (h : ContDiffAt ℝ ((n : WithTop ℕ∞) + 1) f p) : ContDiffAt ℝ n (D i f) p := by
  cases i <;> exact (h.fderiv_right le_rfl).clm_apply contDiffAt_const

private theorem jet_continuousAt (J : JetIndex) {f : Scalar} {p : Plane} (h : ContDiffAt ℝ 2 f p) :
    ContinuousAt (jet J f) p := by
  rcases J with _ | J
  · exact h.continuousAt
  · rcases J with i | ⟨i,j⟩
    · exact (D_smooth (n := 1) i h).continuousAt
    · exact (D_smooth (n := 0) i (D_smooth (n := 1) j h)).continuousAt

private theorem jet_memLp {l r : Plane} {f : Scalar} (hf : ClassicalH2 l r f) (i : JetIndex) :
    MemLp (jet i f) 2 (volume.restrict (Icc l r)) := by
  have hc : ContinuousOn (jet i f) (Icc l r) := fun p hp => (jet_continuousAt i (hf p hp)).continuousWithinAt
  exact (memLp_two_iff_integrable_sq (hc.aestronglyMeasurable measurableSet_Icc)).2
    ((hc.pow 2).integrableOn_compact isCompact_Icc)

private def jetLp {l r : Plane} {f : Scalar} (hf : ClassicalH2 l r f) :
    PiLp 2 (fun _ : JetIndex => Lp ℝ 2 (volume.restrict (Icc l r))) :=
  WithLp.toLp 2 (fun i => (jet_memLp hf i).toLp (jet i f))

private theorem jetLp_norm {l r : Plane} {f : Scalar} (hf : ClassicalH2 l r f) : ‖jetLp hf‖ = H2 l r f := by
  have hsum := integral_finset_sum (μ := volume.restrict (Icc l r)) Finset.univ
    (fun i _ => (jet_memLp hf i).integrable_sq)
  rw [PiLp.norm_eq_of_L2, H2, scalarH2Squared, hsum]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  change ‖(jet_memLp hf i).toLp (jet i f)‖ ^ 2 = _
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [(jet_memLp hf i).coeFn_toLp] with p hp
  change ((jet_memLp hf i).toLp (jet i f)) p * ((jet_memLp hf i).toLp (jet i f)) p = _
  rw [hp, sq]

private theorem D_eq_of_eventuallyEq {f g : Scalar} {p : Plane} (i : Bool) (he : f =ᶠ[𝓝 p] g) :
    D i f p = D i g p := by
  cases i
  · change fderiv ℝ f p (1,0) = fderiv ℝ g p (1,0)
    rw [he.fderiv_eq]
  · change fderiv ℝ f p (0,1) = fderiv ℝ g p (0,1)
    rw [he.fderiv_eq]

private theorem D_add_at {f g : Scalar} {p : Plane} (i : Bool)
    (hf : DifferentiableAt ℝ f p) (hg : DifferentiableAt ℝ g p) :
    D i (fun x => f x + g x) p = D i f p + D i g p := by
  cases i
  · exact (hasDerivAt_first (hf.add hg)).unique ((hasDerivAt_first hf).add (hasDerivAt_first hg))
  · exact (hasDerivAt_second (hf.add hg)).unique ((hasDerivAt_second hf).add (hasDerivAt_second hg))

private theorem jet_add_at {f g : Scalar} {p : Plane} (J : JetIndex)
    (hf : ContDiffAt ℝ 2 f p) (hg : ContDiffAt ℝ 2 g p) :
    jet J (fun x => f x + g x) p = jet J f p + jet J g p := by
  rcases J with _ | J
  · rfl
  rcases J with i | ⟨i,j⟩
  · exact D_add_at i (hf.differentiableAt (by norm_num)) (hg.differentiableAt (by norm_num))
  · have hf₁ : ContDiffAt ℝ 1 f p := hf.of_le (by norm_num)
    have hg₁ : ContDiffAt ℝ 1 g p := hg.of_le (by norm_num)
    have he : D j (fun x => f x + g x) =ᶠ[𝓝 p] (fun x => D j f x + D j g x) := by
      filter_upwards [hf₁.eventually (by norm_num), hg₁.eventually (by norm_num)] with x hx hy
      exact D_add_at j (hx.differentiableAt one_ne_zero) (hy.differentiableAt one_ne_zero)
    exact (D_eq_of_eventuallyEq i he).trans (D_add_at i
      ((D_smooth (n := 1) j hf).differentiableAt one_ne_zero)
      ((D_smooth (n := 1) j hg).differentiableAt one_ne_zero))

/-- Triangle inequality for the true rectangular H² norm. -/
theorem H2_triangle {l r : Plane} {f g : Scalar} (hf : ClassicalH2 l r f) (hg : ClassicalH2 l r g) :
    H2 l r (fun p => f p + g p) ≤ H2 l r f + H2 l r g := by
  have hfg : ClassicalH2 l r (fun p => f p + g p) := fun p hp => (hf p hp).add (hg p hp)
  have he : jetLp hfg = jetLp hf + jetLp hg := by
    apply WithLp.ofLp_injective
    funext i
    change (jet_memLp hfg i).toLp (jet i (fun p => f p + g p)) =
      (jet_memLp hf i).toLp (jet i f) + (jet_memLp hg i).toLp (jet i g)
    rw [← MemLp.toLp_add]
    apply MemLp.toLp_congr
    filter_upwards [ae_restrict_mem measurableSet_Icc] with p hp
    exact jet_add_at i (hf p hp) (hg p hp)
  rw [← jetLp_norm hfg, ← jetLp_norm hf, ← jetLp_norm hg, he]
  exact norm_add_le _ _

theorem D_const_mul (i : Bool) (c : ℝ) (f : Scalar) :
    D i (fun p => c * f p) = fun p => c * D i f p := by
  funext p
  have he : (fun x => c * f x) = c • f := rfl
  rw [he]
  cases i
  · change fderiv ℝ (c • f) p (1,0) = c * fderiv ℝ f p (1,0)
    rw [fderiv_const_smul_field]
    rfl
  · change fderiv ℝ (c • f) p (0,1) = c * fderiv ℝ f p (0,1)
    rw [fderiv_const_smul_field]
    rfl

theorem jet_const_mul (J : JetIndex) (c : ℝ) (f : Scalar) :
    jet J (fun p => c * f p) = fun p => c * jet J f p := by
  rcases J with _ | J
  · rfl
  rcases J with i | ⟨i,j⟩
  · exact D_const_mul i c f
  · change D i (D j (fun p => c * f p)) = _
    rw [D_const_mul j, D_const_mul i]
    rfl

/-- Scalar multiplication passes through all jet orders. -/
theorem H2_const_mul (l r : Plane) (c : ℝ) (f : Scalar) :
    H2 l r (fun p => c * f p) = |c| * H2 l r f := by
  unfold H2 scalarH2Squared
  simp_rw [jet_const_mul, mul_pow, ← Finset.mul_sum]
  rw [integral_const_mul, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs]

private theorem rectangle_product (l r : Plane) : Icc l r = Icc l.1 r.1 ×ˢ Icc l.2 r.2 := by
  ext p
  exact ⟨fun hp => ⟨⟨hp.1.1, hp.2.1⟩, ⟨hp.1.2, hp.2.2⟩⟩,
    fun hp => ⟨⟨hp.1.1, hp.2.1⟩, ⟨hp.1.2, hp.2.2⟩⟩⟩

private theorem D_eqOn_open {s : Set Plane} {f g : Scalar} (i : Bool) (hs : IsOpen s) (he : EqOn f g s) :
    EqOn (D i f) (D i g) s :=
  fun _ hp => D_eq_of_eventuallyEq i (he.eventuallyEq_of_mem (hs.mem_nhds hp))

private theorem jet_eqOn_open {s : Set Plane} {f g : Scalar} (J : JetIndex) (hs : IsOpen s) (he : EqOn f g s) :
    EqOn (jet J f) (jet J g) s := by
  rcases J with _ | J
  · exact he
  rcases J with i | ⟨i,j⟩
  · exact D_eqOn_open i hs he
  · exact D_eqOn_open i hs (D_eqOn_open j hs he)

/-- Equality on the closed rectangle suffices for equality of the norms. The boundary is null,
and all jets coincide on the open rectangle even before any regularity assumptions. -/
theorem H2_congrOn {l r : Plane} {f g : Scalar} (he : EqOn f g (Icc l r)) : H2 l r f = H2 l r g := by
  let U := Ioo l.1 r.1 ×ˢ Ioo l.2 r.2
  have hU : IsOpen U := isOpen_Ioo.prod isOpen_Ioo
  have hsub : U ⊆ Icc l r := by
    rw [rectangle_product]
    exact Set.prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self
  have hAe : U =ᵐ[(volume : Measure Plane)] Icc l r := by
    rw [rectangle_product, Measure.volume_eq_prod ℝ ℝ]
    exact Measure.set_prod_ae_eq Ioo_ae_eq_Icc Ioo_ae_eq_Icc
  have hJet (J : JetIndex) := jet_eqOn_open J hU (he.mono hsub)
  unfold H2 scalarH2Squared
  apply congrArg Real.sqrt
  rw [← Measure.restrict_congr_set hAe]
  apply setIntegral_congr_fun hU.measurableSet
  intro p hp
  exact Finset.sum_congr rfl (fun i _ => by rw [hJet i hp])

/-- Instantiate all of the local algebra interface on the actual classical rectangular H² norm. -/
def classicalLocalNorm {l r : Plane} (h₁ : l.1 < r.1) (h₂ : l.2 < r.2) :
    LocalAlgebraNorm (Icc l r) (H2 l r) (Real.sqrt (448 * rectangleFactor l r)) where
  admissible := ClassicalH2 l r
  nonneg := H2_nonnegative l r
  congrOn := H2_congrOn
  zero := by
    have h := H2_const_mul l r 0 (fun _ => 0)
    simpa only [zero_mul, abs_zero] using h
  zero_mem := fun _ _ => contDiffAt_const
  add_mem := fun hf hg p hp => (hf p hp).add (hg p hp)
  const_mul_mem := by intro c f hf p hp; exact contDiffAt_const.mul (hf p hp)
  mul_mem := fun hf hg p hp => (hf p hp).mul (hg p hp)
  add_le := H2_triangle
  const_mul := H2_const_mul l r
  mul_le := by
    intro f g hf hg
    simpa only [H2, mul_assoc] using rectangle_H2_norm_mul h₁ h₂ hf hg

/-- Three continuously differentiable germs at every point of the rectangle. -/
def ClassicalH3 (l r : Plane) (f : Scalar) : Prop := ∀ p ∈ Icc l r, ContDiffAt ℝ 3 f p

private theorem gradient_nonnegative (u v : Scalar) (p : Plane) : 0 ≤ gradientSquares u v p := by
  unfold gradientSquares
  positivity

private theorem H3_pointwise_nonnegative (u v : Scalar) (p : Plane) : 0 ≤ H3Squares u v p := by
  apply add_nonneg
  · unfold pairSquares; positivity
  · exact Finset.sum_nonneg (fun _ _ => gradient_nonnegative _ _ _)

private theorem jet_smooth (J : JetIndex) {u : Scalar} {p : Plane} (hu : ContDiffAt ℝ 3 u p) :
    ContDiffAt ℝ 1 (jet J u) p := by
  rcases J with _ | J
  · exact hu.of_le (by norm_num)
  rcases J with i | ⟨i,j⟩
  · exact D_smooth i (hu.of_le (by norm_num))
  · exact D_smooth i (D_smooth (n := 2) j hu)

private theorem gradient_integrable {l r : Plane} {u v : Scalar}
    (hu : ∀ p ∈ Icc l r, ContDiffAt ℝ 1 u p) (hv : ∀ p ∈ Icc l r, ContDiffAt ℝ 1 v p) :
    IntegrableOn (gradientSquares u v) (Icc l r) := by
  apply ContinuousOn.integrableOn_compact isCompact_Icc
  intro p hp
  have h₁ := (D_smooth (n := 0) false (hu p hp)).continuousAt
  have h₂ := (D_smooth (n := 0) true (hu p hp)).continuousAt
  have h₃ := (D_smooth (n := 0) false (hv p hp)).continuousAt
  have h₄ := (D_smooth (n := 0) true (hv p hp)).continuousAt
  exact ((((h₁.pow 2).add (h₂.pow 2)).add (h₃.pow 2)).add (h₄.pow 2)).continuousWithinAt

private theorem H3_integrable {l r : Plane} {u v : Scalar}
    (hu : ClassicalH3 l r u) (hv : ClassicalH3 l r v) : IntegrableOn (H3Squares u v) (Icc l r) := by
  have hp : IntegrableOn (pairSquares u v) (Icc l r) := by
    apply ContinuousOn.integrableOn_compact isCompact_Icc
    intro p hq
    exact (((hu p hq).continuousAt.pow 2).add ((hv p hq).continuousAt.pow 2)).continuousWithinAt
  exact hp.add (integrable_finset_sum Finset.univ fun J _ =>
    gradient_integrable (fun p hp => jet_smooth J (hu p hp)) (fun p hp => jet_smooth J (hv p hp)))

private theorem jet_gradient_le (J : JetIndex) (u v : Scalar) (p : Plane) :
    gradientSquares (jet J u) (jet J v) p ≤ H3Squares u v p := by
  exact (Finset.single_le_sum (f := fun i => gradientSquares (jet i u) (jet i v) p)
    (fun i _ => gradient_nonnegative _ _ _) (Finset.mem_univ J)).trans
    (le_add_of_nonneg_left (by unfold pairSquares; positivity))

private theorem D_square_bound (i : Bool) (u v : Scalar) (p : Plane) :
    D i u p ^ 2 ≤ gradientSquares u v p := by
  cases i <;> simp only [D, Bool.false_eq_true, ↓reduceIte, gradientSquares] <;>
    linarith [sq_nonneg (first u p), sq_nonneg (second u p), sq_nonneg (first v p), sq_nonneg (second v p)]

private theorem jet_bound_H3 (J : JetIndex) (u v : Scalar) (p : Plane) : jet J u p ^ 2 ≤ H3Squares u v p := by
  rcases J with _ | J
  · change u p ^ 2 ≤ _
    unfold H3Squares pairSquares
    exact (le_add_of_nonneg_right (sq_nonneg (v p))).trans
      (le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => gradient_nonnegative _ _ _))
  rcases J with i | ⟨i,j⟩
  · exact (D_square_bound i u v p).trans (jet_gradient_le none u v p)
  · exact (D_square_bound i (D j u) (D j v) p).trans (jet_gradient_le (some (.inl j)) u v p)

private theorem jet_D_bound_H3 (J : JetIndex) (k : Bool) (u v : Scalar) (p : Plane) :
    jet J (D k u) p ^ 2 ≤ H3Squares u v p := by
  rcases J with _ | J
  · exact (D_square_bound k u v p).trans (jet_gradient_le none u v p)
  rcases J with i | ⟨i,j⟩
  · exact (D_square_bound i (D k u) (D k v) p).trans (jet_gradient_le (some (.inl k)) u v p)
  · exact (D_square_bound i (D j (D k u)) (D j (D k v)) p).trans
      (jet_gradient_le (some (.inr (j,k))) u v p)

private theorem H2_bound_from_jet {l r : Plane} {w u v : Scalar}
    (hw : ClassicalH2 l r w) (hu : ClassicalH3 l r u) (hv : ClassicalH3 l r v)
    (h : ∀ J p, jet J w p ^ 2 ≤ H3Squares u v p) :
    H2 l r w ≤ 3 * H3 l r u v := by
  have hEach (J : JetIndex) :
      (∫ p in Icc l r, jet J w p ^ 2) ≤ ∫ p in Icc l r, H3Squares u v p :=
    integral_mono_ae (jet_memLp hw J).integrable_sq (H3_integrable hu hv)
      (Eventually.of_forall fun p => h J p)
  have hSum : scalarH2Squared l r w ≤ 7 * (∫ p in Icc l r, H3Squares u v p) := by
    unfold scalarH2Squared
    rw [integral_finset_sum Finset.univ (fun J _ => (jet_memLp hw J).integrable_sq)]
    calc
      _ ≤ ∑ _J : JetIndex, ∫ p in Icc l r, H3Squares u v p := Finset.sum_le_sum (fun J _ => hEach J)
      _ = _ := by simp [JetIndex]
  have hE : 0 ≤ (∫ p in Icc l r, H3Squares u v p) := integral_nonneg (H3_pointwise_nonnegative u v)
  unfold H2 H3
  calc
    _ ≤ Real.sqrt (9 * (∫ p in Icc l r, H3Squares u v p)) :=
      Real.sqrt_le_sqrt (hSum.trans (mul_le_mul_of_nonneg_right (by norm_num) hE))
    _ = _ := by rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 9)]; norm_num

/-- A component H² norm and each first-derivative H² norm are controlled by the pair H³ norm. -/
theorem H2_le_H3 {l r : Plane} {u v : Scalar} (hu : ClassicalH3 l r u) (hv : ClassicalH3 l r v) :
    H2 l r u ≤ 3 * H3 l r u v :=
  H2_bound_from_jet (fun p hp => (hu p hp).of_le (by norm_num)) hu hv (fun J p => jet_bound_H3 J u v p)

theorem H2_D_le_H3 {l r : Plane} {u v : Scalar} (k : Bool) (hu : ClassicalH3 l r u) (hv : ClassicalH3 l r v) :
    H2 l r (D k u) ≤ 3 * H3 l r u v :=
  H2_bound_from_jet (fun p hp => D_smooth k (hu p hp)) hu hv (fun J p => jet_D_bound_H3 J k u v p)

theorem H3_swap (l r : Plane) (u v : Scalar) : H3 l r u v = H3 l r v u := by
  unfold H3
  congr 1
  apply integral_congr_ae
  apply Eventually.of_forall
  intro p
  have hgrad (U V : Scalar) : gradientSquares U V p = gradientSquares V U p := by
    unfold gradientSquares
    ring
  simp only [H3Squares, pairSquares, hgrad]
  ring

theorem H3_const_mul (l r : Plane) (c : ℝ) (u v : Scalar) :
    H3 l r (fun p => c * u p) (fun p => c * v p) = |c| * H3 l r u v := by
  have hgrad (U V : Scalar) (p : Plane) :
      gradientSquares (fun q => c * U q) (fun q => c * V q) p = c ^ 2 * gradientSquares U V p := by
    have h₁ := congrFun (D_const_mul false c U) p
    have h₂ := congrFun (D_const_mul true c U) p
    have h₃ := congrFun (D_const_mul false c V) p
    have h₄ := congrFun (D_const_mul true c V) p
    change first (fun q => c * U q) p = c * first U p at h₁
    change second (fun q => c * U q) p = c * second U p at h₂
    change first (fun q => c * V q) p = c * first V p at h₃
    change second (fun q => c * V q) p = c * second V p at h₄
    simp only [gradientSquares, h₁, h₂, h₃, h₄]
    ring
  have heq (p : Plane) : H3Squares (fun q => c * u q) (fun q => c * v q) p = c ^ 2 * H3Squares u v p := by
    simp only [H3Squares, pairSquares, jet_const_mul, hgrad]
    rw [← Finset.mul_sum]
    ring
  unfold H3
  simp_rw [heq]
  rw [integral_const_mul, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs]

/-- Exact relation between the pair squared H² integral and the two scalar norms. -/
theorem pairH2_integral {l r : Plane} {u v : Scalar} (hu : ClassicalH2 l r u) (hv : ClassicalH2 l r v) :
    (∫ p in Icc l r, H2Squares u v p) = H2 l r u ^ 2 + H2 l r v ^ 2 := by
  unfold H2Squares pairSquares H2 scalarH2Squared
  have hn (f : Scalar) : 0 ≤ ∫ p in Icc l r, ∑ J : JetIndex, jet J f p ^ 2 :=
    integral_nonneg fun p => Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  rw [Real.sq_sqrt (hn u), Real.sq_sqrt (hn v)]
  simp_rw [Finset.sum_add_distrib]
  exact integral_add (integrable_finset_sum Finset.univ (fun J _ => (jet_memLp hu J).integrable_sq))
    (integrable_finset_sum Finset.univ (fun J _ => (jet_memLp hv J).integrable_sq))

theorem H3_mono {l r L R : Plane} {u v : Scalar}
    (hsub : Icc l r ⊆ Icc L R) (hu : ClassicalH3 L R u) (hv : ClassicalH3 L R v) :
    H3 l r u v ≤ H3 L R u v :=
  Real.sqrt_le_sqrt (setIntegral_mono_set (H3_integrable hu hv)
    (Eventually.of_forall (H3_pointwise_nonnegative u v)) (Eventually.of_forall hsub))

/-- Convert a squared local energy estimate to the exact first-order cutoff loss in the unsquared norm. -/
theorem H3_from_squared {l r l' r' : Plane} {u v L₁ L₂ : Scalar} {c a b G : ℝ}
    (hc : 0 < c) (ha : 0 ≤ a) (hb : 0 ≤ b) (hG : 0 ≤ G)
    (hu : ClassicalH2 l r u) (hv : ClassicalH2 l r v)
    (hL₁ : ClassicalH2 l r L₁) (hL₂ : ClassicalH2 l r L₂)
    (hEnergy : c * (∫ p in Icc l' r', H3Squares u v p) ≤
      a * (∫ p in Icc l r, H2Squares L₁ L₂ p) +
      b * (1 + G) ^ 2 * (∫ p in Icc l r, H2Squares u v p)) :
    H3 l' r' u v ≤ Real.sqrt ((a + b) / c) *
      ((H2 l r L₁ + H2 l r L₂) + (1 + G) * (H2 l r u + H2 l r v)) := by
  let t := H2 l r L₁ + H2 l r L₂
  let w := (1 + G) * (H2 l r u + H2 l r v)
  let k := Real.sqrt ((a + b) / c)
  have ht : 0 ≤ t := add_nonneg (H2_nonnegative _ _ _) (H2_nonnegative _ _ _)
  have hwp : 0 ≤ 1 + G := by linarith
  have hw : 0 ≤ w := mul_nonneg hwp (add_nonneg (H2_nonnegative _ _ _) (H2_nonnegative _ _ _))
  have hk : 0 ≤ k := Real.sqrt_nonneg _
  have hI : a * (∫ p in Icc l r, H2Squares L₁ L₂ p) ≤ a * t ^ 2 := by
    apply mul_le_mul_of_nonneg_left _ ha
    rw [pairH2_integral hL₁ hL₂]
    dsimp [t]
    nlinarith [mul_nonneg (H2_nonnegative l r L₁) (H2_nonnegative l r L₂)]
  have hJ : b * (1 + G) ^ 2 * (∫ p in Icc l r, H2Squares u v p) ≤ b * w ^ 2 := by
    rw [show w ^ 2 = (1 + G) ^ 2 * (H2 l r u + H2 l r v) ^ 2 by exact mul_pow _ _ 2]
    rw [← mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (mul_nonneg hb (sq_nonneg _))
    rw [pairH2_integral hu hv]
    nlinarith [mul_nonneg (H2_nonnegative l r u) (H2_nonnegative l r v)]
  have hScale : c * k ^ 2 = a + b := by
    dsimp only [k]
    rw [Real.sq_sqrt (div_nonneg (add_nonneg ha hb) hc.le)]
    field_simp
  have htw : a * t ^ 2 + b * w ^ 2 ≤ c * (k * (t + w)) ^ 2 := by
    rw [show c * (k * (t + w)) ^ 2 = (c * k ^ 2) * (t + w) ^ 2 by ring, hScale]
    nlinarith only [mul_nonneg ha (sq_nonneg w), mul_nonneg hb (sq_nonneg t),
      mul_nonneg (mul_nonneg ha ht) hw, mul_nonneg (mul_nonneg hb ht) hw]
  have hAll := (hEnergy.trans (add_le_add hI hJ)).trans htw
  change Real.sqrt _ ≤ k * (t + w)
  exact (Real.sqrt_le_iff).2 ⟨mul_nonneg hk (add_nonneg ht hw), le_of_mul_le_mul_left hAll hc⟩

#print axioms H2_triangle
#print axioms H2_const_mul
#print axioms H2_congrOn
#print axioms classicalLocalNorm
#print axioms H2_D_le_H3
#print axioms H3_const_mul
#print axioms pairH2_integral
#print axioms H3_mono
#print axioms H3_from_squared

end
end CriticalEuler.RectangleNorms
