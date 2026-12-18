import CharacteristicGains

open Set
open scoped ContDiff BigOperators

namespace CriticalEuler.OpenChartLowOrderBounds

open EllipticEnergy InteriorElliptic RectangleNorms
open AnalyticClosure TransverseRecurrence CharacteristicGains

private theorem fixed_column_smooth {Y : Plane → Plane} {p e : Plane}
    (hY : ContDiffAt ℝ 3 Y p) :
    ContDiffAt ℝ 2 (fun x => fderiv ℝ Y x e) p :=
  (hY.fderiv_right (by norm_num : 2 + 1 ≤ (3 : WithTop ENat))).clm_apply contDiffAt_const

theorem factor_classicalH2_of_chart {l r : Plane} {Y : Plane → Plane}
    (hY : ∀ p ∈ Icc l r, ContDiffAt ℝ 3 Y p) (F : Option (Bool × Bool)) :
    ClassicalH2 l r (chartFactor Y F) := by
  intro p hp
  rcases F with _ | ⟨i,j⟩
  · exact contDiffAt_fst.comp p ((hY p hp).of_le (by norm_num))
  · cases i <;> cases j
    · exact contDiffAt_fst.comp p (fixed_column_smooth (hY p hp))
    · exact contDiffAt_snd.comp p (fixed_column_smooth (hY p hp))
    · exact contDiffAt_fst.comp p (fixed_column_smooth (hY p hp))
    · exact contDiffAt_snd.comp p (fixed_column_smooth (hY p hp))

theorem rows_classicalH2_of_chart {l r : Plane} {Y : Plane → Plane}
    (hY : ∀ p ∈ Icc l r, ContDiffAt ℝ 3 Y p) (ij : Bool × Bool) :
    ClassicalH2 l r (divRow Y ij) ∧ ClassicalH2 l r (curlRow Y ij) := by
  let h := factor_classicalH2_of_chart hY
  rcases ij with ⟨i,j⟩
  cases i <;> cases j
  · exact ⟨h (some (true,true)),fun p hp => (h (some (true,false)) p hp).neg⟩
  · exact ⟨fun p hp => (h (some (false,true)) p hp).neg,h (some (false,false))⟩
  · exact ⟨fun p hp => (h (some (true,false)) p hp).neg,fun p hp =>
      (contDiffAt_const.mul (h none p hp)).mul (h (some (true,true)) p hp)⟩
  · exact ⟨h (some (false,false)),fun p hp =>
      (contDiffAt_const.mul (h none p hp)).mul (h (some (false,true)) p hp)⟩

private theorem fixed_H2_le {l r : Plane} {σ σ₀ : ℝ} {f : Scalar}
    (hσ : σ ∈ Ioc 0 σ₀) (hf : ClassicalH2 l r f) :
    H2 (lowerInset l σ) (upperInset r σ) f ≤ H2 l r f := by
  have hRaw : rawNormal 0 f = f := by funext p; simp [rawNormal]
  have hWeighted (s : ℝ) : normalJet s 0 f = f := by
    rw [weighted_eq,hRaw]
    funext p
    simp [weightFactor]
  have hf' : ClassicalH2 l r (rawNormal 0 f) := by simpa only [hRaw] using hf
  simpa only [hWeighted,hRaw,weightFactor,pow_zero,Nat.factorial_zero,Nat.cast_one,div_one,one_mul]
    using H2_normalJet_uniform_bound hσ hf'

/-- The unweighted chart factors and the two rows have finite uniform H²
bounds on the positive insets of the base. The base chart only needs C³. -/
theorem finite_chart_H2_constants {l r : Plane} {σ₀ : ℝ} {Y : Plane → Plane}
    (hY : ∀ p ∈ Icc l r, ContDiffAt ℝ 3 Y p) :
    ∃ Lfactor Lrow : ℝ, 0 ≤ Lfactor ∧ 0 ≤ Lrow ∧
      (∀ s ∈ Ioc 0 σ₀, ∀ F,
        H2 (lowerInset l s) (upperInset r s) (normalJet s 0 (chartFactor Y F)) ≤ Lfactor) ∧
      (∀ s ∈ Ioc 0 σ₀, ∀ ij,
        H2 (lowerInset l s) (upperInset r s) (divRow Y ij) ≤ Lrow ∧
        H2 (lowerInset l s) (upperInset r s) (curlRow Y ij) ≤ Lrow) := by
  classical
  let A (F : Option (Bool × Bool)) := H2 l r (chartFactor Y F)
  let B (ij : Bool × Bool) := H2 l r (divRow Y ij) + H2 l r (curlRow Y ij)
  have hA (F) : 0 ≤ A F := H2_nonnegative _ _ _
  have hB (ij) : 0 ≤ B ij := add_nonneg (H2_nonnegative _ _ _) (H2_nonnegative _ _ _)
  have hFA (F) : A F ≤ ∑ F, A F :=
    Finset.single_le_sum (fun i _ => hA i) (Finset.mem_univ F)
  have hFB (ij) : B ij ≤ ∑ ij, B ij :=
    Finset.single_le_sum (fun i _ => hB i) (Finset.mem_univ ij)
  refine ⟨∑ F, A F,∑ ij,B ij,Finset.sum_nonneg (fun i _ => hA i),
    Finset.sum_nonneg (fun i _ => hB i),?_,?_⟩
  · intro s hs F
    have hz : normalJet s 0 (chartFactor Y F) = chartFactor Y F := by
      funext p
      simp [weighted_eq,weightFactor,rawNormal]
    rw [hz]
    exact (fixed_H2_le hs (factor_classicalH2_of_chart hY F)).trans (hFA F)
  · intro s hs ij
    have hRows := rows_classicalH2_of_chart hY ij
    refine ⟨(fixed_H2_le hs hRows.1).trans ?_,(fixed_H2_le hs hRows.2).trans ?_⟩
    · exact (le_add_of_nonneg_right (H2_nonnegative _ _ _)).trans (hFB ij)
    · exact (le_add_of_nonneg_left (H2_nonnegative _ _ _)).trans (hFB ij)

private theorem D_lower_smooth {f : Scalar} {p : Plane} {n : ℕ} (k : Bool)
    (hf : ContDiffAt ℝ ((n : WithTop ENat)+1) f p) : ContDiffAt ℝ n (D k f) p := by
  cases k <;> exact (hf.fderiv_right le_rfl).clm_apply contDiffAt_const

private theorem finite_coordinate_bound {I : Type*} [Fintype I] {J : Set Plane}
    (hJ : IsCompact J) {g : I → Scalar} (hg : ∀ i, ContinuousOn (g i) J) :
    ∃ C ≥ 0, ∀ i p, p ∈ J → |g i p| ≤ C := by
  classical
  have hi (i : I) : ∃ c, ∀ p ∈ J, ‖g i p‖ ≤ c := hJ.exists_bound_of_continuousOn (hg i)
  choose c hc using hi
  refine ⟨∑ i, max 0 (c i),Finset.sum_nonneg (fun _ _ => le_max_left _ _),fun i p hp => ?_⟩
  rw [← Real.norm_eq_abs]
  exact ((hc i p hp).trans (le_max_right _ _)).trans
    (Finset.single_le_sum (fun _ _ => le_max_left _ _) (Finset.mem_univ i))

/-- A finite C³ chart supplies the finite derivative constants entering the
interior div-curl estimate. -/
theorem finite_interior_chart_constants {l r : Plane} {Y : Plane → Plane}
    (hY : ∀ p ∈ Icc l r, ContDiffAt ℝ 3 Y p) :
    ∃ K C₀ : ℝ,
      (∀ p ∈ Icc l r, ‖fderiv ℝ Y p‖ ≤ K) ∧
      (∀ p ∈ Icc l r, ∀ (k : Bool) ij,
        |D k (divRow Y ij) p| ≤ C₀ ∧ |D k (curlRow Y ij) p| ≤ C₀) ∧
      (∀ p ∈ Icc l r, ∀ (k j : Bool) ij,
        |D k (D j (divRow Y ij)) p| ≤ C₀ ∧ |D k (D j (curlRow Y ij)) p| ≤ C₀) := by
  have hDY : ContinuousOn (fderiv ℝ Y) (Icc l r) := by
    intro p hp
    exact ((hY p hp).fderiv_right (by norm_num : 0 + 1 ≤ (3 : WithTop ENat))).continuousAt.continuousWithinAt
  obtain ⟨K,hK⟩ := isCompact_Icc.exists_bound_of_continuousOn hDY
  let A (row : Bool) (ij : Bool × Bool) := if row then curlRow Y ij else divRow Y ij
  have hA (row : Bool) (ij : Bool × Bool) : ClassicalH2 l r (A row ij) := by
    cases row
    · exact (rows_classicalH2_of_chart hY ij).1
    · exact (rows_classicalH2_of_chart hY ij).2
  let G₁ (i : Bool × Bool × (Bool × Bool)) := D i.2.1 (A i.1 i.2.2)
  let G₂ (i : Bool × Bool × Bool × (Bool × Bool)) := D i.2.1 (D i.2.2.1 (A i.1 i.2.2.2))
  have hG₁ (i) : ContinuousOn (G₁ i) (Icc l r) := fun p hp =>
    (D_lower_smooth (n := 1) i.2.1 (hA i.1 i.2.2 p hp)).continuousAt.continuousWithinAt
  have hG₂ (i) : ContinuousOn (G₂ i) (Icc l r) := fun p hp =>
    (D_lower_smooth (n := 0) i.2.1
      (D_lower_smooth (n := 1) i.2.2.1 (hA i.1 i.2.2.2 p hp))).continuousAt.continuousWithinAt
  obtain ⟨C₁,_,hC₁⟩ := finite_coordinate_bound isCompact_Icc hG₁
  obtain ⟨C₂,_,hC₂⟩ := finite_coordinate_bound isCompact_Icc hG₂
  exact ⟨K,max C₁ C₂,hK,
    fun p hp k ij => ⟨(hC₁ (false,k,ij) p hp).trans (le_max_left _ _),
      (hC₁ (true,k,ij) p hp).trans (le_max_left _ _)⟩,
    fun p hp k j ij => ⟨(hC₂ (false,k,j,ij) p hp).trans (le_max_right _ _),
      (hC₂ (true,k,j,ij) p hp).trans (le_max_right _ _)⟩⟩

end CriticalEuler.OpenChartLowOrderBounds
