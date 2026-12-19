import CapWinding
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-! Exact trace and circulation under subdivision and increasing reparametrization. -/

open Set Filter Topology MeasureTheory intervalIntegral

namespace CriticalEuler.OrientedSegmentOps

open CapWinding

noncomputable section

private theorem integrand_continuous (A : Segment) {z : ℂ} (hz : z ∉ A.trace) :
    ContinuousOn (fun t ↦ A.rate t / (A.path t - z)) (Icc A.lo A.hi) :=
  A.rate_continuous.div (A.continuous.sub continuousOn_const)
    (fun t ht ↦ sub_ne_zero.mpr (fun h ↦ hz ⟨t, ht, h⟩))

/-- The same oriented segment restricted to a nondegenerate closed subinterval. -/
def restrictSegment (A : Segment) {l r : ℝ} (hl : A.lo ≤ l) (hr : r ≤ A.hi) (h : l < r) : Segment where
  lo := l
  hi := r
  strict := h
  path := A.path
  rate := A.rate
  continuous := A.continuous.mono (Icc_subset_Icc hl hr)
  rate_continuous := A.rate_continuous.mono (Icc_subset_Icc hl hr)
  diff := fun t ht ↦ A.diff t ((Ioo_subset_Ioo hl hr) ht)

/-- Splitting an actual oriented segment preserves its exact trace and adds its circulation.
The circulation identity is asserted for centers off the trace. -/
theorem split_segment_preserves_trace_and_circulation
    (A : Segment) {m : ℝ} (hm : m ∈ Ioo A.lo A.hi) :
    let A₁ := restrictSegment A le_rfl hm.2.le hm.1
    let A₂ := restrictSegment A hm.1.le le_rfl hm.2
    A₁.trace ∪ A₂.trace = A.trace ∧
      ∀ z ∉ A.trace, A₁.circulation z + A₂.circulation z = A.circulation z := by
  constructor
  · change A.path '' Icc A.lo m ∪ A.path '' Icc m A.hi = A.path '' Icc A.lo A.hi
    rw [← image_union, Icc_union_Icc_eq_Icc hm.1.le hm.2.le]
  · intro z hz
    change (∫ t in A.lo..m, A.rate t / (A.path t - z)) +
      (∫ t in m..A.hi, A.rate t / (A.path t - z)) =
        ∫ t in A.lo..A.hi, A.rate t / (A.path t - z)
    have h := integrand_continuous A hz
    have hL : IntervalIntegrable (fun t ↦ A.rate t / (A.path t - z)) volume A.lo m :=
      (h.mono (Icc_subset_Icc_right hm.2.le)).intervalIntegrable_of_Icc hm.1.le
    have hR : IntervalIntegrable (fun t ↦ A.rate t / (A.path t - z)) volume m A.hi :=
      (h.mono (Icc_subset_Icc_left hm.1.le)).intervalIntegrable_of_Icc hm.2.le
    exact integral_add_adjacent_intervals hL hR

/-- Reparametrize an oriented segment using a C¹ scalar parameter map. The endpoint values
and corresponding closed/open interval conditions specify the orientation and range. -/
def reparametrizedSegment (A : Segment) {l r : ℝ} (h : l < r) {θ θ' : ℝ → ℝ}
    (hθ : ContinuousOn θ (Icc l r))
    (hθ' : ContinuousOn θ' (Icc l r))
    (hD : ∀ t ∈ Ioo l r, HasDerivAt θ (θ' t) t)
    (hMap : MapsTo θ (Icc l r) (Icc A.lo A.hi))
    (hInt : MapsTo θ (Ioo l r) (Ioo A.lo A.hi)) : Segment where
  lo := l
  hi := r
  strict := h
  path := A.path ∘ θ
  rate := fun t ↦ θ' t • A.rate (θ t)
  continuous := A.continuous.comp hθ hMap
  rate_continuous := by
    have hmul : ContinuousOn (fun t ↦ (θ' t : ℂ) * A.rate (θ t)) (Icc l r) :=
      (Complex.continuous_ofReal.comp_continuousOn hθ').mul (A.rate_continuous.comp hθ hMap)
    simpa only [Complex.real_smul] using hmul
  diff := fun t ht ↦ (A.diff (θ t) (hInt ht)).scomp t (hD t ht)

/-- Reparametrizing onto the original interval in its orientation leaves the trace and
winding contribution unchanged away from the trace. -/
theorem reparametrization_preserves_trace_and_circulation
    (A : Segment) {l r : ℝ} (h : l < r) {θ θ' : ℝ → ℝ}
    (hθ : ContinuousOn θ (Icc l r)) (hθ' : ContinuousOn θ' (Icc l r))
    (hD : ∀ t ∈ Ioo l r, HasDerivAt θ (θ' t) t)
    (hMap : MapsTo θ (Icc l r) (Icc A.lo A.hi))
    (hInt : MapsTo θ (Ioo l r) (Ioo A.lo A.hi))
    (hL : θ l = A.lo) (hR : θ r = A.hi) :
    let S := reparametrizedSegment A h hθ hθ' hD hMap hInt
    S.path S.lo = A.path A.lo ∧ S.path S.hi = A.path A.hi ∧ S.trace = A.trace ∧
      ∀ z ∉ A.trace, S.circulation z = A.circulation z := by
  have hOnto : θ '' Icc l r = Icc A.lo A.hi := by
    apply Subset.antisymm (mapsTo_iff_image_subset.mp hMap)
    rw [← hL, ← hR]
    exact intermediate_value_Icc h.le hθ
  refine ⟨congrArg A.path hL, congrArg A.path hR, ?_, ?_⟩
  · change (A.path ∘ θ) '' Icc l r = A.path '' Icc A.lo A.hi
    rw [image_comp, hOnto]
  · intro z hz
    let f := fun t ↦ A.rate t / (A.path t - z)
    have hC : ContinuousOn f (θ '' uIcc l r) := by
      rw [uIcc_of_le h.le, hOnto]
      exact integrand_continuous A hz
    have hi := integral_deriv_smul_comp'' (f := θ) (f' := θ') (g := f)
      (by rwa [uIcc_of_le h.le])
      (fun t ht ↦ (hD t (by simpa only [min_eq_left h.le, max_eq_right h.le] using ht)).hasDerivWithinAt)
      (by rwa [uIcc_of_le h.le]) hC
    rw [hL, hR] at hi
    change (∫ t in l..r, (θ' t • A.rate (θ t)) / (A.path (θ t) - z)) =
      ∫ t in A.lo..A.hi, A.rate t / (A.path t - z)
    simp_rw [smul_div_assoc]
    exact hi

end
end CriticalEuler.OrientedSegmentOps

#print axioms CriticalEuler.OrientedSegmentOps.split_segment_preserves_trace_and_circulation
#print axioms CriticalEuler.OrientedSegmentOps.reparametrization_preserves_trace_and_circulation
