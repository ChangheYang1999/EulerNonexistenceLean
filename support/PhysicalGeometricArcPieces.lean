import RegularIntervalPatches
import OrderedGeometricArcs

/-! The finite graph edges retain genuine regular planar chart representatives. -/

open Set Filter Function Topology
open scoped ContDiff

namespace CriticalEuler.CompactIntervalPatches

/-- An oriented regular planar curve on the unit interval with the exact
open and closed images of a geometric edge of the trace. -/
structure RegularArcPiece (K : Set Plane) (a b : K) (E : Set K) where
  path : ℝ → Plane
  start : path 0 = a.1
  stop : path 1 = b.1
  smooth : ∀ t ∈ Icc (0 : ℝ) 1, ContDiffAt ℝ 1 path t
  regular : ∀ t ∈ Icc (0 : ℝ) 1, deriv path t ≠ 0
  injOn : InjOn path (Icc (0 : ℝ) 1)
  openTrace : path '' Ioo (0 : ℝ) 1 = (Subtype.val : K → Plane) '' E
  closedTrace : path '' Icc (0 : ℝ) 1 = (Subtype.val : K → Plane) '' closure E

private theorem unit_to_interval_images {a b : ℝ} (h : a < b) :
    (fun t : ℝ => a+(b-a)*t) '' Icc 0 1 = Icc a b ∧
      (fun t : ℝ => a+(b-a)*t) '' Ioo 0 1 = Ioo a b := by
  have hp : 0 < b-a := sub_pos.mpr h
  have hor (y : ℝ) : a+(b-a)*((y-a)/(b-a)) = y := by field_simp; ring
  constructor
  · ext y
    constructor
    · rintro ⟨t,ht,rfl⟩
      have h₀ := mul_nonneg hp.le ht.1
      have h₁ := mul_le_mul_of_nonneg_left ht.2 hp.le
      exact ⟨by linarith,by linarith⟩
    · intro hy
      refine ⟨(y-a)/(b-a),⟨div_nonneg (sub_nonneg.mpr hy.1) hp.le,?_⟩,hor y⟩
      exact (div_le_one hp).mpr (by linarith [hy.2])
  · ext y
    constructor
    · rintro ⟨t,ht,rfl⟩
      have h₀ := mul_pos hp ht.1
      have h₁ := mul_lt_mul_of_pos_left ht.2 hp
      exact ⟨by linarith,by linarith⟩
    · intro hy
      refine ⟨(y-a)/(b-a),⟨div_pos (sub_pos.mpr hy.1) hp,?_⟩,hor y⟩
      exact (div_lt_one hp).mpr (by linarith [hy.2])

private theorem unit_reflection_images :
    (fun t : ℝ => 1-t) '' Icc 0 1 = Icc 0 1 ∧
      (fun t : ℝ => 1-t) '' Ioo 0 1 = Ioo 0 1 := by
  constructor
  · ext t
    constructor
    · rintro ⟨s,hs,rfl⟩
      exact ⟨by linarith [hs.2],by linarith [hs.1]⟩
    · intro ht
      exact ⟨1-t,⟨by linarith [ht.2],by linarith [ht.1]⟩,by ring⟩
  · ext t
    constructor
    · rintro ⟨s,hs,rfl⟩
      exact ⟨by linarith [hs.2],by linarith [hs.1]⟩
    · intro ht
      exact ⟨1-t,⟨by linarith [ht.2],by linarith [ht.1]⟩,by ring⟩

/-- Reverse an oriented unit arc without altering its two image sets. -/
def RegularArcPiece.reverse {K : Set Plane} {a b : K} {E : Set K}
    (A : RegularArcPiece K a b E) : RegularArcPiece K b a E := by
  let θ := fun t : ℝ => 1-t
  have hΘ : ContDiff ℝ 1 θ := contDiff_const.sub contDiff_id
  have hθ (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : 1-t ∈ Icc (0 : ℝ) 1 :=
    ⟨by linarith [ht.2],by linarith [ht.1]⟩
  refine ⟨A.path ∘ θ,by simpa [θ] using A.stop,by simpa [θ] using A.start,
    fun t ht => (A.smooth _ (hθ t ht)).comp t hΘ.contDiffAt,?_,?_,?_,?_⟩
  · intro t ht
    have hD : HasDerivAt θ (-1) t := (hasDerivAt_id t).const_sub 1
    have hPath := ((A.smooth _ (hθ t ht)).differentiableAt one_ne_zero).hasDerivAt
    rw [(hPath.scomp t hD).deriv]
    exact smul_ne_zero (by norm_num) (A.regular _ (hθ t ht))
  · intro t ht u hu he
    have h := A.injOn (hθ t ht) (hθ u hu) he
    change 1-t=1-u at h
    linarith
  · have hh : θ '' Ioo (0 : ℝ) 1 = Ioo (0 : ℝ) 1 := unit_reflection_images.2
    change (fun t => A.path (θ t)) '' Ioo (0 : ℝ) 1 = _
    rw [← image_image A.path θ,hh,A.openTrace]
  · have hh : θ '' Icc (0 : ℝ) 1 = Icc (0 : ℝ) 1 := unit_reflection_images.1
    change (fun t => A.path (θ t)) '' Icc (0 : ℝ) 1 = _
    rw [← image_image A.path θ,hh,A.closedTrace]

/-- The primitive geometric edge is an actual regular parametrization of
the original local chart restricted and affinely normalized to the unit interval. -/
def RegularIntervalPatch.edgePiece {K : Set Plane} (P : RegularIntervalPatch K)
    {V : Set K} (E : IntervalEdge P.toIntervalPatch V) :
    RegularArcPiece K (P.curve E.left) (P.curve E.right) E.openTrace := by
  let θ := fun t : ℝ => E.left+(E.right-E.left)*t
  have hΘ : ContDiff ℝ 1 θ := contDiff_const.add (contDiff_const.mul contDiff_id)
  have hPos : 0 < E.right-E.left := sub_pos.mpr E.ordered
  have hSmall : Icc E.left E.right ⊆ Icc P.left P.right :=
    Icc_subset_Icc E.lower E.upper
  have hMap (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : θ t ∈ Icc E.left E.right := by
    have hIm := unit_to_interval_images E.ordered
    exact hIm.1 ▸ mem_image_of_mem _ ht
  have hLeft : θ 0 = E.left := by simp [θ]
  have hRight : θ 1 = E.right := by simp [θ]
  refine ⟨P.ambientCurve ∘ θ,?_,?_,fun t ht =>
    (P.smooth _ (hSmall (hMap t ht))).comp t hΘ.contDiffAt,?_,?_,?_,?_⟩
  · change P.ambientCurve (θ 0) = (P.curve E.left).1
    rw [hLeft]
    exact (P.agrees E.left (hSmall ⟨le_rfl,E.ordered.le⟩)).symm
  · change P.ambientCurve (θ 1) = (P.curve E.right).1
    rw [hRight]
    exact (P.agrees E.right (hSmall ⟨E.ordered.le,le_rfl⟩)).symm
  · intro t ht
    have hD : HasDerivAt θ (E.right-E.left) t :=
      (hasDerivAt_const_mul (x := t) (E.right-E.left)).const_add E.left
    have hPath := ((P.smooth _ (hSmall (hMap t ht))).differentiableAt one_ne_zero).hasDerivAt
    rw [(hPath.scomp t hD).deriv]
    exact smul_ne_zero hPos.ne' (P.regular _ (hSmall (hMap t ht)))
  · intro t ht u hu he
    have hAgree (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) :
        (P.curve (θ s)).1 = P.ambientCurve (θ s) := P.agrees _ (hSmall (hMap s hs))
    have h := P.injOn (hSmall (hMap t ht)) (hSmall (hMap u hu))
      (Subtype.ext ((hAgree t ht).trans (he.trans (hAgree u hu).symm)))
    change E.left+(E.right-E.left)*t = E.left+(E.right-E.left)*u at h
    exact mul_left_cancel₀ hPos.ne' (add_left_cancel h)
  · have hh : θ '' Ioo (0 : ℝ) 1 = Ioo E.left E.right := (unit_to_interval_images E.ordered).2
    change (fun t => P.ambientCurve (θ t)) '' Ioo (0 : ℝ) 1 = _
    rw [← image_image P.ambientCurve θ,hh]
    change P.ambientCurve '' Ioo E.left E.right =
      (Subtype.val : K → Plane) '' (P.curve '' Ioo E.left E.right)
    rw [image_image]
    apply EqOn.image_eq
    intro t ht
    exact (P.agrees t (hSmall (Ioo_subset_Icc_self ht))).symm
  · have hh : θ '' Icc (0 : ℝ) 1 = Icc E.left E.right := (unit_to_interval_images E.ordered).1
    change (fun t => P.ambientCurve (θ t)) '' Icc (0 : ℝ) 1 = _
    rw [← image_image P.ambientCurve θ,hh,E.closure_open_trace]
    change P.ambientCurve '' Icc E.left E.right =
      (Subtype.val : K → Plane) '' (P.curve '' Icc E.left E.right)
    rw [image_image]
    apply EqOn.image_eq
    intro t ht
    exact (P.agrees t (hSmall ht)).symm

/-- Ordered regular pieces covering the actual connected component of a
compact planar trace equipped with the local regular interval charts. -/
theorem regular_pieces_of_compact_component {K : Set Plane} (hK : IsCompact K)
    (hLocal : ∀ x : K, Nonempty (AmbientIntervalChart K x)) (x : K) :
    ∃ (V : Set K) (n : ℕ), 0 < n ∧ ∃ A : GeometricArcChain V n,
      connectedComponent x = ⋃ i : Fin n, closure (A.edge i).1 ∧
      ∀ i : Fin n, Nonempty
        (RegularArcPiece K (A.vertex i.castSucc) (A.vertex i.succ) (A.edge i).1) := by
  classical
  obtain ⟨J,R,hRCover⟩ := exists_finite_regular_interval_cover hK hLocal
  let P (i : J) : IntervalPatch K := (R i).toIntervalPatch
  have hCover (y : K) : ∃ i : J, y ∈ (P i).trace := by
    obtain ⟨i,hi⟩ := hRCover y
    exact ⟨i,mem_of_mem_nhds hi⟩
  let V := patchVertices P
  have hV : V.Finite := patchVertices_finite P
  obtain ⟨hE,hEnds⟩ := geometric_edge_endpoints P hCover
  obtain ⟨node,hX⟩ := footprint_covers V x
  let C := (incidenceGraph V).connectedComponentMk node
  obtain ⟨T⟩ := exists_incidence_traversal hV hE hEnds
    (ambient_charts_give_local_intervals hLocal) C
  obtain ⟨n,hn,A,hA⟩ := T.ordered_geometric_edges hEnds
  have hReal : realizedComponent C = connectedComponent x :=
    realizedComponent_eq_topological_component hV hE hEnds hX
  refine ⟨V,n,hn,A,hReal.symm.trans hA,fun i => ?_⟩
  obtain ⟨p,hp,hComp⟩ := (A.edge i).2
  obtain ⟨_,hGeom⟩ := finite_geometric_edges P hCover
  obtain ⟨j,E,hTrace,_,hBoundary⟩ := hGeom p hp
  have hSame : (A.edge i).1 = E.openTrace := hComp.trans hTrace
  have hPair : ({(A.vertex i.castSucc).1,(A.vertex i.succ).1} : Set K) =
      ({(P j).curve E.left,(P j).curve E.right} : Set K) := by
    rw [← A.edge_boundary i,hSame,hBoundary]
  have hFirst : (A.vertex i.castSucc).1 ∈
      ({(P j).curve E.left,(P j).curve E.right} : Set K) := by
    rw [← hPair]
    exact Or.inl rfl
  have hLast : (A.vertex i.succ).1 ∈
      ({(P j).curve E.left,(P j).curve E.right} : Set K) := by
    rw [← hPair]
    exact Or.inr rfl
  let piece := (R j).edgePiece E
  rcases hFirst with hL | hL <;> rcases hLast with hR | hR
  · exact (A.adjoining_distinct i (Subtype.ext (hL.trans hR.symm))).elim
  · rw [hL,hR,hSame]
    exact ⟨piece⟩
  · rw [hL,hR,hSame]
    exact ⟨piece.reverse⟩
  · exact (A.adjoining_distinct i (Subtype.ext (hL.trans hR.symm))).elim

end CriticalEuler.CompactIntervalPatches
