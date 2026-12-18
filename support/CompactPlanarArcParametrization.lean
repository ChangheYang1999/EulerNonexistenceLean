import PhysicalGeometricArcPieces
import FlatArcAssembly

/-! Actual simple interval or loop parametrizations of compact planar interval components. -/

open Set Filter Topology
open scoped ContDiff

namespace CriticalEuler.CompactIntervalPatches

open FlatArcAssembly

/-- An actual piecewise regular C¹ planar parametrization. The only possible
repetition of the curve is equality between its two terminal points. -/
structure ComponentParametrization (K : Set Plane) (x : K) where
  pieces : ℕ
  positive : 0 < pieces
  curve : ℝ → Plane
  velocity : ℝ → Plane
  continuous : ContinuousOn curve (Icc (0 : ℝ) (pieces : ℝ))
  velocity_continuous : ContinuousOn velocity (Icc (0 : ℝ) (pieces : ℝ))
  derivative : ∀ t ∈ Ioo (0 : ℝ) (pieces : ℝ), HasDerivAt curve (velocity t) t
  regular : ∀ i : Fin pieces, ∀ t ∈ Ioo (i.1 : ℝ) ((i.1 : ℝ)+1), velocity t ≠ 0
  trace : curve '' Icc (0 : ℝ) (pieces : ℝ) = (Subtype.val : K → Plane) '' connectedComponent x
  only_terminal_repetition : ∀ s ∈ Icc (0 : ℝ) (pieces : ℝ), ∀ t ∈ Icc (0 : ℝ) (pieces : ℝ),
    s<t → curve s=curve t → s=0 ∧ t=(pieces : ℝ)

private theorem shifted_cell_image {n : ℕ} (i : Fin n) :
    (fun t : ℝ => t-(i.1 : ℝ)) '' unitCell i = Icc (0 : ℝ) 1 := by
  ext s
  constructor
  · rintro ⟨t,ht,rfl⟩
    exact ⟨by linarith [ht.1],by linarith [ht.2]⟩
  · intro hs
    exact ⟨(i.1 : ℝ)+s,⟨by linarith [hs.1],by linarith [hs.2]⟩,by ring⟩

private theorem endpoint_mem_of_distinct_edges {K : Set Plane} {V : Set K}
    {E F : geometricEdges V} (hne : E ≠ F) {p : K} (hE : p ∈ closure E.1) (hF : p ∈ closure F.1)
    (hEndE : closure E.1 \ E.1 ⊆ V) (hEndF : closure F.1 \ F.1 ⊆ V) :
    p ∈ closure E.1 \ E.1 ∧ p ∈ closure F.1 \ F.1 := by
  have hV : p ∈ V := by
    by_contra hx
    have he : p ∈ E.1 := by by_contra hn; exact hx (hEndE ⟨hE,hn⟩)
    have hf : p ∈ F.1 := by by_contra hn; exact hx (hEndF ⟨hF,hn⟩)
    exact hne (geometric_edge_overlap he hf)
  exact ⟨⟨hE,fun he => geometric_edge_subset_compl E he hV⟩,
    ⟨hF,fun hf => geometric_edge_subset_compl F hf hV⟩⟩

/-- Construct an actual simple piecewise regular C¹ parametrization of the
component, either a compact interval or a closed loop. -/
theorem compact_planar_component_parametrized {K : Set Plane} (hK : IsCompact K)
    (hLocal : ∀ x : K, Nonempty (AmbientIntervalChart K x)) (x : K) :
    Nonempty (ComponentParametrization K x) := by
  classical
  obtain ⟨V,n,hn,A,hA,hPieces⟩ := regular_pieces_of_compact_component hK hLocal x
  let P (i : Fin n) := (hPieces i).some
  let paths (i : Fin n) := (P i).path
  have hJoin (i j : Fin n) (h : i.1+1=j.1) : paths i 1 = paths j 0 := by
    have he : i.succ = j.castSucc := Fin.ext h
    change (P i).path 1 = (P j).path 0
    rw [(P i).stop,(P j).start,he]
  obtain ⟨F⟩ := exists_flat_assembly hn (fun i => (P i).smooth) hJoin
  have hCellImg (i : Fin n) :
      F.curve '' unitCell i = (P i).path '' Icc (0 : ℝ) 1 := by
    calc
      _ = (fun t : ℝ => paths i (flattenUnit (t-(i.1 : ℝ)))) '' unitCell i :=
        EqOn.image_eq (fun _ ht => F.curve_on_cell i _ ht)
      _ = paths i '' (flattenUnit '' ((fun t : ℝ => t-(i.1 : ℝ)) '' unitCell i)) := by
        simp only [image_image]
      _ = _ := by rw [shifted_cell_image,flatten_closed_image]
  have hTrace : F.curve '' Icc (0 : ℝ) (n : ℝ) =
      (Subtype.val : K → Plane) '' connectedComponent x := by
    rw [← unitCell_cover hn,image_iUnion,hA,image_iUnion]
    apply iUnion_congr
    intro i
    rw [hCellImg i,(P i).closedTrace]
  have hReg (i : Fin n) (t : ℝ) (ht : t ∈ Ioo (i.1 : ℝ) ((i.1 : ℝ)+1)) :
      F.velocity t ≠ 0 := by
    have hs : t-(i.1 : ℝ) ∈ Ioo (0 : ℝ) 1 := by constructor <;> linarith [ht.1,ht.2]
    have hRate : 0 < flattenRate (t-(i.1 : ℝ)) := by
      unfold flattenRate
      exact mul_pos (mul_pos (by norm_num) hs.1) (sub_pos.mpr hs.2)
    rw [F.velocity_on_cell i t (Ioo_subset_Icc_self ht)]
    exact smul_ne_zero hRate.ne' ((P i).regular _ (Ioo_subset_Icc_self (flatten_inside hs)))
  have hPrim (i : Fin n) {t : ℝ} (ht : t ∈ unitCell i) :
      t-(i.1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨by linarith [ht.1],by linarith [ht.2]⟩
  have hSameCell (i : Fin n) {s t : ℝ} (hs : s ∈ unitCell i) (ht : t ∈ unitCell i)
      (hEq : F.curve s = F.curve t) : s=t := by
    rw [F.curve_on_cell i _ hs,F.curve_on_cell i _ ht] at hEq
    have hIn := (P i).injOn (flatten_closed (hPrim i hs)) (flatten_closed (hPrim i ht)) hEq
    have hRaw := flatten_strictMono.injOn (hPrim i hs) (hPrim i ht) hIn
    linarith
  have hCoord (i : Fin n) {t : ℝ} (ht : t ∈ unitCell i) {q : K}
      (hq : q ∈ closure (A.edge i).1 \ (A.edge i).1) (hEq : F.curve t = q.1) :
      ∃ j : Fin (n+1), t=(j.1 : ℝ) ∧ q=(A.vertex j).1 := by
    rw [A.edge_boundary i] at hq
    have hSame := F.curve_on_cell i _ ht
    rcases hq with hLeft | hRight
    · have h : (P i).path (flattenUnit (t-(i.1 : ℝ))) = (P i).path 0 := by
        rw [← hSame,(P i).start]
        exact hEq.trans (congrArg Subtype.val hLeft)
      have he := (P i).injOn (flatten_closed (hPrim i ht)) ⟨le_rfl,zero_le_one⟩ h
      have h0 := flatten_strictMono.injOn (hPrim i ht) ⟨le_rfl,zero_le_one⟩
        (he.trans flattenUnit_zero.symm)
      exact ⟨i.castSucc,by change t=(i.1 : ℝ); linarith,hLeft⟩
    · have h : (P i).path (flattenUnit (t-(i.1 : ℝ))) = (P i).path 1 := by
        rw [← hSame,(P i).stop]
        exact hEq.trans (congrArg Subtype.val hRight)
      have he := (P i).injOn (flatten_closed (hPrim i ht)) ⟨zero_le_one,le_rfl⟩ h
      have h1 := flatten_strictMono.injOn (hPrim i ht) ⟨zero_le_one,le_rfl⟩
        (he.trans flattenUnit_one.symm)
      exact ⟨i.succ,by change t=((i.1+1 : ℕ) : ℝ); push_cast; linarith,hRight⟩
  refine ⟨⟨n,hn,F.curve,F.velocity,F.continuous,F.velocity_continuous,F.derivative,hReg,hTrace,?_⟩⟩
  intro s hs t ht hst hEq
  obtain ⟨i,hi⟩ := mem_iUnion.mp ((unitCell_cover hn).symm ▸ hs)
  obtain ⟨j,hj⟩ := mem_iUnion.mp ((unitCell_cover hn).symm ▸ ht)
  have hne : i≠j := fun h => hst.ne (hSameCell i hi (h.symm ▸ hj) hEq)
  have hsTrace : F.curve s ∈ (Subtype.val : K → Plane) '' closure (A.edge i).1 := by
    rw [← (P i).closedTrace,← hCellImg]
    exact mem_image_of_mem _ hi
  have htTrace : F.curve t ∈ (Subtype.val : K → Plane) '' closure (A.edge j).1 := by
    rw [← (P j).closedTrace,← hCellImg]
    exact mem_image_of_mem _ hj
  obtain ⟨q,hqI,hqS⟩ := hsTrace
  obtain ⟨r,hrJ,hrT⟩ := htTrace
  have hrq : r = q := Subtype.ext ((hrT.trans hEq.symm).trans hqS.symm)
  subst r
  have hEnd (k : Fin n) : closure (A.edge k).1 \ (A.edge k).1 ⊆ V := by
    rw [A.edge_boundary k]
    intro z hz
    rcases hz with hz | hz
    · exact hz.symm ▸ (A.vertex k.castSucc).2
    · exact hz.symm ▸ (A.vertex k.succ).2
  obtain ⟨hqI',hqJ'⟩ := endpoint_mem_of_distinct_edges (fun h => hne (A.edge_inj h))
    hqI hrJ (hEnd i) (hEnd j)
  obtain ⟨a,ha,hqa⟩ := hCoord i hi hqI' hqS.symm
  obtain ⟨b,hb,hqb⟩ := hCoord j hj hqJ' hrT.symm
  have hab : a<b := by
    rw [ha,hb] at hst
    exact Fin.lt_def.mpr (by exact_mod_cast hst)
  have hVert : A.vertex a = A.vertex b := Subtype.ext (hqa.symm.trans hqb)
  obtain ⟨h0,hn'⟩ := A.only_terminal_repetition a b hab hVert
  rw [ha,hb,h0,hn']
  norm_num

/-- The parametrization is an embedded interval unless its endpoints coincide;
in the latter case its restriction to the half-open interval is injective. -/
theorem ComponentParametrization.injective_interval_or_simple_loop {K : Set Plane} {x : K}
    (P : ComponentParametrization K x) :
    InjOn P.curve (Icc (0 : ℝ) (P.pieces : ℝ)) ∨
      P.curve 0 = P.curve (P.pieces : ℝ) ∧ InjOn P.curve (Ico (0 : ℝ) (P.pieces : ℝ)) := by
  by_cases h : P.curve 0 = P.curve (P.pieces : ℝ)
  · refine Or.inr ⟨h,?_⟩
    intro s hs t ht he
    rcases lt_trichotomy s t with hlt | hst | hgt
    · exact (ht.2.ne (P.only_terminal_repetition s ⟨hs.1,hs.2.le⟩ t
        ⟨ht.1,ht.2.le⟩ hlt he).2).elim
    · exact hst
    · exact (hs.2.ne (P.only_terminal_repetition t ⟨ht.1,ht.2.le⟩ s
        ⟨hs.1,hs.2.le⟩ hgt he.symm).2).elim
  · refine Or.inl (fun s hs t ht he => ?_)
    rcases lt_trichotomy s t with hlt | hst | hgt
    · obtain ⟨h₀,h₁⟩ := P.only_terminal_repetition s hs t ht hlt he
      exact (h (by simpa [h₀,h₁] using he)).elim
    · exact hst
    · obtain ⟨h₀,h₁⟩ := P.only_terminal_repetition t ht s hs hgt he.symm
      exact (h (by simpa [h₀,h₁] using he.symm)).elim

end CriticalEuler.CompactIntervalPatches
