import ActualFlowBox
import LocalWindingJump
import CapGeometry

/-! Exact bridge from moving orbit pieces and common local winding jumps to the fixed
half-box estimate. The global winding/inside correspondence is supplied explicitly. -/

open Set Filter Topology

namespace CriticalEuler.FlowBoxOrientation

open CapGeometry

/-- A physical orbit segment with outside endpoints crosses the central transversal for
any visit to the open flow box. The chart's actual time law gives the required point. -/
theorem orbit_segment_visits_central_transversal
    {Φ : Plane → ℝ → Plane} (hAdd : ∀ x t s, Φ x (t + s) = Φ (Φ x t) s)
    (e : OpenPartialHomeomorph Plane Plane)
    (hTime : ∀ t z u : ℝ, e (t + u, z) = Φ (e (t, z)) u)
    {a b lo hi t : ℝ} (ha : 0 < a) {x q : Plane}
    (ht : t ∈ Icc lo hi) (hq : q ∈ flowBox a b) (he : e q = Φ x t)
    (hLo : Φ x lo ∉ e '' flowBox a b) (hHi : Φ x hi ∉ e '' flowBox a b) :
    ∃ u ∈ Icc lo hi, Φ x u = e (0, q.2) := by
  have hHere (u : ℝ) : Φ x u = e (q.1 + (u - t), q.2) := by
    rw [hTime, show e (q.1, q.2) = Φ x t from he, ← hAdd]
    rw [show t + (u - t) = u by ring]
  have hLower : lo ≤ t - q.1 := by
    by_contra! h
    have hQ : (q.1 + (lo - t), q.2) ∈ flowBox a b := by
      refine ⟨⟨?_, ?_⟩, hq.2⟩
      · change -a < q.1 + (lo - t)
        linarith only [ha, h]
      · change q.1 + (lo - t) < a
        linarith only [hq.1.2, ht.1]
    exact hLo ((hHere lo).symm ▸ mem_image_of_mem e hQ)
  have hUpper : t - q.1 ≤ hi := by
    by_contra! h
    have hQ : (q.1 + (hi - t), q.2) ∈ flowBox a b := by
      refine ⟨⟨?_, ?_⟩, hq.2⟩
      · change -a < q.1 + (hi - t)
        linarith only [hq.1.1, ht.2]
      · change q.1 + (hi - t) < a
        linarith only [ha, h]
    exact hHi ((hHere hi).symm ▸ mem_image_of_mem e hQ)
  refine ⟨t - q.1, ⟨hLower, hUpper⟩, ?_⟩
  rw [hHere, show q.1 + (t - q.1 - t) = 0 by ring]

/-- If all frontier points in the box lie on physical orbit pieces traversing the box,
each such visit gives a frontier hit at the matching transverse coordinate. -/
theorem frontier_visit_reaches_transversal
    {Φ : Plane → ℝ → Plane} (hAdd : ∀ x t s, Φ x (t + s) = Φ (Φ x t) s)
    (e : OpenPartialHomeomorph Plane Plane)
    (hTime : ∀ t z u : ℝ, e (t + u, z) = Φ (e (t, z)) u)
    {G : Set Plane} {a b : ℝ} (ha : 0 < a)
    (hPieces : ∀ q ∈ flowBox a b, e q ∈ frontier G →
      ∃ (x : Plane) (lo hi t : ℝ), t ∈ Icc lo hi ∧ e q = Φ x t ∧
        Φ x lo ∉ e '' flowBox a b ∧ Φ x hi ∉ e '' flowBox a b ∧
        MapsTo (Φ x) (Icc lo hi) (frontier G)) :
    ∀ q ∈ flowBox a b, e q ∈ frontier G → e (0, q.2) ∈ frontier G := by
  intro q hq h
  obtain ⟨x, lo, hi, t, ht, he, hLo, hHi, hc⟩ := hPieces q hq h
  obtain ⟨u, hu, heq⟩ := orbit_segment_visits_central_transversal hAdd e hTime ha ht hq he hLo hHi
  exact heq ▸ hc hu

/-- A common nonzero signed winding jump forces the same orientation at every hit along a
transversal. The two constants are the values of the same oriented-loop winding on the
interior and exterior regions. -/
theorem signed_winding_jumps_imply_uniform_orientation
    (e : OpenPartialHomeomorph Plane Plane) {b : ℝ}
    (hSrc : ∀ y ∈ Ioo (-b) b, ((0, y) : Plane) ∈ e.source)
    {G E : Set Plane} (hDis : Disjoint G E)
    (w : Plane → ℂ) (cG cE jump : ℂ) (hJump : jump ≠ 0)
    (hG : ∀ p ∈ G, w p = cG) (hE : ∀ p ∈ E, w p = cE)
    (hLocal : ∀ y ∈ transverseBoundaryHits e G ∩ Ioo (-b) b, ∃ ε > 0,
      ∀ s ∈ Ioo 0 ε, y - s ∈ Ioo (-b) b ∧ y + s ∈ Ioo (-b) b ∧
        e (0, y - s) ∈ G ∪ E ∧ e (0, y + s) ∈ G ∪ E ∧
        w (e (0, y - s)) - w (e (0, y + s)) = jump) :
    (∀ t ∈ transverseBoundaryHits e G ∩ Ioo (-b) b, Enters (transverseInside e G) t) ∨
    (∀ t ∈ transverseBoundaryHits e G ∩ Ioo (-b) b, Exits (transverseInside e G) t) := by
  have hClass (y : ℝ) (hy : y ∈ transverseBoundaryHits e G ∩ Ioo (-b) b) : ∃ ε > 0,
      ∀ s ∈ Ioo 0 ε, y - s ∈ Ioo (-b) b ∧ y + s ∈ Ioo (-b) b ∧
        ((e (0, y - s) ∈ E ∧ e (0, y + s) ∈ G ∧ cE - cG = jump) ∨
        (e (0, y - s) ∈ G ∧ e (0, y + s) ∈ E ∧ cG - cE = jump)) := by
    obtain ⟨ε, hε, h⟩ := hLocal y hy
    refine ⟨ε, hε, ?_⟩
    intro s hs
    obtain ⟨hl, hr, h₁, h₂, he⟩ := h s hs
    refine ⟨hl, hr, ?_⟩
    rcases h₁ with h₁ | h₁ <;> rcases h₂ with h₂ | h₂
    · rw [hG _ h₁, hG _ h₂, sub_self] at he
      exact (hJump he.symm).elim
    · exact Or.inr ⟨h₁, h₂, by simpa only [hG _ h₁, hE _ h₂] using he⟩
    · exact Or.inl ⟨h₁, h₂, by simpa only [hE _ h₁, hG _ h₂] using he⟩
    · rw [hE _ h₁, hE _ h₂, sub_self] at he
      exact (hJump he.symm).elim
  have hOpp (h₁ : cE - cG = jump) (h₂ : cG - cE = jump) : False := by
    apply hJump
    linear_combination -(1 / 2 : ℂ) * h₁ - (1 / 2 : ℂ) * h₂
  by_cases hEnt : cE - cG = jump
  · left
    intro y hy
    obtain ⟨ε, hε, h⟩ := hClass y hy
    have hEntAt (s : ℝ) (hs : s ∈ Ioo 0 ε) :
        e (0, y - s) ∈ E ∧ y + s ∈ Ioo (-b) b ∧ e (0, y + s) ∈ G := by
      obtain ⟨_, hI, hSide | hSide⟩ := h s hs
      · exact ⟨hSide.1, hI, hSide.2.1⟩
      · exact (hOpp hEnt hSide.2.2).elim
    refine ⟨ε, hε, ?_, ?_⟩
    · intro x hx hInside
      have hX := hEntAt (y - x) ⟨by linarith only [hx.2], by linarith only [hx.1]⟩
      rw [show y - (y - x) = x by ring] at hX
      exact Set.disjoint_left.mp hDis (show e (0, x) ∈ G from hInside.2) hX.1
    · intro x hx
      have hX := hEntAt (x - y) ⟨by linarith only [hx.1], by linarith only [hx.2]⟩
      rw [show y + (x - y) = x by ring] at hX
      exact ⟨hSrc _ hX.2.1, hX.2.2⟩
  · right
    intro y hy
    obtain ⟨ε, hε, h⟩ := hClass y hy
    have hExitAt (s : ℝ) (hs : s ∈ Ioo 0 ε) :
        y - s ∈ Ioo (-b) b ∧ e (0, y - s) ∈ G ∧ e (0, y + s) ∈ E := by
      obtain ⟨hI, _, hSide | hSide⟩ := h s hs
      · exact (hEnt hSide.2.2).elim
      · exact ⟨hI, hSide.1, hSide.2.1⟩
    refine ⟨ε, hε, ?_, ?_⟩
    · intro x hx
      have hX := hExitAt (y - x) ⟨by linarith only [hx.2], by linarith only [hx.1]⟩
      rw [show y - (y - x) = x by ring] at hX
      exact ⟨hSrc _ hX.1, hX.2.1⟩
    · intro x hx hInside
      have hX := hExitAt (x - y) ⟨by linarith only [hx.1], by linarith only [hx.2]⟩
      rw [show y + (x - y) = x by ring] at hX
      exact Set.disjoint_left.mp hDis (show e (0, x) ∈ G from hInside.2) hX.2.2

/-- The actual moving pieces and oriented winding jumps imply that the entire upper or
lower flow half-box lies inside the region. -/
theorem one_halfBox_inside_of_orbits_and_winding
    {Φ : Plane → ℝ → Plane} (hAdd : ∀ x t s, Φ x (t + s) = Φ (Φ x t) s)
    (e : OpenPartialHomeomorph Plane Plane)
    (hTime : ∀ t z u : ℝ, e (t + u, z) = Φ (e (t, z)) u)
    {G E : Set Plane} {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hSrc : flowBox a b ⊆ e.source) (hGopen : IsOpen G)
    (hCenter : ∀ s ∈ Ioo (-a) a, e (s, 0) ∈ frontier G)
    (hPieces : ∀ q ∈ flowBox a b, e q ∈ frontier G →
      ∃ (x : Plane) (lo hi t : ℝ), t ∈ Icc lo hi ∧ e q = Φ x t ∧
        Φ x lo ∉ e '' flowBox a b ∧ Φ x hi ∉ e '' flowBox a b ∧
        MapsTo (Φ x) (Icc lo hi) (frontier G))
    (hDis : Disjoint G E) (w : Plane → ℂ) (cG cE jump : ℂ) (hJump : jump ≠ 0)
    (hG : ∀ p ∈ G, w p = cG) (hE : ∀ p ∈ E, w p = cE)
    (hLocal : ∀ y ∈ transverseBoundaryHits e G ∩ Ioo (-b) b, ∃ ε > 0,
      ∀ s ∈ Ioo 0 ε, y - s ∈ Ioo (-b) b ∧ y + s ∈ Ioo (-b) b ∧
        e (0, y - s) ∈ G ∪ E ∧ e (0, y + s) ∈ G ∪ E ∧
        w (e (0, y - s)) - w (e (0, y + s)) = jump) :
    e '' upperHalfBox a b ⊆ G ∨ e '' lowerHalfBox a b ⊆ G :=
  one_halfBox_inside_of_oriented_visits e ha hb hSrc hGopen hCenter
    (frontier_visit_reaches_transversal hAdd e hTime ha hPieces)
    (signed_winding_jumps_imply_uniform_orientation e
      (fun _ hy ↦ hSrc ⟨⟨neg_lt_zero.mpr ha, ha⟩, hy⟩) hDis w cG cE jump hJump hG hE hLocal)

/-- An oriented normalization of the contour at one transversal hit. The local vertical
piece and the return retain the global trace and the common oriented circulation. -/
structure MovingGraphNormalization (J : CapWinding.ClosedPair) (e : Plane → Plane) (y : ℝ) where
  localLoop : CapWinding.ClosedPair
  same_trace : localLoop.trace = J.trace
  same_circulation : ∀ z ∉ J.trace, localLoop.circulation z = J.circulation z
  graph_continuous : Continuous localLoop.second.path
  vertical : ∀ t, (localLoop.second.path t).im = t
  height : ℝ
  height_interior : height ∈ Ioo localLoop.second.lo localLoop.second.hi
  return_away : localLoop.second.path height ∉ localLoop.first.trace
  chartDerivative : Flow.End
  derivative : HasFDerivAt e chartDerivative (0, y)
  determinant_pos : 0 < chartDerivative.det
  speed : ℝ
  speed_pos : 0 < speed
  moving : chartDerivative Flow.xBasis = speed • ((localLoop.second.rate height).re, (1 : ℝ))
  hit : Complex.equivRealProdCLM.symm (e (0, y)) = localLoop.second.path height

/-- A common oriented contour with bounded/exterior sides and a vertical normalization at
each moving hit supplies the uniform winding orientation and whole fixed half-box. The
moving pieces may be cut into finite physical orbit segments near the flow box. -/
theorem one_halfBox_inside_of_orbits_and_local_winding
    {Φ : Plane → ℝ → Plane} (hAdd : ∀ x t s, Φ x (t + s) = Φ (Φ x t) s)
    (e : OpenPartialHomeomorph Plane Plane)
    (hTime : ∀ t z u : ℝ, e (t + u, z) = Φ (e (t, z)) u)
    {G E : Set Plane} {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hSrc : flowBox a b ⊆ e.source) (hGopen : IsOpen G)
    (hCenter : ∀ s ∈ Ioo (-a) a, e (s, 0) ∈ frontier G)
    (hPieces : ∀ q ∈ flowBox a b, e q ∈ frontier G →
      ∃ (x : Plane) (lo hi t : ℝ), t ∈ Icc lo hi ∧ e q = Φ x t ∧
        Φ x lo ∉ e '' flowBox a b ∧ Φ x hi ∉ e '' flowBox a b ∧
        MapsTo (Φ x) (Icc lo hi) (frontier G))
    (J : CapWinding.ClosedPair) (hDis : Disjoint G E) (hG : IsConnected G) (hE : IsConnected E)
    (hComplement : ∀ p : Plane, Complex.equivRealProdCLM.symm p ∉ J.trace ↔ p ∈ G ∪ E)
    (hNormalized : ∀ y ∈ transverseBoundaryHits e G ∩ Ioo (-b) b,
      Nonempty (MovingGraphNormalization J e y)) :
    e '' upperHalfBox a b ⊆ G ∨ e '' lowerHalfBox a b ⊆ G := by
  let C := Complex.equivRealProdCLM.symm
  let w := fun p : Plane ↦ J.circulation (C p)
  obtain ⟨qG, hqG⟩ := hG.nonempty
  obtain ⟨qE, hqE⟩ := hE.nonempty
  have hConst {S : Set Plane} (hS : IsPreconnected S) (hSub : S ⊆ G ∪ E)
      {x y : Plane} (hx : x ∈ S) (hy : y ∈ S) : w x = w y := by
    have hPre : IsPreconnected (C '' S) := hS.image _ C.continuous.continuousOn
    have hAway : C '' S ⊆ J.traceᶜ := by
      rintro _ ⟨z, hz, rfl⟩
      exact (hComplement z).mpr (hSub hz)
    exact LocalWindingJump.constant_on_preconnected_away J hPre hAway
      (mem_image_of_mem C hx) (mem_image_of_mem C hy)
  let jump : ℂ := -((2 * Real.pi : ℝ) * Complex.I)
  have hNe : jump ≠ 0 := neg_ne_zero.mpr
    (mul_ne_zero (by exact_mod_cast mul_ne_zero (by norm_num : (2 : ℝ) ≠ 0) Real.pi_ne_zero) Complex.I_ne_zero)
  refine one_halfBox_inside_of_orbits_and_winding hAdd e hTime ha hb hSrc hGopen hCenter hPieces
    hDis w (w qG) (w qE) jump hNe
    (fun _ hp ↦ hConst hG.isPreconnected subset_union_left hp hqG)
    (fun _ hp ↦ hConst hE.isPreconnected subset_union_right hp hqE) ?_
  intro y hy
  obtain ⟨K⟩ := hNormalized y hy
  obtain ⟨ε, hε, hLocal⟩ := LocalWindingJump.circulation_jump_along_oriented_box_transversal
    K.localLoop K.graph_continuous K.vertical K.height_interior K.return_away K.derivative K.determinant_pos
    K.speed_pos K.moving K.hit
  let ρ := min ε (min (y + b) (b - y))
  have hρ : 0 < ρ := lt_min hε (lt_min (by linarith only [hy.2.1]) (sub_pos.mpr hy.2.2))
  refine ⟨ρ, hρ, ?_⟩
  intro s hs
  have hse : s < ε := hs.2.trans_le (min_le_left _ _)
  have hsl : s < y + b := hs.2.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hsr : s < b - y := hs.2.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have hL : y - s ∈ Ioo (-b) b :=
    ⟨by linarith only [hsl], by linarith only [hy.2.2, hs.1]⟩
  have hR : y + s ∈ Ioo (-b) b :=
    ⟨by linarith only [hy.2.1, hs.1], by linarith only [hsr]⟩
  obtain ⟨hl, hr, he⟩ := hLocal s ⟨hs.1, hse⟩
  rw [K.same_trace] at hl hr
  refine ⟨hL, hR, (hComplement _).mp hl, (hComplement _).mp hr, ?_⟩
  rw [K.same_circulation _ hl, K.same_circulation _ hr] at he
  exact he

/-- The time column of an actual flow box is the flow's drift at every chart point. -/
theorem actual_box_time_column
    {Φ : Plane → ℝ → Plane} {g : Plane → Plane} (h0 : ∀ x, Φ x 0 = x)
    (hODE : ∀ x t, HasDerivAt (Φ x) (g (Φ x t)) t)
    {e : Plane → Plane} (hTime : ∀ t z u : ℝ, e (t + u, z) = Φ (e (t, z)) u)
    {D : Flow.End} {t y : ℝ} (hD : HasFDerivAt e D (t, y)) : D Flow.xBasis = g (e (t, y)) := by
  let Q := fun u : ℝ ↦ (t + u, y)
  have hQ : HasDerivAt Q Flow.xBasis 0 :=
    ((hasDerivAt_id (0 : ℝ)).const_add t).prodMk (hasDerivAt_const (0 : ℝ) y)
  have hQ0 : Q 0 = (t, y) := by simp [Q]
  have hE : HasFDerivAt e D (Q 0) := hQ0.symm ▸ hD
  have h₁ := hE.comp_hasDerivAt 0 hQ
  have h₂ : HasDerivAt (Φ (e (t, y))) (g (e (t, y))) 0 := by
    simpa only [h0] using hODE (e (t, y)) 0
  have hEq : e ∘ Q = Φ (e (t, y)) := funext fun u ↦ hTime t y u
  rw [hEq] at h₁
  exact h₁.unique h₂

/-- A forward reparametrization of an actual moving piece supplies the positive velocity
scale in the oriented local winding computation. -/
theorem forward_orbit_supplies_positive_graph_scale
    {Φ : Plane → ℝ → Plane} {g : Plane → Plane} (h0 : ∀ x, Φ x 0 = x)
    (hODE : ∀ x t, HasDerivAt (Φ x) (g (Φ x t)) t)
    {e : Plane → Plane} (hTime : ∀ t z u : ℝ, e (t + u, z) = Φ (e (t, z)) u)
    {D : Flow.End} {y m speed : ℝ} (hD : HasFDerivAt e D (0, y))
    (A : CapWinding.Segment) (hm : m ∈ Ioo A.lo A.hi) (hVert : ∀ u, (A.path u).im = u)
    {x : Plane} {τ : ℝ → ℝ} (hτ : HasDerivAt τ speed m) (hSpeed : 0 < speed)
    (hEqual : (fun u ↦ Complex.equivRealProdCLM.symm (Φ x (τ u))) =ᶠ[𝓝 m] A.path)
    (hHit : Φ x (τ m) = e (0, y)) :
    ∃ k : ℝ, 0 < k ∧ D Flow.xBasis = k • ((A.rate m).re, (1 : ℝ)) := by
  let C := Complex.equivRealProdCLM.symm
  have hV := actual_box_time_column h0 hODE hTime hD
  have h₁ := (hODE x (τ m)).scomp m hτ
  have hReal : HasDerivAt (fun u ↦ Φ x (τ u)) (speed • g (e (0, y))) m := by
    rw [hHit] at h₁
    exact h₁
  have hC : HasFDerivAt (fun p : Plane ↦ C p) C.toContinuousLinearMap (Φ x (τ m)) :=
    C.toContinuousLinearMap.hasFDerivAt
  have h₂ := hC.comp_hasDerivAt m hReal
  have hRate : A.rate m = C (speed • g (e (0, y))) :=
    (A.diff m hm).unique (h₂.congr_of_eventuallyEq hEqual.symm)
  have hIm := Complex.imCLM.hasFDerivAt.comp_hasDerivAt m (A.diff m hm)
  have hFn : (fun u ↦ (A.path u).im) = (id : ℝ → ℝ) := funext hVert
  have hImVal : (A.rate m).im = 1 := by
    change HasDerivAt (fun u ↦ (A.path u).im) (A.rate m).im m at hIm
    rw [hFn] at hIm
    exact hIm.unique (hasDerivAt_id m)
  have hRe : (A.rate m).re = speed * (g (e (0, y))).1 := by
    rw [hRate]
    change (Complex.equivRealProdCLM.symm (speed • g (e (0, y)))).re = _
    simp [Complex.equivRealProdCLM_symm_apply, Prod.smul_def, smul_eq_mul]
  have hI : (1 : ℝ) = speed * (g (e (0, y))).2 := by
    rw [← hImVal, hRate]
    change (Complex.equivRealProdCLM.symm (speed • g (e (0, y)))).im = _
    simp [Complex.equivRealProdCLM_symm_apply, Prod.smul_def, smul_eq_mul]
  refine ⟨1 / speed, one_div_pos.mpr hSpeed, ?_⟩
  rw [hV, hRe]
  apply Prod.ext
  · change (g (e (0, y))).1 = (1 / speed) * (speed * (g (e (0, y))).1)
    rw [← mul_assoc, one_div_mul_cancel hSpeed.ne', one_mul]
  · change (g (e (0, y))).2 = (1 / speed) * 1
    calc
      (g (e (0, y))).2 = (1 / speed) * (speed * (g (e (0, y))).2) := by
        rw [← mul_assoc, one_div_mul_cancel hSpeed.ne', one_mul]
      _ = (1 / speed) * 1 := congrArg (fun a : ℝ ↦ (1 / speed) * a) hI.symm

end CriticalEuler.FlowBoxOrientation

#print axioms CriticalEuler.FlowBoxOrientation.orbit_segment_visits_central_transversal
#print axioms CriticalEuler.FlowBoxOrientation.frontier_visit_reaches_transversal
#print axioms CriticalEuler.FlowBoxOrientation.signed_winding_jumps_imply_uniform_orientation
#print axioms CriticalEuler.FlowBoxOrientation.one_halfBox_inside_of_orbits_and_winding
#print axioms CriticalEuler.FlowBoxOrientation.one_halfBox_inside_of_orbits_and_local_winding
#print axioms CriticalEuler.FlowBoxOrientation.actual_box_time_column
#print axioms CriticalEuler.FlowBoxOrientation.forward_orbit_supplies_positive_graph_scale
