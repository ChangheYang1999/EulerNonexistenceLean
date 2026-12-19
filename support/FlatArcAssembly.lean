import PhysicalArea

/-! A finite regular arc chain pasted with flat endpoint speeds. -/

open Set Filter Function Topology
open scoped ContDiff Interval

namespace CriticalEuler.FlatArcAssembly

/-- A monotone cubic relabels the unit interval with zero endpoint speeds. -/
noncomputable def flattenUnit (t : ℝ) : ℝ := t^2*(3-2*t)

noncomputable def flattenRate (t : ℝ) : ℝ := 6*t*(1-t)

@[simp] theorem flattenUnit_zero : flattenUnit 0 = 0 := by norm_num [flattenUnit]
@[simp] theorem flattenUnit_one : flattenUnit 1 = 1 := by norm_num [flattenUnit]
@[simp] theorem flattenRate_zero : flattenRate 0 = 0 := by norm_num [flattenRate]
@[simp] theorem flattenRate_one : flattenRate 1 = 0 := by norm_num [flattenRate]

theorem flatten_hasDerivAt (t : ℝ) : HasDerivAt flattenUnit (flattenRate t) t := by
  have h : HasDerivAt (fun x : ℝ => x ^ 2) (2 * t) t := by
    simpa using hasDerivAt_pow 2 t
  have h' : HasDerivAt (fun x : ℝ => 3 - 2 * x) (-2) t := by
    simpa using ((hasDerivAt_id t).const_mul 2).const_sub 3
  have hm : HasDerivAt (fun x : ℝ => x ^ 2 * (3 - 2 * x)) (flattenRate t) t := by
    convert h.mul h' using 1
    unfold flattenRate
    ring
  exact hm

theorem flatten_continuous : Continuous flattenUnit :=
  continuous_iff_continuousAt.mpr fun t => (flatten_hasDerivAt t).continuousAt

theorem flattenRate_continuous : Continuous flattenRate := by unfold flattenRate; fun_prop

theorem flatten_inside {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) : flattenUnit s ∈ Ioo (0 : ℝ) 1 := by
  have h₁ : 0 < flattenUnit s := mul_pos (sq_pos_of_pos hs.1) (by linarith [hs.2])
  have he : 1-flattenUnit s = (1-s)^2*(1+2*s) := by unfold flattenUnit; ring
  have h₂ : 0 < (1-s)^2*(1+2*s) := mul_pos (sq_pos_of_pos (sub_pos.mpr hs.2))
    (by linarith [hs.1])
  exact ⟨h₁,by linarith⟩

theorem flatten_closed {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) : flattenUnit s ∈ Icc (0 : ℝ) 1 := by
  rcases eq_or_lt_of_le hs.1 with h | h
  · rw [← h,flattenUnit_zero]
    exact ⟨le_rfl,zero_le_one⟩
  rcases eq_or_lt_of_le hs.2 with h' | h'
  · rw [h',flattenUnit_one]
    exact ⟨zero_le_one,le_rfl⟩
  exact Ioo_subset_Icc_self (flatten_inside ⟨h,h'⟩)

theorem flatten_strictMono : StrictMonoOn flattenUnit (Icc (0 : ℝ) 1) := by
  apply strictMonoOn_of_deriv_pos (convex_Icc _ _) flatten_continuous.continuousOn
  rw [interior_Icc]
  intro t ht
  rw [(flatten_hasDerivAt t).deriv]
  unfold flattenRate
  exact mul_pos (mul_pos (by norm_num) ht.1) (sub_pos.mpr ht.2)

theorem flatten_closed_image : flattenUnit '' Icc (0 : ℝ) 1 = Icc (0 : ℝ) 1 := by
  refine le_antisymm ?_ ?_
  · rintro y ⟨x,hx,rfl⟩
    exact flatten_closed hx
  · have h := intermediate_value_Icc (zero_le_one : (0 : ℝ) ≤ 1) flatten_continuous.continuousOn
    simpa only [flattenUnit_zero,flattenUnit_one] using h

theorem flatten_open_image : flattenUnit '' Ioo (0 : ℝ) 1 = Ioo (0 : ℝ) 1 := by
  refine le_antisymm ?_ ?_
  · rintro y ⟨x,hx,rfl⟩
    exact flatten_inside hx
  intro y hy
  have h : y ∈ flattenUnit '' Icc (0 : ℝ) 1 := flatten_closed_image.symm ▸ Ioo_subset_Icc_self hy
  obtain ⟨t,ht,he⟩ := h
  have ht₀ : 0 < t := by
    rcases eq_or_lt_of_le ht.1 with hh | hh
    · rw [← hh,flattenUnit_zero] at he
      exact (hy.1.ne' he.symm).elim
    · exact hh
  have ht₁ : t < 1 := by
    rcases eq_or_lt_of_le ht.2 with hh | hh
    · rw [hh,flattenUnit_one] at he
      exact (hy.2.ne he.symm).elim
    · exact hh
  exact ⟨t,⟨ht₀,ht₁⟩,he⟩

noncomputable def unitCell {n : ℕ} (i : Fin n) : Set ℝ :=
  Icc (i.1 : ℝ) ((i.1 : ℝ)+1)

theorem unitCell_cover {n : ℕ} (hn : 0 < n) :
    (⋃ i : Fin n, unitCell i) = Icc (0 : ℝ) (n : ℝ) := by
  ext t
  constructor
  · intro ht
    obtain ⟨i,hi⟩ := mem_iUnion.mp ht
    have hi₀ : 0 ≤ (i.1 : ℝ) := by positivity
    have hi₁ : (i.1 : ℝ)+1 ≤ (n : ℝ) := by exact_mod_cast i.isLt
    exact ⟨hi₀.trans hi.1,hi.2.trans hi₁⟩
  · induction n with
    | zero => omega
    | succ n ih =>
      intro ht
      have hNext : ((n+1 : ℕ) : ℝ) = (n : ℝ)+1 := by exact_mod_cast rfl
      by_cases hn' : 0 < n
      · by_cases ht₁ : t ≤ (n : ℝ)
        · obtain ⟨i,hi⟩ := mem_iUnion.mp (ih hn' ⟨ht.1,ht₁⟩)
          exact mem_iUnion.mpr ⟨i.castSucc,hi⟩
        · exact mem_iUnion.mpr ⟨Fin.last n,(show t ∈ Icc (n : ℝ) ((n : ℝ)+1) from
            ⟨le_of_not_ge ht₁,ht.2.trans_eq hNext⟩)⟩
      · have h0 : n = 0 := by omega
        subst n
        exact mem_iUnion.mpr ⟨0,by simpa [unitCell] using ht⟩

private theorem overlap_cell {n : ℕ} {i j : Fin n} {t : ℝ}
    (hi : t ∈ unitCell i) (hj : t ∈ unitCell j) :
    i=j ∨ (i.1+1=j.1 ∧ t=(j.1 : ℝ)) ∨ (j.1+1=i.1 ∧ t=(i.1 : ℝ)) := by
  have h₁ : (i.1 : ℝ) ≤ (j.1 : ℝ)+1 := hi.1.trans hj.2
  have h₂ : (j.1 : ℝ) ≤ (i.1 : ℝ)+1 := hj.1.trans hi.2
  have hI : i.1 ≤ j.1+1 := by exact_mod_cast h₁
  have hJ : j.1 ≤ i.1+1 := by exact_mod_cast h₂
  by_cases h : i.1 = j.1
  · exact Or.inl (Fin.ext h)
  by_cases h' : i.1+1=j.1
  · right
    left
    have he : (i.1 : ℝ)+1 = (j.1 : ℝ) := by exact_mod_cast h'
    exact ⟨h',le_antisymm (hi.2.trans_eq he) hj.1⟩
  · have hi' : j.1+1=i.1 := by omega
    have he : (j.1 : ℝ)+1 = (i.1 : ℝ) := by exact_mod_cast hi'
    exact Or.inr (Or.inr ⟨hi',le_antisymm (hj.2.trans_eq he) hi.1⟩)

/-- Assembly retaining the exact piece and its derivative on every unit cell. -/
structure Assembly {n : ℕ} (pieces : Fin n → ℝ → Plane) where
  curve : ℝ → Plane
  velocity : ℝ → Plane
  continuous : ContinuousOn curve (Icc (0 : ℝ) (n : ℝ))
  velocity_continuous : ContinuousOn velocity (Icc (0 : ℝ) (n : ℝ))
  derivative : ∀ t ∈ Ioo (0 : ℝ) (n : ℝ), HasDerivAt curve (velocity t) t
  curve_on_cell : ∀ i : Fin n, ∀ t ∈ unitCell i,
    curve t = pieces i (flattenUnit (t-(i.1 : ℝ)))
  velocity_on_cell : ∀ i : Fin n, ∀ t ∈ unitCell i,
    velocity t = flattenRate (t-(i.1 : ℝ)) • deriv (pieces i) (flattenUnit (t-(i.1 : ℝ)))

/-- Glue all original regular pieces by an explicit flattening at the joins. -/
theorem exists_flat_assembly {n : ℕ} (hn : 0 < n) {P : Fin n → ℝ → Plane}
    (hSmooth : ∀ i : Fin n, ∀ t ∈ Icc (0 : ℝ) 1, ContDiffAt ℝ 1 (P i) t)
    (hJoin : ∀ i j : Fin n, i.1+1=j.1 → P i 1 = P j 0) :
    Nonempty (Assembly P) := by
  classical
  let φ (i : Fin n) : ℝ → Plane := fun t => P i (flattenUnit (t-(i.1 : ℝ)))
  let ψ (i : Fin n) : ℝ → Plane := fun t =>
    flattenRate (t-(i.1 : ℝ)) • deriv (P i) (flattenUnit (t-(i.1 : ℝ)))
  let chooseCell (p : Fin n → ℝ → Plane) (t : ℝ) : Plane :=
    if h : ∃ i : Fin n, t ∈ unitCell i then p h.choose t else 0
  let F := chooseCell φ
  let R := chooseCell ψ
  have hMap (i : Fin n) {t : ℝ} (ht : t ∈ unitCell i) :
      t-(i.1 : ℝ) ∈ Icc (0 : ℝ) 1 := by
    exact ⟨sub_nonneg.mpr ht.1,by linarith [ht.2]⟩
  have hφ (i j : Fin n) (h : i.1+1=j.1) : φ i (j.1 : ℝ) = φ j (j.1 : ℝ) := by
    have hR : (j.1 : ℝ)-(i.1 : ℝ) = 1 := by
      have he : (i.1 : ℝ)+1 = (j.1 : ℝ) := by exact_mod_cast h
      linarith
    simpa [φ,hR] using hJoin i j h
  have hψ (i j : Fin n) (h : i.1+1=j.1) : ψ i (j.1 : ℝ) = ψ j (j.1 : ℝ) := by
    have hR : (j.1 : ℝ)-(i.1 : ℝ) = 1 := by
      have he : (i.1 : ℝ)+1 = (j.1 : ℝ) := by exact_mod_cast h
      linarith
    simp [ψ,hR]
  have hPaste (p : Fin n → ℝ → Plane)
      (hc : ∀ i j : Fin n, i.1+1=j.1 → p i (j.1 : ℝ) = p j (j.1 : ℝ))
      (i : Fin n) {t : ℝ} (ht : t ∈ unitCell i) :
      chooseCell p t = p i t := by
    have h : ∃ j : Fin n, t ∈ unitCell j := ⟨i,ht⟩
    have hh : chooseCell p t = p h.choose t := by simp [chooseCell,h]
    rw [hh]
    rcases overlap_cell h.choose_spec ht with h' | ⟨he,htEq⟩ | ⟨he,htEq⟩
    · rw [h']
    · exact (congrArg (p h.choose) htEq).trans
        ((hc _ _ he).trans (congrArg (p i) htEq).symm)
    · exact (congrArg (p h.choose) htEq).trans
        ((hc _ _ he).symm.trans (congrArg (p i) htEq).symm)
  have hF (i : Fin n) {t : ℝ} (ht : t ∈ unitCell i) : F t = φ i t := hPaste φ hφ i ht
  have hR (i : Fin n) {t : ℝ} (ht : t ∈ unitCell i) : R t = ψ i t := hPaste ψ hψ i ht
  have hP_C (i : Fin n) : ContinuousOn (P i) (Icc (0 : ℝ) 1) :=
    fun t ht => (hSmooth i t ht).continuousAt.continuousWithinAt
  have hD_C (i : Fin n) : ContinuousOn (deriv (P i)) (Icc (0 : ℝ) 1) := by
    intro t ht
    have hc := ((hSmooth i t ht).continuousAt_fderiv one_ne_zero).clm_apply
      (show ContinuousAt (fun _ : ℝ => (1 : ℝ)) t from continuousAt_const)
    simpa only [fderiv_apply_one_eq_deriv] using hc.continuousWithinAt
  have hReparam (i : Fin n) :
      MapsTo (fun t : ℝ => flattenUnit (t-(i.1 : ℝ))) (unitCell i) (Icc (0 : ℝ) 1) :=
    fun _ ht => flatten_closed (hMap i ht)
  have hφC (i : Fin n) : ContinuousOn (φ i) (unitCell i) :=
    (hP_C i).comp (flatten_continuous.comp (continuous_id.sub continuous_const)).continuousOn
      (hReparam i)
  have hψC (i : Fin n) : ContinuousOn (ψ i) (unitCell i) :=
    (flattenRate_continuous.comp (continuous_id.sub continuous_const)).continuousOn.smul
      ((hD_C i).comp (flatten_continuous.comp (continuous_id.sub continuous_const)).continuousOn
        (hReparam i))
  have hFc : ContinuousOn F (Icc (0 : ℝ) (n : ℝ)) := by
    rw [← unitCell_cover hn]
    exact (locallyFinite_of_finite unitCell).continuousOn_iUnion
      (fun _ => isClosed_Icc) (fun i => (hφC i).congr (fun _ ht => hF i ht))
  have hRc : ContinuousOn R (Icc (0 : ℝ) (n : ℝ)) := by
    rw [← unitCell_cover hn]
    exact (locallyFinite_of_finite unitCell).continuousOn_iUnion
      (fun _ => isClosed_Icc) (fun i => (hψC i).congr (fun _ ht => hR i ht))
  have hD (i : Fin n) (t : ℝ) (ht : t ∈ unitCell i) : HasDerivAt (φ i) (ψ i t) t := by
    have hOut : HasDerivAt (P i) (deriv (P i) (flattenUnit (t - (i.1 : ℝ))))
        (flattenUnit (t - (i.1 : ℝ))) :=
      ((hSmooth i _ (hReparam i ht)).differentiableAt one_ne_zero).hasDerivAt
    have hIn : HasDerivAt (fun x : ℝ => flattenUnit (x - (i.1 : ℝ)))
        (flattenRate (t - (i.1 : ℝ))) t := by
      have h := (flatten_hasDerivAt (t - (i.1 : ℝ))).comp t ((hasDerivAt_id t).sub_const (i.1 : ℝ))
      simpa only [Function.comp_def, id_eq, mul_one] using h
    exact HasDerivAt.scomp (𝕜 := ℝ) (𝕜' := ℝ) (F := Plane) t hOut hIn
  have hBridge (i j : Fin n) (hij : i.1+1=j.1) :
      HasDerivAt F (R (j.1 : ℝ)) (j.1 : ℝ) := by
    have he : (i.1 : ℝ)+1 = (j.1 : ℝ) := by exact_mod_cast hij
    have hi : (j.1 : ℝ) ∈ unitCell i := by rw [← he]; exact ⟨by linarith,le_rfl⟩
    have hj : (j.1 : ℝ) ∈ unitCell j := ⟨le_rfl,by linarith⟩
    have hL := ((hD i _ hi).hasDerivWithinAt).congr_of_mem (fun _ ht => hF i ht) hi
    have hU := ((hD j _ hj).hasDerivWithinAt).congr_of_mem (fun _ ht => hF j ht) hj
    have hRL := hR i hi
    have hRU := hR j hj
    rw [← hRL] at hL
    rw [← hRU] at hU
    apply (hL.union hU).hasDerivAt
    unfold unitCell
    rw [he,Icc_union_Icc_eq_Icc (by linarith) (by linarith)]
    exact Icc_mem_nhds (by linarith) (by linarith)
  refine ⟨⟨F,R,hFc,hRc,?_,fun i _ h => hF i h,fun i _ h => hR i h⟩⟩
  intro t ht
  have htC : t ∈ (⋃ i : Fin n, unitCell i) := (unitCell_cover hn).symm ▸ Ioo_subset_Icc_self ht
  obtain ⟨i,hi⟩ := mem_iUnion.mp htC
  change (i.1 : ℝ) ≤ t ∧ t ≤ (i.1 : ℝ)+1 at hi
  rcases eq_or_lt_of_le hi.1 with he | hLo
  · have h₀ : 0 < i.1 := by
      have hT : (0 : ℝ) < (i.1 : ℝ) := he ▸ ht.1
      exact_mod_cast hT
    let j : Fin n := ⟨i.1-1,by have := i.isLt; omega⟩
    have hij : j.1+1=i.1 := by dsimp [j]; omega
    rw [← he]
    exact hBridge j i hij
  · rcases eq_or_lt_of_le hi.2 with he | hHi
    · have h₀ : i.1+1 < n := by
        have hT : (i.1 : ℝ)+1 < (n : ℝ) := he ▸ ht.2
        exact_mod_cast hT
      let j : Fin n := ⟨i.1+1,h₀⟩
      have hj : (j.1 : ℝ) = t := by change ((i.1+1 : ℕ) : ℝ) = t; exact_mod_cast he.symm
      rw [← hj]
      exact hBridge i j rfl
    · have hE : F =ᶠ[𝓝 t] φ i :=
        Filter.mem_of_superset (Icc_mem_nhds hLo hHi) (fun _ h => hF i h)
      have h := (hD i t hi).congr_of_eventuallyEq hE
      rwa [← hR i hi] at h

end CriticalEuler.FlatArcAssembly
