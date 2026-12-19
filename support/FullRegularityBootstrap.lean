import CharacteristicBootstrap
import DominatedSmoothIntegral
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Data.Nat.Choose.Sum

open Set Filter MeasureTheory
open scoped Topology ContDiff

namespace EulerNonexistence.FullRegularityBootstrap

open EulerNonexistence.CharacteristicBootstrap

variable {E : Type*} {Z : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]

/-- The actual normal slice derivative of order `n` in chart coordinates. -/
noncomputable def normalJet (n : ℕ) (Y : ℝ × ℝ → E) (p : ℝ × ℝ) : E :=
  iteratedDeriv n (fun b => Y (b, p.2)) p.1

private theorem partSize_lt {n : ℕ} (c : OrderedFinpartition n)
    (h : 2 ≤ c.length) (i : Fin c.length) : c.partSize i < n := by
  letI : Nontrivial (Fin c.length) := Fin.nontrivial_iff_two_le.mpr h
  obtain ⟨j, hj⟩ := exists_ne i
  have hAdd : c.partSize i + c.partSize j ≤ ∑ k, c.partSize k := by
    rw [← Finset.sum_pair hj.symm]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => Nat.zero_le _)
  have hsum : ∑ k, c.partSize k = n := by
    simpa using c.sum_sigma_eq_sum (fun _ => (1 : ℕ))
  rw [hsum] at hAdd
  have hjpos := c.partSize_pos j
  omega

set_option backward.isDefEq.respectTransparency false in
private theorem smooth_evaluation
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {r : WithTop ENat} {x : X} {n : ℕ}
    {A : X → ContinuousMultilinearMap ℝ (fun _ : Fin n => E) Z}
    {v : X → Fin n → E}
    (hA : ContDiffAt ℝ r A x) (hv : ∀ i, ContDiffAt ℝ r (fun y => v y i) x) :
    ContDiffAt ℝ r (fun y => A y (v y)) x := by
  induction n with
  | zero =>
    let empty : Fin 0 → E := fun i => Fin.elim0 i
    have he (y : X) : v y = empty := Subsingleton.elim _ _
    simpa only [he, Function.comp_def, ContinuousMultilinearMap.apply_apply] using
      ((ContinuousMultilinearMap.apply ℝ (fun _ : Fin 0 => E) Z empty).contDiff.contDiffAt.comp x hA)
  | succ n ih =>
    let curryEquiv := continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (n + 1) => E) Z
    let curl : ContinuousMultilinearMap ℝ (fun _ : Fin (n + 1) => E) Z →L[ℝ]
        (E →L[ℝ] ContinuousMultilinearMap ℝ (fun _ : Fin n => E) Z) :=
      curryEquiv.toContinuousLinearEquiv.toContinuousLinearMap
    have hBounded : IsBoundedLinearMap ℝ
        (fun M : ContinuousMultilinearMap ℝ (fun _ : Fin (n + 1) => E) Z => curl M) := by
      refine ⟨⟨fun u v => curl.map_add u v, fun c u => curl.map_smul c u⟩, 1, zero_lt_one, ?_⟩
      intro M
      rw [one_mul]
      exact (curryEquiv.norm_map M).le
    have hC : ContDiffAt ℝ r (fun y => curl (A y)) x := hBounded.contDiff.contDiffAt.comp x hA
    have hLeft : ContDiffAt ℝ r (fun y => curl (A y) (v y 0)) x := hC.clm_apply (hv 0)
    have hTail := ih hLeft (fun i => hv i.succ)
    have he (y : X) : Fin.cons (v y 0) (fun i : Fin n => v y i.succ) = v y :=
      Fin.cons_self_tail _
    simpa only [curl, curryEquiv, ContinuousLinearEquiv.coe_coe, LinearIsometryEquiv.coe_toContinuousLinearEquiv,
      continuousMultilinearCurryLeftEquiv_apply, he] using hTail

/-- The proper-part chain rule as a smooth function of jets (0,ldots,n-1). -/
noncomputable def properPartProfile (B : E → Z) (n : ℕ) (J : Fin n → E) : Z :=
  ∑ c : OrderedFinpartition n, if h : 2 ≤ c.length then
    iteratedFDeriv ℝ c.length B (J ⟨0, by have := c.length_le; omega⟩)
      (fun i => J ⟨c.partSize i, partSize_lt c h i⟩)
    else 0

theorem properPartProfile_contDiff {B : E → Z} {n r : ℕ}
    (hB : ContDiff ℝ ((r + n : ℕ) : WithTop ENat) B) :
    ContDiff ℝ (r : WithTop ENat) (properPartProfile B n) := by
  apply contDiff_iff_contDiffAt.mpr
  intro J
  unfold properPartProfile
  apply ContDiffAt.sum
  intro c _
  by_cases h : 2 ≤ c.length
  · simp only [dite_eq_left h]
    have hDiff := hB.iteratedFDeriv_right
      (show (r : WithTop ENat) + c.length ≤ ((r + n : ℕ) : WithTop ENat) by
        exact_mod_cast Nat.add_le_add_left c.length_le r)
    have hBase (i : Fin n) : ContDiffAt ℝ (r : WithTop ENat) (fun P : Fin n → E => P i) J :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => E) i).contDiff.contDiffAt
    exact smooth_evaluation (hDiff.contDiffAt.comp J (hBase _)) (fun _ => hBase _)
  · simpa only [dite_eq_right h] using
      (contDiffAt_const : ContDiffAt ℝ (r : WithTop ENat) (fun _ : Fin n → E => (0 : Z)) J)

theorem properPartVariation_eq_profile (B : E → Z) (Y : ℝ × ℝ → E) (n : ℕ)
    (p : ℝ × ℝ) :
    properPartVariation B n (fun b => Y (b, p.2)) p.1 =
      properPartProfile B n (fun i => normalJet i Y p) := by
  classical
  unfold properPartVariation properPartProfile
  apply Finset.sum_congr rfl
  intro c _
  by_cases h : 2 ≤ c.length
  · simp [h, normalJet]
  · simp [h]

theorem normalJet_hasDerivAt {Y : ℝ × ℝ → E} {D : Set (ℝ × ℝ)} {i : ℕ} {p : ℝ × ℝ}
    (hD : IsOpen D) (hY : ContDiffOn ℝ 1 (normalJet i Y) D) (hp : p ∈ D) :
    HasDerivAt (fun b => normalJet i Y (b, p.2)) (normalJet (i + 1) Y p) p.1 := by
  have ha : ContDiffAt ℝ 1 (fun b : ℝ => (b, p.2)) p.1 := contDiffAt_id.prodMk contDiffAt_const
  have hc := (hY.contDiffAt (hD.mem_nhds hp)).comp p.1 ha
  have hd := (hc.differentiableAt one_ne_zero).hasDerivAt
  simpa only [normalJet, Function.comp_def, iteratedDeriv_succ] using hd

/-- The exact source in the unpulled normal-order variational equation. -/
noncomputable def normalSource
    (B : E → Z) (n : ℕ) (Y : ℝ × ℝ → E) (F : ℝ × ℝ → Z) (p : ℝ × ℝ) : Z :=
  properPartVariation B n (fun b => Y (b, p.2)) p.1 + normalJet n F p

/-- Its normal derivative uses the shifted tuple of the known chart jets. -/
noncomputable def normalSourceDerivative
    (B : E → Z) (n : ℕ) (Y : ℝ × ℝ → E) (F : ℝ × ℝ → Z) (p : ℝ × ℝ) : Z :=
  fderiv ℝ (properPartProfile B n) (fun i => normalJet i Y p)
    (fun i => normalJet (i + 1) Y p) + normalJet (n + 1) F p

/-- Unpulled source and its actual normal derivative are both full `C^r`.
Only chart jets through order `n` are needed. -/
theorem normalSource_full_regularities
    {B : E → Z} {Y : ℝ × ℝ → E} {F : ℝ × ℝ → Z} {D : Set (ℝ × ℝ)} {n r : ℕ}
    (hD : IsOpen D) (hr : 1 ≤ r)
    (hB : ContDiff ℝ ((r + 1 + n : ℕ) : WithTop ENat) B)
    (hY : ∀ i ≤ n, ContDiffOn ℝ (r : WithTop ENat) (normalJet i Y) D)
    (hF : ContDiffOn ℝ (r : WithTop ENat) (normalJet n F) D)
    (hFs : ContDiffOn ℝ (r : WithTop ENat) (normalJet (n + 1) F) D) :
    ContDiffOn ℝ (r : WithTop ENat) (normalSource B n Y F) D ∧
      ContDiffOn ℝ (r : WithTop ENat) (normalSourceDerivative B n Y F) D ∧
      ∀ p ∈ D, HasDerivAt (fun b => normalSource B n Y F (b, p.2))
        (normalSourceDerivative B n Y F p) p.1 := by
  let J (p : ℝ × ℝ) (i : Fin n) := normalJet i Y p
  let Js (p : ℝ × ℝ) (i : Fin n) := normalJet (i + 1) Y p
  have hJ : ContDiffOn ℝ (r : WithTop ENat) J D :=
    contDiffOn_pi.mpr fun i => hY i (Nat.le_of_lt i.isLt)
  have hJs : ContDiffOn ℝ (r : WithTop ENat) Js D :=
    contDiffOn_pi.mpr fun i => hY (i + 1) i.isLt
  have hProfile : ContDiff ℝ ((r + 1 : ℕ) : WithTop ENat) (properPartProfile B n) :=
    properPartProfile_contDiff hB
  have hProfile' : ContDiff ℝ (r : WithTop ENat) (fderiv ℝ (properPartProfile B n)) :=
    hProfile.fderiv_right (by exact_mod_cast (le_rfl : r + 1 ≤ r + 1))
  have hle : (1 : WithTop ENat) ≤ r := by exact_mod_cast hr
  have hrlt : (r : WithTop ENat) ≤ ((r + 1 : ℕ) : WithTop ENat) := by
    exact_mod_cast Nat.le_succ r
  have he (p : ℝ × ℝ) : normalSource B n Y F p =
      properPartProfile B n (J p) + normalJet n F p := by
    unfold normalSource
    rw [properPartVariation_eq_profile]
  refine ⟨?_, ((hProfile'.comp_contDiffOn hJ).clm_apply hJs).add hFs, ?_⟩
  · rw [show normalSource B n Y F = fun p => properPartProfile B n (J p) + normalJet n F p from
      funext he]
    exact ((hProfile.of_le hrlt).comp_contDiffOn hJ).add hF
  · intro p hp
    have hJb : HasDerivAt (fun b => J (b, p.2)) (Js p) p.1 :=
      hasDerivAt_pi.mpr fun i => normalJet_hasDerivAt hD
        ((hY i (Nat.le_of_lt i.isLt)).of_le hle) hp
    have hProfileb := (hProfile.differentiable
      (by exact_mod_cast (Nat.succ_ne_zero r)) (J p)).hasFDerivAt.comp_hasDerivAt p.1 hJb
    have hSum := hProfileb.add (normalJet_hasDerivAt hD (hF.of_le hle) hp)
    simpa only [he, Function.comp_def, Pi.add_def, normalSourceDerivative, J, Js] using hSum


/-- The backward characteristic, affine in its normal starting coordinate. -/
def backwardChart (β φ : ℝ → ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (p.1 * β p.2, φ p.2)

/-- An inverse variational matrix applied after characteristic pullback. -/
def weightedPullback
    (β φ : ℝ → ℝ) (K : ℝ × ℝ → Z →L[ℝ] Z) (G : ℝ × ℝ → Z)
    (n : ℕ) (p : ℝ × ℝ) : Z :=
  (β p.2) ^ n • K p (G (backwardChart β φ p))

theorem backwardChart_contDiffOn
    {β φ : ℝ → ℝ} {P : Set (ℝ × ℝ)} {r : WithTop ENat}
    (hβ : ContDiffOn ℝ r (fun p : ℝ × ℝ => β p.2) P)
    (hφ : ContDiffOn ℝ r (fun p : ℝ × ℝ => φ p.2) P) :
    ContDiffOn ℝ r (backwardChart β φ) P :=
  (contDiffOn_fst.mul hβ).prodMk hφ

theorem weightedPullback_contDiffOn
    {β φ : ℝ → ℝ} {K : ℝ × ℝ → Z →L[ℝ] Z} {G : ℝ × ℝ → Z}
    {P D : Set (ℝ × ℝ)} {r : WithTop ENat} {n : ℕ}
    (hβ : ContDiffOn ℝ r (fun p : ℝ × ℝ => β p.2) P)
    (hφ : ContDiffOn ℝ r (fun p : ℝ × ℝ => φ p.2) P)
    (hK : ContDiffOn ℝ r K P) (hG : ContDiffOn ℝ r G D)
    (hTrap : MapsTo (backwardChart β φ) P D) :
    ContDiffOn ℝ r (weightedPullback β φ K G n) P :=
  (hβ.pow n).smul (hK.clm_apply (hG.comp (backwardChart_contDiffOn hβ hφ) hTrap))

theorem weightedPullback_hasDerivAt_normal
    {β φ : ℝ → ℝ} {K Kb : ℝ × ℝ → Z →L[ℝ] Z} {G Gb : ℝ × ℝ → Z}
    {n : ℕ} {p : ℝ × ℝ}
    (hKb : HasDerivAt (fun b => K (b, p.2)) (Kb p) p.1)
    (hGb : HasDerivAt (fun b => G (b, φ p.2)) (Gb (backwardChart β φ p)) (p.1 * β p.2)) :
    HasDerivAt (fun b => weightedPullback β φ K G n (b, p.2))
      (weightedPullback β φ Kb G n p + weightedPullback β φ K Gb (n + 1) p) p.1 := by
  have ha : HasDerivAt (fun b : ℝ => b * β p.2) (β p.2) p.1 := by
    simpa only [one_mul] using (hasDerivAt_id' p.1).mul_const (β p.2)
  have hPull : HasDerivAt (fun b => G (backwardChart β φ (b, p.2)))
      (β p.2 • Gb (backwardChart β φ p)) p.1 := by
    change HasDerivAt ((fun b => G (b, φ p.2)) ∘ fun b : ℝ => b * β p.2) _ p.1
    exact hGb.scomp p.1 ha
  have hWeighted := (hKb.clm_apply hPull).const_smul ((β p.2) ^ n)
  simpa only [weightedPullback, Pi.smul_def, smul_add, map_smul, smul_smul, pow_succ] using hWeighted

/-- Take the exact normal derivative before full spatial differentiation.
Both resulting kernels are full `C^r` using only the prescribed source
and its already controlled normal derivative. -/
theorem inverse_weighted_source_full_regularities
    {B : E → Z} {Y : ℝ × ℝ → E} {F : ℝ × ℝ → Z}
    {β φ : ℝ → ℝ} {K Kb : ℝ × ℝ → Z →L[ℝ] Z}
    {P D : Set (ℝ × ℝ)} {n r : ℕ}
    (hD : IsOpen D) (hr : 1 ≤ r)
    (hB : ContDiff ℝ ((r + 1 + n : ℕ) : WithTop ENat) B)
    (hY : ∀ i ≤ n, ContDiffOn ℝ (r : WithTop ENat) (normalJet i Y) D)
    (hF : ContDiffOn ℝ (r : WithTop ENat) (normalJet n F) D)
    (hFs : ContDiffOn ℝ (r : WithTop ENat) (normalJet (n + 1) F) D)
    (hβ : ContDiffOn ℝ (r : WithTop ENat) (fun p : ℝ × ℝ => β p.2) P)
    (hφ : ContDiffOn ℝ (r : WithTop ENat) (fun p : ℝ × ℝ => φ p.2) P)
    (hK : ContDiffOn ℝ (r : WithTop ENat) K P)
    (hKb : ContDiffOn ℝ (r : WithTop ENat) Kb P)
    (hKbEq : ∀ p ∈ P, HasDerivAt (fun b => K (b, p.2)) (Kb p) p.1)
    (hTrap : MapsTo (backwardChart β φ) P D) :
    let G := normalSource B n Y F
    let Gb := normalSourceDerivative B n Y F
    let W := weightedPullback β φ K G n
    let Wb := weightedPullback β φ Kb G n + weightedPullback β φ K Gb (n + 1)
    ContDiffOn ℝ (r : WithTop ENat) W P ∧ ContDiffOn ℝ (r : WithTop ENat) Wb P ∧
      ∀ p ∈ P, HasDerivAt (fun b => W (b, p.2)) (Wb p) p.1 := by
  obtain ⟨hG, hGb, hNormal⟩ := normalSource_full_regularities hD hr hB hY hF hFs
  exact ⟨weightedPullback_contDiffOn hβ hφ hK hG hTrap,
    (weightedPullback_contDiffOn hβ hφ hKb hG hTrap).add
      (weightedPullback_contDiffOn hβ hφ hK hGb hTrap),
    fun p hp => weightedPullback_hasDerivAt_normal (hKbEq p hp) (hNormal _ (hTrap hp))⟩


private theorem le_binomial_envelope {A B : ℕ → ℝ} {a b : ℝ} {m : ℕ}
    (ha : 0 ≤ a) (hB0 : ∀ i, 0 ≤ B i) (hA : ∀ i ≤ m, A i ≤ a) (hB : ∀ i ≤ m, B i ≤ b) :
    (∑ i ∈ Finset.range (m + 1), (m.choose i : ℝ) * A i * B (m - i)) ≤
      (2 : ℝ) ^ m * (a * b) := by
  calc
    _ ≤ ∑ i ∈ Finset.range (m + 1), (m.choose i : ℝ) * (a * b) := by
      apply Finset.sum_le_sum
      intro i hi
      have hi' : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul (hA i hi') (hB (m-i) (Nat.sub_le _ _)) (hB0 _) ha) (by positivity)
    _ = _ := by
      rw [← Finset.sum_mul]
      congr 1
      exact_mod_cast Nat.sum_range_choose m

/-- A fixed-order full derivative bound for the inverse-weighted
pullback on open chart domains. All unpulled source jet norms are
evaluated at the one characteristic point. -/
theorem weightedPullback_jet_bound
    {β φ : ℝ → ℝ} {K : ℝ × ℝ → Z →L[ℝ] Z} {G : ℝ × ℝ → Z}
    {P D : Set (ℝ × ℝ)} {j r m : ℕ} {p : ℝ × ℝ} {W M C A : ℝ}
    (hP : IsOpen P) (hD : IsOpen D) (hp : p ∈ P) (hm : m ≤ r)
    (hWreg : ContDiffOn ℝ (r : WithTop ENat) (fun q : ℝ × ℝ => (β q.2)^j) P)
    (hχreg : ContDiffOn ℝ (r : WithTop ENat) (backwardChart β φ) P)
    (hKreg : ContDiffOn ℝ (r : WithTop ENat) K P)
    (hGreg : ContDiffOn ℝ (r : WithTop ENat) G D)
    (hTrap : MapsTo (backwardChart β φ) P D)
    (hW : ∀ i ≤ r, ‖iteratedFDeriv ℝ i (fun q : ℝ × ℝ => (β q.2)^j) p‖ ≤ W)
    (hK : ∀ i ≤ r, ‖iteratedFDeriv ℝ i K p‖ ≤ M)
    (hG : ∀ i ≤ r, ‖iteratedFDeriv ℝ i G (backwardChart β φ p)‖ ≤ C)
    (hA : 1 ≤ A) (hχ : ∀ i, 1 ≤ i → i ≤ r →
      ‖iteratedFDeriv ℝ i (backwardChart β φ) p‖ ≤ A ^ i) :
    ‖iteratedFDeriv ℝ m (weightedPullback β φ K G j) p‖ ≤
      (4 : ℝ)^r * (W * (M * ((r.factorial : ℝ) * C * A^r))) := by
  have hC : 0 ≤ C := (norm_nonneg _).trans (hG 0 (Nat.zero_le _))
  have hM : 0 ≤ M := (norm_nonneg _).trans (hK 0 (Nat.zero_le _))
  have hW' : 0 ≤ W := (norm_nonneg _).trans (hW 0 (Nat.zero_le _))
  let χ := backwardChart β φ
  let w (q : ℝ × ℝ) := (β q.2)^j
  let H : ℝ × ℝ → Z := G ∘ χ
  let c := (r.factorial : ℝ) * C * A^r
  have hc : 0 ≤ c := by dsimp [c]; positivity
  have hHreg : ContDiffOn ℝ (r : WithTop ENat) H P := hGreg.comp hχreg hTrap
  have hH (i : ℕ) (hi : i ≤ r) : ‖iteratedFDeriv ℝ i H p‖ ≤ c := by
    have hbound := norm_iteratedFDerivWithin_comp_le hGreg hχreg
      (show (i : WithTop ENat) ≤ r by exact_mod_cast hi)
      hD.uniqueDiffOn hP.uniqueDiffOn hTrap hp
      (fun k hk => by simpa only [iteratedFDerivWithin_of_isOpen _ hD (hTrap hp)] using hG k (hk.trans hi))
      (fun k hk hki => by simpa only [iteratedFDerivWithin_of_isOpen _ hP hp] using hχ k hk (hki.trans hi))
    rw [iteratedFDerivWithin_of_isOpen _ hP hp] at hbound
    calc
      _ ≤ (i.factorial : ℝ) * C * A^i := hbound
      _ ≤ c := by
        dsimp [c]
        exact mul_le_mul
          (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.factorial_le hi) hC)
          (pow_le_pow_right₀ hA hi) (by positivity) (by positivity)
  let L (q : ℝ × ℝ) := K q (H q)
  have hLreg : ContDiffOn ℝ (r : WithTop ENat) L P := hKreg.clm_apply hHreg
  have hL (i : ℕ) (hi : i ≤ r) : ‖iteratedFDeriv ℝ i L p‖ ≤ (2 : ℝ)^r * (M*c) := by
    have hBound := norm_iteratedFDerivWithin_clm_apply hKreg hHreg hP.uniqueDiffOn hp
      (show (i : WithTop ENat) ≤ r by exact_mod_cast hi)
    simp only [iteratedFDerivWithin_of_isOpen _ hP hp] at hBound
    exact hBound.trans ((le_binomial_envelope hM (fun _ => norm_nonneg _)
      (fun k hk => hK k (hk.trans hi)) (fun k hk => hH k (hk.trans hi))).trans
        (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hi) (mul_nonneg hM hc)))
  have hBound := norm_iteratedFDerivWithin_smul_le hWreg hLreg hP.uniqueDiffOn hp
    (show (m : WithTop ENat) ≤ r by exact_mod_cast hm)
  simp only [iteratedFDerivWithin_of_isOpen _ hP hp] at hBound
  have hL0 : 0 ≤ (2 : ℝ)^r * (M*c) := by positivity
  calc
    _ ≤ (2 : ℝ)^m * (W * ((2 : ℝ)^r * (M*c))) :=
      hBound.trans (le_binomial_envelope hW' (fun _ => norm_nonneg _)
        (fun k hk => hW k (hk.trans hm)) (fun k hk => hL k (hk.trans hm)))
    _ ≤ (2 : ℝ)^r * (W * ((2 : ℝ)^r * (M*c))) :=
      mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hm) (mul_nonneg hW' hL0)
    _ = _ := by rw [show (4 : ℝ) = 2*2 by norm_num, mul_pow]; ring


/-- Common exponential bounds and time continuity for actual spatial jets. -/
structure KernelJetEnvelope (W : (ℝ × ℝ) → ℝ → Z) (P : Set (ℝ × ℝ))
    (r : ℕ) (d C : ℝ) : Prop where
  timeContinuous : ∀ i ≤ r, ∀ p ∈ P,
    ContinuousOn (fun u => iteratedFDeriv ℝ i (W · u) p) (Ioi 0)
  normBound : ∀ i ≤ r, ∀ u > 0, ∀ p ∈ P, ‖iteratedFDeriv ℝ i (W · u) p‖ ≤ C * Real.exp (-d*u)

private theorem KernelJetEnvelope.continuousOn_value
    {W : (ℝ × ℝ) → ℝ → Z} {P : Set (ℝ × ℝ)} {r : ℕ} {d C : ℝ}
    (hW : KernelJetEnvelope W P r d C) {p : ℝ × ℝ} (hp : p ∈ P) :
    ContinuousOn (W p) (Ioi 0) := by
  have h := (continuousMultilinearCurryFin0 ℝ (ℝ × ℝ) Z).continuous.comp_continuousOn
    (hW.timeContinuous 0 (Nat.zero_le _) p hp)
  simpa [Function.comp_def, iteratedFDeriv_zero_eq_comp] using h

private theorem KernelJetEnvelope.value_bound
    {W : (ℝ × ℝ) → ℝ → Z} {P : Set (ℝ × ℝ)} {r : ℕ} {d C : ℝ}
    (hW : KernelJetEnvelope W P r d C) {p : ℝ × ℝ} (hp : p ∈ P) {u : ℝ} (hu : 0 < u) :
    ‖W p u‖ ≤ C * Real.exp (-d*u) := by
  simpa only [norm_iteratedFDeriv_zero] using hW.normBound 0 (Nat.zero_le _) u hu p hp

theorem dominated_chart_integral_full_regularity [CompleteSpace Z]
    {W : (ℝ × ℝ) → ℝ → Z} {P : Set (ℝ × ℝ)} {r : ℕ} {d C : ℝ}
    (hP : IsOpen P) (hd : 0 < d)
    (hW : KernelJetEnvelope W P r d C)
    (hSpace : ∀ u > 0, ContDiffOn ℝ (r : WithTop ENat) (W · u) P) :
    ContDiffOn ℝ (r : WithTop ENat) (fun p => ∫ u in Ioi (0 : ℝ), W p u) P := by
  refine (DominatedSmoothIntegral.parameter_integral_contDiffOn
    (μ := volume.restrict (Ioi (0 : ℝ))) hP r Z W (fun _ u => C * Real.exp (-d*u))
    ?_ ?_ ?_ ?_).1
  · exact (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall hSpace)
  · intro i hi p hp
    exact (hW.timeContinuous i hi p hp).aestronglyMeasurable measurableSet_Ioi
  · intro i hi
    exact (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hd) 0).const_mul C
  · intro i hi
    exact (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall (hW.normBound i hi))

/-- If the order-`j` chart jet has the exact characteristic integral
representation, its next normal jet is represented by the differentiated
kernel and enjoys full `C^r` regularity. -/
theorem normal_gain_from_dominated_kernel [CompleteSpace Z]
    {Y : ℝ × ℝ → Z} {W Wb : (ℝ × ℝ) → ℝ → Z} {P : Set (ℝ × ℝ)}
    {j r : ℕ} {d C Cb : ℝ}
    (hP : IsOpen P) (hd : 0 < d)
    (hW : KernelJetEnvelope W P r d C) (hWb : KernelJetEnvelope Wb P r d Cb)
    (hWbSpace : ∀ u > 0, ContDiffOn ℝ (r : WithTop ENat) (Wb · u) P)
    (hNormal : ∀ u > 0, ∀ p ∈ P,
      HasDerivAt (fun b => W (b, p.2) u) (Wb p u) p.1)
    (hRep : EqOn (normalJet j Y) (fun p => ∫ u in Ioi (0 : ℝ), W p u) P) :
    ContDiffOn ℝ (r : WithTop ENat) (normalJet (j + 1) Y) P ∧
      EqOn (normalJet (j + 1) Y) (fun p => ∫ u in Ioi (0 : ℝ), Wb p u) P := by
  have hRep' : EqOn (normalJet (j + 1) Y) (fun p => ∫ u in Ioi (0 : ℝ), Wb p u) P := by
    intro p hp
    let J := (fun b : ℝ => (b, p.2)) ⁻¹' P
    have hJ : IsOpen J := hP.preimage (continuous_id.prodMk continuous_const)
    have hpJ : p.1 ∈ J := hp
    have hDiff := infinite_time_parameter_derivative (F := fun b u => W (b, p.2) u)
      (F' := fun b u => Wb (b, p.2) u) hJ hpJ hd
      (fun b hb => hW.continuousOn_value hb) (fun b hb => hWb.continuousOn_value hb)
      (fun u hu b hb => hW.value_bound hb hu) (fun u hu b hb => hWb.value_bound hb hu)
      (fun u hu b hb => hNormal u hu (b, p.2) hb)
    have hLocal : (fun b => ∫ u in Ioi (0 : ℝ), W (b, p.2) u) =ᶠ[𝓝 p.1]
        (fun b => normalJet j Y (b, p.2)) := by
      filter_upwards [hJ.mem_nhds hpJ] with b hb
      exact (hRep hb).symm
    simpa only [normalJet, iteratedDeriv_succ] using
      (hDiff.congr_of_eventuallyEq hLocal.symm).deriv
  exact ⟨(dominated_chart_integral_full_regularity hP hd hWb hWbSpace).congr hRep', hRep'⟩


/-- Turning the contraction-power polynomial loss into a fixed
exponential leaves an explicit integrable rate for sufficiently large
normal order. The prefactor is allowed to depend on the normal order. -/
theorem weightedPullback_exponential_jet_bound
    {β φ : ℝ → ℝ} {K : ℝ × ℝ → Z →L[ℝ] Z} {G : ℝ × ℝ → Z}
    {P D : Set (ℝ × ℝ)} {j r m : ℕ} {p : ℝ × ℝ}
    {u κ dW dK dχ CW CK CG Cχ : ℝ}
    (hP : IsOpen P) (hD : IsOpen D) (hp : p ∈ P) (hm : m ≤ r)
    (hj : 1 ≤ j) (hu : 0 ≤ u) (hCW : 0 ≤ CW) (hCχ : 1 ≤ Cχ) (hdχ : 0 ≤ dχ)
    (hWreg : ContDiffOn ℝ (r : WithTop ENat) (fun q : ℝ × ℝ => (β q.2)^j) P)
    (hχreg : ContDiffOn ℝ (r : WithTop ENat) (backwardChart β φ) P)
    (hKreg : ContDiffOn ℝ (r : WithTop ENat) K P)
    (hGreg : ContDiffOn ℝ (r : WithTop ENat) G D)
    (hTrap : MapsTo (backwardChart β φ) P D)
    (hW : ∀ i ≤ r, ‖iteratedFDeriv ℝ i (fun q : ℝ × ℝ => (β q.2)^j) p‖ ≤
      CW * (1 + (j : ℝ)*u)^r * Real.exp ((dW - (j : ℝ)*κ)*u))
    (hK : ∀ i ≤ r, ‖iteratedFDeriv ℝ i K p‖ ≤ CK * Real.exp (dK*u))
    (hG : ∀ i ≤ r, ‖iteratedFDeriv ℝ i G (backwardChart β φ p)‖ ≤ CG)
    (hχ : ∀ i, 1 ≤ i → i ≤ r →
      ‖iteratedFDeriv ℝ i (backwardChart β φ) p‖ ≤ (Cχ * Real.exp (dχ*u))^i) :
    ‖iteratedFDeriv ℝ m (weightedPullback β φ K G j) p‖ ≤
      ((4 : ℝ)^r * (CW * (j : ℝ)^r) * CK * ((r.factorial : ℝ) * CG * Cχ^r)) *
        Real.exp (-((j : ℝ)*κ - (dW + dK + (r : ℝ)*(dχ + 1)))*u) := by
  have hj' : (1 : ℝ) ≤ j := by exact_mod_cast hj
  have hA : 1 ≤ Cχ * Real.exp (dχ*u) := by
    apply one_le_mul_of_one_le_of_one_le hCχ
    exact Real.one_le_exp (mul_nonneg hdχ hu)
  have hPolynomial : (1 + (j : ℝ)*u)^r ≤ (j : ℝ)^r * Real.exp ((r : ℝ)*u) := by
    have hbase : 1 + (j : ℝ)*u ≤ (j : ℝ) * Real.exp u := by
      calc
        _ ≤ (j : ℝ) * (u + 1) := by nlinarith
        _ ≤ _ := mul_le_mul_of_nonneg_left (Real.add_one_le_exp u) (by positivity)
    rw [Real.exp_natCast_mul, ← mul_pow]
    exact pow_le_pow_left₀ (by positivity) hbase r
  have hw (i : ℕ) (hi : i ≤ r) :
      ‖iteratedFDeriv ℝ i (fun q : ℝ × ℝ => (β q.2)^j) p‖ ≤
        (CW * (j : ℝ)^r) * Real.exp ((dW - (j : ℝ)*κ + (r : ℝ))*u) := by
    calc
      _ ≤ _ := hW i hi
      _ ≤ (CW * ((j : ℝ)^r * Real.exp ((r : ℝ)*u))) * Real.exp ((dW - (j : ℝ)*κ)*u) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hPolynomial hCW) (by positivity)
      _ = _ := by rw [add_mul, Real.exp_add]; ring
  calc
    _ ≤ _ := weightedPullback_jet_bound hP hD hp hm hWreg hχreg hKreg hGreg hTrap hw hK hG hA hχ
    _ = _ := by
      rw [mul_pow, ← Real.exp_natCast_mul]
      rw [show -((j : ℝ)*κ - (dW + dK + (r : ℝ)*(dχ + 1)))*u =
        ((dW - (j : ℝ)*κ + (r : ℝ))*u + dK*u) + (r : ℝ)*(dχ*u) by ring,
        Real.exp_add, Real.exp_add]
      ring


/-- Every integrated full spatial jet is uniformly controlled on the
same chart by the integral of its exponential envelope. -/
theorem dominated_chart_integral_uniform_jet_bound [CompleteSpace Z]
    {W : (ℝ × ℝ) → ℝ → Z} {P : Set (ℝ × ℝ)} {m r : ℕ} {d C : ℝ}
    (hP : IsOpen P) (hd : 0 < d) (hm : m ≤ r)
    (hW : KernelJetEnvelope W P r d C)
    (hSpace : ∀ u > 0, ContDiffOn ℝ (r : WithTop ENat) (W · u) P)
    {p : ℝ × ℝ} (hp : p ∈ P) :
    ‖iteratedFDeriv ℝ m (fun p => ∫ u in Ioi (0 : ℝ), W p u) p‖ ≤ C / d := by
  have hInt := (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hd) 0).const_mul C
  have hBound (i : ℕ) (hi : i ≤ m) :
      ∀ᵐ u ∂volume.restrict (Ioi (0 : ℝ)), ∀ p ∈ P,
        ‖iteratedFDeriv ℝ i (W · u) p‖ ≤ C * Real.exp (-d*u) :=
    (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall (hW.normBound i (hi.trans hm)))
  have hreg : (m : WithTop ENat) ≤ (r : WithTop ENat) := by exact_mod_cast hm
  rw [DominatedSmoothIntegral.parameter_integral_iteratedFDeriv
    (μ := volume.restrict (Ioi (0 : ℝ))) hP m Z W (fun _ u => C * Real.exp (-d*u))
    ((ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun u hu => (hSpace u hu).of_le hreg))
    (fun i hi q hq => (hW.timeContinuous i (hi.trans hm) q hq).aestronglyMeasurable measurableSet_Ioi)
    (fun _ _ => hInt) hBound p hp]
  calc
    _ ≤ ∫ u in Ioi (0 : ℝ), C * Real.exp (-d*u) :=
      norm_integral_le_of_norm_le hInt ((hBound m le_rfl).mono fun _ hu => hu p hp)
    _ = C / d := by
      rw [integral_const_mul, integral_exp_mul_Ioi (neg_lt_zero.mpr hd)]
      simp [div_eq_mul_inv]

/-- Uniformly bounded full spatial jets. -/
def boundedFullJet {Z' : Type*} [NormedAddCommGroup Z'] [NormedSpace ℝ Z']
    (r : ℕ) (P : Set (ℝ × ℝ)) (G : ℝ × ℝ → Z') : Prop :=
  ContDiffOn ℝ (r : WithTop ENat) G P ∧
    ∃ C, ∀ m ≤ r, ∀ p ∈ P, ‖iteratedFDeriv ℝ m G p‖ ≤ C

/-- The full normal gain preserves a uniform bound on every spatial
derivative through the target order on the trapped chart itself. -/
theorem bounded_full_normal_gain_from_dominated_kernel [CompleteSpace Z]
    {Y : ℝ × ℝ → Z} {W Wb : (ℝ × ℝ) → ℝ → Z} {P : Set (ℝ × ℝ)}
    {j r : ℕ} {d C Cb : ℝ}
    (hP : IsOpen P) (hd : 0 < d)
    (hW : KernelJetEnvelope W P r d C) (hWb : KernelJetEnvelope Wb P r d Cb)
    (hWbSpace : ∀ u > 0, ContDiffOn ℝ (r : WithTop ENat) (Wb · u) P)
    (hNormal : ∀ u > 0, ∀ p ∈ P,
      HasDerivAt (fun b => W (b, p.2) u) (Wb p u) p.1)
    (hRep : EqOn (normalJet j Y) (fun p => ∫ u in Ioi (0 : ℝ), W p u) P) :
    boundedFullJet r P (normalJet (j + 1) Y) := by
  obtain ⟨hGain, hGainEq⟩ := normal_gain_from_dominated_kernel hP hd hW hWb hWbSpace hNormal hRep
  refine ⟨hGain, Cb / d, fun m hm p hp => ?_⟩
  have hEq : normalJet (j + 1) Y =ᶠ[𝓝 p] (fun q => ∫ u in Ioi (0 : ℝ), Wb q u) := by
    filter_upwards [hP.mem_nhds hp] with q hq
    exact hGainEq hq
  rw [(hEq.iteratedFDeriv ℝ m).eq_of_nhds]
  exact dominated_chart_integral_uniform_jet_bound hP hd hm hWb hWbSpace hp


private theorem boundedFullJet_add {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {r : ℕ} {P : Set (ℝ × ℝ)} {f g : ℝ × ℝ → V} (hP : IsOpen P)
    (hf : boundedFullJet r P f) (hg : boundedFullJet r P g) :
    boundedFullJet r P (f + g) := by
  obtain ⟨hfr, C, hC⟩ := hf
  obtain ⟨hgr, D, hD⟩ := hg
  refine ⟨hfr.add hgr, C+D, fun i hi p hp => ?_⟩
  have hle : (i : WithTop ENat) ≤ (r : WithTop ENat) := by exact_mod_cast hi
  rw [iteratedFDeriv_add_apply ((hfr.contDiffAt (hP.mem_nhds hp)).of_le hle)
    ((hgr.contDiffAt (hP.mem_nhds hp)).of_le hle)]
  exact norm_add_le_of_le (hC i hi p hp) (hD i hi p hp)

private theorem boundedFullJet_prod
    {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    {r : ℕ} {P : Set (ℝ × ℝ)} {f : ℝ × ℝ → V} {g : ℝ × ℝ → W} (hP : IsOpen P)
    (hf : boundedFullJet r P f) (hg : boundedFullJet r P g) :
    boundedFullJet r P (fun p => (f p, g p)) := by
  obtain ⟨hfr, C, hC⟩ := hf
  obtain ⟨hgr, D, hD⟩ := hg
  refine ⟨hfr.prodMk hgr, max C D, fun i hi p hp => ?_⟩
  have hle : (i : WithTop ENat) ≤ (r : WithTop ENat) := by exact_mod_cast hi
  rw [iteratedFDeriv_prodMk (hfr.contDiffAt (hP.mem_nhds hp)) (hgr.contDiffAt (hP.mem_nhds hp)) hle,
    ContinuousMultilinearMap.opNorm_prod]
  exact max_le_max (hC i hi p hp) (hD i hi p hp)

private theorem boundedFullJet_pi
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {n r : ℕ}
    {P : Set (ℝ × ℝ)} {f : (ℝ × ℝ) → Fin n → V} (hP : IsOpen P)
    (hf : ∀ j : Fin n, boundedFullJet r P (fun p => f p j)) :
    boundedFullJet r P f := by
  classical
  choose C hC using fun j => (hf j).2
  let A := ∑ j : Fin n, max 0 (C j)
  have hA : 0 ≤ A := Finset.sum_nonneg fun _ _ => le_max_left _ _
  have hfr : ContDiffOn ℝ (r : WithTop ENat) f P := contDiffOn_pi.mpr fun j => (hf j).1
  refine ⟨hfr, A, fun i hi p hp => ?_⟩
  have hle : (i : WithTop ENat) ≤ (r : WithTop ENat) := by exact_mod_cast hi
  apply ContinuousMultilinearMap.opNorm_le_bound hA
  intro v
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro j
  let L : (Fin n → V) →L[ℝ] V := ContinuousLinearMap.proj j
  have hj : C j ≤ A := (le_max_right 0 _).trans
    (Finset.single_le_sum (fun _ _ => le_max_left 0 _) (Finset.mem_univ j))
  have he :
      (iteratedFDeriv ℝ i f p v) j = iteratedFDeriv ℝ i (fun q => f q j) p v := by
    have hh := congrArg (fun M : ContinuousMultilinearMap ℝ (fun _ : Fin i => ℝ × ℝ) V => M v)
      (L.iteratedFDeriv_comp_left (hfr.contDiffAt (hP.mem_nhds hp)) hle)
    exact hh.symm
  rw [he]
  exact ((iteratedFDeriv ℝ i (fun q => f q j) p).le_opNorm v).trans
    (mul_le_mul_of_nonneg_right ((hC j i hi p hp).trans hj) (by positivity))

private theorem boundedFullJet_comp
    {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [ProperSpace V]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    {r : ℕ} {P : Set (ℝ × ℝ)} {f : ℝ × ℝ → V} {g : V → W} (hP : IsOpen P)
    (hf : boundedFullJet r P f) (hg : ContDiff ℝ (r : WithTop ENat) g) :
    boundedFullJet r P (g ∘ f) := by
  classical
  obtain ⟨hfr, A, hA⟩ := hf
  let R := max 1 A
  have hR : 1 ≤ R := le_max_left _ _
  let D := Metric.closedBall (0 : V) R
  have hD : IsCompact D := isCompact_closedBall _ _
  have hgf : ∀ p ∈ P, f p ∈ D := by
    intro p hp
    have h := hA 0 (Nat.zero_le _) p hp
    rw [norm_iteratedFDeriv_zero] at h
    simpa only [D, Metric.mem_closedBall, dist_zero_right] using h.trans (le_max_right 1 A)
  have hEach (i : Fin (r + 1)) : ∃ C, ∀ x ∈ D, ‖iteratedFDeriv ℝ (i : ℕ) g x‖ ≤ C :=
    hD.exists_bound_of_continuousOn
      (hg.continuous_iteratedFDeriv (by exact_mod_cast Nat.le_of_lt_succ i.isLt)).continuousOn
  choose B hB using hEach
  let C := ∑ i : Fin (r + 1), max 0 (B i)
  have hC : 0 ≤ C := Finset.sum_nonneg fun _ _ => le_max_left _ _
  have hOuter (i : ℕ) (hi : i ≤ r) (x : V) (hx : x ∈ D) :
      ‖iteratedFDeriv ℝ i g x‖ ≤ C := by
    let j : Fin (r+1) := ⟨i, Nat.lt_succ_iff.mpr hi⟩
    exact ((hB j x hx).trans (le_max_right 0 _)).trans
      (Finset.single_le_sum (fun _ _ => le_max_left 0 _) (Finset.mem_univ j))
  refine ⟨hg.comp_contDiffOn hfr, (r.factorial : ℝ) * C * R^r, fun i hi p hp => ?_⟩
  have hBound := norm_iteratedFDerivWithin_comp_le (C := C) (D := R) hg.contDiffOn hfr
    (show (i : WithTop ENat) ≤ (r : WithTop ENat) by exact_mod_cast hi)
    uniqueDiffOn_univ hP.uniqueDiffOn (fun _ _ => Set.mem_univ _) hp
    (fun k hk => by simpa only [iteratedFDerivWithin_univ] using hOuter k (hk.trans hi) (f p) (hgf p hp))
    (fun k hk hki => by
      rw [iteratedFDerivWithin_of_isOpen _ hP hp]
      have hAR : A ≤ R := le_max_right (1 : ℝ) A
      refine (hA k (hki.trans hi) p hp).trans (hAR.trans ?_)
      simpa only [pow_one] using pow_le_pow_right₀ hR hk)
  rw [iteratedFDerivWithin_of_isOpen _ hP hp] at hBound
  exact hBound.trans (mul_le_mul
    (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.factorial_le hi) hC)
    (pow_le_pow_right₀ hR hi) (by positivity) (by positivity))

/-- Uniformly bounded chart and forcing jets give uniformly bounded
full derivatives of the exact unpulled source and its normal derivative.
Properness holds in particular for the physical plane. -/
theorem normalSource_bounded_full_jets [ProperSpace E]
    {B : E → Z} {Y : ℝ × ℝ → E} {F : ℝ × ℝ → Z} {D : Set (ℝ × ℝ)} {n r : ℕ}
    (hD : IsOpen D)
    (hB : ContDiff ℝ ((r + 1 + n : ℕ) : WithTop ENat) B)
    (hY : ∀ i ≤ n, boundedFullJet r D (normalJet i Y))
    (hF : boundedFullJet r D (normalJet n F)) (hFs : boundedFullJet r D (normalJet (n + 1) F)) :
    boundedFullJet r D (normalSource B n Y F) ∧
      boundedFullJet r D (normalSourceDerivative B n Y F) := by
  let J (p : ℝ × ℝ) (i : Fin n) := normalJet i Y p
  let Js (p : ℝ × ℝ) (i : Fin n) := normalJet (i + 1) Y p
  have hJ : boundedFullJet r D J := boundedFullJet_pi hD fun i => hY i i.isLt.le
  have hJs : boundedFullJet r D Js := boundedFullJet_pi hD fun i => hY (i + 1) i.isLt
  have hProfile : ContDiff ℝ ((r + 1 : ℕ) : WithTop ENat) (properPartProfile B n) :=
    properPartProfile_contDiff hB
  have hProfile' : ContDiff ℝ (r : WithTop ENat) (fderiv ℝ (properPartProfile B n)) :=
    hProfile.fderiv_right (by exact_mod_cast (le_rfl : r + 1 ≤ r + 1))
  have hrlt : (r : WithTop ENat) ≤ ((r + 1 : ℕ) : WithTop ENat) := by
    exact_mod_cast Nat.le_succ r
  have he (p : ℝ × ℝ) : normalSource B n Y F p =
      properPartProfile B n (J p) + normalJet n F p := by
    unfold normalSource
    rw [properPartVariation_eq_profile]
  have hQ : ContDiff ℝ (r : WithTop ENat)
      (fun V : (Fin n → E) × (Fin n → E) => fderiv ℝ (properPartProfile B n) V.1 V.2) :=
    (hProfile'.comp contDiff_fst).clm_apply contDiff_snd
  refine ⟨?_, boundedFullJet_add hD (boundedFullJet_comp hD (boundedFullJet_prod hD hJ hJs) hQ) hFs⟩
  have h := boundedFullJet_add hD (boundedFullJet_comp hD hJ (hProfile.of_le hrlt)) hF
  rw [show normalSource B n Y F = fun i => properPartProfile B n (J i) + normalJet n F i from
    funext he]
  exact h


@[simp] theorem normalJet_zero (Y : ℝ × ℝ → E) : normalJet 0 Y = Y := by
  funext p
  simp [normalJet, iteratedDeriv_zero]

/-- Continuous normal jets on an open chart imply the corresponding
actual one-variable smoothness along each open normal slice. -/
theorem normal_slice_contDiffOn
    {Y : ℝ × ℝ → E} {P : Set (ℝ × ℝ)} {t : ℝ} {n m : ℕ}
    (hP : IsOpen P)
    (hY : ∀ i ≤ n, ContDiffOn ℝ 1 (normalJet (m + i) Y) P) :
    ContDiffOn ℝ (n : WithTop ENat) (fun b => normalJet m Y (b,t))
      ((fun b : ℝ => (b,t)) ⁻¹' P) := by
  let J := (fun b : ℝ => (b,t)) ⁻¹' P
  have hJ : IsOpen J := hP.preimage (continuous_id.prodMk continuous_const)
  induction n generalizing m with
  | zero =>
    have hEmbed : ContDiff ℝ 0 (fun b : ℝ => (b,t)) := contDiff_id.prodMk contDiff_const
    have hM : ContDiffOn ℝ 0 (normalJet m Y) P := by
      simpa using (hY 0 le_rfl).of_le (show (0 : WithTop ENat) ≤ 1 by norm_num)
    exact hM.comp hEmbed.contDiffOn (fun _ hb => hb)
  | succ n ih =>
    have hM : ContDiffOn ℝ 1 (normalJet m Y) P := by
      simpa using hY 0 (Nat.zero_le _)
    have hShift :
        ∀ i ≤ n, ContDiffOn ℝ 1 (normalJet (m+1+i) Y) P := by
      intro i hi
      have he : m + 1 + i = m + (i+1) := by omega
      rw [he]
      exact hY (i+1) (Nat.succ_le_succ hi)
    have hD (b : ℝ) (hb : b ∈ J) :
        HasDerivAt (fun a => normalJet m Y (a,t)) (normalJet (m+1) Y (b,t)) b :=
      normalJet_hasDerivAt hP hM hb
    rw [Nat.cast_succ, contDiffOn_succ_iff_deriv_of_isOpen hJ]
    exact ⟨fun b hb => (hD b hb).differentiableAt.differentiableWithinAt, by simp,
      (ih hShift).congr fun b hb => (hD b hb).deriv⟩

/-- The exact highest normal derivative on the local chart is the
linearized physical field plus the proper-part source. -/
theorem normalJet_nonlinear_eq
    {B : E → Z} {Y : ℝ × ℝ → E} {F : ℝ × ℝ → Z} {P : Set (ℝ × ℝ)} {j : ℕ}
    (hP : IsOpen P) (hj : 0 < j) (hB : ContDiff ℝ (j : WithTop ENat) B)
    (hY : ∀ i ≤ j, ContDiffOn ℝ 1 (normalJet i Y) P)
    (hF : ∀ i ≤ j, ContDiffOn ℝ 1 (normalJet i F) P) {p : ℝ × ℝ} (hp : p ∈ P) :
    normalJet j (B ∘ Y + F) p =
      fderiv ℝ B (Y p) (normalJet j Y p) + normalSource B j Y F p := by
  let J := (fun b : ℝ => (b,p.2)) ⁻¹' P
  have hJ : IsOpen J := hP.preimage (continuous_id.prodMk continuous_const)
  have hp' : J ∈ 𝓝 p.1 := hJ.mem_nhds hp
  have hYs : ContDiffOn ℝ (j : WithTop ENat) (fun b => Y (b,p.2)) J := by
    simpa only [normalJet_zero] using normal_slice_contDiffOn (t := p.2) (m := 0)
      hP (fun i hi => by simpa using hY i hi)
  have hFs : ContDiffOn ℝ (j : WithTop ENat) (fun b => F (b,p.2)) J := by
    simpa only [normalJet_zero] using normal_slice_contDiffOn (t := p.2) (m := 0)
      hP (fun i hi => by simpa using hF i hi)
  have h := nonlinear_normal_derivative_with_forcing (E := E) (Z := Z) hj
    (B := B) (contDiff_iff_contDiffAt.mp hB (Y p))
    (hYs.contDiffAt hp') (hFs.contDiffAt hp')
  exact h

private theorem boundedFullJet_congr
    {r : ℕ} {P : Set (ℝ × ℝ)} {f g : ℝ × ℝ → Z} (hP : IsOpen P)
    (hf : boundedFullJet r P f) (he : EqOn g f P) :
    boundedFullJet r P g := by
  obtain ⟨hfr, C, hC⟩ := hf
  refine ⟨hfr.congr he, C, fun i hi p hp => ?_⟩
  have h : g =ᶠ[𝓝 p] f := by
    filter_upwards [hP.mem_nhds hp] with q hq
    exact he hq
  rw [(h.iteratedFDeriv ℝ i).eq_of_nhds]
  exact hC i hi p hp

/-- Known bounded full normal chart jets control the corresponding
bounded full normal jets of the physical transport source. -/
theorem nonlinear_chart_bounded_normal_jets [ProperSpace E]
    {B : E → Z} {Y : ℝ × ℝ → E} {F : ℝ × ℝ → Z} {D : Set (ℝ × ℝ)} {n r : ℕ}
    (hD : IsOpen D) (hr : 1 ≤ r)
    (hB : ContDiff ℝ ((r + 1 + n : ℕ) : WithTop ENat) B)
    (hY : ∀ i ≤ n, boundedFullJet r D (normalJet i Y))
    (hF : ∀ i ≤ n + 1, boundedFullJet r D (normalJet i F)) :
    ∀ i ≤ n, boundedFullJet r D (normalJet i (B ∘ Y + F)) := by
  have hY0 : boundedFullJet r D Y := by simpa using hY 0 (Nat.zero_le _)
  have hBr : ContDiff ℝ (r : WithTop ENat) B := hB.of_le (by exact_mod_cast (show r ≤ r + 1 + n by omega))
  intro j hj
  rcases Nat.eq_zero_or_pos j with rfl | hjpos
  · simpa using boundedFullJet_add hD (boundedFullJet_comp hD hY0 hBr) (hF 0 (Nat.zero_le _))
  · have hBj : ContDiff ℝ ((r + 1 + j : ℕ) : WithTop ENat) B :=
      hB.of_le (by exact_mod_cast Nat.add_le_add_left hj (r+1))
    obtain ⟨hG, _⟩ := normalSource_bounded_full_jets hD hBj
      (fun i hi => hY i (hi.trans hj)) (hF j (hj.trans (Nat.le_succ _)))
      (hF (j+1) (Nat.succ_le_succ hj))
    have hB' : ContDiff ℝ (r : WithTop ENat) (fderiv ℝ B) :=
      hB.fderiv_right (by exact_mod_cast (show r + 1 ≤ r + 1 + n by omega))
    have hL : ContDiff ℝ (r : WithTop ENat) (fun v : E × E => fderiv ℝ B v.1 v.2) :=
      (hB'.comp contDiff_fst).clm_apply contDiff_snd
    have hTop := boundedFullJet_comp hD (boundedFullJet_prod hD hY0 (hY j hj)) hL
    apply boundedFullJet_congr hD (boundedFullJet_add hD hTop hG)
    intro p hp
    have hle : (1 : WithTop ENat) ≤ (r : WithTop ENat) := by exact_mod_cast hr
    exact normalJet_nonlinear_eq hD hjpos
      (hB.of_le (by exact_mod_cast (show j ≤ r + 1 + n by omega)))
      (fun i hi => ((hY i (hi.trans hj)).1).of_le hle)
      (fun i hi => ((hF i (hi.trans (hj.trans (Nat.le_succ _)))).1).of_le hle) hp

end EulerNonexistence.FullRegularityBootstrap
