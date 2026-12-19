import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Tactic

/-! Tangential differentiation of G(τ(t), h(t)b) when G is jointly analytic.
Only a fixed finite number of derivatives of the scalar weights is used. -/

open Filter Set
open scoped Topology

namespace CriticalEuler.InletJets

variable {X E : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

/-- Evaluation of the k-th derivative along a curve from its first k jets. -/
noncomputable def alongJet (G : X → E) : (k : ℕ) → (Fin (k + 1) → X) → E
  | 0, a => G (a 0)
  | k + 1, a => fderiv ℂ (alongJet G k) (fun j => a j.castSucc) (fun j => a j.succ)

private noncomputable def dropLast (k : ℕ) :
    (Fin (k + 2) → X) →L[ℂ] (Fin (k + 1) → X) :=
  ContinuousLinearMap.pi fun j : Fin (k + 1) => ContinuousLinearMap.proj j.castSucc

private noncomputable def dropFirst (k : ℕ) :
    (Fin (k + 2) → X) →L[ℂ] (Fin (k + 1) → X) :=
  ContinuousLinearMap.pi fun j : Fin (k + 1) => ContinuousLinearMap.proj j.succ

theorem analyticAt_alongJet {G : X → E} (k : ℕ) {a : Fin (k + 1) → X}
    (hG : AnalyticAt ℂ G (a 0)) : AnalyticAt ℂ (alongJet G k) a := by
  induction k with
  | zero =>
    exact hG.comp (f := ContinuousLinearMap.proj (R := ℂ) (0 : Fin 1))
      (ContinuousLinearMap.analyticAt _ _)
  | succ k ih =>
    let c := dropLast (X := X) k
    let d := dropFirst (X := X) k
    have h₀ : (c a) 0 = a 0 := by
      change a (Fin.castSucc (0 : Fin (k + 1))) = a 0
      simp
    have hA : AnalyticAt ℂ (alongJet G k) (c a) := ih (h₀ ▸ hG)
    have hg : AnalyticAt ℂ (fun z => fderiv ℂ (alongJet G k) (c z)) a :=
      hA.fderiv.comp (f := c) (c.analyticAt a)
    let eval : ((Fin (k + 1) → X) →L[ℂ] E) →L[ℂ] (Fin (k + 1) → X) →L[ℂ] E :=
      ContinuousLinearMap.id ℂ _
    have hinner := hg.prod (d.analyticAt a)
    exact (eval.analyticAt_bilinear _).comp hinner

theorem hasDerivAt_alongJet [NormedSpace ℝ X] [IsScalarTower ℝ ℂ X]
    [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E]
    {G : X → E} {q : ℕ → ℝ → X} (k : ℕ) {t : ℝ}
    (hG : AnalyticAt ℂ G (q 0 t))
    (hq : ∀ j ≤ k, HasDerivAt (q j) (q (j + 1) t) t) :
    HasDerivAt (fun s : ℝ => alongJet G k (fun j => q j s))
      (alongJet G (k + 1) (fun j => q j t)) t := by
  let b (s : ℝ) (j : Fin (k + 1)) := q j s
  let b' (j : Fin (k + 1)) := q (j + 1) t
  have hb : HasDerivAt b b' t :=
    hasDerivAt_pi.mpr (fun j => hq j (Nat.le_of_lt_succ j.isLt))
  have ha : AnalyticAt ℂ (alongJet G k) (b t) := analyticAt_alongJet k hG
  have hf := (ha.differentiableAt.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt t hb
  exact hf

/-- The real tangential jet of Y(b,t)=G(τ(t),b h(t)) is obtained by applying
the actual complex Fréchet derivatives of G to the scalar time jets. -/
noncomputable def inletJet (G : (ℂ × ℂ) → ℂ) (τ h : ℕ → ℝ → ℂ)
    (k : ℕ) (t : ℝ) (b : ℂ) : ℂ :=
  alongJet G k (fun j => (τ j t, b * h j t))

theorem inletJet_zero (G : (ℂ × ℂ) → ℂ) (τ h : ℕ → ℝ → ℂ) (t : ℝ) (b : ℂ) :
    inletJet G τ h 0 t b = G (τ 0 t, b * h 0 t) := rfl

theorem analyticAt_inletJet {G : (ℂ × ℂ) → ℂ} {τ h : ℕ → ℝ → ℂ}
    (k : ℕ) {t : ℝ} {b : ℂ} (hG : AnalyticAt ℂ G (τ 0 t, b * h 0 t)) :
    AnalyticAt ℂ (inletJet G τ h k t) b := by
  let p (w : ℂ) (j : Fin (k + 1)) : ℂ × ℂ := (τ j t, w * h j t)
  have ha : AnalyticAt ℂ (alongJet G k) (p b) := analyticAt_alongJet k hG
  have hp : AnalyticAt ℂ p b := AnalyticAt.pi (fun _ =>
    analyticAt_const.prod (analyticAt_id.mul analyticAt_const))
  exact ha.comp (f := p) hp

theorem hasDerivAt_inletJet {G : (ℂ × ℂ) → ℂ} {τ h : ℕ → ℝ → ℂ}
    (k : ℕ) {t : ℝ} {b : ℂ} (hG : AnalyticAt ℂ G (τ 0 t, b * h 0 t))
    (hτ : ∀ j ≤ k, HasDerivAt (τ j) (τ (j + 1) t) t)
    (hh : ∀ j ≤ k, HasDerivAt (h j) (h (j + 1) t) t) :
    HasDerivAt (fun s : ℝ => inletJet G τ h k s b) (inletJet G τ h (k + 1) t b) t := by
  let towerC : IsScalarTower ℝ ℂ ℂ :=
    ⟨fun x y z => by simp [Complex.real_smul, smul_eq_mul, mul_assoc]⟩
  letI : IsScalarTower ℝ ℂ ℂ := towerC
  let tower : IsScalarTower ℝ ℂ (ℂ × ℂ) :=
    ⟨fun x y p => by ext <;> exact smul_assoc x y _⟩
  exact @hasDerivAt_alongJet (ℂ × ℂ) ℂ _ _ _ _ _ _ tower _ towerC
    G (fun j s => (τ j s, b * h j s)) k t hG
    (fun j hj => (hτ j hj).prodMk ((hh j hj).const_mul b))

/-- The finite list of tangential inlet jets has a common bound on a compact
time interval times a compact complex transverse set. -/
theorem inletJet_uniform_bound {G : (ℂ × ℂ) → ℂ} {τ h : ℕ → ℝ → ℂ}
    (N : ℕ) {J : Set ℝ} {K : Set ℂ} (hJ : IsCompact J) (hK : IsCompact K)
    (hτ : ∀ j ≤ N, ContinuousOn (τ j) J) (hh : ∀ j ≤ N, ContinuousOn (h j) J)
    (hG : ∀ t ∈ J, ∀ b ∈ K, AnalyticAt ℂ G (τ 0 t, b * h 0 t)) :
    ∃ M > 0, ∀ k ≤ N, ∀ t ∈ J, ∀ b ∈ K, ‖inletJet G τ h k t b‖ ≤ M := by
  classical
  have hcont (k : ℕ) (hk : k ≤ N) :
      ContinuousOn (fun p : ℝ × ℂ => inletJet G τ h k p.1 p.2) (J ×ˢ K) := by
    let pjet (p : ℝ × ℂ) (j : Fin (k + 1)) := (τ j p.1, p.2 * h j p.1)
    have hjoint : ContinuousOn pjet (J ×ˢ K) := by
      apply continuousOn_pi.2
      intro j
      have hj : (j : ℕ) ≤ N := (Nat.le_of_lt_succ j.isLt).trans hk
      exact ((hτ j hj).comp continuous_fst.continuousOn (fun (p : ℝ × ℂ) (hp : p ∈ J ×ˢ K) => hp.1)).prodMk
        (continuous_snd.continuousOn.mul
          ((hh j hj).comp continuous_fst.continuousOn (fun (p : ℝ × ℂ) (hp : p ∈ J ×ˢ K) => hp.1)))
    intro p hp
    have ha : AnalyticAt ℂ (alongJet G k) (pjet p) := analyticAt_alongJet k (hG p.1 hp.1 p.2 hp.2)
    exact ha.continuousAt.comp_continuousWithinAt (hjoint p hp)
  have hOne (k : Fin (N + 1)) : ∃ M : ℝ, ∀ p ∈ J ×ˢ K, ‖inletJet G τ h k p.1 p.2‖ ≤ M := by
    have hc := continuous_norm.comp_continuousOn (hcont k (Nat.le_of_lt_succ k.isLt))
    obtain ⟨M, hM⟩ := (hJ.prod hK).bddAbove_image hc
    exact ⟨M, fun p hp => hM (mem_image_of_mem _ hp)⟩
  choose M hM using hOne
  let bound := 1 + ∑ k : Fin (N + 1), max 0 (M k)
  have hsum : 0 ≤ ∑ k : Fin (N + 1), max 0 (M k) :=
    Finset.sum_nonneg (fun k _ => le_max_left _ _)
  refine ⟨bound, by dsimp [bound]; linarith, ?_⟩
  intro k hk t ht b hb
  let i : Fin (N + 1) := ⟨k, Nat.lt_succ_of_le hk⟩
  have hh' : max 0 (M i) ≤ ∑ j : Fin (N + 1), max 0 (M j) :=
    Finset.single_le_sum (f := fun j : Fin (N + 1) => max 0 (M j))
      (fun j _ => le_max_left _ _) (Finset.mem_univ i)
  exact (hM i (t,b) ⟨ht,hb⟩).trans
    ((le_max_right _ _).trans (hh'.trans (by dsimp [bound]; linarith)))

end CriticalEuler.InletJets

#print axioms CriticalEuler.InletJets.analyticAt_alongJet
#print axioms CriticalEuler.InletJets.hasDerivAt_alongJet
#print axioms CriticalEuler.InletJets.analyticAt_inletJet
#print axioms CriticalEuler.InletJets.hasDerivAt_inletJet

#print axioms CriticalEuler.InletJets.inletJet_uniform_bound
