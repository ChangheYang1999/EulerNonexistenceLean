import SmoothActualVectorFlow
import ActualBackwardChart

/-! Exact finite-order variational equations of the actual autonomous vector flow. -/

open Set Filter Function MeasureTheory
open scoped ContDiff Topology Interval NNReal

namespace EulerNonexistence.ActualVectorFlowJets

open SmoothActualVectorFlow SmoothPathSuperposition

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]

/-- The genuine spatial derivative of a fixed-time map, evaluated in an
arbitrary tuple of directions. -/
noncomputable def flowJet (n : ℕ) (Φ : X → ℝ → X) (u : ℝ) (p : X) (v : Fin n → X) : X :=
  iteratedFDeriv ℝ n (fun x => Φ x u) p v

omit [CompleteSpace X] in
private theorem evaluate_jet {U : ℝ} (hU : 0 ≤ U) {A : X → Paths X U} {p : X} {n : ℕ}
    (hA : ContDiffAt ℝ (n : ℕ) A p) (v : Fin n → X) (t : ℝ) :
    iteratedFDeriv ℝ n (fun q => extendPath hU (A q) t) p v =
      extendPath hU (iteratedFDeriv ℝ n A p v) t := by
  let L := ContinuousMap.evalCLM (R := ℝ) (M := X) (projIcc 0 U hU t)
  have he := L.iteratedFDeriv_comp_left hA le_rfl
  exact congrArg (fun J : X [×n]→L[ℝ] X => J v) he

/-- The actual vector trajectory satisfies the integrated equation in the
entire continuous-path norm. Applying finite spatial derivatives there
and the time FTC gives the exact commuted equation. -/
theorem vector_flow_jets_on_window
    {g : X → X} {Φ : X → ℝ → X} {K : ℝ≥0} {U : ℝ} {n : ℕ}
    (hU : 0 ≤ U) (hn : 1 ≤ n) (hg : ContDiff ℝ (n : ℕ) g) (hLip : LipschitzWith K g)
    (h₀ : ∀ x, Φ x 0 = x) (hD : ∀ x u, HasDerivAt (Φ x) (g (Φ x u)) u) :
    (∀ u ∈ Icc 0 U, ContDiff ℝ (n : ℕ) (fun x => Φ x u)) ∧
    ∀ i ≤ n, ∀ p (v : Fin i → X),
      ContinuousOn (fun u => flowJet i Φ u p v) (Icc 0 U) ∧
      ∀ u ∈ Icc 0 U, HasDerivWithinAt (fun t => flowJet i Φ t p v)
        (iteratedFDeriv ℝ i (fun x => g (Φ x u)) p v) (Icc 0 U) u := by
  obtain ⟨A,hA,hAeq⟩ := actual_flow_path_contDiff hU hn hg hLip h₀ hD
  let G : C(X,X) := ⟨g,hg.continuous⟩
  let C : X →L[ℝ] Paths X U := ContinuousLinearMap.const ℝ (Icc (0 : ℝ) U)
  let P (x : X) : Paths X U := G.comp (A x)
  let J := integratePath (R := X) hU
  have hP : ContDiff ℝ (n : ℕ) P := (contDiff_postcomp hg).comp hA
  have hAll : A = (fun x => C x) + J ∘ P := by
    funext x
    apply ContinuousMap.ext
    intro t
    change A x t = x + J (P x) t
    rw [hAeq x t,show J (P x) t = _ from integratePath_apply hU _ t]
    have hI : (∫ v in 0..(t : ℝ), extendPath hU (P x) v) = ∫ v in 0..(t : ℝ), g (Φ x v) := by
      apply intervalIntegral.integral_congr
      intro v hv
      rw [uIcc_of_le t.2.1] at hv
      have hvU : v ∈ Icc 0 U := ⟨hv.1,hv.2.trans t.2.2⟩
      change g (A x (projIcc 0 U hU v)) = g (Φ x v)
      rw [projIcc_of_mem hU hvU,hAeq]
    rw [hI,intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun v _ => hD x v) ((hg.continuous.comp
        (continuous_iff_continuousAt.mpr fun v => (hD x v).continuousAt)).intervalIntegrable 0 t),h₀]
    abel
  have hValue (t : ℝ) (ht : t ∈ Icc 0 U) : (fun x => extendPath hU (A x) t) = (fun x => Φ x t) := by
    funext x
    unfold extendPath
    rw [projIcc_of_mem hU ht,hAeq]
  have hSource (t : ℝ) (ht : t ∈ Icc 0 U) :
      (fun x => extendPath hU (P x) t) = (fun x => g (Φ x t)) := by
    funext x
    change g (extendPath hU (A x) t) = g (Φ x t)
    rw [congrFun (hValue t ht) x]
  refine ⟨?_,?_⟩
  · intro u hu
    rw [← hValue u hu]
    exact (ContinuousMap.evalCLM (R := ℝ) (M := X) (projIcc 0 U hU u)).contDiff.comp hA
  · intro i hi p v
    have hiN : (i : WithTop ENat) ≤ n := by exact_mod_cast hi
    have hAi := (hA.of_le hiN).contDiffAt (x := p)
    have hPi := (hP.of_le hiN).contDiffAt (x := p)
    let W := iteratedFDeriv ℝ i A p v
    let Z := iteratedFDeriv ℝ i P p v
    have hWhat (t : ℝ) (ht : t ∈ Icc 0 U) : flowJet i Φ t p v = extendPath hU W t := by
      unfold flowJet
      rw [← hValue t ht,evaluate_jet hU hAi]
    have hZhat (t : ℝ) (ht : t ∈ Icc 0 U) :
        iteratedFDeriv ℝ i (fun x => g (Φ x t)) p v = extendPath hU Z t := by
      rw [← hSource t ht,evaluate_jet hU hPi]
    have hEq := congrArg (fun f : X → Paths X U => iteratedFDeriv ℝ i f p v) hAll
    change iteratedFDeriv ℝ i A p v = iteratedFDeriv ℝ i ((C : X → Paths X U) + J ∘ P) p v at hEq
    rw [iteratedFDeriv_add_apply C.contDiff.contDiffAt
      (J.contDiff.contDiffAt.comp p hPi), J.iteratedFDeriv_comp_left hPi le_rfl] at hEq
    let W₀ := iteratedFDeriv ℝ i (C : X → Paths X U) p v
    have hW : W = W₀ + J Z := hEq
    have hE (t : ℝ) (ht : t ∈ Icc 0 U) : flowJet i Φ t p v =
        iteratedFDeriv ℝ i (id : X → X) p v + ∫ s in 0..t, extendPath hU Z s := by
      rw [hWhat t ht,hW]
      change extendPath hU W₀ t + extendPath hU (J Z) t = _
      have hI : (fun x => extendPath hU (C x) t) = (id : X → X) := rfl
      have hC := evaluate_jet hU (p := p) C.contDiff.contDiffAt v t
      rw [hI] at hC
      rw [← hC]
      unfold extendPath
      rw [projIcc_of_mem hU ht,show J Z ⟨t,ht⟩ = _ from integratePath_apply hU Z ⟨t,ht⟩]
      rfl
    refine ⟨(continuous_extendPath hU W).continuousOn.congr (fun u hu => hWhat u hu),?_⟩
    intro u hu
    rw [hZhat u hu]
    exact (((continuous_extendPath hU Z).integral_hasStrictDerivAt 0 u).hasDerivAt.const_add
      (iteratedFDeriv ℝ i (id : X → X) p v)).hasDerivWithinAt.congr_of_mem hE hu

/-- The commuted variational equation holds along all positive times,
with the exact initial jets and time continuity on the full half-line. -/
theorem actual_vector_flow_variations
    {g : X → X} {Φ : X → ℝ → X} {K : ℝ≥0} {n : ℕ}
    (hn : 1 ≤ n) (hg : ContDiff ℝ (n : ℕ) g) (hLip : LipschitzWith K g)
    (h₀ : ∀ x, Φ x 0 = x) (hD : ∀ x u, HasDerivAt (Φ x) (g (Φ x u)) u) :
    (∀ u ≥ 0, ContDiff ℝ (n : ℕ) (fun x => Φ x u)) ∧
    ∀ i ≤ n, ∀ p (v : Fin i → X),
      flowJet i Φ 0 p v = iteratedFDeriv ℝ i (id : X → X) p v ∧
      ContinuousOn (fun u => flowJet i Φ u p v) (Ici 0) ∧
      ∀ u > 0, HasDerivAt (fun t => flowJet i Φ t p v)
        (iteratedFDeriv ℝ i (fun x => g (Φ x u)) p v) u := by
  refine ⟨fun u hu => (vector_flow_jets_on_window hu hn hg hLip h₀ hD).1 u ⟨hu,le_rfl⟩,?_⟩
  intro i hi p v
  refine ⟨?_,?_,?_⟩
  · simp only [flowJet,h₀]
    rfl
  · intro u hu
    let U := u+1
    have hU : 0 ≤ U := by dsimp [U]; linarith [mem_Ici.mp hu]
    have hLt : u < U := by dsimp [U]; linarith
    have hCont := ((vector_flow_jets_on_window hU hn hg hLip h₀ hD).2 i hi p v).1 u ⟨hu,hLt.le⟩
    apply hCont.mono_of_mem_nhdsWithin
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hLt)] with t ht htu
    exact ⟨ht,htu.le⟩
  · intro u hu
    have hU : 0 ≤ u+1 := by linarith
    have hLt : u < u+1 := by linarith
    have h := ((vector_flow_jets_on_window hU hn hg hLip h₀ hD).2 i hi p v).2 u ⟨hu.le,hLt.le⟩
    exact h.hasDerivAt (Icc_mem_nhds hu hLt)

end EulerNonexistence.ActualVectorFlowJets
