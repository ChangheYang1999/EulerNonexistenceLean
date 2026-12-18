import InletJointRegularity

/-! The actual stronger correction hypothesis on the full tapered rectangle. -/

open Filter Set Metric
open scoped Topology ContDiff

namespace CriticalEuler.TaperedInletCertification

open InletTimeCoefficients InletJointRegularity InletRepair

/-- The inlet correction has all normal derivatives in full C³ on the tapered
block and a uniform mixed factorial bound there. The regularity of the physical
flow is used solely on a neighborhood of the compact collar. -/
theorem tapered_inlet_correction_C3_factorial
    {f : ℝ → ℝ} {G : ℂ × ℂ → ℂ} {I J V S : Set ℝ} {K : Set ℂ}
    {ti r B : ℝ} (hti : 0 < ti) (hiV : ti ∈ V)
    (hI : IsOpen I) (hIJ : I ⊆ J) (hJ : IsCompact J) (hJV : J ⊆ V)
    (hCollar : Icc (ti / 3) (2 * ti / 3) ⊆ I)
    (hV : IsOpen V) (hOrd : OrdConnected V)
    (hK : IsCompact K) (hr : 0 < r) (hB : 0 ≤ B)
    (hRadius : ∀ c ∈ S, closedBall (c : ℂ) (2 * r) ⊆ K)
    (hCenter : ∀ c ∈ S, ‖(c : ℂ)‖ ≤ B)
    (hf : ContDiffOn ℝ 4 f V) (hnz : ∀ t ∈ V, f t ≠ 0)
    (hFlow : ∀ t ∈ J, ∀ b ∈ K,
      AnalyticAt ℂ G
        ((inletTime f ti t : ℝ), b * (EulerNonexistence.Inlet.inletLabelScale
          (inletTime f ti) f (f ti) t : ℝ))) :
    let τ : ℝ → ℂ := fun t => inletTime f ti t
    let h : ℝ → ℂ := fun t => EulerNonexistence.Inlet.inletLabelScale (inletTime f ti) f (f ti) t
    let a := fun t : ℝ => (inletTaper ti t - 1) * f t
    let d := deriv a
    let F := realCorrection G τ h (fun x => a x) (fun x => d x)
    (∀ c ∈ S, ∀ t ≤ 2 * ti / 3, ∀ n,
      ContDiffAt ℝ 3 (fun p : ℝ × ℝ => iteratedDeriv n (F p.2) p.1) (c,t)) ∧
    ∃ C > 0, ∀ c ∈ S, ∀ t ≤ 2 * ti / 3, ∀ n i k : ℕ, i + k ≤ 3 →
      ‖iteratedDeriv k (fun s : ℝ => iteratedDeriv (n + i) (F s) c) t‖ ≤
        C ^ (n + 1) * n.factorial := by
  intro τ h a d F
  have hZero (t : ℝ) (ht : t < ti / 3) : F t = fun _ => 0 := by
    funext b
    exact correction_zero_before_collar G τ h (inletTaper ti) f ht
      (fun s hs => (inlet_taper_smooth_and_values hti).2.1 s hs.le) b
  have hJet0 (t : ℝ) (ht : t < ti / 3) (n : ℕ) (b : ℝ) : iteratedDeriv n (F t) b = 0 := by
    rw [hZero t ht]
    cases n <;> simp
  have hSample (c : ℝ) (hc : c ∈ S) (t : ℝ) (ht : t ∈ I) :
      AnalyticAt ℂ G (τ t, (c : ℂ) * h t) :=
    hFlow t (hIJ ht) c (hRadius c hc (mem_closedBall_self (by positivity)))
  refine ⟨?_, ?_⟩
  · intro c hc t htr n
    by_cases hl : t < ti / 3
    · apply (contDiffAt_const : ContDiffAt ℝ 3 (fun _ : ℝ × ℝ => (0 : ℂ)) (c,t)).congr_of_eventuallyEq
      filter_upwards [continuous_snd.continuousAt.tendsto (Iio_mem_nhds hl)] with p hp
      exact hJet0 p.2 hp n p.1
    · have htc : t ∈ I := hCollar ⟨le_of_not_gt hl,htr⟩
      exact actual_inlet_correction_normal_contDiffAt (G := G) hV hOrd hiV hf hnz (p := (c,t))
        (hJV (hIJ htc)) (hSample c hc t htc) n
  · obtain ⟨C,hC,hBound⟩ := actual_inlet_correction_factorial hI hIJ hJ hJV hV hOrd hK
      hiV hr hB hRadius hCenter hf hnz hFlow
    refine ⟨C,hC,?_⟩
    intro c hc t ht n i k hk
    by_cases hl : t < ti / 3
    · have he : (fun s : ℝ => iteratedDeriv (n + i) (F s) c) =ᶠ[𝓝 t] (fun _ => (0 : ℂ)) := by
        filter_upwards [Iio_mem_nhds hl] with s hs
        exact hJet0 s hs (n + i) c
      rw [he.iteratedDeriv_eq]
      cases k <;> simp <;> positivity
    · exact hBound c hc t (hCollar ⟨le_of_not_gt hl,ht⟩) n i k hk

end CriticalEuler.TaperedInletCertification

#print axioms CriticalEuler.TaperedInletCertification.tapered_inlet_correction_C3_factorial
