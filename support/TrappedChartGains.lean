import CharacteristicDirectionalClosure
import EarlyChartGain
import SourceGain
import CorrectionPDEBound

/-! Assemble the actual backward and source estimates for the corrected PDE. -/

open Set MeasureTheory
open scoped ContDiff Topology ENNReal

namespace CriticalEuler.TrappedChartGains

open EllipticEnergy InteriorElliptic RectangleNorms AnalyticClosure TransverseRecurrence
open CharacteristicDirectionalClosure ChartGainAssembly CharacteristicGains EarlyChartGain
open PDEAnalyticClosure CorrectionPDEBound
open EulerNonexistence.NormalPullback (insetRectangle End)

/-- The spatial derivatives and exact flow identities used by the quantitative estimate.
The center flow and its variational estimates supply these data. -/
structure BackwardChart (b₀ left right σ₀ ε D A : ℝ)
    (P : ℝ → Plane → Plane) (J : ℝ → Plane → End) (L : ℝ → ℝ → ℝ) : Prop where
  positiveInset : 0 < σ₀
  positiveRate : 0 ≤ ε ∧ ε < 3 / 4 ∧ 0 ≤ D ∧ ε ≤ D ∧ 1 ≤ A
  nonempty : (Icc (-b₀,left) (b₀,right) : Set Plane).Nonempty
  mapsClosed : ∀ u > 0, MapsTo (P u) (Icc (-b₀,left) (b₀,right)) (Icc (-b₀,left) (b₀,right))
  injective : ∀ σ ∈ Ioc 0 σ₀, ∀ u > 0, InjOn (P u) (insetRectangle b₀ left right σ)
  derivative : ∀ σ ∈ Ioc 0 σ₀, ∀ u > 0, ∀ p ∈ insetRectangle b₀ left right σ,
    HasFDerivWithinAt (P u) (J u p) (insetRectangle b₀ left right σ) p
  determinant : ∀ σ ∈ Ioc 0 σ₀, ∀ u > 0, ∀ p ∈ insetRectangle b₀ left right σ,
    (J u p).det = Real.exp (-(3 * u / 2))
  mapsInset : ∀ σ ∈ Ioc 0 σ₀, ∀ u > 0, MapsTo (P u) (insetRectangle b₀ left right σ)
    (insetRectangle b₀ left right (σ * Real.exp (-ε * u)))
  smooth : ∀ u > 0, ContDiff ℝ 3 (L u) ∧ ContDiff ℝ 3 (P u)
  contraction : ∀ u > 0, ∀ p ∈ Icc (-b₀,left) (b₀,right), L u p.2 ≤ -(3 / 2 - ε) * u
  logarithmJet : ∀ u > 0, ∀ p ∈ Icc (-b₀,left) (b₀,right), ∀ i, 1 ≤ i → i ≤ 3 →
    ‖iteratedDeriv i (L u) p.2‖ ≤ A * u * Real.exp ((i : ℝ) * ε * u)
  chartJet : ∀ u > 0, ∀ p ∈ Icc (-b₀,left) (b₀,right), ∀ i, 1 ≤ i → i ≤ 3 →
    ‖iteratedFDeriv ℝ i (P u) p‖ ≤ A ^ i * Real.exp ((i : ℝ) * D * u)

private theorem M_swap (l r : Plane) (σ₀ : ℝ) (U V : Scalar) (n : ℕ) :
    M l r σ₀ V U n = M l r σ₀ U V n := by
  unfold M
  simp_rw [H3_swap _ _ (normalJet _ n V) (normalJet _ n U)]

/-- All positive orders of the actual chart factors gain 1/n. Large orders follow
from the differentiated integral and low orders from the exact zero case of Mₙ. -/
theorem factor_gain_from_trapped_characteristics
    {b₀ left right σ₀ ε D A : ℝ} {P : ℝ → Plane → Plane} {J : ℝ → Plane → End}
    {L : ℝ → ℝ → ℝ} {Y : Plane → Plane} {u v f g : Scalar}
    (chart : BackwardChart b₀ left right σ₀ ε D A P J L)
    (hY : ∀ j n, ClassicalH3 (-b₀,left) (b₀,right) (rawNormal n (chartComponent Y j)))
    (hu : ∀ n, ClassicalH3 (-b₀,left) (b₀,right) (rawNormal n (scalarAdd u f)))
    (hv : ∀ n, ClassicalH3 (-b₀,left) (b₀,right) (rawNormal n (scalarAdd v g)))
    (hFactors : ∀ G n, ClassicalH2 (-b₀,left) (b₀,right) (rawNormal n (chartFactor Y G)))
    (hId : ∀ σ ∈ Ioc 0 σ₀, ∀ (j : Bool) n, 1 ≤ n →
      EqOn (rawNormal n (chartComponent Y j))
        (fun p => ∫ t in Ioi (0 : ℝ), Real.exp (L t p.2) ^ n *
          rawNormal n (if j then scalarAdd v g else scalarAdd u f) (P t p))
        (insetRectangle b₀ left right σ))
    (hCont : ∀ (j : Bool) n, 1 ≤ n → ∀ i ≤ 3,
      Continuous (fun q : (Ioi (0 : ℝ)) × (Icc (-b₀,left) (b₀,right) : Set Plane) =>
        iteratedFDeriv ℝ i (fun p => Real.exp (L q.1 p.2) ^ n *
          rawNormal n (if j then scalarAdd v g else scalarAdd u f) (P q.1 p)) q.2)) :
    ∃ G : ℝ, 0 ≤ G ∧ ∀ σ ∈ Ioc 0 σ₀, ∀ F n, 1 ≤ n →
      H2 (lowerInset (-b₀,left) σ) (upperInset (b₀,right) σ) (normalJet σ n (chartFactor Y F)) ≤
        G * (M (-b₀,left) (b₀,right) σ₀ (scalarAdd u f) (scalarAdd v g) n / (n : ℝ)) := by
  obtain ⟨hε₀,hε,hD,hεD,hA⟩ := chart.positiveRate
  obtain ⟨C,hC,N,hGain⟩ := directional_gain_from_characteristic ε D A hε₀ hε hD hεD hA
  let U := scalarAdd u f
  let V := scalarAdd v g
  have hDir (σ : ℝ) (hσ : σ ∈ Ioc 0 σ₀) (j : Bool) (n : ℕ) (hn : N ≤ n) (hn₁ : 1 ≤ n)
      (m : ℕ) (hm : m ≤ 3) (kn : Fin m → Plane) (hk : ∀ i, ‖kn i‖ ≤ 1) :
      let F := fun p => iteratedFDeriv ℝ m (normalJet σ n (chartComponent Y j)) p kn
      let μ := volume.restrict (insetRectangle b₀ left right σ)
      MemLp F 2 μ ∧ eLpNorm F 2 μ ≤ ENNReal.ofReal
        (C * (M (-b₀,left) (b₀,right) σ₀ U V n / (n : ℝ))) := by
    let W := if j then V else U
    let Z := if j then U else V
    have hW : ClassicalH3 (-b₀,left) (b₀,right) (rawNormal n W) := by
      cases j <;> first | exact hu n | exact hv n
    have hZ : ClassicalH3 (-b₀,left) (b₀,right) (rawNormal n Z) := by
      cases j <;> first | exact hv n | exact hu n
    have hM : M (-b₀,left) (b₀,right) σ₀ W Z n = M (-b₀,left) (b₀,right) σ₀ U V n := by
      cases j <;> simp [W, Z, M_swap]
    have hh := hGain n hn hσ P J L W Z (rawNormal n (chartComponent Y j))
      chart.nonempty hW hZ chart.mapsClosed (chart.injective σ hσ) (chart.derivative σ hσ)
      (chart.determinant σ hσ)
      (chart.mapsInset σ hσ) chart.smooth chart.contraction chart.logarithmJet chart.chartJet
      (hId σ hσ j n hn₁) (hCont j n hn₁) m hm kn hk
    simp only [weighted_eq, hM] at hh ⊢
    exact hh
  have hTail := chart_factor_gain_from_actual_directions hC.le hY hu hv hDir
  apply complete_chart_factor_gain chart.positiveInset (by positivity : 0 ≤ 7 * C) hu hv hFactors hTail
  intro n hn _ hz
  exact chart_factor_zero_of_characteristic (β := fun t p => Real.exp (L t p.2)) hε₀
    hY (hu n) (hv n) chart.mapsInset (fun σ hσ j => hId σ hσ j n hn) hz

end CriticalEuler.TrappedChartGains

#print axioms CriticalEuler.TrappedChartGains.factor_gain_from_trapped_characteristics
