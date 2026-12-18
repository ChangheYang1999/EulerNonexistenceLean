import InletWallFlattening
import Geometry

/-! Continue a stationary interval through the actual inlet wall from an analytic comparison. -/

open Filter Function Metric Set
open scoped Topology ContDiff

namespace CriticalEuler.InletWallContinuation

open Flow InletAnalyticWall InletWallFlattening Geometry

noncomputable section

private theorem stationary_ray_from_comparison
    {W C : Plane → Plane}
    (hW : ContDiffAt ℝ ∞ W (0,0)) (hC : AnalyticAt ℝ C (0,0))
    (hW₀ : W (0,0) = 0) (hWD : fderiv ℝ W (0,0) zBasis ≠ 0)
    (hAgree : W =ᶠ[𝓝[positiveFirst] ((0,0) : Plane)] C)
    (hAcc : ∀ ε > 0, ∃ p : Plane, p ≠ (0,0) ∧ dist p (0,0) < ε ∧ W p = 0) :
    ∃ v : ℝ → ℝ, v 0 = 0 ∧ AnalyticAt ℝ v 0 ∧
      ∀ᶠ x in 𝓝[>] (0 : ℝ), W (x,v x) = 0 := by
  let d := fderiv ℝ W ((0,0) : Plane) zBasis
  obtain ⟨E,hE⟩ : ∃ E : Plane ≃L[ℝ] Plane, (E d).1 ≠ 0 := by
    by_cases h₁ : d.1 = 0
    · refine ⟨wallSwap,?_⟩
      intro h₂
      exact hWD (Prod.ext h₁ h₂)
    · exact ⟨ContinuousLinearEquiv.refl ℝ Plane,h₁⟩
  let L : Plane →L[ℝ] ℝ := (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (E : Flow.End)
  have hU : ContDiffAt ℝ ∞ (E ∘ W) (0,0) := E.contDiff.contDiffAt.comp _ hW
  have hV : AnalyticAt ℝ (E ∘ C) (0,0) := ((E : Flow.End).analyticAt (C (0,0))).comp hC
  have hU₀ : (E ∘ W) (0,0) = 0 := by simp [hW₀]
  have hIntro : fderiv ℝ (fun p => ((E ∘ W) p).1) (0,0) zBasis = (E d).1 := by
    have hd := L.hasFDerivAt.comp (0,0) (hW.differentiableAt (by simp)).hasFDerivAt
    change fderiv ℝ (L ∘ W) (0,0) zBasis = _
    rw [hd.fderiv]
    rfl
  have hSmoothZeroes (ε : ℝ) (hε : 0 < ε) :
      ∃ p : Plane, p ≠ (0,0) ∧ dist p (0,0) < ε ∧ (E ∘ W) p = 0 := by
    obtain ⟨p,hp,hd,hw⟩ := hAcc ε hε
    exact ⟨p,hp,hd,by simp [hw]⟩
  obtain ⟨v,hv, hvA, hvZ⟩ := analytic_stationary_half_arc_in_flattened_wall
    hU hV hU₀ (hIntro ▸ hE) (hAgree.mono (fun p h => congrArg E h)) hSmoothZeroes
  refine ⟨v,hv,hvA, hvZ.mono (fun x hx => ?_)⟩
  apply E.injective
  simpa only [map_zero] using hx

private theorem stationary_interval_from_ray {f t : ℝ → ℝ}
    (ht₀ : t 0 = 0) (ht : ContDiffAt ℝ 1 t 0)
    (hPos : ∀ᶠ x in 𝓝[>] (0 : ℝ), 0 < t x ∧ f (t x) = 0) :
    ∃ r > 0, ∀ y ∈ Ioo 0 r, f y = 0 := by
  have hC : ∀ᶠ x in 𝓝[>] (0 : ℝ), ContDiffAt ℝ 1 t x :=
    (ht.eventually (by norm_num)).filter_mono nhdsWithin_le_nhds
  obtain ⟨d,hd,hD⟩ := Metric.mem_nhdsWithin_iff.mp (hPos.and hC)
  let x₀ := d/2
  have hx₀ : 0 < x₀ := by dsimp [x₀]; positivity
  have hDData (x : ℝ) (hx : x ∈ Ioc 0 x₀) :
      (0 < t x ∧ f (t x) = 0) ∧ ContDiffAt ℝ 1 t x := by
    apply hD
    refine ⟨?_,hx.1⟩
    change dist x 0 < d
    rw [Real.dist_eq,sub_zero,abs_of_pos hx.1]
    exact hx.2.trans_lt (by dsimp [x₀]; linarith)
  have htC : ContinuousOn t (Icc 0 x₀) := by
    intro x hx
    rcases eq_or_lt_of_le hx.1 with hx0 | hxP
    · rw [← hx0]
      exact ht.continuousAt.continuousWithinAt
    · exact (hDData x ⟨hxP,hx.2⟩).2.continuousAt.continuousWithinAt
  have hImage := intermediate_value_Icc hx₀.le htC
  rw [ht₀] at hImage
  refine ⟨t x₀,(hDData x₀ ⟨hx₀,le_rfl⟩).1.1,?_⟩
  intro y hy
  obtain ⟨x,hx,hxy⟩ := hImage ⟨hy.1.le,hy.2.le⟩
  have hxP : 0 < x := by
    rcases eq_or_lt_of_le hx.1 with hx0 | hlt
    · rw [← hx0,ht₀] at hxy
      exact (hy.1.ne' hxy.symm).elim
    · exact hlt
  simpa only [hxy] using (hDData x ⟨hxP,hx.2⟩).1.2

/-- An analytic comparison drift on the open vacuum side of the invariant
physical wall forces the actual center speed to vanish on a positive interval.
The analytic Dirichlet boundary theorem enters through precisely the analytic
comparison germ and its one-sided equality to the physical drift. -/
theorem stationary_interval_across_analytic_chart_wall
    {Y B C : Plane → Plane} {f : ℝ → ℝ}
    (hY : ContDiffAt ℝ 2 Y (0,0)) (hB : ContDiffAt ℝ ∞ B (Y (0,0)))
    (hDet : ∀ᶠ p in 𝓝 ((0,0) : Plane), (fderiv ℝ Y p).det = 1)
    (hT : ∀ᶠ p in 𝓝 ((0,0) : Plane),
      fderiv ℝ Y p ((3/2-deriv f p.2)*p.1,f p.2) = B (Y p))
    (hf₀ : f 0 = 0) (hDf₀ : deriv f 0 = 0)
    (hAcc : HasAccumulatingZeros f 0) (hWall : AnalyticAt ℝ (fun y => Y (y,0)) 0)
    (hC : AnalyticAt ℝ C (Y (0,0)))
    (hEq : ∀ᶠ p in 𝓝[positiveSecond] ((0,0) : Plane), B (Y p) = C (Y p)) :
    ∃ r > 0, ∀ t ∈ Ioo 0 r, f t = 0 := by
  let p₀ : Plane := (0,0)
  obtain ⟨X,H,hXA,hX₀,hXwall,hH,hH₀,hHD,hRight,hSide⟩ :=
    analytic_wall_flattening_for_actual_chart hY hDet.self_of_nhds hWall
  let W := B ∘ X
  let C₁ := C ∘ X
  have hW : ContDiffAt ℝ ∞ W p₀ := (hX₀.symm ▸ hB).comp _ hXA.contDiffAt
  have hC₁ : AnalyticAt ℝ C₁ p₀ := (hX₀.symm ▸ hC).comp hXA
  have hW₀ : W p₀ = 0 := by
    change B (X p₀) = 0
    rw [show X p₀ = Y p₀ from hX₀]
    have h := hT.self_of_nhds
    have hZ : ((0,0) : Plane) = 0 := rfl
    simpa only [p₀,hf₀,mul_zero,hZ,map_zero] using h.symm
  let γ : ℝ → Plane := fun b => Y (b,0)
  have hΓT : Tendsto (fun b : ℝ => (b,(0 : ℝ))) (𝓝 0) (𝓝 p₀) :=
    (continuous_id.prodMk continuous_const).continuousAt
  obtain ⟨hΓA,hΓD,hInv⟩ := inlet_analytic_fiber_is_invariant hY hDet.self_of_nhds
    hf₀ hDf₀ (hΓT.eventually hT) hWall
  have hWD : fderiv ℝ W p₀ zBasis ≠ 0 := by
    have hLine : HasDerivAt (fun b : ℝ => ((0 : ℝ),b)) zBasis 0 :=
      (hasFDerivAt_prodMk_right (𝕜 := ℝ) (0 : ℝ) (0 : ℝ)).hasDerivAt
    have hActual : HasDerivAt (fun b => W (0,b)) (fderiv ℝ W p₀ zBasis) 0 :=
      (hW.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt 0 hLine
    have hVelocity : HasDerivAt (fun b => ((3/2 : ℝ)*b) • deriv γ b)
        ((3/2 : ℝ) • deriv γ 0) 0 := by
      have h := ((hasDerivAt_id (0 : ℝ)).const_mul (3/2 : ℝ)).smul
        (hΓA.deriv.differentiableAt.hasDerivAt)
      simpa only [id_eq,mul_one,mul_zero,zero_smul,zero_add,add_zero] using h
    have hVEq : (fun b => W (0,b)) =ᶠ[𝓝 (0 : ℝ)]
        (fun b => ((3/2 : ℝ)*b) • deriv γ b) :=
      hInv.mono (fun b hb => by simpa only [W,Function.comp_apply,hXwall] using hb)
    rw [hActual.unique (hVelocity.congr_of_eventuallyEq hVEq)]
    exact smul_ne_zero (by norm_num) hΓD
  have hCW : W =ᶠ[𝓝[positiveFirst] p₀] C₁ := by
    filter_upwards [hRight.filter_mono (nhdsWithin_le_nhds : 𝓝[positiveFirst] p₀ ≤ 𝓝 p₀),
      hSide.eventually hEq] with x hx hEqx
    exact (congrArg B hx).symm.trans (hEqx.trans (congrArg C hx))
  have hAccW (ε : ℝ) (hε : 0 < ε) :
      ∃ x : Plane, x ≠ p₀ ∧ dist x p₀ < ε ∧ W x = 0 := by
    let R := hH.localInverse hHD (by norm_num : (2 : WithTop ℕ∞) ≠ 0)
    have hH₀' : H p₀ = p₀ := hH₀
    have hR₀ : R p₀ = p₀ := by
      have hInit : R (H p₀) = p₀ := hH.localInverse_apply_image hHD (by norm_num)
      exact (congrArg R hH₀'.symm).trans hInit
    have hR' : ContDiffAt ℝ 2 R (H p₀) := hH.to_localInverse hHD (by norm_num)
    have hR : ContDiffAt ℝ 2 R p₀ := hH₀' ▸ hR'
    have hRinv' : (H ∘ R) =ᶠ[𝓝 (H p₀)] id :=
      (hH.hasStrictFDerivAt' hHD (by norm_num : (2 : WithTop ℕ∞) ≠ 0)).eventually_right_inverse
    have hRinv : (H ∘ R) =ᶠ[𝓝 p₀] id := hH₀' ▸ hRinv' 
    let Z : ℝ → Plane := fun t => (0,t)
    let g : ℝ → Plane := R ∘ Z
    have hZ : Tendsto Z (𝓝 0) (𝓝 p₀) := (continuous_const.prodMk continuous_id).continuousAt
    have hg : Tendsto g (𝓝 0) (𝓝 p₀) := by
      have hRT : Tendsto R (𝓝 p₀) (𝓝 (R p₀)) := hR.continuousAt
      rw [hR₀] at hRT
      exact hRT.comp hZ
    have hNear : ∀ᶠ t in 𝓝 0, dist (g t) p₀ < ε ∧ H (g t) = Z t ∧
        Y (H (g t)) = X (g t) ∧
        fderiv ℝ Y (Z t) ((3/2-deriv f t)*0,f t) = B (Y (Z t)) := by
      filter_upwards [hg.eventually (ball_mem_nhds p₀ hε),hZ.eventually hRinv,
        hg.eventually hRight,hZ.eventually hT] with t ht hAfter hp hEq'
      exact ⟨ht,hAfter,hp,hEq'⟩
    obtain ⟨δ,hδ,hBall⟩ := Metric.mem_nhds_iff.mp hNear
    obtain ⟨t,ht,hD,htZero⟩ := hAcc δ hδ
    obtain ⟨hx,hAfter,hYX,hTransport⟩ := hBall (by
      simpa only [Metric.mem_ball] using hD)
    refine ⟨g t,?_,hx,?_⟩
    · intro he
      rw [he,hH₀] at hAfter
      exact ht (congrArg Prod.snd hAfter).symm
    · change B (X (g t)) = 0
      rw [← hYX,hAfter,← hTransport,htZero,mul_zero]
      exact map_zero _
  obtain ⟨v,hv₀,hvA,hvZero⟩ := stationary_ray_from_comparison hW hC₁ hW₀ hWD hCW hAccW
  let P : ℝ → Plane := fun x => (x,v x)
  have hP : ContDiffAt ℝ 2 P 0 := contDiffAt_id.prodMk hvA.contDiffAt
  have hP₀ : P 0 = p₀ := Prod.ext rfl hv₀
  have hPside : Tendsto P (𝓝[>] (0 : ℝ)) (𝓝[positiveFirst] p₀) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · have h := hP.continuousAt
      change Tendsto P (𝓝 0) (𝓝 (P 0)) at h
      rw [hP₀] at h
      exact h.mono_left nhdsWithin_le_nhds
    · exact eventually_mem_nhdsWithin
  have hHPside := hSide.comp hPside
  let t : ℝ → ℝ := fun x => (H (P x)).2
  have ht₀ : t 0 = 0 := by simp [t,hP₀,hH₀,p₀]
  have hHC₂ : ContDiffAt ℝ 2 H (P 0) :=
    hP₀.symm ▸ (show ContDiffAt ℝ 2 H p₀ from hH)
  have hHP : ContDiffAt ℝ 1 (H ∘ P) 0 :=
    (hHC₂.of_le (by norm_num)).comp 0 (hP.of_le (by norm_num))
  have htC : ContDiffAt ℝ 1 t 0 := contDiffAt_snd.comp 0 hHP
  apply stationary_interval_from_ray ht₀ htC
  filter_upwards [hHPside.eventually (eventually_mem_nhdsWithin (s := positiveSecond)),
    hHPside.eventually (hDet.filter_mono nhdsWithin_le_nhds),
    hHPside.eventually (hT.filter_mono nhdsWithin_le_nhds),
    hPside.eventually (hRight.filter_mono nhdsWithin_le_nhds),hvZero]
    with x hx hD hTr hxEq hZ
  refine ⟨hx,?_⟩
  by_contra hn
  have hNo := inlet_no_stationary_at_nonzero_center_speed hn hD hTr
  exact hNo ((congrArg B hxEq).trans hZ)

/-- The signed incoming drift excludes the vacuum wall under the stated
analytic comparison germ. -/
theorem vacuum_inlet_impossible_of_analytic_comparison
    {Y B C : Plane → Plane} {f : ℝ → ℝ}
    (hY : ContDiffAt ℝ 2 Y (0,0)) (hB : ContDiffAt ℝ ∞ B (Y (0,0)))
    (hDet : ∀ᶠ p in 𝓝 ((0,0) : Plane), (fderiv ℝ Y p).det = 1)
    (hT : ∀ᶠ p in 𝓝 ((0,0) : Plane),
      fderiv ℝ Y p ((3/2-deriv f p.2)*p.1,f p.2) = B (Y p))
    (hf₀ : f 0 = 0) (hDf₀ : deriv f 0 = 0)
    (hAcc : HasAccumulatingZeros f 0) (hWall : AnalyticAt ℝ (fun y => Y (y,0)) 0)
    (hC : AnalyticAt ℝ C (Y (0,0)))
    (hEq : ∀ᶠ p in 𝓝[positiveSecond] ((0,0) : Plane), B (Y p) = C (Y p))
    (hIncoming : ∀ᶠ t in 𝓝[>] (0 : ℝ), f t ≠ 0) : False := by
  obtain ⟨r,hr,hPlateau⟩ := stationary_interval_across_analytic_chart_wall hY hB hDet hT
    hf₀ hDf₀ hAcc hWall hC hEq
  have hNear : ∀ᶠ t in 𝓝[>] (0 : ℝ), t < r :=
    mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hr)
  have hBad : ∀ᶠ t in 𝓝[>] (0 : ℝ), False := by
    filter_upwards [hIncoming,hNear,eventually_mem_nhdsWithin] with t ht hSmall hPos
    exact ht (hPlateau t ⟨hPos,hSmall⟩)
  exact hBad.exists.elim fun _ h => h

end

end CriticalEuler.InletWallContinuation

#print axioms CriticalEuler.InletWallContinuation.stationary_interval_across_analytic_chart_wall
#print axioms CriticalEuler.InletWallContinuation.vacuum_inlet_impossible_of_analytic_comparison
