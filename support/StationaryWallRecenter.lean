import InletWallContinuation

/-! Recenter both orientations of an arbitrary accumulating stationary fiber. -/

open Filter Function Metric Set
open scoped Topology ContDiff

namespace CriticalEuler.StationaryWallRecenter

open Geometry Flow InletWallFlattening InletWallContinuation

noncomputable section

def fiberSide (a e : ℝ) : Set Plane := {p | 0 < e*(p.2-a)}

theorem accumulating_root_zero_and_derivative
    {f : ℝ → ℝ} {a : ℝ} (hf : ContDiffAt ℝ 1 f a) (hAcc : HasAccumulatingZeros f a) :
    f a = 0 ∧ deriv f a = 0 := by
  have hZero : f a = 0 := by
    by_contra hn
    obtain ⟨r,hr,hR⟩ := Metric.mem_nhds_iff.mp (hf.continuousAt.eventually_ne hn)
    obtain ⟨x,_,hx,hxZ⟩ := hAcc r hr
    exact hR hx hxZ
  refine ⟨hZero,?_⟩
  by_contra hn
  have hD := (hf.hasStrictFDerivAt one_ne_zero).hasStrictDerivAt
  have hD' : HasStrictDerivAt f (deriv f a) a := by
    simpa only [fderiv_apply_one_eq_deriv] using hD
  let R := hD'.localInverse f (deriv f a) a hn
  have hInv : ∀ᶠ t in 𝓝 a, R (f t) = t := hD'.eventually_left_inverse hn
  obtain ⟨r,hr,hR⟩ := Metric.mem_nhds_iff.mp hInv
  obtain ⟨x,hx,hxd,hxz⟩ := hAcc r hr
  have ha := hInv.self_of_nhds
  have hB := hR hxd
  change R (f x) = x at hB
  rw [hxz] at hB
  rw [hZero] at ha
  exact hx (hB.symm.trans ha)

/-- The local comparison theorem applies at any interior accumulating root,
with either orientation of its one-sided vacuum region. -/
theorem stationary_half_interval_of_recentered_comparison
    {Y B C : Plane → Plane} {f : ℝ → ℝ} {a e : ℝ} (he : e*e = 1)
    (hY : ContDiffAt ℝ 2 Y (0,a)) (hF : ContDiffAt ℝ 1 f a)
    (hB : ContDiffAt ℝ ∞ B (Y (0,a)))
    (hDet : ∀ᶠ p in 𝓝 ((0,a) : Plane), (fderiv ℝ Y p).det = 1)
    (hT : ∀ᶠ p in 𝓝 ((0,a) : Plane),
      fderiv ℝ Y p ((3/2-deriv f p.2)*p.1,f p.2) = B (Y p))
    (hAcc : HasAccumulatingZeros f a) (hWall : AnalyticAt ℝ (fun b => Y (b,a)) 0)
    (hC : AnalyticAt ℝ C (Y (0,a)))
    (hEq : ∀ᶠ p in 𝓝[fiberSide a e] ((0,a) : Plane), B (Y p) = C (Y p)) :
    ∃ r > 0, ∀ t ∈ Ioo 0 r, f (a+e*t) = 0 := by
  have he₀ : e ≠ 0 := by intro hn; simp [hn] at he
  have heAbs : |e| = 1 := by
    have h := abs_mul_abs_self e
    nlinarith [abs_nonneg e]
  let A : Flow.End := e • ContinuousLinearMap.id ℝ Plane
  let c : Plane := (0,a)
  let S : Plane → Plane := fun p => (e*p.1,a+e*p.2)
  have hS0 : S (0,0) = c := by simp [S,c]
  have hSA (p : Plane) : HasFDerivAt S A p := by
    have h := A.hasFDerivAt (x := p)
    have hQ : HasFDerivAt (fun _ : Plane => c) (0 : Flow.End) p :=
      hasFDerivAt_const c p
    have hFun : S = fun p => c + A p := by funext q; simp [S,A,c,Prod.smul_def]
    rw [hFun]
    simpa only [zero_add] using hQ.add h
  have hSC : ContDiff ℝ 2 S := by
    have hFun : S = fun p => c + A p := by funext q; simp [S,A,c,Prod.smul_def]
    rw [hFun]
    exact contDiff_const.add A.contDiff
  have hDA : A.det = 1 := by
    rw [determinant_entries]
    simpa [A,xBasis,zBasis,Prod.smul_def] using he
  have hST : Tendsto S (𝓝 ((0,0) : Plane)) (𝓝 c) := hS0 ▸ hSC.continuous.continuousAt
  have hSideT : Tendsto S (𝓝[positiveSecond] ((0,0) : Plane)) (𝓝[fiberSide a e] c) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨hST.mono_left nhdsWithin_le_nhds,?_⟩
    filter_upwards [eventually_mem_nhdsWithin] with p hp
    change 0 < e*((a+e*p.2)-a)
    have hX : e*((a+e*p.2)-a) = p.2 := by
      calc
        _ = (e*e)*p.2 := by ring
        _ = _ := by rw [he,one_mul]
    rw [hX]
    exact hp
  let G := Y ∘ S
  let g : ℝ → ℝ := fun t => e * f (a+e*t)
  have hFD (t : ℝ) (ht : DifferentiableAt ℝ f (a+e*t)) :
      HasDerivAt g (deriv f (a+e*t)) t := by
    have hT : HasDerivAt (fun u : ℝ => a+e*u) e t := by
      simpa only [mul_one] using (((hasDerivAt_id t).const_mul e).const_add a)
    have h1 := ((ht.hasDerivAt.comp t hT).const_mul e)
    apply h1.congr_deriv
    calc
      e * (deriv f (a+e*t) * e) = (e*e) * deriv f (a+e*t) := by ring
      _ = _ := by rw [he,one_mul]
  have hG : ContDiffAt ℝ 2 G (0,0) :=
    (hS0.symm ▸ (show ContDiffAt ℝ 2 Y c from hY)).comp (0,0) hSC.contDiffAt
  have hB' : ContDiffAt ℝ ∞ B (G (0,0)) := by
    change ContDiffAt ℝ ∞ B (Y (S (0,0)))
    rw [hS0]
    exact hB
  have hC' : AnalyticAt ℝ C (G (0,0)) := by
    change AnalyticAt ℝ C (Y (S (0,0)))
    rw [hS0]
    exact hC
  have hYNear := hST.eventually (hY.eventually (by norm_num))
  have hGDer (p : Plane) (hp : ContDiffAt ℝ 2 Y (S p)) :
      fderiv ℝ G p = (fderiv ℝ Y (S p)).comp A :=
    ((hp.differentiableAt (by norm_num)).hasFDerivAt.comp p (hSA p)).fderiv
  have hDet' : ∀ᶠ p in 𝓝 ((0,0) : Plane), (fderiv ℝ G p).det = 1 := by
    filter_upwards [hYNear,hST.eventually hDet] with p hp hpdet
    rw [hGDer p hp]
    change LinearMap.det ((fderiv ℝ Y (S p)).toLinearMap.comp A.toLinearMap) = 1
    rw [LinearMap.det_comp]
    change (fderiv ℝ Y (S p)).det * A.det = 1
    rw [hpdet,hDA,mul_one]
  have hFNear : ∀ᶠ x in 𝓝 a, DifferentiableAt ℝ f x :=
    (hF.eventually (by norm_num)).mono fun _ h => h.differentiableAt one_ne_zero
  have hTproj : Tendsto (fun p : Plane => (S p).2) (𝓝 (0,0)) (𝓝 a) := by
    exact continuous_snd.continuousAt.tendsto.comp hST
  have hT' : ∀ᶠ p in 𝓝 ((0,0) : Plane),
      fderiv ℝ G p ((3/2-deriv g p.2)*p.1,g p.2) = B (G p) := by
    filter_upwards [hYNear,hST.eventually hT,hTproj.eventually hFNear] with p hp htp hfp
    have hDg : deriv g p.2 = deriv f (S p).2 := (hFD p.2 hfp).deriv
    rw [hGDer p hp,hDg]
    change fderiv ℝ Y (S p) (A (((3/2-deriv f (S p).2)*p.1,g p.2) : Plane)) = B (Y (S p))
    have hVec : A (((3/2-deriv f (S p).2)*p.1,g p.2) : Plane) =
        ((3/2-deriv f (S p).2)*(S p).1,f (S p).2) := by
      apply Prod.ext
      · change e*((3/2-deriv f (S p).2)*p.1) = (3/2-deriv f (S p).2)*(e*p.1)
        ring
      · change e*(e*f (S p).2) = f (S p).2
        rw [← mul_assoc,he,one_mul]
    rw [hVec]
    exact htp
  obtain ⟨hF0,hFderiv⟩ := accumulating_root_zero_and_derivative hF hAcc
  have hg0 : g 0 = 0 := by simp [g,hF0]
  have hgD0 : deriv g 0 = 0 := by
    have h := hFD 0 (by simpa only [mul_zero,add_zero] using hF.differentiableAt one_ne_zero)
    simpa only [mul_zero,add_zero,hFderiv] using h.deriv
  have hgAcc : HasAccumulatingZeros g 0 := by
    intro r hr
    obtain ⟨x,hx,hxd,hx0⟩ := hAcc r hr
    let t := e*(x-a)
    have ht : t ≠ 0 := mul_ne_zero he₀ (sub_ne_zero.mpr hx)
    have hEqx : a+e*t = x := by
      dsimp [t]
      calc
        _ = a+(e*e)*(x-a) := by ring
        _ = _ := by rw [he,one_mul]; ring
    have hDt : dist t 0 = dist x a := by
      simp [t,Real.dist_eq,heAbs]
    exact ⟨t,ht,hDt ▸ hxd,by simp [g,hEqx,hx0]⟩
  have hWall' : AnalyticAt ℝ (fun b => G (b,0)) 0 := by
    have heAn : AnalyticAt ℝ (fun b : ℝ => e*b) 0 := analyticAt_const.mul analyticAt_id
    have hWall₀ : AnalyticAt ℝ (fun b => Y (b,a)) (e*0) := by simpa only [mul_zero] using hWall
    have h := hWall₀.comp heAn
    simpa only [G,S,Function.comp_apply,mul_zero,add_zero] using h
  obtain ⟨r,hr,hR⟩ := stationary_interval_across_analytic_chart_wall hG hB' hDet' hT'
    hg0 hgD0 hgAcc hWall' hC' (hSideT.eventually hEq)
  exact ⟨r,hr,fun t ht => (mul_eq_zero.mp (hR t ht)).resolve_left he₀⟩

end

end CriticalEuler.StationaryWallRecenter

#print axioms CriticalEuler.StationaryWallRecenter.stationary_half_interval_of_recentered_comparison
