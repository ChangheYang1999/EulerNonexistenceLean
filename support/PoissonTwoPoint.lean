import Mathlib

/-! An elementary interior Poisson gradient estimate by a two-point maximum. -/

open Filter Function Set InnerProductSpace Laplacian
open scoped ContDiff Topology RealInnerProductSpace

namespace CriticalEuler.PoissonTwoPoint

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private theorem second_deriv_nonpos {f : ℝ → ℝ} {x : ℝ}
    (hmax : IsLocalMax f x) (hc : Continuous f) : iteratedDeriv 2 f x ≤ 0 := by
  rw [show (2 : ℕ) = 1+1 by decide,iteratedDeriv_succ,iteratedDeriv_one]
  by_contra! hpos
  have hp := eventually_nhdsWithin_sign_eq_of_deriv_pos hpos hmax.deriv_eq_zero
  obtain ⟨δ,hδ,hloc⟩ := Metric.eventually_nhds_iff.mp (hp.and hmax)
  let y := x+δ/2
  have hxy : x < y := by dsimp [y]; linarith
  have hdist (z : ℝ) (hz : z ∈ Icc x y) : dist z x < δ := by
    rw [Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr hz.1)]
    have hUpper : z ≤ x+δ/2 := hz.2
    linarith
  have hD : ∀ z ∈ interior (Icc x y), 0 < deriv f z := by
    rw [interior_Icc]
    intro z hz
    have h := (hloc (hdist z ⟨hz.1.le,hz.2.le⟩)).1
    rwa [sign_pos (sub_pos.mpr hz.1),sign_eq_one_iff] at h
  have hStrict := strictMonoOn_of_deriv_pos (convex_Icc x y) hc.continuousOn hD
    (left_mem_Icc.mpr hxy.le) (right_mem_Icc.mpr hxy.le) hxy
  exact (not_lt_of_ge (hloc (hdist y (right_mem_Icc.mpr hxy.le))).2) hStrict

private theorem line_smooth (x v : E) :
    ContDiff ℝ 2 (fun t : ℝ => x+t•v) :=
  contDiff_const.add (contDiff_id.smul contDiff_const)

private theorem iteratedDeriv_line_two {f : E → ℝ} (hf : ContDiff ℝ 2 f) (x v : E) :
    iteratedDeriv 2 (fun t : ℝ => f (x+t•v)) 0 =
      iteratedFDeriv ℝ 2 f x ![v,v] := by
  let L : ℝ →L[ℝ] E := (ContinuousLinearMap.id ℝ ℝ).smulRight v
  let g := fun u : E => f (x+u)
  have hg : ContDiff ℝ 2 g := hf.comp (contDiff_const.add contDiff_id)
  rw [iteratedDeriv_eq_iteratedFDeriv]
  change iteratedFDeriv ℝ 2 (g ∘ L) 0 (fun _ => 1) = _
  rw [L.iteratedFDeriv_comp_right hg 0 (by norm_num)]
  rw [ContinuousMultilinearMap.compContinuousLinearMap_apply,map_zero]
  dsimp only [g]
  rw [iteratedFDeriv_comp_add_left,add_zero]
  congr 1
  funext i
  fin_cases i <;> simp [L]

private theorem quadratic_second (a b c : ℝ) :
    iteratedDeriv 2 (fun t : ℝ => a+b*t+c*t^2) 0 = 2*c := by
  have h₁ (t : ℝ) : HasDerivAt (fun s : ℝ => a+b*s+c*s^2) (b+2*c*t) t := by
    exact (((hasDerivAt_const_mul (x := t) b).const_add a).add
      (((hasDerivAt_id t).pow 2).const_mul c)).congr_deriv (by simp; ring)
  have h₂ : HasDerivAt (fun t : ℝ => b+2*c*t) (2*c) 0 :=
    (hasDerivAt_const_mul (x := (0 : ℝ)) (2*c)).const_add b
  rw [show (2 : ℕ) = 1+1 by decide,iteratedDeriv_succ,iteratedDeriv_one,
    show deriv (fun t : ℝ => a+b*t+c*t^2) = (fun t => b+2*c*t) from funext fun t => (h₁ t).deriv,
    h₂.deriv]

private theorem iteratedDeriv_normsq_line (x v : E) :
    iteratedDeriv 2 (fun t : ℝ => ‖x+t•v‖^2) 0 = 2*‖v‖^2 := by
  have h : (fun t : ℝ => ‖x+t•v‖^2) =
      fun t => ‖x‖^2+(2*inner ℝ x v)*t+‖v‖^2*t^2 := by
    funext t
    rw [norm_add_sq_real,real_inner_smul_right,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs]
    ring
  rw [h,quadratic_second]

/-- The two-point comparison with a concave radial modulus and a quadratic
penalty at the center of the ball. -/
private noncomputable def auxiliary (f : E → ℝ) (c : E) (R L M : ℝ) (p : E × E) : ℝ :=
  f p.1-f p.2-L*(‖p.1-p.2‖-‖p.1-p.2‖^2/(4*R))-M*(‖p.1-c‖^2+‖p.2-c‖^2)

omit [InnerProductSpace ℝ E] in
private theorem auxiliary_continuous {f : E → ℝ} (hf : Continuous f) (c : E) (R L M : ℝ) :
    Continuous (auxiliary f c R L M) := by unfold auxiliary; fun_prop

private theorem line_penalty_smooth (x v : E) :
    ContDiff ℝ 2 (fun t : ℝ => ‖x+t•v‖^2) :=
  (line_smooth x v).norm_sq ℝ

private theorem line_comparison {f : E → ℝ} (hf : ContDiff ℝ 2 f)
    {c x y : E} {R L M : ℝ}
    (hR : 0 < R) (hne : x ≠ y) (hmax : IsLocalMax (auxiliary f c R L M) (x,y)) :
    ∀ v : E,
      let Q := (ℝ ∙ (x-y))ᗮ.reflection
      iteratedFDeriv ℝ 2 f x ![v,v]-iteratedFDeriv ℝ 2 f y ![Q v,Q v] ≤
        L*((-2/(R*‖x-y‖^2))*inner ℝ (x-y) v ^ 2) + 4*M*‖v‖^2 := by
  intro v Q
  let w := x-y
  let σ := 2*(inner ℝ w v / ‖w‖^2)
  let a := ‖w‖
  have hStrict : 0 < a := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  have hReflection : v - Q v = σ • w := by
    dsimp [Q,σ,w]
    rw [Submodule.reflection_orthogonal_apply,Submodule.reflection_singleton_apply]
    simp only [RCLike.ofReal_real_eq_id,id_eq]
    module
  let path : ℝ → E × E := fun t => (x+t•v,y+t•Q v)
  have hpath : path 0 = (x,y) := by simp [path]
  have hC : Continuous path := (line_smooth x v).continuous.prodMk (line_smooth y (Q v)).continuous
  have hPathMax : IsLocalMax (auxiliary f c R L M ∘ path) 0 := by
    apply IsLocalMax.comp_continuous _ hC.continuousAt
    rwa [hpath]
  let p : ℝ → ℝ := fun t => (a-a^2/(4*R))+(a*σ-2*a^2*σ/(4*R))*t+
    (-(a^2*σ^2)/(4*R))*t^2
  let fx : ℝ → ℝ := fun t => f (x+t•v)
  let fy : ℝ → ℝ := fun t => f (y+t•Q v)
  let pL : ℝ → ℝ := fun t => L*p t
  let p₁ : ℝ → ℝ := fun t => ‖(x-c)+t•v‖^2
  let p₂ : ℝ → ℝ := fun t => ‖(y-c)+t•Q v‖^2
  let pM : ℝ → ℝ := fun t => M*(p₁ t+p₂ t)
  let A : ℝ → ℝ := ((fx-fy)-pL)-pM
  have hP : ContDiff ℝ 2 p := by unfold p; fun_prop
  have hxDiff : ContDiff ℝ 2 fx := hf.comp (line_smooth x v)
  have hyDiff : ContDiff ℝ 2 fy := hf.comp (line_smooth y (Q v))
  have hLDiff : ContDiff ℝ 2 pL := contDiff_const.mul hP
  have h₁Diff : ContDiff ℝ 2 p₁ := line_penalty_smooth (x-c) v
  have h₂Diff : ContDiff ℝ 2 p₂ := line_penalty_smooth (y-c) (Q v)
  have hMDiff : ContDiff ℝ 2 pM := contDiff_const.mul (h₁Diff.add h₂Diff)
  have hA : ContDiff ℝ 2 A := (((hxDiff.sub hyDiff).sub hLDiff).sub hMDiff)
  have hPlus : ∀ᶠ t : ℝ in 𝓝 0, 0 < 1+t*σ := by
    have hCont : Continuous (fun t : ℝ => 1+t*σ) := by fun_prop
    exact hCont.continuousAt.preimage_mem_nhds (Ioi_mem_nhds (by norm_num : (0 : ℝ) < 1 + 0 * σ))
  have he : auxiliary f c R L M ∘ path =ᶠ[𝓝 (0 : ℝ)] A := by
    filter_upwards [hPlus] with t ht
    have hScale : x+t•v-(y+t•Q v) = (1+t*σ)•w := by
      calc
        _ = w+t•(v-Q v) := by dsimp [w]; module
        _ = _ := by rw [hReflection]; module
    have hx : x+t•v-c = (x-c)+t•v := by abel
    have hy : y+t•Q v-c = (y-c)+t•Q v := by abel
    simp only [Function.comp_apply,auxiliary,path,A,Pi.sub_apply,fx,fy,pL,pM,p₁,p₂,
      hScale,hx,hy,norm_smul,Real.norm_eq_abs,abs_of_pos ht,p]
    change _ - L*((1+t*σ)*a-((1+t*σ)*a)^2/(4*R)) - _ = _
    ring
  have hD := second_deriv_nonpos (hPathMax.congr he) hA.continuous
  change iteratedDeriv 2 (((fx-fy)-pL)-pM) 0 ≤ 0 at hD
  have hDiff₁ : ContDiff ℝ 2 (fx-fy) := hxDiff.sub hyDiff
  have hDiff₂ : ContDiff ℝ 2 ((fx-fy)-pL) := hDiff₁.sub hLDiff
  rw [iteratedDeriv_sub hDiff₂.contDiffAt hMDiff.contDiffAt,
    iteratedDeriv_sub hDiff₁.contDiffAt hLDiff.contDiffAt,
    iteratedDeriv_sub hxDiff.contDiffAt hyDiff.contDiffAt] at hD
  change iteratedDeriv 2 (fun t => f (x+t•v)) 0-iteratedDeriv 2 (fun t => f (y+t•Q v)) 0-
    iteratedDeriv 2 (fun t => L*p t) 0-iteratedDeriv 2 (fun t => M*(p₁ t+p₂ t)) 0 ≤ 0 at hD
  rw [iteratedDeriv_const_mul_field,iteratedDeriv_const_mul_field,
    iteratedDeriv_fun_add h₁Diff.contDiffAt h₂Diff.contDiffAt,
    iteratedDeriv_line_two hf,iteratedDeriv_line_two hf] at hD
  dsimp only [p₁,p₂] at hD
  rw [iteratedDeriv_normsq_line,iteratedDeriv_normsq_line,Q.norm_map] at hD
  have hpD : iteratedDeriv 2 p 0 = (-2/(R*‖w‖^2))*inner ℝ w v ^ 2 := by
    dsimp [p]
    rw [quadratic_second]
    dsimp [σ,a]
    have hw : ‖w‖ ≠ 0 := hStrict.ne'
    field_simp
    ring
  rw [hpD] at hD
  change _ ≤ L*((-2/(R*‖w‖^2))*inner ℝ w v^2)+4*M*‖v‖^2
  linarith

variable [FiniteDimensional ℝ E]

private theorem laplacian_comparison {f : E → ℝ} (hf : ContDiff ℝ 2 f)
    {c x y : E} {R L M : ℝ} (hR : 0 < R) (hne : x ≠ y)
    (hmax : IsLocalMax (auxiliary f c R L M) (x,y)) :
    (Δ f) x-(Δ f) y ≤ -2*L/R+4*(Module.finrank ℝ E : ℝ)*M := by
  let d := Module.finrank ℝ E
  let e := stdOrthonormalBasis ℝ E
  let Q := (ℝ ∙ (x-y))ᗮ.reflection
  let e' := e.map Q
  have h₁ : (Δ f) x = ∑ i, iteratedFDeriv ℝ 2 f x ![e i,e i] := by
    rw [laplacian_eq_iteratedFDeriv_orthonormalBasis _ e]
  have h₂ : (Δ f) y = ∑ i, iteratedFDeriv ℝ 2 f y ![Q (e i),Q (e i)] := by
    rw [laplacian_eq_iteratedFDeriv_orthonormalBasis _ e']
    rfl
  rw [h₁,h₂,← Finset.sum_sub_distrib]
  have hBound (i : Fin d) :
      iteratedFDeriv ℝ 2 f x ![e i,e i]-iteratedFDeriv ℝ 2 f y ![Q (e i),Q (e i)] ≤
        L*((-2/(R*‖x-y‖^2))*inner ℝ (x-y) (e i)^2)+4*M*‖e i‖^2 :=
    line_comparison hf hR hne hmax (e i)
  refine (Finset.sum_le_sum fun i _ => hBound i).trans_eq ?_
  simp_rw [Finset.sum_add_distrib,← Finset.mul_sum]
  have hNorm (i : Fin d) : ‖e i‖ = 1 := e.orthonormal.1 i
  have hInner : (∑ i, inner ℝ (x-y) (e i)^2) = ‖x-y‖^2 := by
    simpa only [real_inner_comm (x-y)] using e.sum_sq_inner_left (x-y)
  rw [hInner]
  simp only [hNorm,one_pow,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one]
  have hNormNe : ‖x-y‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hne)
  dsimp [d]
  field_simp


private theorem auxiliary_nonpos {f : E → ℝ} (hf : ContDiff ℝ 2 f)
    {c : E} {R A W L : ℝ} (hR : 0 < R) (hL : 0 ≤ L)
    (hLbig : R*W+4*(Module.finrank ℝ E : ℝ)*A/R < L)
    (hBound : ∀ x ∈ Metric.closedBall c R, |f x| ≤ A ∧ |(Δ f) x| ≤ W)
    (x y : E) (hx : x ∈ Metric.closedBall c R) (hy : y ∈ Metric.closedBall c R) :
    auxiliary f c R L (2*A/R^2) (x,y) ≤ 0 := by
  let M := 2*A/R^2
  have hA : 0 ≤ A := (abs_nonneg _).trans (hBound x hx).1
  have hM : 0 ≤ M := by dsimp [M]; positivity
  have hMA : M*R^2 = 2*A := by dsimp [M]; field_simp
  let F := auxiliary f c R L M
  change F (x,y) ≤ 0
  by_contra! hP
  let D := Metric.closedBall c R ×ˢ Metric.closedBall c R
  have hD : IsCompact D := (isCompact_closedBall c R).prod (isCompact_closedBall c R)
  have hxy : (x,y) ∈ D := ⟨hx,hy⟩
  obtain ⟨p,hp,hMax⟩ := hD.exists_isMaxOn ⟨(x,y),hxy⟩
    (auxiliary_continuous hf.continuous c R L M).continuousOn
  have hPos : 0 < F p := hP.trans_le (hMax hxy)
  obtain ⟨u,v⟩ := p
  have hu : u ∈ Metric.closedBall c R := hp.1
  have hv : v ∈ Metric.closedBall c R := hp.2
  have hdu : ‖u-c‖ ≤ R := by simpa only [dist_eq_norm] using Metric.mem_closedBall.mp hu
  have hdv : ‖v-c‖ ≤ R := by simpa only [dist_eq_norm] using Metric.mem_closedBall.mp hv
  have hDist : ‖u-v‖ ≤ 2*R := by
    have h := norm_sub_le (u-c) (v-c)
    have he : u-c-(v-c) = u-v := by abel
    rw [he] at h
    linarith
  have hΔ : 0 ≤ ‖u-v‖-‖u-v‖^2/(4*R) := by
    apply sub_nonneg.mpr
    apply (div_le_iff₀ (mul_pos (by norm_num) hR)).mpr
    have hMul := mul_le_mul_of_nonneg_left hDist (norm_nonneg (u-v))
    nlinarith [mul_nonneg (norm_nonneg (u-v)) hR.le]
  have hDataU := hBound u hu
  have hDataV := hBound v hv
  have hFu : f u ≤ A := (abs_le.mp hDataU.1).2
  have hFv : -A ≤ f v := (abs_le.mp hDataV.1).1
  have hAux (hEdge : R^2 ≤ ‖u-c‖^2+‖v-c‖^2) : F (u,v) ≤ 0 := by
    have hPenalty := mul_le_mul_of_nonneg_left hEdge hM
    change f u-f v-L*(‖u-v‖-‖u-v‖^2/(4*R))-M*(‖u-c‖^2+‖v-c‖^2) ≤ 0
    linarith [mul_nonneg hL hΔ]
  have huStrict : ‖u-c‖ < R := by
    by_contra! h
    have he := hdu.antisymm h
    exact hPos.not_ge (hAux (by rw [he]; exact le_add_of_nonneg_right (sq_nonneg _)))
  have hvStrict : ‖v-c‖ < R := by
    by_contra! h
    have he := hdv.antisymm h
    exact hPos.not_ge (hAux (by rw [he]; exact le_add_of_nonneg_left (sq_nonneg _)))
  have hne : u ≠ v := by
    intro he
    change 0 < f u-f v-L*(‖u-v‖-‖u-v‖^2/(4*R))-M*(‖u-c‖^2+‖v-c‖^2) at hPos
    subst u
    simp only [sub_self,norm_zero,zero_pow (by norm_num : 2 ≠ 0),zero_div,mul_zero,zero_sub] at hPos
    have h : 0 ≤ M*(‖v-c‖^2+‖v-c‖^2) := by positivity
    exact (not_lt_of_ge (neg_nonpos.mpr h)) hPos
  have hDnear : D ∈ 𝓝 (u,v) :=
    prod_mem_nhds (Metric.closedBall_mem_nhds_of_mem (by simpa only [Metric.mem_ball,dist_eq_norm] using huStrict))
      (Metric.closedBall_mem_nhds_of_mem (by simpa only [Metric.mem_ball,dist_eq_norm] using hvStrict))
  have hLoc : IsLocalMax F (u,v) := hMax.isLocalMax hDnear
  have hE := laplacian_comparison hf hR hne hLoc
  have hSource : -2*W ≤ (Δ f) u-(Δ f) v := by
    linarith [(abs_le.mp hDataU.2).1,(abs_le.mp hDataV.2).2]
  have hPDE := mul_le_mul_of_nonneg_right (hSource.trans hE) hR.le
  rw [add_mul,div_mul_cancel₀ _ hR.ne'] at hPDE
  have hFactor : 2*(Module.finrank ℝ E : ℝ)*M*R = 4*(Module.finrank ℝ E : ℝ)*A/R := by
    dsimp [M]
    field_simp
    ring
  nlinarith

/-- A local C² Poisson gradient estimate on a genuine Euclidean ball.
The proof uses the Laplacian of the actual function at a two-point maximum. -/
theorem gradient_bound_on_ball {f : E → ℝ} (hf : ContDiff ℝ 2 f)
    (c : E) {R A W : ℝ} (hR : 0 < R)
    (hBound : ∀ x ∈ Metric.closedBall c R, |f x| ≤ A ∧ |(Δ f) x| ≤ W) :
    ‖fderiv ℝ f c‖ ≤ R*W+4*(Module.finrank ℝ E : ℝ)*A/R := by
  let B := R*W+4*(Module.finrank ℝ E : ℝ)*A/R
  let M := 2*A/R^2
  have hc : c ∈ Metric.closedBall c R := Metric.mem_closedBall_self hR.le
  have hA : 0 ≤ A := (abs_nonneg _).trans (hBound c hc).1
  have hW : 0 ≤ W := (abs_nonneg _).trans (hBound c hc).2
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hM : 0 ≤ M := by dsimp [M]; positivity
  change ‖fderiv ℝ f c‖ ≤ B
  refine le_of_forall_pos_le_add fun ε hε => ?_
  let L := B+ε/2
  have hL : 0 ≤ L := add_nonneg hB (by positivity)
  have hLB : B < L := by dsimp [L]; linarith
  have hC : 0 ≤ B+ε := add_nonneg hB hε.le
  apply ((hf.differentiable (by norm_num) c).hasFDerivAt).le_of_lip' hC
  have hr : 0 < ε/(2*(M+1)) := by positivity
  filter_upwards [Metric.closedBall_mem_nhds c hR, Metric.closedBall_mem_nhds c hr] with x hx hx'
  have hxD : ‖x-c‖ ≤ ε/(2*(M+1)) := by simpa only [dist_eq_norm] using Metric.mem_closedBall.mp hx'
  have h₁ := auxiliary_nonpos hf hR hL hLB hBound x c hx hc
  have h₂ := auxiliary_nonpos hf hR hL hLB hBound c x hc hx
  have hQ : 0 ≤ L*(‖x-c‖^2/(4*R)) := by positivity
  have hMain : |f x-f c| ≤ L*‖x-c‖+M*‖x-c‖^2 := by
    change auxiliary f c R L M (x,c) ≤ 0 at h₁
    change auxiliary f c R L M (c,x) ≤ 0 at h₂
    unfold auxiliary at h₁ h₂
    simp only [sub_self,norm_zero,zero_pow (by norm_num : 2 ≠ 0),add_zero,zero_add] at h₁ h₂
    rw [norm_sub_rev] at h₂
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  rw [Real.norm_eq_abs]
  refine hMain.trans ?_
  have hSmall : M*‖x-c‖ ≤ ε/2 := by
    have h := (le_div_iff₀ (by positivity : 0 < 2*(M+1))).mp hxD
    nlinarith [norm_nonneg (x-c)]
  have hMul := mul_le_mul_of_nonneg_right hSmall (norm_nonneg (x-c))
  dsimp [L]
  nlinarith

end CriticalEuler.PoissonTwoPoint
