import AxisymmetricRadialLift

/-! The area-independent five-dimensional Laplacian identity for the genuine
axisymmetric physical stream function, with a regularized quotient on the axis. -/

open Set Filter Function InnerProductSpace Laplacian
open scoped ContDiff Topology RealInnerProductSpace

namespace CriticalEuler.AxisymmetricRadialLift

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem lift_fderiv_apply_of_factor {u a : Scalar} (hu : Differentiable ℝ u)
    (ha : ∀ p, first u p = p.1*a p) (q v : AxialSpace E) :
    fderiv ℝ (lift u) q v =
      a (cylindrical q)*⟪q.fst,v.fst⟫_ℝ + second u (cylindrical q)*v.snd := by
  rw [(lift_hasFDerivAt hu ha q).fderiv]
  simp only [gradientVector,innerSL_apply_apply,WithLp.prod_inner_apply,real_inner_smul_left,
    real_inner_multiplication]
  rfl

private theorem hessian_diag_as_eval_deriv {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] {u : X → ℝ} (hu : ContDiff ℝ 2 u) (q v : X) :
    iteratedFDeriv ℝ 2 u q ![v,v] = fderiv ℝ (fun p => fderiv ℝ u p v) q v := by
  have hu₁ : ContDiff ℝ 1 (fderiv ℝ u) :=
    hu.fderiv_right (by norm_num : (1 : WithTop ENat)+1 ≤ 2)
  have h := (ContinuousLinearMap.apply ℝ ℝ v).hasFDerivAt.comp q
    ((hu₁.differentiable one_ne_zero q).hasFDerivAt)
  rw [iteratedFDeriv_two_apply]
  change fderiv ℝ (fderiv ℝ u) q v v = _
  rw [show fderiv ℝ (fun p => fderiv ℝ u p v) q =
    (ContinuousLinearMap.apply ℝ ℝ v).comp (fderiv ℝ (fderiv ℝ u) q) from h.fderiv]
  rfl

private theorem radial_hessian_diag {u a a₁ : Scalar}
    (hU : ContDiff ℝ 2 (lift u : AxialSpace E → ℝ)) (hu : Differentiable ℝ u)
    (ha : Differentiable ℝ a) (hA : ∀ p, first u p = p.1*a p)
    (hA₁ : ∀ p, first a p = p.1*a₁ p) (q : AxialSpace E) (e : E) :
    iteratedFDeriv ℝ 2 (lift u) q ![WithLp.toLp 2 (e,0),WithLp.toLp 2 (e,0)] =
      a₁ (cylindrical q)*⟪q.fst,e⟫_ℝ^2 + a (cylindrical q)*‖e‖^2 := by
  let v : AxialSpace E := WithLp.toLp 2 (e,0)
  let L : AxialSpace E →L[ℝ] ℝ := (innerSL ℝ e).comp (WithLp.fstL 2 ℝ E ℝ)
  have hL (p : AxialSpace E) : L p = ⟪p.fst,e⟫_ℝ := by
    change ⟪e,p.fst⟫_ℝ = ⟪p.fst,e⟫_ℝ
    exact real_inner_comm _ _
  have hEq : (fun p : AxialSpace E => fderiv ℝ (lift u) p v) =
      fun p => lift a p * L p := by
    funext p
    rw [lift_fderiv_apply_of_factor hu hA,hL]
    simp [v,lift]
  have hP : HasFDerivAt (fun p => lift a p * L p)
      (lift a q • L + L q • innerSL ℝ (gradientVector a a₁ q)) q :=
    (lift_hasFDerivAt ha hA₁ q).mul L.hasFDerivAt
  rw [hessian_diag_as_eval_deriv hU,hEq,hP.fderiv]
  change (lift a q • L + L q • innerSL ℝ (gradientVector a a₁ q)) v = _
  simp only [ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,smul_eq_mul,hL,
    v,WithLp.toLp_fst,lift,innerSL_apply_apply,gradientVector,WithLp.prod_inner_apply,
    real_inner_smul_left,inner_zero_right,add_zero,
    real_inner_self_eq_norm_sq]
  ring

private theorem axial_hessian_diag {u a b : Scalar}
    (hU : ContDiff ℝ 2 (lift u : AxialSpace E → ℝ)) (hu : Differentiable ℝ u)
    (h₂ : Differentiable ℝ (second u)) (hA : ∀ p, first u p = p.1*a p)
    (hB : ∀ p, first (second u) p = p.1*b p) (q : AxialSpace E) :
    iteratedFDeriv ℝ 2 (lift u) q ![WithLp.toLp 2 (0,1),WithLp.toLp 2 (0,1)] =
      second (second u) (cylindrical q) := by
  let v : AxialSpace E := WithLp.toLp 2 (0,1)
  have hEq : (fun p : AxialSpace E => fderiv ℝ (lift u) p v) = lift (second u) := by
    funext p
    rw [lift_fderiv_apply_of_factor hu hA]
    simp [v,lift]
  rw [hessian_diag_as_eval_deriv hU,hEq,lift_fderiv_apply_of_factor h₂ hB]
  simp

variable [FiniteDimensional ℝ E]

/-- Exact Laplacian of the radial lift with the regular quotient
`first u(r,z)/r`. The same expression applies at zero radial coordinate. -/
theorem lift_laplacian_eq {u : Scalar} (hu : ContDiff ℝ 4 u)
    (heven : ∀ r z, u (-r,z) = u (r,z)) :
    ∃ a : Scalar, ContDiff ℝ 2 a ∧ (∀ p, first u p = p.1*a p) ∧
      (∀ z, a (0,z) = first (first u) (0,z)) ∧
      ∀ q : AxialSpace E,
        (Δ (lift u : AxialSpace E → ℝ)) q = first (first u) (cylindrical q) +
          ((Module.finrank ℝ E : ℝ)-1)*a (cylindrical q) +
          second (second u) (cylindrical q) := by
  obtain ⟨a,ha,hA,hA₀,haEven⟩ := even_profile_first_factor (n := 2) (by norm_num; exact hu) heven
  have huD := hu.differentiable (by norm_num)
  have hSecond : ContDiff ℝ 2 (second u) :=
    (hu.fderiv_right (by norm_num : (2 : WithTop ENat)+1 ≤ 4)).clm_apply contDiff_const
  obtain ⟨a₁,_,hA₁,_,_⟩ :=
    even_profile_first_factor (n := 0) (by norm_num; exact_mod_cast ha) haEven
  obtain ⟨b,_,hB,_,_⟩ :=
    even_profile_first_factor (n := 0) (by norm_num; exact hSecond) (second_even huD heven)
  have hLift : ContDiff ℝ 2 (lift u : AxialSpace E → ℝ) := lift_contDiff_two hu heven
  have haD := ha.differentiable (by norm_num)
  have hB_D := hSecond.differentiable (by norm_num)
  refine ⟨a,by exact_mod_cast ha,hA,hA₀,fun q => ?_⟩
  let e := stdOrthonormalBasis ℝ E
  let v := e.prod (OrthonormalBasis.singleton Unit ℝ)
  have hLap : (Δ (lift u : AxialSpace E → ℝ)) q =
      ∑ i, iteratedFDeriv ℝ 2 (lift u) q ![v i,v i] :=
    congrFun (laplacian_eq_iteratedFDeriv_orthonormalBasis (lift u : AxialSpace E → ℝ) v) q
  rw [hLap]
  rw [Fintype.sum_sum_type]
  have hR (i : Fin (Module.finrank ℝ E)) : v (.inl i) = WithLp.toLp 2 (e i,0) := by simp [v]
  have hZ (i : Unit) : v (.inr i) = WithLp.toLp 2 (0,1) := by simp [v]
  simp_rw [hR,hZ,radial_hessian_diag hLift huD haD hA hA₁,
    axial_hessian_diag hLift huD hB_D hA hB,Finset.sum_add_distrib,← Finset.mul_sum]
  have hNorm (i : Fin (Module.finrank ℝ E)) : ‖e i‖ = 1 := e.orthonormal.1 i
  have hInner : (∑ i, ⟪q.fst,e i⟫_ℝ ^ 2) = ‖q.fst‖^2 := by
    simpa only [real_inner_comm q.fst] using e.sum_sq_inner_left q.fst
  rw [hInner]
  simp only [hNorm,one_pow,Finset.sum_const,Finset.card_univ,Fintype.card_fin,Fintype.card_unit,
    nsmul_eq_mul,one_mul,mul_one,Nat.cast_one]
  let r := ‖q.fst‖
  let z := q.snd
  have hF : (fun s : ℝ => first u (s,z)) = fun s => s*a (s,z) := funext fun s => hA (s,z)
  have hFirst : ContDiff ℝ 1 (first u) :=
    (hu.fderiv_right (by norm_num : (1 : WithTop ENat)+1 ≤ 4)).clm_apply contDiff_const
  have hDer : HasDerivAt (fun s : ℝ => s*a (s,z)) (1*a (r,z)+r*first a (r,z)) r :=
    (hasDerivAt_id r).mul (hasDerivAt_first (haD (r,z)))
  have hD : first (first u) (r,z) = r*first a (r,z)+a (r,z) := by
    rw [← (hasDerivAt_first (hFirst.differentiable one_ne_zero (r,z))).deriv,hF]
    change deriv (fun s : ℝ => s*a (s,z)) r = _
    rw [hDer.deriv,one_mul,add_comm]
  change a₁ (r,z)*r^2+a (r,z)*(Module.finrank ℝ E : ℝ)+_ = _
  rw [show cylindrical q = (r,z) from rfl, hD,hA₁ (r,z)]
  ring

/-- The lifted physical Poisson equation in four radial dimensions. At
zero radial coordinate the source identity follows by continuity of the
regularized radial coefficient. -/
theorem lift_poisson_four {u omega : Scalar} (hu : ContDiff ℝ 4 u)
    (heven : ∀ r z, u (-r,z) = u (r,z)) (ho : Continuous omega)
    (hPoisson : ∀ p : Plane, 0 < p.1 → -axisymmetricLaplacian u p = omega p) :
    ∀ q : AxialSpace (EuclideanSpace ℝ (Fin 4)), -(Δ (lift u : AxialSpace (EuclideanSpace ℝ (Fin 4)) → ℝ)) q = lift omega q := by
  obtain ⟨a,ha,hA,_,hΔ⟩ := lift_laplacian_eq (E := EuclideanSpace ℝ (Fin 4)) hu heven
  have hDim : Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 4 := by simp
  let h : Scalar := fun p => -(first (first u) p + 3*a p + second (second u) p)
  have hEq (p : Plane) (hp : 0 < p.1) : h p = omega p := by
    have hAux : first u p / p.1 = a p := by rw [hA]; exact mul_div_cancel_left₀ _ hp.ne'
    have hP := hPoisson p hp
    unfold axisymmetricLaplacian at hP
    change -(first (first u) p+3*a p+second (second u) p) = _
    rw [← hP]
    have hProd : 3 / p.1 * first u p = 3*a p := by
      calc
        _ = 3 * (first u p / p.1) := by ring
        _ = _ := by rw [hAux]
    rw [hProd]
  have hFirst : ContDiff ℝ 2 (first u) :=
    (hu.fderiv_right (by norm_num : (2 : WithTop ENat)+1 ≤ 4)).clm_apply contDiff_const
  have hSecond : ContDiff ℝ 2 (second u) :=
    (hu.fderiv_right (by norm_num : (2 : WithTop ENat)+1 ≤ 4)).clm_apply contDiff_const
  have h₁ : Continuous (first (first u)) := (hFirst.continuous_fderiv (by norm_num)).clm_apply continuous_const
  have h₂ : Continuous (second (second u)) := (hSecond.continuous_fderiv (by norm_num)).clm_apply continuous_const
  have hh : Continuous h := ((h₁.add (continuous_const.mul ha.continuous)).add h₂).neg
  have hAxis (z : ℝ) : h (0,z) = omega (0,z) := by
    have hl : Continuous (fun r : ℝ => (r,z)) := continuous_id.prodMk continuous_const
    have ht : Tendsto (fun r : ℝ => h (r,z)) (𝓝[>] 0) (𝓝 (h (0,z))) :=
      (hh.comp hl).continuousAt (x := (0 : ℝ)) |>.tendsto.mono_left nhdsWithin_le_nhds
    have ht' : Tendsto (fun r : ℝ => omega (r,z)) (𝓝[>] 0) (𝓝 (omega (0,z))) :=
      (ho.comp hl).continuousAt (x := (0 : ℝ)) |>.tendsto.mono_left nhdsWithin_le_nhds
    have he : (fun r : ℝ => h (r,z)) =ᶠ[𝓝[>] 0] (fun r : ℝ => omega (r,z)) := by
      filter_upwards [self_mem_nhdsWithin] with r hr
      exact hEq (r,z) hr
    exact tendsto_nhds_unique_of_eventuallyEq ht ht' he
  intro q
  rw [hΔ q,hDim]
  rw [show ((4 : ℕ) : ℝ)-1 = 3 by norm_num]
  change h (cylindrical q) = omega (cylindrical q)
  by_cases hq : q.fst = 0
  · simpa [cylindrical,hq] using hAxis q.snd
  · exact hEq _ (norm_pos_iff.mpr hq)

end CriticalEuler.AxisymmetricRadialLift
