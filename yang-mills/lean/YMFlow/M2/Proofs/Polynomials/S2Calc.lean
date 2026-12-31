module

public import YMFlow.M2.Proofs.Polynomials.RDeriv
public import YMFlow.Lib.Taylor.Taylor12

/-!
# Polynomials, helper (Step 2): the gradient of `𝓜_𝓡 f` and its derivative along a link

For a `C²` function `g` of the fine field, `|∂_eg| ≤ Σ_a |Dg[u_a 1_e]|` and the derivative of `X ↦ ∂_eg(Y + X 1_{e'})`
at `0` has norm at most `Σ_{a,c} |D²g[u_c 1_{e'}][u_a 1_e]|`. For `g = Σ_k γ_k p_k r_k` the product rule gives these
derivatives; the bounds are the sums of the products of the absolute values.
-/

@[expose] public section
noncomputable section

namespace YMFlow.M2.Proofs.Polynomials

open YMFlow
open scoped ENNReal

variable {N : ℕ} {L : ℕ+}

/-- The gradient in the basis. -/
theorem coordGrad_eq_sum {g : Field (Torus L) (Lie N) → ℝ} {Y : Field (Torus L) (Lie N)}
    (hg : DifferentiableAt ℝ g Y) (e : Link (Torus L)) :
    coordGrad g Y e = ∑ a, fderiv ℝ g Y (atLink e (lieBasis N a)) • lieBasis N a := by
  conv_lhs => rw [← (lieBasis N).sum_repr' (coordGrad g Y e)]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [YMFlow.Lib.Taylor.inner_coordGrad' hg]

theorem norm_coordGrad_le_sum {g : Field (Torus L) (Lie N) → ℝ} {Y : Field (Torus L) (Lie N)}
    (hg : DifferentiableAt ℝ g Y) (e : Link (Torus L)) :
    ‖coordGrad g Y e‖ ≤ ∑ a, |fderiv ℝ g Y (atLink e (lieBasis N a))| := by
  refine (YMFlow.Lib.SUChart.norm_le_sum_inner _).trans (le_of_eq ?_)
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [YMFlow.Lib.Taylor.inner_coordGrad' hg]

/-- A linear form on the Lie algebra is bounded by its values on the basis. -/
theorem norm_clm_le_basis (ℓ : Lie N →L[ℝ] ℝ) : ‖ℓ‖ ≤ ∑ c, |ℓ (lieBasis N c)| := by
  refine ℓ.opNorm_le_bound (Finset.sum_nonneg fun _ _ => abs_nonneg _) fun X => ?_
  conv_lhs => rw [← (lieBasis N).sum_repr' X]
  rw [map_sum, Real.norm_eq_abs, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun c _ => ?_)
  rw [map_smul, smul_eq_mul, abs_mul, mul_comm]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  refine (abs_real_inner_le_norm _ _).trans ?_
  rw [(lieBasis N).orthonormal.1 c, one_mul]

/-- The derivative along a link of the gradient at another link. -/
theorem hasFDerivAt_coordGrad_line {g : Field (Torus L) (Lie N) → ℝ} (hg : ContDiff ℝ 2 g)
    (Y : Field (Torus L) (Lie N)) (e e' : Link (Torus L)) :
    HasFDerivAt (fun X : Lie N => coordGrad g (Y + atLink e' X) e)
      (∑ a, ((ContinuousLinearMap.apply ℝ ℝ (atLink e (lieBasis N a))).comp
        ((fderiv ℝ (fderiv ℝ g) Y).comp
          (ContinuousLinearMap.single ℝ (fun _ : Link (Torus L) => Lie N) e'))).smulRight (lieBasis N a)) 0 := by
  have hd1 : Differentiable ℝ g := hg.differentiable (by norm_num)
  have hd2 : Differentiable ℝ (fderiv ℝ g) :=
    (hg.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)
  have hfun : (fun X : Lie N => coordGrad g (Y + atLink e' X) e) =
      fun X => ∑ a, fderiv ℝ g (Y + atLink e' X) (atLink e (lieBasis N a)) • lieBasis N a :=
    funext fun X => coordGrad_eq_sum (hd1 _) e
  rw [hfun]
  refine HasFDerivAt.fun_sum fun a _ => ?_
  have hL : HasFDerivAt (fun X : Lie N => Y + atLink e' X)
      (ContinuousLinearMap.single ℝ (fun _ : Link (Torus L) => Lie N) e') 0 := by
    have : (fun X : Lie N => Y + atLink e' X) =
        fun X => Y + ContinuousLinearMap.single ℝ (fun _ : Link (Torus L) => Lie N) e' X := by
      funext X; rfl
    rw [this]
    exact (ContinuousLinearMap.hasFDerivAt _).const_add Y
  have hY : Y + atLink e' (0 : Lie N) = Y := by simp [atLink]
  have hD : HasFDerivAt (fderiv ℝ g) (fderiv ℝ (fderiv ℝ g) Y) (Y + atLink e' (0 : Lie N)) := by
    rw [hY]; exact (hd2 Y).hasFDerivAt
  have hc := HasFDerivAt.comp (g := fderiv ℝ g) (f := fun X : Lie N => Y + atLink e' X) (0 : Lie N) hD hL
  have h2 := ((ContinuousLinearMap.apply ℝ ℝ (atLink e (lieBasis N a))).hasFDerivAt.comp (0 : Lie N) hc).smul_const
    (lieBasis N a)
  exact h2

/-- **The derivative along `e'` of the gradient at `e` is bounded by the second derivatives in the basis.** -/
theorem norm_fderiv_coordGrad_le {g : Field (Torus L) (Lie N) → ℝ} (hg : ContDiff ℝ 2 g)
    (Y : Field (Torus L) (Lie N)) (e e' : Link (Torus L)) :
    ‖fderiv ℝ (fun X : Lie N => coordGrad g (Y + atLink e' X) e) 0‖ ≤
      ∑ a, ∑ c, |fderiv ℝ (fderiv ℝ g) Y (atLink e' (lieBasis N c)) (atLink e (lieBasis N a))| := by
  rw [(hasFDerivAt_coordGrad_line hg Y e e').fderiv]
  refine (norm_sum_le (E := Lie N →L[ℝ] Lie N) _ _).trans (Finset.sum_le_sum fun a _ => ?_)
  rw [ContinuousLinearMap.norm_smulRight_apply, (lieBasis N).orthonormal.1 a, mul_one]
  refine (norm_clm_le_basis _).trans (le_of_eq (Finset.sum_congr rfl fun c _ => ?_))
  rfl

variable {K : Type} [Fintype K]

/-- The first derivative of `Σ_k γ_k p_k r_k`. -/
theorem hasFDerivAt_sum_mul (γ : K → ℝ) (p r : K → Field (Torus L) (Lie N) → ℝ)
    (hp : ∀ k, Differentiable ℝ (p k)) (hr : ∀ k, Differentiable ℝ (r k)) (Y : Field (Torus L) (Lie N)) :
    HasFDerivAt (fun Y => ∑ k, γ k * (p k Y * r k Y))
      (∑ k, γ k • (p k Y • fderiv ℝ (r k) Y + r k Y • fderiv ℝ (p k) Y)) Y :=
  HasFDerivAt.fun_sum fun k _ =>
    (((hp k Y).hasFDerivAt).mul ((hr k Y).hasFDerivAt)).const_mul (γ k)

theorem fderiv_sum_mul (γ : K → ℝ) (p r : K → Field (Torus L) (Lie N) → ℝ)
    (hp : ∀ k, Differentiable ℝ (p k)) (hr : ∀ k, Differentiable ℝ (r k)) :
    fderiv ℝ (fun Y => ∑ k, γ k * (p k Y * r k Y)) =
      fun Y => ∑ k, γ k • (p k Y • fderiv ℝ (r k) Y + r k Y • fderiv ℝ (p k) Y) :=
  funext fun Y => (hasFDerivAt_sum_mul γ p r hp hr Y).fderiv

/-- The derivative of `Y ↦ Dr(Y)h`. -/
theorem hasFDerivAt_fderiv_apply {r : Field (Torus L) (Lie N) → ℝ} (hr : ContDiff ℝ 2 r)
    (Y h : Field (Torus L) (Lie N)) :
    HasFDerivAt (fun Y => fderiv ℝ r Y h)
      ((ContinuousLinearMap.apply ℝ ℝ h).comp (fderiv ℝ (fderiv ℝ r) Y)) Y := by
  have hr2 : Differentiable ℝ (fderiv ℝ r) :=
    (hr.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)
  exact (ContinuousLinearMap.apply ℝ ℝ h).hasFDerivAt.comp Y (hr2 Y).hasFDerivAt

/-- **The second derivative of `Σ_k γ_k p_k r_k`.** -/
theorem fderiv_fderiv_sum_mul (γ : K → ℝ) (p r : K → Field (Torus L) (Lie N) → ℝ)
    (hp : ∀ k, ContDiff ℝ 2 (p k)) (hr : ∀ k, ContDiff ℝ 2 (r k)) (Y h' h : Field (Torus L) (Lie N)) :
    fderiv ℝ (fderiv ℝ (fun Y => ∑ k, γ k * (p k Y * r k Y))) Y h' h =
      ∑ k, γ k * (p k Y * fderiv ℝ (fderiv ℝ (r k)) Y h' h + fderiv ℝ (p k) Y h' * fderiv ℝ (r k) Y h +
        (r k Y * fderiv ℝ (fderiv ℝ (p k)) Y h' h + fderiv ℝ (r k) Y h' * fderiv ℝ (p k) Y h)) := by
  have hp1 : ∀ k, Differentiable ℝ (p k) := fun k => (hp k).differentiable (by norm_num)
  have hr1 : ∀ k, Differentiable ℝ (r k) := fun k => (hr k).differentiable (by norm_num)
  have hg : ContDiff ℝ 2 (fun Y => ∑ k, γ k * (p k Y * r k Y)) :=
    ContDiff.sum fun k _ => contDiff_const.mul ((hp k).mul (hr k))
  have h1 := hasFDerivAt_fderiv_apply hg Y h
  have hφ : (fun Y => fderiv ℝ (fun Y => ∑ k, γ k * (p k Y * r k Y)) Y h) =
      fun Y => ∑ k, γ k * (p k Y * fderiv ℝ (r k) Y h + r k Y * fderiv ℝ (p k) Y h) := by
    funext Y
    rw [fderiv_sum_mul γ p r hp1 hr1]
    simp only [_root_.sum_apply, _root_.smul_apply, _root_.add_apply, smul_eq_mul]
  rw [hφ] at h1
  have hk : ∀ k, HasFDerivAt (fun Y => γ k * (p k Y * fderiv ℝ (r k) Y h + r k Y * fderiv ℝ (p k) Y h))
      (γ k • ((p k Y • (ContinuousLinearMap.apply ℝ ℝ h).comp (fderiv ℝ (fderiv ℝ (r k)) Y) +
        fderiv ℝ (r k) Y h • fderiv ℝ (p k) Y) +
        (r k Y • (ContinuousLinearMap.apply ℝ ℝ h).comp (fderiv ℝ (fderiv ℝ (p k)) Y) +
          fderiv ℝ (p k) Y h • fderiv ℝ (r k) Y))) Y := fun k =>
    ((((hp1 k Y).hasFDerivAt.mul (hasFDerivAt_fderiv_apply (hr k) Y h)).add
      ((hr1 k Y).hasFDerivAt.mul (hasFDerivAt_fderiv_apply (hp k) Y h))).const_mul (γ k))
  have h2 := HasFDerivAt.fun_sum (u := Finset.univ) (x := Y) fun k _ => hk k
  have h3 := h1.unique h2
  have h4 := congrArg (fun T => T h') h3
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply, _root_.sum_apply,
    _root_.smul_apply, _root_.add_apply, smul_eq_mul] at h4
  rw [h4]
  refine Finset.sum_congr rfl fun k _ => ?_
  ring

/-- **The bound of the gradient of `Σ_k γ_k p_k r_k`.** -/
theorem norm_coordGrad_sum_mul_le (γ : K → ℝ) (p r : K → Field (Torus L) (Lie N) → ℝ)
    (hp : ∀ k, Differentiable ℝ (p k)) (hr : ∀ k, Differentiable ℝ (r k)) (Y : Field (Torus L) (Lie N))
    (e : Link (Torus L)) :
    ‖coordGrad (fun Y => ∑ k, γ k * (p k Y * r k Y)) Y e‖ ≤
      ∑ a, ∑ k, |γ k| * (|fderiv ℝ (p k) Y (atLink e (lieBasis N a))| * |r k Y| +
        |p k Y| * |fderiv ℝ (r k) Y (atLink e (lieBasis N a))|) := by
  refine (norm_coordGrad_le_sum (hasFDerivAt_sum_mul γ p r hp hr Y).differentiableAt e).trans
    (Finset.sum_le_sum fun a _ => ?_)
  rw [(hasFDerivAt_sum_mul γ p r hp hr Y).fderiv]
  simp only [_root_.sum_apply, _root_.smul_apply, _root_.add_apply, smul_eq_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => ?_)
  rw [abs_mul]
  refine mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (le_of_eq ?_)) (abs_nonneg _)
  rw [abs_mul, abs_mul]
  ring

/-- **The bound of the derivative along `e'` of the gradient at `e` of `Σ_k γ_k p_k r_k`.** -/
theorem norm_fderiv_coordGrad_sum_mul_le (γ : K → ℝ) (p r : K → Field (Torus L) (Lie N) → ℝ)
    (hp : ∀ k, ContDiff ℝ 2 (p k)) (hr : ∀ k, ContDiff ℝ 2 (r k)) (Y : Field (Torus L) (Lie N))
    (e e' : Link (Torus L)) :
    ‖fderiv ℝ (fun X : Lie N => coordGrad (fun Y => ∑ k, γ k * (p k Y * r k Y)) (Y + atLink e' X) e) 0‖ ≤
      ∑ a, ∑ c, ∑ k, |γ k| *
        (|p k Y| * |fderiv ℝ (fderiv ℝ (r k)) Y (atLink e' (lieBasis N c)) (atLink e (lieBasis N a))| +
          |fderiv ℝ (p k) Y (atLink e' (lieBasis N c))| * |fderiv ℝ (r k) Y (atLink e (lieBasis N a))| +
          (|r k Y| * |fderiv ℝ (fderiv ℝ (p k)) Y (atLink e' (lieBasis N c)) (atLink e (lieBasis N a))| +
            |fderiv ℝ (r k) Y (atLink e' (lieBasis N c))| * |fderiv ℝ (p k) Y (atLink e (lieBasis N a))|)) := by
  have hg : ContDiff ℝ 2 (fun Y => ∑ k, γ k * (p k Y * r k Y)) :=
    ContDiff.sum fun k _ => contDiff_const.mul ((hp k).mul (hr k))
  refine (norm_fderiv_coordGrad_le hg Y e e').trans (Finset.sum_le_sum fun a _ =>
    Finset.sum_le_sum fun c _ => ?_)
  rw [fderiv_fderiv_sum_mul γ p r hp hr]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => ?_)
  rw [abs_mul]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (le_of_eq ?_))
    ((abs_add_le _ _).trans (le_of_eq ?_)))
  · rw [abs_mul, abs_mul]
  · rw [abs_mul, abs_mul]

end YMFlow.M2.Proofs.Polynomials
