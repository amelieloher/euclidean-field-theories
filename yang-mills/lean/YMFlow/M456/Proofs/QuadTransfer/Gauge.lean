module

public import YMFlow.Lib.Taylor.Taylor01
public import YMFlow.Lib.Haar.Haar05
public import YMFlow.Paper.Defs.S13

/-!
# l.quadtransfer: gauge covariance of gradients and Hessians

For a gauge transformation `g` under which `F` is invariant, `∂F(gU)_e = Ad_{g(e.1)} ∂F(U)_e`; so the Gram
matrices `Σ_c ∂_cF ∂_cF'` take the same value at `U` and `gU`. For gauge invariant `H`,
`Hess H(gU)(Ad_g B) = Hess H(U)(B)`. The tree gauge is `1` at the root (`torusTreeGauge_root`).
-/

@[expose] public section

noncomputable section

namespace YMFlow.M456.Proofs.QuadTransfer

open YMFlow YMFlow.Lib.Haar

variable {N : ℕ} {L : ℕ+}

theorem toDual_symm_comp_lie (φ : Lie N →L[ℝ] ℝ) (A : Lie N ≃ₗᵢ[ℝ] Lie N) :
    (InnerProductSpace.toDual ℝ (Lie N)).symm (φ.comp (A.toContinuousLinearEquiv : Lie N →L[ℝ] Lie N)) =
      A.symm ((InnerProductSpace.toDual ℝ (Lie N)).symm φ) := by
  apply (InnerProductSpace.toDual ℝ (Lie N)).injective
  ext X
  simp only [InnerProductSpace.toDual_apply_apply, LinearIsometryEquiv.apply_symm_apply,
    ContinuousLinearMap.comp_apply]
  rw [← LinearIsometryEquiv.inner_map_map A, LinearIsometryEquiv.apply_symm_apply,
    ← InnerProductSpace.toDual_apply_apply, LinearIsometryEquiv.apply_symm_apply]
  rfl

/-- **Covariance of the gradient** under a gauge transformation that leaves `F` invariant. -/
theorem lieGrad_gaugeAct {F : Field (Torus L) (SU N) → ℝ} {g : Gauge (Torus L) N}
    (hF : ∀ U, F (gaugeAct g U) = F U) (U : Field (Torus L) (SU N)) (e : Link (Torus L)) :
    lieGrad F (gaugeAct g U) e = adSU (g e.1) (lieGrad F U e) := by
  set A := (YMFlow.Lib.Taylor.adLI (g e.1)⁻¹).toContinuousLinearEquiv with hA
  have key : (fun X : Lie N => F (expMul (atLink e X) (gaugeAct g U))) =
      (fun X : Lie N => F (expMul (atLink e X) U)) ∘ A := by
    funext X
    simp only [Function.comp, hA]
    rw [← YMFlow.Lib.Taylor.gaugeAct_expMul_Byparts g U e X, hF]
    rfl
  unfold lieGrad
  rw [key, ContinuousLinearEquiv.comp_right_fderiv]
  have h0 : A 0 = 0 := map_zero A
  rw [h0, hA, toDual_symm_comp_lie]
  show adSU (g e.1)⁻¹⁻¹ _ = _
  rw [inv_inv]

theorem vD_eq_inner_lieGrad {F : Field (Torus L) (SU N) → ℝ} (hF : HS.IsSmooth F) (U : Field (Torus L) (SU N))
    (c : HS.VecIdx (Link (Torus L)) N) : vD F c U = inner ℝ (lieGrad F U c.1) (lieBasis N c.2) := by
  have h := inner_grad hF U c.1 (lieBasis N c.2)
  have e1 : lieGrad F U c.1 = HS.grad F U c.1 := rfl
  have e2 : vD F c U = HS.vDeriv F U (Pi.single c.1 (lieBasis N c.2)) := rfl
  rw [e1, e2, h]

/-- The Gram sum of the frame derivatives at one link is an inner product of gradients. -/
theorem sum_vD_mul_vD {F F' : Field (Torus L) (SU N) → ℝ} (hF : HS.IsSmooth F) (hF' : HS.IsSmooth F')
    (U : Field (Torus L) (SU N)) (e : Link (Torus L)) :
    ∑ b : LieIdx N, vD F (e, b) U * vD F' (e, b) U = inner ℝ (lieGrad F U e) (lieGrad F' U e) := by
  have h : ∀ b : LieIdx N, vD F (e, b) U * vD F' (e, b) U =
      inner ℝ (lieGrad F U e) (lieBasis N b) * inner ℝ (lieBasis N b) (lieGrad F' U e) := by
    intro b
    rw [vD_eq_inner_lieGrad hF U (e, b), vD_eq_inner_lieGrad hF' U (e, b), real_inner_comm (lieGrad F' U e)]
  rw [Finset.sum_congr rfl fun b _ => h b]
  exact (lieBasis N).sum_inner_mul_inner _ _

/-- **The Gram matrix of the frame derivatives is invariant** under a gauge transformation that leaves
both functions invariant. -/
theorem gram_gaugeAct {F F' : Field (Torus L) (SU N) → ℝ} (hF : HS.IsSmooth F) (hF' : HS.IsSmooth F')
    {g : Gauge (Torus L) N} (hgF : ∀ U, F (gaugeAct g U) = F U) (hgF' : ∀ U, F' (gaugeAct g U) = F' U)
    (U : Field (Torus L) (SU N)) :
    ∑ c : HS.VecIdx (Link (Torus L)) N, vD F c (gaugeAct g U) * vD F' c (gaugeAct g U) =
      ∑ c : HS.VecIdx (Link (Torus L)) N, vD F c U * vD F' c U := by
  have h : ∀ V : Field (Torus L) (SU N), ∑ c : HS.VecIdx (Link (Torus L)) N, vD F c V * vD F' c V =
      ∑ e : Link (Torus L), inner ℝ (lieGrad F V e) (lieGrad F' V e) := by
    intro V
    rw [Fintype.sum_prod_type (f := fun c : HS.VecIdx (Link (Torus L)) N => vD F c V * vD F' c V)]
    exact Fintype.sum_congr _ _ fun e => sum_vD_mul_vD hF hF' V e
  rw [h, h]
  refine Fintype.sum_congr _ _ fun e => ?_
  rw [lieGrad_gaugeAct hgF, lieGrad_gaugeAct hgF']
  exact (YMFlow.Lib.Taylor.adLI (g e.1)).inner_map_map (lieGrad F U e) (lieGrad F' U e)

theorem expMul_gaugeAct (g : Gauge (Torus L) N) (U : Field (Torus L) (SU N)) (B : Field (Torus L) (Lie N))
    (t : ℝ) : HS.expMul (t • fun e => adSU (g e.1) (B e)) (gaugeAct g U) =
      gaugeAct g (HS.expMul (t • B) U) := by
  funext e
  simp only [HS.expMul, gaugeAct, Pi.smul_apply, ← YMFlow.Lib.SUChart.adSU_smul,
    YMFlow.Lib.SUChart.expSU_adSU]
  group

/-- **Covariance of the Hessian** of a gauge invariant function. -/
theorem vHess_gaugeAct {H : Field (Torus L) (SU N) → ℝ} (hH : GaugeInv H) (g : Gauge (Torus L) N)
    (U : Field (Torus L) (SU N)) (B : Field (Torus L) (Lie N)) :
    HS.vHess H (gaugeAct g U) (fun e => adSU (g e.1) (B e)) = HS.vHess H U B := by
  unfold HS.vHess
  congr 1
  funext t
  rw [expMul_gaugeAct, hH]

/-- The gradient field of a gauge invariant function is covariant. -/
theorem gradField_gaugeAct {Φ : Field (Torus L) (SU N) → ℝ} (hΦ : GaugeInv Φ) (g : Gauge (Torus L) N)
    (U : Field (Torus L) (SU N)) :
    gradField Φ (gaugeAct g U) = fun e => adSU (g e.1) (gradField Φ U e) :=
  funext fun e => lieGrad_gaugeAct (fun U => hΦ g U) U e

/-- `Hess H(U)(∂Φ(U))` is the same at `U` and `gU`. -/
theorem vHess_gradField_gaugeAct {H Φ : Field (Torus L) (SU N) → ℝ} (hH : GaugeInv H) (hΦ : GaugeInv Φ)
    (g : Gauge (Torus L) N) (U : Field (Torus L) (SU N)) :
    HS.vHess H (gaugeAct g U) (gradField Φ (gaugeAct g U)) = HS.vHess H U (gradField Φ U) := by
  rw [gradField_gaugeAct hΦ, vHess_gaugeAct hH]

/-- The tree gauge is `1` at the root. -/
theorem torusTreeGauge_root (R : ℕ) (U : Field (Torus L) (SU N)) :
    torusTreeGauge (0 : Pt (Torus L)) R U 0 = 1 := by
  unfold torusTreeGauge
  have hz : (fun i => ((0 : Pt (Torus L)) i - (0 : Pt (Torus L)) i).valMinAbs) = (0 : Pt ℤ) := by
    funext i; simp
  simp only [hz]
  have hc : InCube 0 R (0 : Pt ℤ) := fun a => by simp
  rw [if_pos hc]
  simp [pathProd, segProd, segPos]

end YMFlow.M456.Proofs.QuadTransfer
