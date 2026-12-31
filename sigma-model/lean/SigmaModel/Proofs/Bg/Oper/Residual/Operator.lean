module

public import SigmaModel.Statements.Bg.Oper.HilbertResidual

/-!
# Bounded linear residual selection and uniqueness

For `ResidualOperator` and `ResidualUnique`, the weak equation at L4730–L4747 is solved
by projection onto a rescaled graph. This also gives the linear dependence used at L5735–L5740
and L5869.
-/

public section

open RCLike
open scoped InnerProductSpace

namespace SigmaModel.Bg

open HilbertResidual

variable {𝕜 E F : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F]

private noncomputable def scaleSnd (a : 𝕜) : WithLp 2 (E × F) →L[𝕜] WithLp 2 (E × F) :=
  let e := WithLp.prodContinuousLinearEquiv 2 𝕜 E F
  e.symm.toContinuousLinearMap ∘L
    ((ContinuousLinearMap.id 𝕜 E).prodMap (a • ContinuousLinearMap.id 𝕜 F)) ∘L
    e.toContinuousLinearMap

private theorem scaleSnd_apply (a : 𝕜) (p : WithLp 2 (E × F)) :
    scaleSnd a p = WithLp.toLp 2 (p.fst, a • p.snd) := rfl

theorem ResidualOperator.proof : ResidualOperator.Stmt := by
  intro 𝕜 _ E _ _ _ F _ _ _ G hG μ hμ
  let a : 𝕜 := (Real.sqrt μ : ℝ)
  have ha : a ≠ 0 := ofReal_ne_zero.mpr (Real.sqrt_pos.2 hμ).ne'
  have hmul : (μ : 𝕜) * a⁻¹ = a := by
    have hs : a * a = (μ : 𝕜) := by
      dsimp [a]
      rw [← ofReal_mul, Real.mul_self_sqrt hμ.le]
    rw [← hs, mul_assoc, mul_inv_cancel₀ ha, mul_one]
  let K := G.comap (scaleSnd a).toLinearMap
  have hK : IsClosed (K : Set (WithLp 2 (E × F))) := hG.preimage (scaleSnd a).continuous
  let : CompleteSpace K := hK.completeSpace_coe
  let incl := (WithLp.prodContinuousLinearEquiv 2 𝕜 E F).symm.toContinuousLinearMap ∘L
    ContinuousLinearMap.inl 𝕜 E F
  refine ⟨scaleSnd a⁻¹ ∘L K.starProjection ∘L incl, fun U => ?_⟩
  let p := K.starProjection (incl U)
  change IsResidual G μ U p.fst (a⁻¹ • p.snd)
  constructor
  · have hp : scaleSnd a p ∈ G := K.starProjection_apply_mem (incl U)
    simpa only [scaleSnd_apply, smul_smul, hmul] using hp
  · intro w hw
    let w' := scaleSnd a⁻¹ w
    have hw' : w' ∈ K := by
      change scaleSnd a w' ∈ G
      rw [scaleSnd_apply, show w'.fst = w.fst from rfl,
        show w'.snd = a⁻¹ • w.snd from rfl, smul_smul, mul_inv_cancel₀ ha, one_smul]
      exact hw
    have h := Submodule.starProjection_inner_eq_zero (incl U) w' hw'
    rw [WithLp.prod_inner_apply] at h
    change ⟪U - p.fst, w.fst⟫_𝕜 + ⟪(0 : F) - p.snd, a⁻¹ • w.snd⟫_𝕜 = 0 at h
    rw [zero_sub, inner_neg_left, inner_smul_right, ← sub_eq_add_neg] at h
    simpa only [inner_smul_left, map_inv₀, show starRingEnd 𝕜 a = a from conj_ofReal _] using
      sub_eq_zero.mp h

private theorem residual_pair_eq
    {G : Submodule 𝕜 (WithLp 2 (E × F))} {μ : ℝ} {U : E}
    {p q : E × F} (hμ : 0 < μ)
    (hp : IsResidual G μ U p.1 p.2) (hq : IsResidual G μ U q.1 q.2) :
    p = q := by
  let w := WithLp.toLp 2 (p.1 - q.1, (μ : 𝕜) • (p.2 - q.2))
  have hw : w ∈ G := by
    have hdiff : w = WithLp.toLp 2 (p.1, (μ : 𝕜) • p.2) -
        WithLp.toLp 2 (q.1, (μ : 𝕜) • q.2) := by
      change WithLp.toLp 2 (p.1 - q.1, (μ : 𝕜) • (p.2 - q.2)) =
        WithLp.toLp 2 (p.1 - q.1, (μ : 𝕜) • p.2 - (μ : 𝕜) • q.2)
      rw [smul_sub]
    rw [hdiff]
    exact G.sub_mem hp.mem hq.mem
  have h₁ := hp.adj w hw
  have h₂ := hq.adj w hw
  have h : ⟪p.1 - q.1, p.1 - q.1⟫_𝕜 +
      (μ : 𝕜) * ⟪p.2 - q.2, p.2 - q.2⟫_𝕜 = 0 := by
    change ⟪U - p.1, p.1 - q.1⟫_𝕜 = ⟪p.2, (μ : 𝕜) • (p.2 - q.2)⟫_𝕜 at h₁
    change ⟪U - q.1, p.1 - q.1⟫_𝕜 = ⟪q.2, (μ : 𝕜) • (p.2 - q.2)⟫_𝕜 at h₂
    simp only [inner_sub_left, inner_smul_right] at h₁ h₂ ⊢
    linear_combination h₂ - h₁
  have hs : ‖p.1 - q.1‖ ^ 2 + μ * ‖p.2 - q.2‖ ^ 2 = 0 := by
    simpa only [map_add, re_ofReal_mul, inner_self_eq_norm_sq, map_zero] using congrArg re h
  have hE : ‖p.1 - q.1‖ ^ 2 = 0 := by
    linarith only [hs, sq_nonneg ‖p.1 - q.1‖, mul_nonneg hμ.le (sq_nonneg ‖p.2 - q.2‖)]
  have hF : ‖p.2 - q.2‖ ^ 2 = 0 := by
    rw [hE, zero_add] at hs
    exact (mul_eq_zero.mp hs).resolve_left hμ.ne'
  exact Prod.ext
    (sub_eq_zero.mp (norm_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp hE)))
    (sub_eq_zero.mp (norm_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp hF)))

theorem ResidualUnique.proof : ResidualUnique.Stmt := by
  intro 𝕜 _ E _ _ _ F _ _ _ G hG μ U hμ
  obtain ⟨R, hR⟩ := ResidualOperator.proof 𝕜 E F G hG μ hμ
  exact ⟨(R U).ofLp, hR U, fun q hq => residual_pair_eq hμ hq (hR U)⟩

end SigmaModel.Bg
