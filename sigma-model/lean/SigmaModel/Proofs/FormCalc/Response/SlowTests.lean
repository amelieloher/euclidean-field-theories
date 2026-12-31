module

public import SigmaModel.Statements.FormCalc.CostForms
import SigmaModel.Proofs.Bg.Forms.Graph.ExtGraphComplex
import SigmaModel.Proofs.Bg.Forms.Penalty.ConstantSpeed
import SigmaModel.Proofs.Bg.Forms.Penalty.MinPairResidual
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Resolvent tests for the rotation cost

Proof of `FormCalc.SlowTests` for the resolvent version of L4792–L4796 and L4940.
-/

public section

open MeasureTheory
open scoped InnerProductSpace

namespace SigmaModel

open FormCalc Bg

namespace FormCalc.Response

variable {𝕜 E F : Type} [RCLike 𝕜]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [CompleteSpace F]

private theorem minPair_snd_and_residual_bound
    (G : Submodule 𝕜 (WithLp 2 (E × F))) [G.HasOrthogonalProjection] (U : E) :
    ‖(minPair G U).snd‖ ≤ ‖U‖ / 2 ∧ ‖U - (minPair G U).fst‖ ≤ ‖U‖ := by
  let m := minPair G U
  have hv := (MinPairResidual.proof 𝕜 E F G U).2.2.2
  rw [WithLp.prod_norm_sq_eq_of_L2] at hv
  change ‖m.fst‖ ^ 2 + ‖m.snd‖ ^ 2 = RCLike.re ⟪U, m.fst⟫_𝕜 at hv
  have hc := re_inner_le_norm (𝕜 := 𝕜) U m.fst
  change ‖m.snd‖ ≤ ‖U‖ / 2 ∧ ‖U - m.fst‖ ≤ ‖U‖
  refine ⟨(sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_,
    (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_⟩
  · nlinarith [sq_nonneg (‖m.fst‖ - ‖U‖ / 2)]
  · rw [norm_sub_sq (𝕜 := 𝕜), ← hv]
    nlinarith [sq_nonneg ‖m.fst‖, sq_nonneg ‖m.snd‖]


end FormCalc.Response

open FormCalc.Response

/-- The slow resolvent bounds the first two exterior derivatives in the graph sense. -/
theorem FormCalc.SlowTests.proof : FormCalc.SlowTests.Stmt := by
  intro 𝕜 _ ι _ n p ν _ β r hβ hr G K
  let c := r / Real.sqrt β
  have hc : 0 < c := div_pos hr (Real.sqrt_pos.2 hβ)
  have hinv : c⁻¹ = Real.sqrt β / r := inv_div _ _
  let H := extGraph 𝕜 ν (fun _ => c) p
  constructor
  · intro Φ Ψ
    have h := H.inner_starProjection_left_eq_right
      (WithLp.toLp 2 (Φ, (0 : FormSp 𝕜 ν (p + 1))))
      (WithLp.toLp 2 (Ψ, (0 : FormSp 𝕜 ν (p + 1))))
    rw [WithLp.prod_inner_apply, WithLp.prod_inner_apply] at h
    change ⟪K Φ, Ψ⟫_𝕜 + ⟪(minPair H Φ).snd, 0⟫_𝕜 =
      ⟪Φ, K Ψ⟫_𝕜 + ⟪0, (minPair H Ψ).snd⟫_𝕜 at h
    simpa only [inner_zero_left, inner_zero_right, add_zero] using h
  · intro Φ
    let m := minPair H Φ
    have hcontract : ‖m‖ ≤ ‖Φ‖ := by
      change ‖H.starProjection (WithLp.toLp 2 (Φ, 0))‖ ≤ _
      simpa only [WithLp.norm_toLp_fst] using
        H.norm_starProjection_apply_le (WithLp.toLp 2 (Φ, (0 : FormSp 𝕜 ν (p + 1))))
    refine ⟨(WithLp.norm_fst_le _ m).trans hcontract, ?_, ?_⟩
    · intro hker
      have hker' := (Penalty.constSpeed_mem_iff c hc.ne' Φ 0).1 hker
      rw [smul_zero] at hker'
      exact congrArg WithLp.fst (Submodule.starProjection_eq_self_iff.2 hker')
    · let T := ((c⁻¹ : ℝ) : 𝕜) • m.snd
      let Z := ((c⁻¹ ^ 2 : ℝ) : 𝕜) • (Φ - m.fst)
      have hres := (MinPairResidual.proof 𝕜 _ _ H Φ).1
      have hT : WithLp.toLp 2 (m.fst, T) ∈ G := by
        apply (Penalty.constSpeed_mem_iff c hc.ne' _ _).2
        have he : (c : 𝕜) • T = m.snd := by
          dsimp only [T]
          rw [smul_smul, ← RCLike.ofReal_mul, mul_inv_cancel₀ hc.ne',
            RCLike.ofReal_one, one_smul]
        rw [he]
        simpa only [RCLike.ofReal_one, one_smul] using hres.mem
      refine ⟨T, Z, hT, (ExtGraphComplex.proof 𝕜 ι n p ν (fun _ => 1)).1 _ _ hT, ?_, ?_, ?_⟩
      · intro w hw
        have he := hres.adj _ ((Penalty.constSpeed_mem_iff c hc.ne' _ _).1 hw)
        change ⟪Φ - m.fst, w.fst⟫_𝕜 = ⟪m.snd, (c : 𝕜) • w.snd⟫_𝕜 at he
        change ⟪Z, w.fst⟫_𝕜 = ⟪T, w.snd⟫_𝕜
        have hscalar : c⁻¹ ^ 2 * c = c⁻¹ := by
          rw [pow_two, mul_assoc, inv_mul_cancel₀ hc.ne', mul_one]
        dsimp only [Z, T]
        rw [inner_smul_left (Φ - m.fst) w.fst (((c⁻¹ ^ 2 : ℝ) : 𝕜)),
          inner_smul_left m.snd w.snd (((c⁻¹ : ℝ) : 𝕜)),
          RCLike.conj_ofReal, RCLike.conj_ofReal, he,
          inner_smul_right m.snd w.snd (c : 𝕜), ← mul_assoc, ← RCLike.ofReal_mul, hscalar]
      · have hb := (minPair_snd_and_residual_bound H Φ).1
        change ‖m.snd‖ ≤ ‖Φ‖ / 2 at hb
        change ‖((c⁻¹ : ℝ) : 𝕜) • m.snd‖ ≤ _
        rw [norm_smul, RCLike.norm_ofReal, abs_of_pos (inv_pos.mpr hc)]
        calc
          _ ≤ c⁻¹ * (‖Φ‖ / 2) := mul_le_mul_of_nonneg_left hb (inv_nonneg.mpr hc.le)
          _ = _ := by
            rw [hinv]
            field_simp [hr.ne']
      · have hb := (minPair_snd_and_residual_bound H Φ).2
        change ‖Φ - m.fst‖ ≤ ‖Φ‖ at hb
        change ‖((c⁻¹ ^ 2 : ℝ) : 𝕜) • (Φ - m.fst)‖ ≤ _
        rw [norm_smul, RCLike.norm_ofReal, abs_of_nonneg (sq_nonneg c⁻¹),
          hinv, div_pow, Real.sq_sqrt hβ.le]
        exact mul_le_mul_of_nonneg_left hb (div_nonneg hβ.le (sq_nonneg _))

end SigmaModel
