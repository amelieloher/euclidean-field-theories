module

public import SigmaModel.Statements.Bg.Forms.Links
import SigmaModel.Proofs.Bg.Forms.Penalty.ConstantSpeed
import SigmaModel.Proofs.Bg.Forms.Penalty.MinPairResidual
import SigmaModel.Proofs.Bg.Oper.Residual.Operator
import SigmaModel.Proofs.Bg.Oper.Residual.Variational

/-!
# Positive penalties as constant speeds

Proof of `Bg.PenaltySpeed` for the penalty in L374, the residual equations at
L4732–L4735, and the weighted derivative at L5735.
-/

public section

open MeasureTheory

namespace SigmaModel.Bg

open FormCalc Penalty

theorem PenaltySpeed.proof : PenaltySpeed.Stmt := by
  intro 𝕜 _ ι _ n p ν _ μ hμ U
  let s := Real.sqrt μ
  have hs : 0 < s := Real.sqrt_pos.2 hμ
  have hss : s * s = μ := by simpa only [pow_two] using Real.sq_sqrt hμ.le
  let G := extGraph 𝕜 ν (fun _ => 1) p
  let H := extGraph 𝕜 ν (fun _ => s⁻¹) p
  let m := minPair H U
  let T₀ := ((s⁻¹ : ℝ) : 𝕜) • m.snd
  have hres := (MinPairResidual.proof 𝕜 _ _ H U).1
  have hres₀ : HilbertResidual.IsResidual G μ U m.fst T₀ := by
    constructor
    · apply (constSpeed_mem_iff s⁻¹ (inv_ne_zero hs.ne') _ _).2
      have hscale : ((s⁻¹ : ℝ) : 𝕜) • (μ : 𝕜) • T₀ = m.snd := by
        dsimp [T₀]
        rw [smul_smul, smul_smul, ← RCLike.ofReal_mul, ← RCLike.ofReal_mul, ← hss,
          ← mul_assoc, inv_mul_cancel₀ hs.ne', one_mul, mul_inv_cancel₀ hs.ne',
          RCLike.ofReal_one, one_smul]
      rw [hscale]
      simpa only [RCLike.ofReal_one, one_smul] using hres.mem
    · exact (constSpeed_adjoint_iff s⁻¹ (inv_ne_zero hs.ne') m.snd _).1 hres.adj
  have hT : (s : 𝕜) • T₀ = m.snd := by
    rw [show T₀ = ((s⁻¹ : ℝ) : 𝕜) • m.snd from rfl, smul_smul, ← RCLike.ofReal_mul,
      mul_inv_cancel₀ hs.ne', RCLike.ofReal_one, one_smul]
  have hnorm : μ * ‖T₀‖ ^ 2 = ‖m.snd‖ ^ 2 := by
    calc
      μ * ‖T₀‖ ^ 2 = ‖(s : 𝕜) • T₀‖ ^ 2 := by
        rw [norm_smul (s : 𝕜) T₀, RCLike.norm_ofReal, abs_of_pos hs, mul_pow, pow_two s, hss]
      _ = ‖m.snd‖ ^ 2 := congrArg (fun z => ‖z‖ ^ 2) hT
  change HilbertResidual.cost G μ U = ‖m‖ ^ 2 ∧
    ∀ Y T, HilbertResidual.IsResidual G μ U Y T ↔ Y = m.fst ∧ (s : 𝕜) • T = m.snd
  refine ⟨?_, ?_⟩
  · rw [(ResidualValue.proof 𝕜 _ _ G μ U m.fst T₀ hμ hres₀).2.1,
      WithLp.prod_norm_sq_eq_of_L2, hnorm]
  · intro Y T
    obtain ⟨P, _, huniq⟩ := ResidualUnique.proof 𝕜 _ _ G
      (Submodule.isClosed_topologicalClosure _) μ U hμ
    constructor
    · intro h
      have he : (Y, T) = (m.fst, T₀) := (huniq (Y, T) h).trans (huniq (m.fst, T₀) hres₀).symm
      exact ⟨congrArg Prod.fst he, (congrArg (fun Q => (s : 𝕜) • Q.2) he).trans hT⟩
    · rintro ⟨rfl, ht⟩
      have he : T = T₀ := by
        rw [← hT] at ht
        apply (smul_right_injective _ (by exact_mod_cast hs.ne' : (s : 𝕜) ≠ 0)) ht
      simpa only [he] using hres₀

end SigmaModel.Bg
