module

public import SigmaModel.Statements.Bg.Forms.Links
import SigmaModel.Proofs.Bg.Forms.Graph.ExtGraphSpeeds

/-!
# Exterior graph at constant speed

Rescaling of the derivative and its adjoint for `Bg.PenaltySpeed` and `Bg.LinkCosts`
(L228–L239, L4732–L4735, L5735).
-/

public section

open MeasureTheory
open scoped InnerProductSpace

namespace SigmaModel.Bg.Penalty

open FormCalc

variable {𝕜 : Type} [RCLike 𝕜] {ι : Type} [Fintype ι] {n p : ℕ}
  {ν : Measure (Config ι n)}

private theorem constantLabelMul (c : ℝ) (V : FormSp 𝕜 ν p) :
    IsLabelMul (fun _ => ∏ _ : Fin p, c) V ((c : 𝕜) ^ p • V) := by
  filter_upwards [Lp.coeFn_smul ((c : 𝕜) ^ p) V.val] with q hq I
  change (((c : 𝕜) ^ p • V.val) q) I = _ * V.val q I
  rw [hq]
  simp

variable [IsFiniteMeasure ν]

/-- Multiplying the speed by a nonzero constant scales just the output of the graph. -/
theorem constSpeed_mem_iff (c : ℝ) (hc : c ≠ 0) (V : FormSp 𝕜 ν p)
    (T : FormSp 𝕜 ν (p + 1)) :
    WithLp.toLp 2 (V, T) ∈ extGraph 𝕜 ν (fun _ => 1) p ↔
      WithLp.toLp 2 (V, (c : 𝕜) • T) ∈ extGraph 𝕜 ν (fun _ => c) p := by
  let G := extGraph 𝕜 ν (fun _ => c) p
  let a : 𝕜 := (c : 𝕜) ^ p
  have ha : a ≠ 0 := pow_ne_zero _ (by exact_mod_cast hc)
  have h := (ExtGraphSpeeds.proof 𝕜 ι n p ν (fun _ => c) (fun _ => hc)
    V (a • V) T ((c : 𝕜) ^ (p + 1) • T) (constantLabelMul c V) (constantLabelMul c T)).1
  rw [h, pow_succ, mul_smul]
  change a • WithLp.toLp 2 (V, (c : 𝕜) • T) ∈ G ↔ _
  exact G.smul_mem_iff ha

/-- At constant real speed the adjoint scales by the same constant. -/
theorem constSpeed_adjoint_iff (c : ℝ) (hc : c ≠ 0) (T : FormSp 𝕜 ν (p + 1))
    (V : FormSp 𝕜 ν p) :
    GraphAdjoint (extGraph 𝕜 ν (fun _ => c) p) T V ↔
      GraphAdjoint (extGraph 𝕜 ν (fun _ => 1) p) ((c : 𝕜) • T) V := by
  constructor
  · intro h w hw
    have he := h _ ((constSpeed_mem_iff c hc w.fst w.snd).1 hw)
    change ⟪V, w.fst⟫_𝕜 = ⟪T, (c : 𝕜) • w.snd⟫_𝕜 at he
    change ⟪V, w.fst⟫_𝕜 = ⟪(c : 𝕜) • T, w.snd⟫_𝕜
    rw [inner_smul_left T w.snd (c : 𝕜), RCLike.conj_ofReal]
    rwa [inner_smul_right T w.snd (c : 𝕜)] at he
  · intro h w hw
    have hw' : WithLp.toLp 2 (w.fst, ((c⁻¹ : ℝ) : 𝕜) • w.snd) ∈
        extGraph 𝕜 ν (fun _ => 1) p := by
      apply (constSpeed_mem_iff c hc _ _).2
      rw [smul_smul, ← RCLike.ofReal_mul, mul_inv_cancel₀ hc, RCLike.ofReal_one, one_smul]
      exact hw
    have he := h _ hw'
    change ⟪V, w.fst⟫_𝕜 = ⟪(c : 𝕜) • T, ((c⁻¹ : ℝ) : 𝕜) • w.snd⟫_𝕜 at he
    rwa [inner_smul_left T (((c⁻¹ : ℝ) : 𝕜) • w.snd) (c : 𝕜),
      inner_smul_right T w.snd ((c⁻¹ : ℝ) : 𝕜), RCLike.conj_ofReal, ← mul_assoc,
      ← RCLike.ofReal_mul, mul_inv_cancel₀ hc, RCLike.ofReal_one, one_mul] at he

end SigmaModel.Bg.Penalty
