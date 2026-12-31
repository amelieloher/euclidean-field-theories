module

public import SigmaModel.Proofs.FormCalc.TwoRotations.ResidualScales
public import SigmaModel.Defs.FormCalc.Box
import SigmaModel.Proofs.Bg.Forms.Penalty.ConstantSpeed
import SigmaModel.Proofs.Bg.Forms.Penalty.MinPairResidual

/-!
# The residuals of the scaled exterior graphs
For TwoRotations and RotationScore (L4842–L4847, L5935–L5938).
-/

@[expose] public section

open MeasureTheory
open scoped InnerProductSpace

namespace SigmaModel.FormCalc.TwoRotations

variable {𝕜 ι : Type} [RCLike 𝕜] [Fintype ι] {n p : ℕ}
  {ν : Measure (Config ι n)} [IsFiniteMeasure ν]

open Bg

private theorem constant_adjoint (v w : ℝ) (hv : v ≠ 0) (hw : w ≠ 0)
    (T : FormSp 𝕜 ν (p + 1)) (Y : FormSp 𝕜 ν p)
    (h : GraphAdjoint (extGraph 𝕜 ν (fun _ => w) p) T Y) :
    GraphAdjoint (extGraph 𝕜 ν (fun _ => v) p) (((w / v : ℝ) : 𝕜) • T) Y := by
  rw [Penalty.constSpeed_adjoint_iff v hv]
  have h' := (Penalty.constSpeed_adjoint_iff w hw T Y).mp h
  have he : (v : 𝕜) • (((w / v : ℝ) : 𝕜) • T) = (w : 𝕜) • T := by
    rw [smul_smul, ← RCLike.ofReal_mul]
    congr 2
    field_simp
  rwa [he]

private theorem constant_mem (v w : ℝ) (hv : v ≠ 0) (hw : w ≠ 0)
    (Y : FormSp 𝕜 ν p) (T : FormSp 𝕜 ν (p + 1))
    (h : WithLp.toLp 2 (Y, T) ∈ extGraph 𝕜 ν (fun _ => w) p) :
    WithLp.toLp 2 (Y, ((v / w : ℝ) : 𝕜) • T) ∈ extGraph 𝕜 ν (fun _ => v) p := by
  have h' := (Penalty.constSpeed_mem_iff w hw Y (((w⁻¹ : ℝ) : 𝕜) • T)).mpr
  rw [smul_smul, ← RCLike.ofReal_mul,
    mul_inv_cancel₀ hw, RCLike.ofReal_one, one_smul] at h'
  have h'' := (Penalty.constSpeed_mem_iff v hv Y (((w⁻¹ : ℝ) : 𝕜) • T)).mp (h' h)
  rwa [smul_smul, ← RCLike.ofReal_mul, ← div_eq_mul_inv] at h''

/-- The scaled graph projection as a residual of the graph at the initial speed. -/
noncomputable def formResiduals (v L : ℝ) (hv : 0 < v) (hL : 1 ≤ L)
    (φ : FormSp 𝕜 ν p) : ScaleResiduals (extGraph 𝕜 ν (fun _ => v) p) L φ where
  Y m := (minPair (extGraph 𝕜 ν (fun _ => v / L ^ m) p) φ).fst
  T m := (((L ^ m)⁻¹ : ℝ) : 𝕜) • (minPair (extGraph 𝕜 ν (fun _ => v / L ^ m) p) φ).snd
  residual m := by
    let w := v / L ^ m
    let P := minPair (extGraph 𝕜 ν (fun _ => w) p) φ
    obtain ⟨hm, ha⟩ := (MinPairResidual.proof 𝕜 (FormSp 𝕜 ν p) (FormSp 𝕜 ν (p + 1))
      (extGraph 𝕜 ν (fun _ => w) p) φ).1
    have hp : 0 < L ^ m := pow_pos (by linarith) _
    have hw : 0 < w := div_pos hv hp
    have hm' : WithLp.toLp 2 (P.fst, P.snd) ∈ extGraph 𝕜 ν (fun _ => w) p := by
      simpa only [RCLike.ofReal_one, one_smul] using hm
    have ha' : GraphAdjoint (extGraph 𝕜 ν (fun _ => w) p) P.snd (φ - P.fst) := ha
    have er : w / v = (L ^ m)⁻¹ := by dsimp [w]; field_simp
    have er' : v / w = L ^ m := by dsimp [w]; field_simp
    constructor
    · have h := constant_mem v w hv.ne' hw.ne' P.fst P.snd hm'
      rw [er'] at h
      change WithLp.toLp 2 (P.fst, (((L ^ m) ^ 2 : ℝ) : 𝕜) •
        (((L ^ m)⁻¹ : ℝ) : 𝕜) • P.snd) ∈ extGraph 𝕜 ν (fun _ => v) p
      rw [smul_smul, ← RCLike.ofReal_mul,
        sq, mul_assoc, mul_inv_cancel₀ hp.ne', mul_one]
      exact h
    · simpa only [er] using constant_adjoint v w hv.ne' hw.ne' P.snd (φ - P.fst) ha'

theorem formResiduals_size (v L : ℝ) (hv : 0 < v) (hL : 1 ≤ L)
    (φ : FormSp 𝕜 ν p) (m : ℕ) :
    (formResiduals v L hv hL φ).size m = √(minCost (fun _ => v / L ^ m) φ) := by
  have hp : 0 < L ^ m := pow_pos (by linarith) _
  unfold ScaleResiduals.size minCost
  simp only [formResiduals, norm_smul, RCLike.norm_ofReal, abs_of_pos (inv_pos.mpr hp)]
  rw [WithLp.prod_norm_sq_eq_of_L2, mul_pow, ← mul_assoc, ← mul_pow,
    mul_inv_cancel₀ hp.ne', one_pow, one_mul]

end SigmaModel.FormCalc.TwoRotations

