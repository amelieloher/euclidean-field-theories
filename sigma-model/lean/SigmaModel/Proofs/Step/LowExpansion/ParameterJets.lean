module

public import SigmaModel.Proofs.Tools.Jet.Composition
public import SigmaModel.Proofs.Tools.Jet.Products
public import SigmaModel.Defs.Forms

/-! Uniform parameter jets of the short fields in LowExpansionParts (L2038). -/

public section

namespace SigmaModel.LowExpansionAux

open LiftFlatScore

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- A short absolutely bounded kernel row preserves a uniform parameter jet bound. -/
theorem kernel_parameter_jet {ι : Type*} {r : ℕ} {x : E} (a : ι → ℝ)
    (S : Finset ι) (f : ι → E → F) {A B : ℝ}
    (hzero : ∀ i ∉ S, a i = 0) (hB : ∑ i ∈ S, |a i| ≤ B)
    (hA : 0 ≤ A) (hf : ∀ i ∈ S, LiftFlatScore.JetAt r (f i) x A) :
    LiftFlatScore.JetAt r (fun y => ∑' i, a i • f i y) x (B * A) := by
  have he : (fun y => ∑' i, a i • f i y) = fun y => ∑ i ∈ S, a i • f i y := by
    funext y
    exact tsum_eq_sum fun i hi => by simp [hzero i hi]
  rw [he]
  apply LiftFlatScore.JetAt.mono
    (LiftFlatScore.JetAt.sum S (fun i hi => (hf i hi).smul (a i)))
  simp only [Real.norm_eq_abs, ← Finset.sum_mul]
  exact mul_le_mul_of_nonneg_right hB hA

theorem parameter_jet_smul {r : ℕ} {x : E} {f : E → ℝ} {g : E → F} {A B : ℝ}
    (hf : LiftFlatScore.JetAt r f x A) (hg : LiftFlatScore.JetAt r g x B) :
    LiftFlatScore.JetAt r (fun y => f y • g y) x (2 ^ r * A * B) := by
  let L : ℝ →L[ℝ] F →L[ℝ] F := ContinuousLinearMap.lsmul ℝ ℝ
  have hL : ‖L‖ ≤ 1 := ContinuousLinearMap.opNorm_lsmul_le
  exact (hf.bilinear hg L).mono (by
    have hA0 := hf.nonneg
    have hB0 := hg.nonneg
    nlinarith [mul_le_mul_of_nonneg_right hL (show 0 ≤ (2 : ℝ)^r * A * B by positivity)])

end SigmaModel.LowExpansionAux
