module

public import SigmaModel.Defs.FormCalc.Laws
import SigmaModel.Proofs.Bg.Forms.Classes.FieldClass

/-!
# Scalar scores as zero-forms
RotationScore (L5924–L5927).
-/

public section

open MeasureTheory

namespace SigmaModel.FormCalc.TwoRotations

variable {𝕜 ι : Type} [RCLike 𝕜] [Fintype ι] {n : ℕ}
  {ν : Measure (Config ι n)}

/-- The class of a square-integrable scalar has its scalar components. -/
theorem funCls_class (G : Config ι n → 𝕜) (hG : MemLp G 2 ν) :
    IsClass (funCls ν G) (fun q => funArr (G q)) := by
  unfold funCls
  apply (Bg.FieldClass.proof 𝕜 ι n 0 ν).1
  · have hc : Continuous (fun a : 𝕜 => arr (funArr (ι := ι) (n := n) a)) := by
      simp only [arr, funArr, Nat.factorial_zero, Nat.cast_one, Real.sqrt_one, inv_one,
        RCLike.ofReal_one, one_mul]
      exact (PiLp.continuous_toLp 2 _).comp (continuous_pi fun _ => continuous_id)
    apply hG.of_le (hc.comp_aestronglyMeasurable hG.aestronglyMeasurable)
    filter_upwards with q
    apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [PiLp.norm_sq_eq_of_L2]
    simp [arr, funArr]
  · filter_upwards with q
    constructor
    · intro I k
      exact Fin.elim0 k
    · intro I k
      exact Fin.elim0 k

end SigmaModel.FormCalc.TwoRotations
