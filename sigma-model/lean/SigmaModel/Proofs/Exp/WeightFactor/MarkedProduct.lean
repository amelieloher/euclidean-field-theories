module

public import SigmaModel.Proofs.Exp.WeightFactor.ProductUniform
public import SigmaModel.Proofs.Exp.WeightFactor.OptionalRatio

/-! # Jet bound for a product with a real multiplier (L7073–L7078). -/

public section

namespace SigmaModel.WeightFactor

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {𝕜 : Type} [RCLike 𝕜]
    {r : ℕ} {m m' : E → ℝ} {f g : E → 𝕜} {A B C D : ℝ}

/-- Compare a product by changing the multiplier and then the other factor. -/
theorem marked_product_difference
    (hm : LiftFlatScore.JetAt r (fun z => m z-m' z) 0 A)
    (hm' : LiftFlatScore.JetAt r m' 0 B) (hf : LiftFlatScore.JetAt r f 0 C)
    (hd : LiftFlatScore.JetAt r (fun z => f z-g z) 0 D) :
    LiftFlatScore.JetAt r (fun z => (m z : 𝕜)*f z-(m' z : 𝕜)*g z) 0
      ((2:ℝ)^r*(A*C+B*D)) := by
  have H := (mul_jet (cast_real_jet (𝕜 := 𝕜) hm) hf).add
    (mul_jet (cast_real_jet (𝕜 := 𝕜) hm') hd)
  have he : (fun z => (m z : 𝕜)*f z-(m' z : 𝕜)*g z) =
      fun z => ((m z-m' z : ℝ) : 𝕜)*f z+(m' z : 𝕜)*(f z-g z) := by
    funext z
    rw [RCLike.ofReal_sub]
    ring
  rw [he]
  have hbound : (2:ℝ)^r*A*C+(2:ℝ)^r*B*D = (2:ℝ)^r*(A*C+B*D) := by ring
  rw [← hbound]
  exact H

end SigmaModel.WeightFactor
