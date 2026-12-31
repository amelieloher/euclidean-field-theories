module

public import SigmaModel.Proofs.Step.WindowRetained.TrimmedMask

/-! Product readout of the trimmed factor. LowWindowRetainedBound, L2028–L2034. -/

public section

namespace SigmaModel.WindowRetained

open Classical

variable {G G' : Type} [AddCommGroup G] [AddCommGroup G'] {n : ℕ}
  (X : StepOn ℝ n G G') (B : Finset G')

theorem trimmed_factor_product (V : Config G' n) (Z : X.free B ∅ × Fin n → ℝ)
    (k : TermKind) (o : G') (R : Finset G') (j : Fin 3) :
    X.factor ⟨B,∅,V,trimmedSample X B (insert o R) V Z⟩ (.term k o R j) =
      X.att (X.calmState B V Z) (insert o R) *
        StepOn.powerPart j (X.expo ⟨B,∅,V,trimmedSample X B (insert o R) V Z⟩ k o R) := by
  simp only [StepOn.factor,StepOn.place,RCLike.ofReal_real_eq_id,id_eq]
  rw [trimmed_att_eq]

end SigmaModel.WindowRetained
