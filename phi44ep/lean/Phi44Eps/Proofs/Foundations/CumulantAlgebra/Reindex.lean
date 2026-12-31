module

public import Phi44Eps.Statements.Foundations.FndA.Cumulants
import Phi44Eps.Proofs.Foundations.CumulantAlgebra.Map

/-! # Joint cumulants do not depend on the names of the entries -/

open Finset MeasureTheory

namespace Phi44Eps.Proofs

open CumulantAlgebra

/-- The target `JointCumulantReindex`. -/
public theorem jointCumulantReindex : JointCumulantReindex.Stmt := by
  intro Ω _ μ ι κ _ _ _ _ e F
  have hprod (Q : Finset κ) (ω : Ω) : ∏ k ∈ Q, F (e k) ω = ∏ i ∈ Q.map e.toEmbedding, F i ω := by
    rw [prod_map]
    rfl
  constructor
  · constructor
    · intro h Q
      have hQ := h (Q.map e.symm.toEmbedding)
      simp only [hprod, map_map] at hQ
      have he : e.symm.toEmbedding.trans e.toEmbedding = Function.Embedding.refl ι := by
        ext i
        exact e.apply_symm_apply i
      rwa [he, map_refl] at hQ
    · intro h Q
      simp only [hprod]
      exact h _
  · have he : (univ : Finset κ).map e.toEmbedding = univ := map_univ_equiv e
    let M (B : Finset ι) := ∫ ω, ∏ i ∈ B, F i ω ∂μ
    calc
      _ = ∑ P : Finpartition (univ : Finset κ), (-1 : ℝ) ^ (#P.parts - 1) *
          (#P.parts - 1).factorial * ∏ B ∈ P.parts, M (B.map e.toEmbedding) := by
        simp only [jointCumulant, M, hprod]
      _ = _ := by
        rw [← partitionSum_map e.toEmbedding M, he]
        rfl

end Phi44Eps.Proofs
