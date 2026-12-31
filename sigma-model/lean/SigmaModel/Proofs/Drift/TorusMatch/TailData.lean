module

public import SigmaModel.Proofs.Step.WindowTail.Coefficients
public import SigmaModel.Proofs.Step.FormalBounds.Assembly
import SigmaModel.Proofs.Step.FormalBounds.Parts
import SigmaModel.Proofs.Step.Evaluation.DegreeBounds

/-!
# Uniform connected window estimates for the cut inputs, L2238–L2240
-/

public section

namespace SigmaModel.DriftTorusMatch

open Classical FormalBoundsEstimates StepEvaluation

/-- The uniform formal coefficient estimates give the data for the
connected-window bound on any compatible quotient. -/
theorem uniform_tail_data (n ℓ : ℕ) (c₀ c B : ℝ) (σ : ℕ × ℕ → ℝ)
    (hc : 0 < c) (hB : 0 ≤ B) (hσ : ∀ p, 0 < σ p) :
    ∃ q N : ℝ, 0 < q ∧ 0 < N ∧
    ∀ (G H : Type) [AddCommGroup G] [AddCommGroup H] (I : FormalInput G H),
      I.n = n → I.grid.side = ℓ → I.c₀ = c₀ → I.grid.IsLawful →
      I.sym.Nonempty → I.fine.IsCoarse I.grid I.coarse →
      I.ops.SmallOn I.grid I.fine I.coarse c B → InBox σ (fun _ => B) I.poly →
      WindowTail.TailBounds I 3000 q c B N ∧
        ∀ y j, j ≤ 5 → (I.lowCoef j y).NormLe (anchorWeight I.grid I.fine I.coarse q y) N := by
  obtain ⟨q,N,hq,hN,hBds⟩ := FormalBounds.proof n ℓ c₀ c B σ hc hσ
  refine ⟨q,N,hq,hN,?_⟩
  intro G H _ _ I hn hℓ hc₀ hg hs hTU hOps hpoly
  have h := hBds I.grid I.sym hg hℓ hs G H I.fine I.coarse hTU I.ops I.poly hOps hpoly
  refine ⟨⟨hg,hTU,hq,hc,hB,hN.le,hOps.cov,?_,?_⟩,?_⟩
  · intro y j hj
    have h' := (h.2.1 y).1 (j+2) (by omega)
    rw [← hn, ← hc₀] at h'
    cases I
    exact h'
  · intro y j _
    exact exponent_degree I y (j+2)
  · intro y j hj
    have h' := (h.2.1 y).2.1 j hj
    rw [← hn, ← hc₀] at h'
    cases I
    exact h'

end SigmaModel.DriftTorusMatch
