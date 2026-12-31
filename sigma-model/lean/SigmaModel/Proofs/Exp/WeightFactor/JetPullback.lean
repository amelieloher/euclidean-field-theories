module

public import SigmaModel.Proofs.Exp.WeightFactor.UniformJets

/-! # Pullback of uniform jet estimates (L7073–L7078). -/

public section

namespace SigmaModel.WeightFactor

/-- A uniform family of jets on one parameter space pulls back through compatible projections. -/
theorem UniformJets.pullback {P Q R : Type*} {E V : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup V] [NormedSpace ℝ V]
    {r : ℕ} (d : R → ℝ) (f g : R → E → V) (a : Q → R) (b : P → R)
    (c : P → Q) (h : ∀ p, a (c p) = b p)
    (H : UniformJets r (d ∘ a) (f ∘ a) (g ∘ a)) :
    UniformJets r (d ∘ b) (f ∘ b) (g ∘ b) := by
  obtain ⟨M,L,hM,hL,H⟩ := H
  exact ⟨M,L,hM,hL,fun p => by simpa only [Function.comp_apply,h p] using H (c p)⟩

end SigmaModel.WeightFactor
