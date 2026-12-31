module

public import SigmaModel.Proofs.Lift.FlatScore.JetBounds
public import SigmaModel.Defs.Exp.Terms

/-! Polynomial derivative envelopes for the retained matrix exponents, L2030–L2034. -/

public section

namespace SigmaModel.WindowRetained

open LiftFlatScore

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {I : Type} [Fintype I] {r : ℕ} {x : E}

/-- The algebraic tangent projection is polynomial in its two arguments. -/
theorem tangent_jet {n : ℕ} {F H : E → Amb n} {A B : ℝ}
    (hf : JetAt r F x A) (hh : JetAt r H x B) :
    JetAt r (fun t => tang (F t) (H t)) x (B + (2 : ℝ) ^ r * (2 ^ r * A * B) * A) := by
  change JetAt r (fun t => H t - inner ℝ (F t) (H t) • F t) x _
  exact hh.sub ((hf.inner hh).smul_fun hf)

end SigmaModel.WindowRetained
