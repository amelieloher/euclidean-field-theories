module

public import SigmaModel.Defs.Hist.Match

/-!
# ClockSystems: monotonicity of the matched energies e.hist.mixed (P2:L1968–1980)

A general lemma: `Hist.MatchedEnergy` persists with a larger constant and exponent and a later
threshold.
-/

public section

open SigmaModel.Compact SigmaModel.Hist

namespace SigmaModel.ClockSystems

/-- Matched energies remain matched with a larger constant and exponent at strength at least one,
and with a later threshold. -/
theorem matchedEnergy_mono {X Y J X' Y' J' : Type} [Fintype X] [Fintype Y] [DecidableEq X]
    [DecidableEq Y] [Fintype X'] [Fintype Y'] [DecidableEq X'] [DecidableEq Y']
    {R R' n : ℕ} [NeZero R] [NeZero R']
    {D : StepData X Y (Site R R) J n} {D' : StepData X' Y' (Site R' R') J' n}
    {A : Finset (Site R R)} {A' : Finset (Site R' R')} {l : ℕ} {m : Match A A' l}
    {p : RulePatchMap D.block D.obsBlock D'.block D'.obsBlock m}
    {C C' α : ℝ} {Q Q' s s' : ℕ} (h : MatchedEnergy D D' p C Q α s) (hb : 1 ≤ D.b)
    (hC : C ≤ C') (hC' : 0 ≤ C') (hQ : Q ≤ Q') (hs : s ≤ s') :
    MatchedEnergy D D' p C' Q' α s' := by
  intro B B' t ht h1 h2 h3 r₀ h₀ r₁ h₁ r₀' h₀' r₁' h₁' e e' f g
  refine (h B B' t (hs.trans ht) h1 h2 h3 r₀ h₀ r₁ h₁ r₀' h₀' r₁' h₁' e e' f g).trans ?_
  have hb₀ : 0 ≤ D.b := zero_le_one.trans hb
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right
      (mul_le_mul hC (pow_le_pow_right₀ hb hQ) (pow_nonneg hb₀ _) hC') (Nat.cast_nonneg _))
    (Real.exp_nonneg _)

end SigmaModel.ClockSystems
