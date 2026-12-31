module

public import SigmaModel.Defs.Dynamics
public import SigmaModel.Statements.Bg.Laws.PathCalculus

/-! # x.model.paths, spin side (L487–L494, L522, L8246–L8250)

The random paths of the rescaled spins in `FieldRates` and in Theorem G.
-/

@[expose] public section

open MeasureTheory
open scoped ContDiff NNReal

namespace SigmaModel

/-- x.model.paths (L487–L494, L522, L8246–L8250), the spin side of `FieldRates`: for every
realisation of the process the cutoff field and the values at finitely many integrable profiles
are measurable random paths. The torus has finitely many sites, so the field is a finite sum of
fixed profiles with continuous coefficients; square integrable profiles lie in `H^{-ε}`.
`Bg.HNegSeparable.Stmt` gives the measurability of the Sobolev paths from the fixed times. -/
def FieldSpinPaths.Stmt : Prop :=
  ∀ (n R : ℕ) [NeZero R] (β r B : ℝ) (h : E2 → ℝ), IsAnchorWeight h → ∀ T : ℝ,
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) (q : ℝ≥0 → Ω → Config (Site R R) n),
      IsLangevin β R P q →
      (∀ ε : ℝ, 0 ≤ ε → ∀ χ : E2 → ℝ, ContDiff ℝ ∞ χ → HasCompactSupport χ →
        ∃ X : Ω → PathSpace n ε T, Measurable X ∧
          ∀ o, IsCutoffPath χ (anchoredField β r B h fun t => q t o) (X o)) ∧
      ∀ (k : ℕ) (f : Fin k → E2 → ℝ), (∀ i, Integrable (f i)) →
        ∃ X : Ω → ProfilePath n k T, Measurable X ∧
          ∀ o t i c, X o t (i, c) = (∫ x, f i x • anchoredField β r B h (fun t => q t o) t x) c

end SigmaModel
