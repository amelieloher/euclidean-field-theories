module

public import SigmaModel.Defs.Del.History

/-!
# l.del.initial, P2:L3870–3894, L3997–4001, L4530–4532
The restricted initial history law has exact exterior dependence. The
bias is integrated against every omission, using the microscopic measure.
The reserved penalties of the tests are positive from ε on, as p.cpt.omit needs at i = -1
(P2:L1894–1918, L3887).
-/

@[expose] public section

namespace SigmaModel

open Compact Hist Grad Del MeasureTheory ProbabilityTheory
open scoped ENNReal ContDiff

/-- l.del.initial: the conditional history law which leaves the square unchanged. -/
def DelInitialRecovery.Stmt : Prop :=
  ∀ n : ℕ, 3 ≤ n → ∀ t : Tests, t.Valid → (∀ s ≥ t.ε, 0 < t.B t.δ s) →
    ∀ (C : ℝ) (P : ℕ) (c₀ cPath : ℝ), 1 ≤ C → 0 < c₀ → 0 < cPath →
    ∃ u₀ c : ℝ, 0 < u₀ ∧ 0 < c ∧
    ∀ u : ℝ, 0 < u → u ≤ u₀ →
    ∀ radius : ℕ, ∃ C_P b₀ : ℝ, 0 < C_P ∧ 1 ≤ b₀ ∧
    ∀ R : ℕ, 3 ≤ R → ∀ [NeZero R] [LinearOrder (InitialLabel R)],
      CutoffGuards (R := R) (n := n) t →
    ∀ d : NoNoise R n (InitialLabel R), b₀ ≤ d.b →
      RuleProperties d C P c₀ cPath → RuleSmooth d C P → InitialStep d t →
    ∀ o : Site R R,
    let A := ball o radius
    let E := avoiding d (neighbourhood A 1)
    let μ := torusLaw d.b R R n
    let U := initialEnergy d.b (fun q => d.Z ∅ (spinState q))
    ∃ κ : Kernel (Spins R n) d.Collection, IsMarkovKernel κ ∧
      (∀ q, Ecut t.rate q < 8*t.T →
        κ q = d.π E (spinState q) ∧ κ q ≤ 2 • d.π ∅ (spinState q) ∧
        ∀ᵐ γ ∂κ q, ∀ x ∈ A, restored d q γ x = q x) ∧
      (∀ q q', Ecut t.rate q < 8*t.T → Ecut t.rate q' < 8*t.T →
        agreesOff A q q' → κ q = κ q' ∧
        ∀ᵐ γ ∂κ q, agreesOff A (restored d q γ) (restored d q' γ)) ∧
      (∀ D : Finset (Site R R), ∀ B : Set (Spins R n), MeasurableSet B →
        (∫⁻ q, κ q {γ | restored d q γ ∈ B} ∂omittedLaw t d.b U D) ≤ 2*μ B) ∧
      ∀ D : Finset (Site R R), ∀ f : Spins R n → ℂ,
        Measurable f → ContDiffOn ℝ ∞ (normalizedExtension f) (ambientChart Set.univ) →
        (∫ q, ‖(∫ γ, f (restored d q γ) ∂κ q) - initialTest d f q‖^2
          ∂omittedLaw t d.b U D) ≤
          C_P * Real.exp (-c*d.b) * ∑ x, Real.exp (-u*siteDist o x) *
            ∫ q, complexSiteSq f q x ∂μ

end SigmaModel
