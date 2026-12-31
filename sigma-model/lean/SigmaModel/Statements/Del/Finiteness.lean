module

public import SigmaModel.Defs.Del.Chain

/-!
# x.del.diskCost, P2:L6292–6297
Finiteness of the disk supremum before conversion to real numbers.
-/

@[expose] public section

namespace SigmaModel

open Compact Stiff Del MeasureTheory
open scoped ENNReal ContDiff

def DelPairL2.Stmt : Prop :=
  ∀ (R n : ℕ) [NeZero R], ∀ (f : Spins R n → ℂ), Measurable f →
    ∀ (μ ν : Measure (Spins R n)) (pair : Measure (Spins R n × Spins R n)),
      pair.map Prod.fst ≤ μ → pair.map Prod.snd ≤ ν →
      pairCost f pair ≤
        2*(∫⁻ q, ENNReal.ofReal (‖f q‖^2) ∂μ) +
        2*(∫⁻ q, ENNReal.ofReal (‖f q‖^2) ∂ν)

/-- Actual omitted law through all reverse steps, including J=0. -/
def DelOmissionL2.Stmt : Prop :=
  ∀ (n L : ℕ) (r : Rules n L), r.Valid →
    ∃ H₀ : ℝ, 1 ≤ H₀ ∧
    ∀ (H β : ℝ) (R : ℕ), H₀ ≤ H → ∀ hs : (r.schedule H β R).Valid,
    ∀ D : Chain (r.schedule H β R) hs, r.ChainValid D →
    ∀ K : ReverseKernels (r.schedule H β R) hs false,
      ReverseIdentities D r.φ r.t K →
    ∀ f : Config ((r.schedule H β R).LevelSite false 0) n → ℂ,
      Measurable f → ∀ i, Measurable (projected K f i) ∧
      ∀ E, (∫⁻ q, ENNReal.ofReal (‖projected K f i q‖^2)
        ∂levelOmission (D.laws false) r.t D.b i E) ≤
        (letI : NeZero ((r.schedule H β R).sideAt false 0) :=
           (r.schedule H β R).levelNeZero hs false 0
         ∫⁻ q, ENNReal.ofReal (‖f q‖^2) ∂torusLaw β
           ((r.schedule H β R).sideAt false 0) ((r.schedule H β R).sideAt false 0) n)

/-- The finite supremum estimate uses no number-of-omissions factor. -/
def DelDiskL2.Stmt : Prop :=
  ∀ (R n : ℕ) [NeZero R], ∀ (f : Spins R n → ℂ), Measurable f →
    ∀ (μ : Finset (Site R R) → Measure (Spins R n)) (M : ℝ≥0∞),
      (∀ D, ∫⁻ q, ENNReal.ofReal (‖f q‖^2) ∂μ D ≤ M) →
      ∀ radius, diskCost μ f radius ≤ (Fintype.card (Site R R) : ℝ≥0∞)*(4*M)

end SigmaModel
