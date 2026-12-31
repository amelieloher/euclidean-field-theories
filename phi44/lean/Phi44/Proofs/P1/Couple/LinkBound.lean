module

public import Phi44.Statements.S1011.OneLink
import Phi44.Proofs.P1.Couple.LinkBudget

/-!
# A single time choice for all tests of a link

The application of Lemma 10.3 at paper line 3322. The score bound and the
initial discrepancy determine the time before choosing the test vector.
-/

open Filter MeasureTheory ProbabilityTheory
open scoped ContDiff ENNReal Matrix

namespace Phi44.Proofs

variable {X : Type} [Fintype X] [DecidableEq X]

/-- Initial `L²` discrepancy for the independent-initialization link law. -/
@[expose] public noncomputable def couplingInitialDiscrepancy (S : Matrix X X ℝ) (V : (X → ℝ) → ℝ)
    (ρ : Measure (X → ℝ)) : ℝ≥0∞ :=
  (∫⁻ a, ∫⁻ x, ∫⁻ y, ENNReal.ofReal (∑ z, (x z - (a z + y z)) ^ 2)
    ∂centredGaussian S ∂linkLaw S V a ∂ρ) ^ (1 / 2 : ℝ)

/-- Supremum of directional score norms for the randomly centred link law. -/
@[expose] public noncomputable def couplingDirectionalScore (S : Matrix X X ℝ) (V : (X → ℝ) → ℝ)
    (ρ : Measure (X → ℝ)) : ℝ≥0∞ :=
  ⨆ (u : X → ℝ) (_ : ∑ z, u z ^ 2 = 1),
    (∫⁻ a, ∫⁻ φ, ENNReal.ofReal ((∑ z, u z * sitePartial z V φ) ^ 2) ∂linkLaw S V a ∂ρ) ^
      (1 / 2 : ℝ)

/-- The transient can be made smaller than `ε` simultaneously in every
direction while retaining both conditional marginals from One Link. -/
public theorem coupling_one_link_bound (hLink : OneLink.Stmt)
    (S : Matrix X X ℝ) (V : (X → ℝ) → ℝ) (k smax ε : ℝ) (B : ℝ≥0∞)
    (hS : S.PosDef) (hV : ContDiff ℝ ∞ V)
    (hcurv : ∀ φ f : X → ℝ, -k * ∑ x, f x ^ 2 ≤
      ∑ x, ∑ x', f x * sitePartial x (sitePartial x' V) φ * f x')
    (hsmax : 0 < smax) (hform : FormLE S (smax • (1 : Matrix X X ℝ))) (hε : 0 < ε)
    (ρ : Measure (X → ℝ)) [IsProbabilityMeasure ρ]
    (hdensity : ∀ᵐ a ∂ρ, HasGibbsDensity fun φ =>
      (1 / 2) * ((φ - a) ⬝ᵥ (S⁻¹ *ᵥ (φ - a))) + V φ)
    (hmoment : (∫⁻ a, ∫⁻ φ, ENNReal.ofReal (∑ x, φ x ^ 2) ∂linkLaw S V a ∂ρ) < ⊤)
    (hforce : (∫⁻ a, ∫⁻ φ, ENNReal.ofReal (∑ x, sitePartial x V φ ^ 2) ∂linkLaw S V a ∂ρ) < ⊤)
    (hinit : couplingInitialDiscrepancy S V ρ < ⊤)
    (hscore : couplingDirectionalScore S V ρ ≤ B) :
    ∃ κ : Kernel (X → ℝ) ((X → ℝ) × (X → ℝ)), IsMarkovKernel κ ∧
      (∀ᵐ a ∂ρ, (κ a).map Prod.fst = linkLaw S V a) ∧
      (∀ a, (κ a).map (fun p => p.2 - a) = centredGaussian S) ∧
      ∀ v : X → ℝ,
        (∫⁻ a, ∫⁻ p, ENNReal.ofReal ((v ⬝ᵥ (p.1 - p.2)) ^ 2) ∂κ a ∂ρ) ^
            (1 / 2 : ℝ) ≤
          (ENNReal.ofReal ε + ENNReal.ofReal smax * B) *
            ENNReal.ofReal (Real.sqrt (∑ z, v z ^ 2)) := by
  obtain ⟨τ, hτ, hTransient⟩ := coupling_transient_time hinit hsmax hε
  obtain ⟨κ, hκ, hleft, hright, hcost⟩ :=
    hLink X S V k hS hV hcurv ρ hdensity hmoment hforce τ hτ
  refine ⟨κ, hκ, hleft, hright, fun v => (hcost smax hsmax hform v).trans ?_⟩
  exact mul_le_mul' (add_le_add hTransient (mul_le_mul' le_rfl hscore)) le_rfl

end Phi44.Proofs
