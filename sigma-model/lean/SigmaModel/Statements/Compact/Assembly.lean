module

public import SigmaModel.Statements.Compact.Tests

/-!
# Assembly of l.cpt.centres and l.cpt.tests (P2:L1008–1016, L1106–1115)

The exact minimum supplied by the local-centre construction is identified
with the unique minimum of the tangent-ball theorem. The allocation coefficients
and the product formula are combined without dividing by any cutoff.
-/

@[expose] public section

open SigmaModel.Compact

namespace SigmaModel

/-- P2:L1010–1013: combine the unique-minimum theorem with the relation
satisfied by the Sstar used in the local-centre construction. -/
theorem compactMinimumAssembly (hmin : CompactMinimum.Stmt) :
    ∀ n : ℕ, 3 ≤ n → ∀ φ : ℝ → ℝ, IsBump φ →
    ∀ cstar Cstar csp : ℝ, 0 < cstar → 0 < Cstar → 0 < csp →
    ∃ L₀ : ℕ, 10 ≤ L₀ ∧ ∀ L ≥ L₀, ∀ C rate : ℝ, 0 < C → 0 < rate →
    ∃ D τ₀ : ℝ, 0 < D ∧ 0 < τ₀ ∧ τ₀ < 1 ∧
    ∀ τ : ℝ, 0 < τ → τ ≤ τ₀ →
    ∀ b : ℝ, (τ ^ 2)⁻¹ ≤ b →
    ∀ g : Grid, g.Legal → g.L = L →
    ∀ I : Incoming g n,
      IsRegularEnergy τ C rate I.U → IsScalarHessian I.U I.K →
      IsQuadratic cstar Cstar csp I.K → g.PredictionBound φ I.K cstar Cstar →
    ∀ Sstar, g.MinimumFamily φ b τ I Sstar →
    ∀ V ∈ chart (4 * τ),
      (∃! S, g.IsMinimum φ b τ I.K I.U V S) ∧
      ∀ x, ‖(Sstar V x : Amb n) - g.T φ I.K V x‖ ≤ D * τ ^ 3 := by
  intro n hn φ hφ cstar Cstar csp hc hC hsp
  obtain ⟨L₀, hL₀, h⟩ := hmin n hn φ hφ cstar Cstar csp hc hC hsp
  refine ⟨L₀, hL₀, ?_⟩
  intro L hL C rate hC' hr
  obtain ⟨D, η, τ₀, hD, _, hτ₀, hτ₀', h⟩ := h L hL C rate hC' hr
  refine ⟨D, τ₀, hD, hτ₀, hτ₀', ?_⟩
  intro τ hτ hτ' b hb g hg hgL I hregular hscalar hquadratic hpred Sstar hSstar V hV
  obtain ⟨_, M, hM, huniq, hclose, _⟩ :=
    h τ hτ hτ' b hb g hg hgL I hregular hscalar hquadratic hpred
  have hV' : V ∈ chart (8 * τ) := by
    intro e
    have hv := hV e
    linarith
  have hEq := huniq V hV' (Sstar V) (hSstar V hV')
  refine ⟨⟨M V, hM V hV', fun S hS => huniq V hV' S hS⟩, ?_⟩
  rw [hEq]
  exact hclose V hV'

/-- Full success-probability product after the local chord transfer. This
also supplies all subproducts in which spin or residual cutoff tests are omitted. -/
def CompactSuccessProbabilities.Stmt : Prop :=
  ∀ φ : ℝ → ℝ, IsBump φ → ∀ C₁ c₁ : ℝ, 0 < C₁ → 0 < c₁ →
    ∀ f : PassProfile 1 2, ∃ Cgrow : ℝ, 0 < Cgrow ∧
    ∃ L₀ : ℕ, 10 ≤ L₀ ∧ ∀ L ≥ L₀, ∀ C₂ c₂ : ℝ, 0 < C₂ → 0 < c₂ →
    ∃ h₀ k₀ τ₀ : ℝ, 0 < h₀ ∧ 0 < k₀ ∧ 0 < τ₀ ∧
    ∀ d : Tests, d.Valid → d.penProfile = f →
      h₀ ≤ d.h → d.kpen ≤ k₀ → d.τ ≤ τ₀ →
    ∀ (g : Grid) (M : ℕ), g.Legal → g.L = L →
    let A := Allocation.literal g d Cgrow (g.aCoeff C₁ c₁ C₂ c₂ d.τ M) (g.bCoeff φ C₂)
    ∀ n : ℕ, 3 ≤ n → ∀ (q : Config g.X n) (V : Config g.Y n) (S : Config g.X n),
      (∀ Y, g.mean φ q Y ≠ 0) →
      (∀ j, g.inputChord φ q V j ≤
        (∑ e, A.a j e * chord V e) + ∑ x, A.b j x * residualChord q S x) →
    ∀ b θ : ℝ, 0 < b → 1 / 2 ≤ θ → θ ≤ 2 →
      (∀ j, 0 ≤ A.pass φ d b θ q V S j ∧ A.pass φ d b θ q V S j ≤ 1) ∧
      ∀ (D : Finset g.Y) (F : Finset g.X),
        (∏ j : g.TestLabel, match j with
          | .inr (.inr (.inl Y)) => if Y ∈ D then 1 else A.pass φ d b θ q V S j
          | .inr (.inr (.inr x)) => if x ∈ F then 1 else A.pass φ d b θ q V S j
          | _ => A.pass φ d b θ q V S j) =
        Real.exp (-b * (θ * d.V V + d.Dres q S - d.V q - g.Nzero φ d q V)) *
          (∏ Y ∈ Finset.univ \ D, d.χ V Y) *
          ∏ x ∈ Finset.univ \ F, d.ξ (residualChord q S x)

theorem compactSuccessProbabilitiesAssembly (hcoeff : CompactAllocationCoefficients.Stmt)
    (hproduct : CompactAllocate.Stmt) : CompactSuccessProbabilities.Stmt := by
  intro φ hφ C₁ c₁ hC₁ hc₁ f
  obtain ⟨Cg, hCg, L₀, hL₀, h⟩ := hcoeff φ hφ C₁ c₁ hC₁ hc₁ f
  refine ⟨Cg, hCg, L₀, hL₀, ?_⟩
  intro L hL C₂ c₂ hC₂ hc₂
  obtain ⟨h₀, k₀, τ₀, hh₀, hk₀, hτ₀, h⟩ := h L hL C₂ c₂ hC₂ hc₂
  refine ⟨h₀, k₀, τ₀, hh₀, hk₀, hτ₀, ?_⟩
  intro d hd hf hh hk hτ g M hg hgL
  dsimp only
  obtain ⟨hbound, hdom⟩ := h d hd hf hh hk hτ g M hg hgL
  intro n hn q V S hmean hchord b θ hb hθ hθ'
  exact hproduct n hn g φ d hd _ q V S hbound hmean (hdom n hn q V S hmean hchord) b θ hb hθ hθ'

end SigmaModel
