module

public import SigmaModel.Defs.Compact.Law

/-!
# u.cpt.law-guards (P2:L915–941, L1876–1890), x.cpt.grids (P2:L874–887)

The history construction supplies the positive, finite, jointly measurable
partition functions. These analytic statements read the literal compact
formulas on their specified domains. Omitted laws use the original normalizer.
-/

@[expose] public section

open SigmaModel.Compact MeasureTheory
open scoped ContDiff ENNReal

namespace SigmaModel

/-- The floor and remainder constraints hold simultaneously on all levels,
with any fixed lower side bound. H is chosen after a, D₀, mesh and that bound. -/
def CompactScheduleLegal.Stmt : Prop :=
  ∀ n L : ℕ, 3 ≤ n → 2 ≤ L → IsDyadic L →
    ∀ (a D₀ : ℝ) (mesh sideMin : ℕ), 0 < a → 0 ≤ D₀ → 0 < mesh →
    ∃ H₀ : ℝ, 1 ≤ H₀ ∧ ∀ H ≥ H₀,
      ∃ β₀ : ℝ, H ≤ β₀ ∧ ∀ β ≥ β₀, ∀ R : ℕ, a * rBeta n β ≤ R →
        let s : Schedule := ⟨n, L, H, β, D₀, R, mesh⟩
        ∃ h : s.Valid, (∀ ref i, i ≤ s.J → sideMin ≤ s.sideAt ref i) ∧
          ∀ ref (i : Fin s.J), (s.grid h ref i).Legal

/-- Positivity and finiteness of the compact normalization, and the correct
normalizer and support for every omitted law. P2:L926–931, L1874. -/
def CompactLawGuards.Stmt : Prop :=
  ∀ (n R : ℕ), 3 ≤ n → 3 ≤ R → ∀ [NeZero R],
    ∀ d : Tests, d.Valid → 8 * d.T < d.τ ^ p →
    (∀ q : Config (Site R R) n, ∀ x,
      0 ≤ weightedEnergy d.rate q x - d.Ezero q x ∧
        weightedEnergy d.rate q x - d.Ezero q x < d.T / 100) →
    ∀ b U, 0 < b → ContinuousOn U (chart d.τ : Set (Config (Site R R) n)) →
      Measurable (compactWeight d b U) ∧
      Integrable (compactWeight d b U) (productUnif (Site R R) n) ∧
      0 < compactZ d b U ∧
      IsProbabilityMeasure (compactLaw d b U) ∧
      (∀ᵐ q ∂compactLaw d b U, q ∈ chart d.τ ∧ Ecut d.rate q < 3 * d.T) ∧
      omittedLaw d b U ∅ = compactLaw d b U ∧
      ∀ D, Measurable (omittedWeight d b U D) ∧
        Integrable (omittedWeight d b U D) (productUnif (Site R R) n) ∧
        IsFiniteMeasure (omittedLaw d b U D)

/-- History partition integrals, including the endpoint extension at cutoff
zeros. The empty-history contribution ≥1 is an obligation of p.cpt.history;
the finite weighted integral must be justified by its compact preimage margins. -/
def CompactHistoryNormalisation.Stmt : Prop :=
  ∀ {r Γ X : Type} [MeasurableSpace r] [MeasurableSpace Γ] [MeasurableSpace X],
    ∀ (h : HistoryWeights r Γ X) (D : Set r),
      IsFiniteMeasure h.reference → MeasurableSet D →
      Measurable (Function.uncurry h.weight) → Measurable (Function.uncurry h.undo) →
      (∀ z ∈ D, ∀ γ, 0 ≤ h.weight z γ) →
      (∀ z ∈ D, Integrable (h.weight z) h.reference ∧ 1 ≤ h.Z z) →
      (∀ z ∈ D, IsProbabilityMeasure (h.law z) ∧
        IsProbabilityMeasure (h.reverse z) ∧ IsProbabilityMeasure (h.joint z)) ∧
      (∀ A : Set Γ, MeasurableSet A → Measurable (fun z : D => h.law z A)) ∧
      (∀ A : Set X, MeasurableSet A → Measurable (fun z : D => h.reverse z A)) ∧
      (∀ A : Set (r × Γ), MeasurableSet A → Measurable (fun z : D => h.joint z A))

/-- The regular observation integral on any chart of coarse fields whose residual support
stays strictly inside the incoming chart: P2:L1876 (ρ = τ) and P2:L2481, L2501, L2602
(ρ = 2τ). -/
def CompactRegularFactorGuards.Stmt : Prop :=
  ∀ n : ℕ, 3 ≤ n → ∀ (g : Grid) (φ : ℝ → ℝ) (d : Tests),
    IsBump φ → g.Legal → d.Valid →
    ∀ ρ ρ' : ℝ, 0 < ρ → ρ' ≤ d.τ →
    ∀ b : ℝ, 0 < b →
    ∀ (U : Config g.X n → ℝ) (S : Config g.Y n → Config g.X n)
      (Z : Config g.X n × Config g.Y n → ℝ),
      ContinuousOn U (chart d.τ) →
      ContinuousOn S (chart ρ) →
      ContinuousOn Z ((chart d.τ : Set (Config g.X n)) ×ˢ (chart ρ : Set (Config g.Y n))) →
      (∀ q ∈ chart d.τ, ∀ V ∈ chart ρ, 1 ≤ Z (q, V)) →
      (∀ V ∈ chart ρ, ∀ q : Config g.X n,
        (∀ x, residualChord q (S V) x ≤ 2 * d.σ) →
          q ∈ chart ρ' ∧ ∀ Y, 1 / 2 < ‖g.mean φ q Y‖) →
      (∀ V ∈ chart ρ,
        IntegrableOn (fun q => g.regularIntegrand φ d b U S Z q V)
          (chart d.τ) (productUnif g.X n) ∧
        0 < g.regularFactor φ d b U S Z V ∧
        IsProbabilityMeasure (g.conditionalFine φ d b U S Z V) ∧
        (∀ᵐ q ∂g.conditionalFine φ d b U S Z V,
          q ∈ chart ρ' ∧ ∀ x, residualChord q (S V) x < 2 * d.σ)) ∧
      Measurable (fun V : (chart ρ : Set (Config g.Y n)) =>
        g.regularFactor φ d b U S Z V) ∧
      (∀ A : Set (Config g.X n), MeasurableSet A →
        Measurable (fun V : (chart ρ : Set (Config g.Y n)) =>
          g.conditionalFine φ d b U S Z V A)) ∧
      ∀ b' : ℝ, 0 < b' → ∀ V ∈ chart ρ,
        Real.exp (-b' * g.nextEnergy φ d b b' U S Z V) = g.regularFactor φ d b U S Z V

/-- Initial and ordinary compact potentials are smooth on their chart once
the history partition and observation factors have been proved smooth there.
P2:L918–925, L1878. -/
def CompactEnergyLog.Stmt : Prop :=
  ∀ n R : ℕ, 3 ≤ n → 3 ≤ R → ∀ [NeZero R],
    ∀ (τ b : ℝ), 0 < τ → 0 < b →
    ∀ Z : Config (Site R R) n → ℝ,
      (∀ q ∈ chart τ, 0 < Z q) →
      ContDiffOn ℝ ∞ (normalizedExtension Z) (ambientChart (chart τ)) →
      ContDiffOn ℝ ∞ (normalizedExtension (initialEnergy b Z)) (ambientChart (chart τ)) ∧
      ContDiffOn ℝ ∞ (normalizedExtension (fun V => -Real.log (Z V) / b))
        (ambientChart (chart τ))

end SigmaModel
