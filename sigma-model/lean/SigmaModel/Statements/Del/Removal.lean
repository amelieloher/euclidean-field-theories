module

public import SigmaModel.Defs.Del.Chain
public import SigmaModel.Defs.Del.Removal

/-!
# p.del.removal/regular, p.del.removal/terminal
P2:L3700–3727, L6197–6206, L6256–6275.
The terminal coefficient includes the polynomial factor per omitted bond.

Each of the two results is split into the increments of the test for one label
(P2:L3708–3719) and the geometric sum over failures with the spatial weights
(P2:L3721–3723). The assemblies are in RemovalAssembly.
-/

@[expose] public section

namespace SigmaModel

open Compact Hist Stiff Grad Del MeasureTheory ProbabilityTheory
open scoped ENNReal ContDiff

/-- P2:L3708–3719 and L3724–3726 at a compact step: majorants of the increments for
each label, with the total bounded by the cost. -/
def DelStepIncrements.Stmt : Prop :=
  ∀ (n L : ℕ) (r : Rules n L), r.Valid →
    ∀ b₁ : ℕ, 10*r.t.mesh < b₁ → r.moveRadius ≤ b₁ → ∀ a : ℝ, 0 < a →
    ∃ C c H₀ : ℝ, 0 < C ∧ 0 < c ∧ 1 ≤ H₀ ∧
    ∀ H ≥ H₀, ∃ β₀ : ℝ, H ≤ β₀ ∧
    ∀ (β : ℝ) (R : ℕ), β₀ ≤ β → a*rBeta n β ≤ R →
    ∀ hs : (r.schedule H β R).Valid,
    ∀ D : Chain (r.schedule H β R) hs, r.ChainValid D →
    ∀ K : ReverseKernels (r.schedule H β R) hs false,
      ReverseIdentities D r.φ r.t K →
    letI := (r.schedule H β R).levelNeZero hs false 0
    ∀ f : Config ((r.schedule H β R).LevelSite false 0) n → ℂ,
      Measurable f → ContDiffOn ℝ ∞ (normalizedExtension f) (ambientChart Set.univ) →
    ∀ i : Fin (r.schedule H β R).J,
      letI := (D.steps false i).order
      ∀ o : PrefixOrder (D.steps false i).data, IsPrefixOrder (D.steps false i).data o →
      ∃ M : ((r.schedule H β R).grid hs false i).TestLabel → ℝ≥0∞,
        IncrementBound (D.steps false i).data o (projected K f i.castSucc) c (D.b i.val) M ∧
        (4 ≤ n → 0 ≤ Pcost D r.φ r.t r.Kvel K f i.castSucc ∧
          ∑ j, M j ≤ ENNReal.ofReal
            (C * Pcost D r.φ r.t r.Kvel K f i.castSucc / D.b i.val)) ∧
        (n = 3 → ∑ j, M j ≤ ENNReal.ofReal C * Qcost D r.t b₁ K f i.castSucc)

/-- P2:L3721–3723 at a compact step. Cauchy–Schwarz with the weights 2^t, the spatial
weights and the history representation of the output law. -/
def DelStepRemovalSum.Stmt : Prop :=
  ∀ (n L : ℕ) (r : Rules n L), r.Valid →
    ∀ u : ℝ, 0 < u → u ≤ r.α/32 → ∀ a : ℝ, 0 < a → ∀ c : ℝ, 0 < c →
    ∃ C H₀ : ℝ, 0 < C ∧ 1 ≤ H₀ ∧
    ∀ H ≥ H₀, ∃ β₀ : ℝ, H ≤ β₀ ∧
    ∀ (β : ℝ) (R : ℕ), β₀ ≤ β → a*rBeta n β ≤ R →
    ∀ hs : (r.schedule H β R).Valid,
    ∀ D : Chain (r.schedule H β R) hs, r.ChainValid D →
    ∀ K : ReverseKernels (r.schedule H β R) hs false,
      ReverseIdentities D r.φ r.t K →
    letI := (r.schedule H β R).levelNeZero hs false 0
    ∀ f : Config ((r.schedule H β R).LevelSite false 0) n → ℂ,
      Measurable f → ContDiffOn ℝ ∞ (normalizedExtension f) (ambientChart Set.univ) →
    ∀ i : Fin (r.schedule H β R).J,
      letI := (D.steps false i).order
      ∀ o : PrefixOrder (D.steps false i).data, IsPrefixOrder (D.steps false i).data o →
      ∀ M : ((r.schedule H β R).grid hs false i).TestLabel → ℝ≥0∞,
        IncrementBound (D.steps false i).data o (projected K f i.castSucc) c (D.b i.val) M →
        ENNReal.ofReal (Rcost D r.φ r.t K f u i) ≤ ENNReal.ofReal C * ∑ j, M j

/-- P2:L3700–3727, the increments at the last change. -/
def DelTerminalIncrements.Stmt : Prop :=
  ∀ (n L : ℕ) (r : Rules n L), r.Valid →
    ∀ b₁ : ℕ, 10*r.t.mesh < b₁ → r.moveRadius ≤ b₁ → ∀ a : ℝ, 0 < a →
    ∃ C c H₀ : ℝ, 0 < C ∧ 0 < c ∧ 1 ≤ H₀ ∧
    ∀ H ≥ H₀, ∃ β₀ : ℝ, H ≤ β₀ ∧
    ∀ (β : ℝ) (R : ℕ), β₀ ≤ β → a*rBeta n β ≤ R →
    ∀ hs : (r.schedule H β R).Valid,
    ∀ D : Chain (r.schedule H β R) hs, r.ChainValid D →
    ∀ K : ReverseKernels (r.schedule H β R) hs false,
      ReverseIdentities D r.φ r.t K →
    letI := (r.schedule H β R).levelNeZero hs false 0
    ∀ f : Config ((r.schedule H β R).LevelSite false 0) n → ℂ,
      Measurable f → ContDiffOn ℝ ∞ (normalizedExtension f) (ambientChart Set.univ) →
      let i := Fin.last (r.schedule H β R).J
      letI := (r.schedule H β R).levelNeZero hs false i
      letI := (D.terminal false).order
      ∀ o : PrefixOrder (D.terminal false).data, IsPrefixOrder (D.terminal false).data o →
      ∃ M : Bond ((r.schedule H β R).sideAt false i) → ℝ≥0∞,
        IncrementBound (D.terminal false).data o (projected K f i) c (D.b i.val) M ∧
        (4 ≤ n → 0 ≤ Pcost D r.φ r.t r.Kvel K f i ∧
          ∑ j, M j ≤ ENNReal.ofReal
            (C * Pcost D r.φ r.t r.Kvel K f i / D.b i.val)) ∧
        (n = 3 → ∑ j, M j ≤ ENNReal.ofReal C * Qcost D r.t b₁ K f i)

/-- P2:L3721–3725, the sum at the last change, with the factor for each omitted bond. -/
def DelTerminalRemovalSum.Stmt : Prop :=
  ∀ (n L : ℕ) (r : Rules n L), r.Valid →
    ∀ u : ℝ, 0 < u → u ≤ r.α/32 → ∀ a : ℝ, 0 < a → ∀ c : ℝ, 0 < c →
    ∃ (C H₀ : ℝ) (P : ℕ), 0 < C ∧ 1 ≤ H₀ ∧
    ∀ m : ℕ, ∀ H ≥ H₀, ∃ β₀ : ℝ, H ≤ β₀ ∧
    ∀ (β : ℝ) (R : ℕ), β₀ ≤ β → a*rBeta n β ≤ R →
    ∀ hs : (r.schedule H β R).Valid,
    ∀ D : Chain (r.schedule H β R) hs, r.ChainValid D →
    ∀ K : ReverseKernels (r.schedule H β R) hs false,
      ReverseIdentities D r.φ r.t K →
    letI := (r.schedule H β R).levelNeZero hs false 0
    ∀ f : Config ((r.schedule H β R).LevelSite false 0) n → ℂ,
      Measurable f → ContDiffOn ℝ ∞ (normalizedExtension f) (ambientChart Set.univ) →
      let i := Fin.last (r.schedule H β R).J
      letI := (r.schedule H β R).levelNeZero hs false i
      letI := (D.terminal false).order
      let ν := terminalLaw r.t (D.b i.val) ((D.laws false).U i)
        (D.laws false).Zterminal (fun e q => terminalPass r.t.mesh 8 r.a₂ r.cut q e)
      ∀ o : PrefixOrder (D.terminal false).data, IsPrefixOrder (D.terminal false).data o →
      ∀ M : Bond ((r.schedule H β R).sideAt false i) → ℝ≥0∞,
        IncrementBound (D.terminal false).data o (projected K f i) c (D.b i.val) M →
        finalRemoval (D.terminal false).data (projected K f i) u ν m ≤
          ENNReal.ofReal (C * (logarithmic C P (D.b i.val))^m) * ∑ j, M j

def DelRegularRemoval.Stmt : Prop :=
  ∀ (n L : ℕ) (r : Rules n L), r.Valid →
    ∀ b₁ : ℕ, 10*r.t.mesh < b₁ → r.moveRadius ≤ b₁ →
    ∀ u : ℝ, 0 < u → u ≤ r.α/32 → ∀ a : ℝ, 0 < a →
    ∃ C H₀ : ℝ, 0 < C ∧ 1 ≤ H₀ ∧
    ∀ H ≥ H₀, ∃ β₀ : ℝ, H ≤ β₀ ∧
    ∀ (β : ℝ) (R : ℕ), β₀ ≤ β → a*rBeta n β ≤ R →
    ∀ hs : (r.schedule H β R).Valid,
    ∀ D : Chain (r.schedule H β R) hs, r.ChainValid D →
    ∀ K : ReverseKernels (r.schedule H β R) hs false,
      ReverseIdentities D r.φ r.t K →
    letI := (r.schedule H β R).levelNeZero hs false 0
    ∀ f : Config ((r.schedule H β R).LevelSite false 0) n → ℂ,
      Measurable f → ContDiffOn ℝ ∞ (normalizedExtension f) (ambientChart Set.univ) →
    ∀ i : Fin (r.schedule H β R).J,
      (4 ≤ n → Rcost D r.φ r.t K f u i ≤
        C * Pcost D r.φ r.t r.Kvel K f i.castSucc / D.b i.val) ∧
      (n = 3 → ENNReal.ofReal (Rcost D r.φ r.t K f u i) ≤
        ENNReal.ofReal C * Qcost D r.t b₁ K f i.castSucc)

def DelTerminalRemoval.Stmt : Prop :=
  ∀ (n L : ℕ) (r : Rules n L), r.Valid →
    ∀ b₁ : ℕ, 10*r.t.mesh < b₁ → r.moveRadius ≤ b₁ →
    ∀ u : ℝ, 0 < u → u ≤ r.α/32 → ∀ a : ℝ, 0 < a →
    ∃ (C H₀ : ℝ) (P : ℕ), 0 < C ∧ 1 ≤ H₀ ∧
    ∀ m : ℕ, ∀ H ≥ H₀, ∃ β₀ : ℝ, H ≤ β₀ ∧
    ∀ (β : ℝ) (R : ℕ), β₀ ≤ β → a*rBeta n β ≤ R →
    ∀ hs : (r.schedule H β R).Valid,
    ∀ D : Chain (r.schedule H β R) hs, r.ChainValid D →
    ∀ K : ReverseKernels (r.schedule H β R) hs false,
      ReverseIdentities D r.φ r.t K →
    letI := (r.schedule H β R).levelNeZero hs false 0
    ∀ f : Config ((r.schedule H β R).LevelSite false 0) n → ℂ,
      Measurable f → ContDiffOn ℝ ∞ (normalizedExtension f) (ambientChart Set.univ) →
      let i := Fin.last (r.schedule H β R).J
      letI := (r.schedule H β R).levelNeZero hs false i
      letI := (D.terminal false).order
      let ν := terminalLaw r.t (D.b i.val) ((D.laws false).U i)
        (D.laws false).Zterminal (fun e q => terminalPass r.t.mesh 8 r.a₂ r.cut q e)
      let cost := finalRemoval (D.terminal false).data (projected K f i) u ν m
      let a := ENNReal.ofReal (C * (logarithmic C P (D.b i.val))^m)
      (4 ≤ n → cost ≤ a * ENNReal.ofReal
        (Pcost D r.φ r.t r.Kvel K f i / D.b i.val)) ∧
      (n = 3 → cost ≤ a * Qcost D r.t b₁ K f i)

end SigmaModel


