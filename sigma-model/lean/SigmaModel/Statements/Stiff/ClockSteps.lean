module

public import SigmaModel.Defs.Stiff.Comparison
public import SigmaModel.Statements.Drift.Map
public import Mathlib.Topology.Order.IntermediateValue

/-!
# u.clk.buffer-geometry, u.clk.clock-exit, u.clk.reference-ratio,
# u.clk.jet-recurrence, P2:L2976–2980,L2995–3058.
The stopped arithmetic is independent of the construction of the next
history. The affine normalization is one common fixed point, not a unique one.
-/

@[expose] public section

open SigmaModel.Compact SigmaModel.Pred SigmaModel.Stiff
open scoped ENNReal

namespace SigmaModel

noncomputable section

/-- The geometry is required also for the first potentially exiting step.
Its side threshold covers every fixed power of 1+log b. P2:L2976–2980. -/
def CompactBufferGeometry.Stmt : Prop :=
  ∀ n L : ℕ, 3 ≤ n → 2 ≤ L → IsDyadic L →
  ∀ a C c B : ℝ, 0 < a → 0 < C → 0 < c → 0 < B →
  ∀ m p : ℕ, 0 < m →
  ∃ H₀ : ℝ, 1 ≤ H₀ ∧
  ∀ (s : Schedule), s.n = n → s.L = L → s.mesh = m →
    H₀ ≤ s.H → 0 ≤ s.D₀ → s.D₀ ≤ s.H →
    a*rBeta n s.β ≤ s.R → s.Valid →
    ∀ i < s.J, ∀ b : ℝ, 1 ≤ b → b ≤ C*(s.H+(s.J-i : ℕ)) →
      B*(1+Real.log b)^p ≤ s.sideAt false (i+1) ∧
      4*s.sideAt false (i+1) ≤ s.sideAt true (i+1) ∧
      Real.exp (-c*s.sideAt true (i+1)) ≤ b⁻¹ ^ 2

/-- Uniform stopped summation with the b^-3/2 error of Paper 2. In particular
the right endpoint may be below H at the start of this argument.
The constants C₁,C' precede D₀ and H (P2:L3034–3058). -/
def CompactClockExit.Stmt : Prop :=
  ∀ n L : ℕ, 3 ≤ n → 2 ≤ L →
  ∀ C ρ : ℝ, 0 < C → 0 < ρ → ρ < 1 →
  ∃ C₁ C' : ℝ, 0 < C₁ ∧ 0 < C' ∧
  ∃ H₀ : ℝ, 1 ≤ H₀ ∧ C₁+2 ≤ H₀ ∧
  ∀ s : Schedule, s.n = n → s.L = L → H₀ ≤ s.H →
    0 ≤ s.D₀ → s.D₀ ≤ s.H → s.Valid →
    ∀ b : ℤ → ℝ, b 0 = s.β →
    ∀ k ≤ s.J,
      (∀ i < k, s.H ≤ b (i : ℕ)) →
      (∀ i < k, |b (i+1 : ℕ) - b (i : ℕ) + stiffGamma n L +
        stiffGamma n L/(2*Real.pi*b (i : ℕ))| ≤
          C*(ρ^i + (b (i : ℕ))^(-(3/2 : ℝ)))) →
      (∀ i ≤ k, 1 ≤ b (i : ℕ)) ∧
      (∑ i ∈ Finset.range k,
        |logLength n (b (i+1 : ℕ)) - logLength n (b (i : ℕ)) + Real.log L|) ≤ C₁ ∧
      (∀ i ≤ k, |logLength n (b (i : ℕ)) - logLength n s.β + i*Real.log L| ≤ C₁) ∧
      (∀ i ≤ k, b (i : ℕ) ≤ C'*(s.H+(s.J-i : ℕ))) ∧
      (∀ l ≤ k, b (k : ℕ) + stiffGamma n L*(k-l : ℕ)/2-C' ≤ b (l : ℕ)) ∧
      (C₁+2 ≤ s.D₀ → ∀ i ≤ k, s.H ≤ b (i : ℕ) ∧
        (s.H+(s.J-i : ℕ))/C' ≤ b (i : ℕ)) ∧
      (k = s.J → s.D₀ = C₁+2 → b (k : ℕ) ≤ s.H+C')

/-- Prefix estimates used by Sections 7 and 9, including the reciprocal
variation estimate P2:L3482–3489 and L3036–3037. -/
def CompactClockSums.Stmt : Prop :=
  ∀ n L : ℕ, 3 ≤ n → 2 ≤ L → ∀ C : ℝ, 0 < C →
  ∀ p : ℝ, 1 < p → ∃ A : ℝ, 0 < A ∧
  ∀ J : ℕ, ∀ H : ℝ, 1 ≤ H → ∀ b : ℕ → ℝ,
    (∀ i ≤ J, H ≤ b i ∧ (H+(J-i : ℕ))/C ≤ b i ∧ b i ≤ C*(H+(J-i : ℕ))) →
    (∀ i < J, |b (i+1)-b i| ≤ C) →
    ∀ i ≤ J,
      (∑ j ∈ Finset.range (i+1), (b j)^(-p)) ≤ A*(b i)^(1-p) ∧
      (∑ j ∈ Finset.range i, |(b (j+1))⁻¹-(b j)⁻¹|) ≤ A/(b i)

/-- Preserve the exact order-zero plane Schur discrepancy before lifting the
finite remainder. This avoids applying a shortest lift to the leading term.
P2:L2995–2999. -/
def referenceLift (s : ℕ) (W : Lattice → ℝ)
    (Kplus : Matrix (Site s s) (Site s s) ℝ) : Lattice → ℝ :=
  fun y => W y + shortestLift s (Kplus - planeFold s (convKer W)) 0 y

def ReferenceFixedPoint.Stmt : Prop :=
  ∀ (f : ℝ → ℝ), ContinuousOn f (Set.Icc (1/2) 2) →
    (∀ θ ∈ Set.Icc (1/2 : ℝ) 2, f θ ∈ Set.Icc (1/2 : ℝ) 2) →
    ∃ θ ∈ Set.Icc (1/2 : ℝ) 2, f θ = θ

/-- P2:L3020–3030. The arithmetic of the three triangular jet recurrences.
The weights are chosen in the order a₆, a₄, a₂ before the small-t threshold. -/
def CompactJetRecurrence.Stmt : Prop :=
  ∀ C : ℝ, 0 < C → ∃ a₂ a₄ a₆ t₀ : ℝ,
    0 < a₂ ∧ 0 < a₄ ∧ 0 < a₆ ∧ 0 < t₀ ∧ t₀ < 1 ∧
  ∀ t θ e₂ e₄ e₆ e₂' e₄' e₆' : ℝ, 0 < t → t ≤ t₀ →
    1/2 ≤ θ → θ ≤ 2 → |θ-1| ≤ C*t →
    0 ≤ e₂ → 0 ≤ e₄ → 0 ≤ e₆ →
    e₂ ≤ a₂*t^(5/2 : ℝ) → e₄ ≤ a₄*t^(3/2 : ℝ) → e₆ ≤ a₆*t^(1/2 : ℝ) →
    e₂' ≤ e₂/4 + C*(t*e₄+t^2*e₆+t^(5/2 : ℝ)) →
    e₄' ≤ e₄/4 + C*(e₂+t*e₆+t^(3/2 : ℝ)) →
    e₆' ≤ e₆/4 + C*(e₂+e₄+t^(1/2 : ℝ)) →
    e₂' ≤ a₂*(t/θ)^(5/2 : ℝ) ∧
    e₄' ≤ a₄*(t/θ)^(3/2 : ℝ) ∧ e₆' ≤ a₆*(t/θ)^(1/2 : ℝ)

end
end SigmaModel
