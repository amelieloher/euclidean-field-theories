module

public import SigmaModel.Defs.Join.Potential

/-!
# B, L2, L3: common weighted potential argument
P2:L4158–4171 (replacement). This statement is the shared finite-walk step
between the pointwise variations and the two lattice path constructions.
The energy drift premise is the summed A2 or A4. No field-dependent
regularization, step size or step count is needed.
-/

@[expose] public section

namespace SigmaModel

open scoped ContDiff

/-- Given the summed drift bound and the adjoint weight equation, a finite walk
with intervening normalized curves realizes a path and the terminal potential
bound. Uniform over supports of bounded cardinality, even in infinite volume.
The error margin h₀ < h leaves room to regularize at η > 0, run the greedy walk
with mesh T/N, and bound the energy between its mesh points. -/
def JoinWeightedPotential.Stmt : Prop :=
  ∀ (M : ℕ) (T lam U h₀ h : ℝ), 0 < T → 0 < lam → 0 ≤ U → h₀ < h →
    ∃ length : ℝ, 0 ≤ length ∧
      ∀ (p : ℕ) (Q P : Finset (Site p p)), (p = 0 ∨ 3 ≤ p) →
        P ⊆ Q → Q.card ≤ M →
      ∀ (c : Sph 3) (χ k : Site p p → ℝ) (μ : Site p p → ℝ → ℝ),
        (∀ x, χ x ∈ Set.Icc 0 1) → (∀ x ∉ P, χ x = 0) →
        (∀ x ∈ Q, 0 ≤ k x ∧ ContDiff ℝ 2 (μ x) ∧
          ∀ t ∈ Set.Icc 0 T, 0 ≤ μ x t ∧ μ x t ≤ U ∧
            |deriv (μ x) t| ≤ U ∧ |deriv (deriv (μ x)) t| ≤ U ∧
            deriv (μ x) t = lam * k x - χ x ^ 2 * μ x t) →
        ∀ q : Config (Site p p) 3,
        (∀ v : Config (Site p p) 3, (∀ x ∉ P, v x = q x) →
          (∑ i : Fin 2, ∑ x ∈ bondsMeeting Q i,
            joinSecond (fun a τ => joinBond (joinCurve c (v x) a (χ x) τ)
              (joinCurve c (v (x + step p p i)) a (χ (x + step p p i)) τ))) ≤
            ∑ x ∈ Q, k x * Real.sqrt (joinDefect c (v x))) →
        ∀ I : ℝ,
          joinPotential Q c q q lam I T μ ≤ h₀ →
          ∃ v : Config (Site p p) 3,
            JoinPath Q P q v length (energyOn 1 Q q + h / lam - I) ∧
            joinPotential Q c q v lam I 0 μ ≤ h

end SigmaModel

