module

public import SigmaModel.Defs.Scales
public import SigmaModel.Statements.Bg.Lattice.SumComparison

/-!
# u.s67.phi, u.s67.exit, t.stiff/ii, t.stiff/iii
L354–363 and L2638–2662. All estimates on `B` use the increasing-branch
relation `IsRemaining`. The input scale is `stepH`.
-/

@[expose] public section

namespace SigmaModel

/-- u.s67.phi, L2638–2642 and L2652–2658. `B` is quantified together with
its defining relation. The exponent `D` is fixed before the threshold in H. -/
def DriftGridCalculus.Stmt : Prop :=
  ∀ (n L : ℕ), 3 ≤ n → 2 ≤ L → ∀ D : ℝ, 0 ≤ D →
    ∃ C H₀ : ℝ, 0 < C ∧ 1 < H₀ ∧ ∀ H β : ℝ, H₀ ≤ H → H ≤ β →
      let N := gridTop n L H β
      (∀ i ≤ N, ∃ B, IsRemaining n β ((L : ℝ) ^ i) B) ∧
      (∀ i ≤ N, ∀ B, IsRemaining n β ((L : ℝ) ^ i) B →
        let h := stepH n L H (N - i)
        H ≤ B ∧ |B - h| ≤ C * (1 + Real.log (h / H))) ∧
      ∀ j ≤ N,
        (∑ i ∈ Finset.range j,
          Real.log (stepH n L H (N - i)) ^ D / stepH n L H (N - i) ^ 2) ≤
          C * (Real.log (stepH n L H (N - j)) ^ D / stepH n L H (N - j))

/-- u.s67.phi, L2646–2651. `K` bounds the increment remainder in units
of `h⁻² (log h)^D`. The strength at the input is in `[h/2,2h]`. -/
def DriftPhiIncrement.Stmt : Prop :=
  ∀ (n L : ℕ), 3 ≤ n → 2 ≤ L → ∀ A D K : ℝ, 0 ≤ A → 0 ≤ D → 0 ≤ K →
    ∃ C H₀ : ℝ, 0 < C ∧ 1 < H₀ ∧
      ∀ h b b' α ζ : ℝ, H₀ ≤ h → h / 2 ≤ b → b ≤ 2 * h →
        |α| + |ζ| ≤ A →
        |b' - b - (α + ζ / b)| ≤ K * (Real.log h ^ D / h ^ 2) →
        let a := ((n : ℝ) - 2) / (2 * Real.pi)
        let e := α + stiffGamma n L
        let η := ζ + stiffGamma n L / (2 * Real.pi)
        h / 3 ≤ b' ∧
        |logLength n b' - logLength n b + Real.log L -
          (e / a + (η - e / (2 * Real.pi)) / (a * b))| ≤
          C * (Real.log h ^ D / h ^ 2)

/-- The common slope bound for the two formal coefficients, L2452. -/
def HasDriftRate (n L : ℕ) (α ζ : ℕ → ℝ) (C ρ : ℝ) : Prop :=
  0 ≤ C ∧ 0 < ρ ∧ ρ < 1 ∧
    ∀ i, |α i + stiffGamma n L| + |ζ i + stiffGamma n L / (2 * Real.pi)| ≤ C * ρ ^ i

/-- The scale-interval increment hypothesis of t.step, with the same sequence
of coefficients at all sides. The antecedent restricts the inputs to the
intervals up to and including i and leaves the first output outside them legal. -/
def HasStoppedDrift (n L N : ℕ) (α ζ b : ℕ → ℝ) (K D H : ℝ) : Prop :=
  let h := fun i => stepH n L H (N - i)
  ∀ i < N, (∀ k ≤ i, h k / 2 ≤ b k ∧ b k ≤ 2 * h k) →
    |b (i + 1) - b i - (α i + ζ i / b i)| ≤
      K * (Real.log (h i) ^ D / h i ^ 2)

/-- u.s67.exit, L2638–2662. The stopped increment and the start `b 0 = β`
suffice to keep the entire sequence in the input intervals. -/
def DriftNoExit.Stmt : Prop :=
  ∀ (n L : ℕ), 3 ≤ n → 2 ≤ L → ∀ (α ζ : ℕ → ℝ) (C₀ ρ : ℝ),
    HasDriftRate n L α ζ C₀ ρ → ∀ D K : ℝ, 0 ≤ D → 0 ≤ K →
      ∃ H₀ : ℝ, 1 < H₀ ∧ ∀ H β : ℝ, H₀ ≤ H → H ≤ β →
        let N := gridTop n L H β
        ∀ b : ℕ → ℝ, b 0 = β → HasStoppedDrift n L N α ζ b K D H →
          ∀ j ≤ N,
            stepH n L H (N - j) / 2 ≤ b j ∧ b j ≤ 2 * stepH n L H (N - j)

/-- t.stiff/ii, L354–358 and L2662. Given the interval estimates, convert
the common increment error from `stepH` to `IsRemaining` units. -/
def DriftRegularIncrement.Stmt : Prop :=
  ∀ (n L : ℕ), 3 ≤ n → 2 ≤ L → ∀ D K : ℝ, 0 ≤ D → 0 ≤ K →
    ∃ H₀ C : ℝ, 1 < H₀ ∧ 0 < C ∧ ∀ H β : ℝ, H₀ ≤ H → H ≤ β →
      let N := gridTop n L H β
      ∀ (α ζ b : ℕ → ℝ), HasStoppedDrift n L N α ζ b K D H →
      (∀ j ≤ N, stepH n L H (N - j) / 2 ≤ b j ∧
        b j ≤ 2 * stepH n L H (N - j)) →
      ∀ i < N, ∀ B, IsRemaining n β ((L : ℝ) ^ i) B →
        |b (i + 1) - b i - (α i + ζ i / b i)| ≤ C * (Real.log B ^ D / B ^ 2)

/-- t.stiff/iii, L359–363 and L2646–2660. The constant in the remaining-strength
estimate is uniform in H, beta and all reached levels. -/
def DriftGridComparison.Stmt : Prop :=
  ∀ (n L : ℕ), 3 ≤ n → 2 ≤ L → ∀ (α ζ : ℕ → ℝ) (C₀ ρ : ℝ),
    HasDriftRate n L α ζ C₀ ρ → ∀ D K : ℝ, 0 ≤ D → 0 ≤ K →
      ∃ H₀ C : ℝ, 1 < H₀ ∧ 0 < C ∧ ∀ H β : ℝ, H₀ ≤ H → H ≤ β →
        let N := gridTop n L H β
        ∀ b : ℕ → ℝ, b 0 = β → HasStoppedDrift n L N α ζ b K D H →
        (∀ j ≤ N, stepH n L H (N - j) / 2 ≤ b j ∧
          b j ≤ 2 * stepH n L H (N - j)) →
        ∀ j ≤ N, ∀ B, IsRemaining n β ((L : ℝ) ^ j) B →
          |logLength n (b j) - logLength n B -
              2 * Real.pi / ((n : ℝ) - 2) *
                ∑ i ∈ Finset.range j, (α i + stiffGamma n L)| ≤
            C * (Real.log B ^ D / B) ∧
          |b j - B| ≤ C

/-- u.s67.phi, L2652–2658 and L2699–2707. The grid spacing is comparable
to the number of observations, uniformly down to the last level. The
weighted inverse-square tails use `DriftGridCalculus`. -/
def DriftGridSpacing.Stmt : Prop :=
  ∀ (n L : ℕ), 3 ≤ n → 2 ≤ L → ∃ c C H₀ : ℝ, 0 < c ∧ 0 < C ∧ 1 < H₀ ∧
    ∀ H β : ℝ, H₀ ≤ H → H ≤ β → ∀ (i j : ℕ), i ≤ j → j ≤ gridTop n L H β →
      ∀ B B' : ℝ, IsRemaining n β ((L : ℝ) ^ i) B →
        IsRemaining n β ((L : ℝ) ^ j) B' →
        c * (j - i : ℕ) ≤ B - B' ∧ B - B' ≤ C * (j - i : ℕ)

/-- u.s67.exit, L2658–2662. The stronger distance bound used at L6941
in the comparison to a chain with an inclined first observation. -/
def DriftIntervalDistance.Stmt : Prop :=
  ∀ (n L : ℕ), 3 ≤ n → 2 ≤ L → ∀ K : ℝ, 0 ≤ K →
    ∃ C H₀ : ℝ, 0 < C ∧ 1 < H₀ ∧ ∀ H β : ℝ, H₀ ≤ H → H ≤ β →
      let N := gridTop n L H β
      ∀ j ≤ N, ∀ B b, IsRemaining n β ((L : ℝ) ^ j) B → |b - B| ≤ K →
        let h := stepH n L H (N - j)
        |b - h| ≤ C * (1 + Real.log (h / H))

end SigmaModel
