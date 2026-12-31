module

public import SigmaModel.Defs.Scales

/-!
# The scales with `k` observations left (paper, L1016-L1030, L1306-L1311)

x.s45.scales. The scales are defined in `Defs/Scales.lean`. `IsLargeScales` lists the inequalities
"for `H` large" which Sections 4 to 6 use; `LargeScales` proves them once. Every inequality holds
with an arbitrary fixed power `s` and an arbitrary constant `K`. The order is that of
the constants: the power `s` before `L`, then `P_cut`, then `D_log`, then `K` (which may
depend on `L` and on all constants `C_L`), then `H`.
-/

@[expose] public section

namespace SigmaModel

/-- The inequalities for large `H` at every number `k` of remaining observations. `s` is a fixed
power, `K` a constant. -/
structure IsLargeScales (n L : ℕ) (H P D : ℝ) (s : ℕ) (K : ℝ) : Prop where
  /-- `H` itself is large -/
  base : K ≤ H
  /-- the logarithm of `H(k)` is large; in particular `H(k) > 1` and `M_k ≥ K` -/
  log : ∀ k, K ≤ Real.log (stepH n L H k)
  /-- one observation changes `H(k)` by a factor close to one (L1020) -/
  ratioH : ∀ k, stepH n L H (k + 1) ≤ (1 + K⁻¹) * stepH n L H k
  /-- `M'/M → 1` (L1020) -/
  ratioM : ∀ k, (stepM n L H k : ℝ) ≤ stepM n L H (k + 1) ∧
    (stepM n L H (k + 1) : ℝ) ≤ (1 + K⁻¹) * stepM n L H k
  /-- `u'/u → 1`; the threshold increases along the chain (L1020) -/
  ratioU : ∀ k, stepU n L H P (k + 1) ≤ stepU n L H P k ∧ stepU n L H P k ≤ (1 + K⁻¹) *
      stepU n L H P (k + 1)
  /-- the threshold beats every fixed power of `M` -/
  window : ∀ k, K * (stepM n L H k : ℝ) ^ s ≤ stepP n L H P k
  /-- the threshold is small, also against powers of `M` and of `p` -/
  small : ∀ k, K * (stepM n L H k : ℝ) ^ s * stepP n L H P k ^ s * stepU n L H P k ≤ 1
  /-- the range of the masks is `o(M)` (L1039, L1098) -/
  mask : ∀ k, K * Real.log (2 / stepU n L H P k) ≤ stepM n L H k
  /-- a tail beyond `M` is smaller than every power of `H(k)` -/
  tail : ∀ k, Real.exp (-(stepM n L H k : ℝ) / K) * K * stepH n L H k ^ s ≤ 1
  /-- the weight of a long bond, with the entropy of its cover, is smaller than every power of
  `H(k)` (L1100) -/
  weight : ∀ k, stepW n L H P k * K * (stepM n L H k : ℝ) ^ s * stepH n L H k ^ s ≤ 1
  /-- the cost of a long bond beats the entropy per unit of load (L1099-L1101) -/
  cost : ∀ k, K * (Real.log (stepM n L H k) + 1) + K * stepP n L H P k ^ (1 / 4 : ℝ) ≤
      stepP n L H P k
  /-- three factors `g²` with any fixed powers of `M` and `p` fit into the bound `δ_k` (L1303,
  L1090) -/
  error : ∀ k, K * (stepM n L H k : ℝ) ^ s * stepP n L H P k ^ s * (stepH n L H k ^ 3)⁻¹ ≤
      stepDelta n L H D k
  /-- `δ_k` with powers of `M` and `p` is still of smaller order than `H(k)⁻²` -/
  delta : ∀ k, K * (stepM n L H k : ℝ) ^ s * stepP n L H P k ^ s * stepDelta n L H D k *
      stepH n L H k ^ 2 ≤ 1

/-- **All inequalities for large `H`** (x.s45.scales, L1016-L1030, L1306-L1311). -/
def LargeScales.Stmt : Prop :=
  ∀ s : ℕ, ∃ P₀ : ℝ, ∀ P : ℝ, P₀ ≤ P → ∃ D₀ : ℝ, ∀ D : ℝ, D₀ ≤ D → ∀ n L : ℕ, 3 ≤ n → 2 ≤ L →
      ∀ K : ℝ, 1 ≤ K →
    ∃ H₀ : ℝ, ∀ H : ℝ, H₀ ≤ H → IsLargeScales n L H P D s K

/-- **The level and the remaining stiffness** (L1024, used in L1096 and for the range of `b_i`): on
the grid of Theorem B, `β` is at least `H(k)` at level zero and at most twice as large, up to the
step of the grid. For `H ≥ H_0(n, L)`. -/
def GridStrength.Stmt : Prop :=
  ∀ n L : ℕ, 3 ≤ n → 2 ≤ L → ∃ H₀ : ℝ, ∀ H β : ℝ, H₀ ≤ H → H ≤ β →
    stepH n L H (gridTop n L H β) ≤ β ∧ β ≤ 2 * stepH n L H (gridTop n L H β)

end SigmaModel
