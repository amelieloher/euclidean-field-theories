module

public import YMFlow.Defs.Construction
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# The one-loop exponent, the exit radius, and the sides of the theorems

The numbers in the statements of Theorem A (sections/01-results.tex:16-28) and of Theorem M1
(the working note for M1, Section 1 and display (2)): the exponent `12π²β/(11N²)`, the exit radius `R_e`, and
the side units along whose multiples the infinite-volume limits are taken, `L₀ b^j b^M` for Theorem A
and `L₂ = L₀ bⁿ` for Theorem M1, built from the block factor `b` and the side unit `L₀` of a
construction.
-/

@[expose] public section

noncomputable section

namespace YMFlow

/-- The exponent `12π²β/(11N²) = β/κ` of (e.Re), with `κ = 11N²/(12π²)` (sections/01-results.tex:16, 41). -/
def oneLoopExponent (N : ℕ) (β : ℝ) : ℝ := 12 * Real.pi ^ 2 * β / (11 * (N : ℝ) ^ 2)

/-- The exit radius `R_e = δ β^{-51/121} exp(12π²β/(11N²))` (sections/01-results.tex:16, "R_e\coloneqq\delta\,
\beta^{-\nf{51}{121}}\exp\Big(\frac{12\pi^2}{11N^2}\,\beta\Big)"). Used only for `δ > 0` and
`β ≥ β̄ > 0`. -/
def exitRadius (N : ℕ) (δ β : ℝ) : ℝ :=
  δ * β ^ (-(51 : ℝ) / 121) * Real.exp (oneLoopExponent N β)

/-- The side unit `L₀ b^j b^M` of a construction along whose multiples Theorem A takes its limits
(sections/04-energy.tex:224, "let $L_1\coloneqq L_0b^j$"; sections/01-results.tex:45, "a multiple
of~$L_1\ell_M$", `ℓ_M = b^M`). -/
def Construction.sideA {N : ℕ} {ε : ℝ} (K : Construction N ε) (j M : ℕ) : ℕ+ :=
  ⟨K.L₀ * K.b ^ j * K.b ^ M,
    Nat.mul_pos (Nat.mul_pos K.L₀_pos (Nat.pow_pos (by have := K.three_le_b; omega)))
      (Nat.pow_pos (by have := K.three_le_b; omega))⟩

/-- The number of steps `n = ⌊(β - β_*)/(κ log b)⌋` of the proof of Theorem M1 (the working note for M1,
display (2) before Statement 3.1), with the floor of Mathlib's natural numbers: it is `0` when
`β - β_* < κ log b`, and the integer floor when `β ≥ β_*`. -/
def Construction.stepsM1 {N : ℕ} {ε : ℝ} (K : Construction N ε) (β : ℝ) : ℕ :=
  ⌊(β - K.βstar) / (kappa N * Real.log K.b)⌋₊

/-- The side unit `L₂ = L₀ bⁿ` of the proof of Theorem M1 (the working note for M1, display (2) before
Statement 3.1). -/
def Construction.sideM1 {N : ℕ} {ε : ℝ} (K : Construction N ε) (β : ℝ) : ℕ+ :=
  ⟨K.L₀ * K.b ^ K.stepsM1 β, Nat.mul_pos K.L₀_pos (Nat.pow_pos (by have := K.three_le_b; omega))⟩

end YMFlow
