module

public import SigmaModel.Defs.Spin.Amplitude

/-!
# Summing and normalizing the prediction errors

e.spin.sum (L3544–L3548). The same estimate is used with 2ν in L3752–L3755,
and on a subinterval in L5010–L5016, L5182 and L7644.
x.s89.exponents (L3376–L3381, L3796–L3800).
-/

@[expose] public section

namespace SigmaModel

/-- After the lower bound for B_i-B_j and a uniform comparison b_i ≥ d B_i,
the exponent and accuracy determine the constant. Inputs: the spacing of `gridTop`
from the stiffness results and the integral comparison in `Bg.SumComparison`.
The sum is over a finite range, also when k = j. -/
def SpinErrorSum.Stmt : Prop :=
  ∀ (c d ν M : ℝ), 0 < c → 0 < d → 0 ≤ ν → ν + 1 < M →
    ∃ C : ℝ, 0 < C ∧ ∀ (B b : ℕ → ℝ) (k j : ℕ), k ≤ j → 1 ≤ B j →
      (∀ i ≤ j, B j + c * (j - i : ℕ) ≤ B i ∧ d * B i ≤ b i) →
      (∑ i ∈ Finset.Ico k j, (B i / B j) ^ ν * (b i) ^ (-M)) ≤ C * (B j) ^ (1 - M)

/-- x.s89.exponents, L3376–L3381 and L3796–L3800. The degree-one amplitude
and the mobility scale use the same B on the same branch. -/
def SpinExponents.Stmt : Prop :=
  ∀ n : ℕ, 3 ≤ n → ∀ β B : ℝ, 0 < β → 0 < B →
    spinNu n 1 = (1 + (((n : ℝ) - 2)⁻¹)) / 2 ∧
    β / mobilityScale n β B * (spinAmplitude n 1 β B) ^ 2 = B

/-- The amplitude normalization used in the variance assembly. -/
theorem spin_exponents : SpinExponents.Stmt := by
  intro n hn β B hβ hB
  have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hd : 0 < (n : ℝ) - 2 := by linarith
  let κ := ((n : ℝ) - 2)⁻¹
  have hν : spinNu n 1 = (1 + κ) / 2 := by
    unfold spinNu harmonicExponent κ
    push_cast
    field_simp
    ring
  refine ⟨hν, ?_⟩
  have hp : 0 < B / β := div_pos hB hβ
  have hθ : 0 < (B / β) ^ κ := Real.rpow_pos_of_pos hp _
  have hpow : spinAmplitude n 1 β B ^ (2 : ℕ) = (B / β) * (B / β) ^ κ := by
    calc
      spinAmplitude n 1 β B ^ (2 : ℕ) =
          ((B / β) ^ ((1 + κ) / 2)) ^ ((2 : ℕ) : ℝ) := by
        rw [spinAmplitude, hν, Real.rpow_natCast]
      _ = (B / β) ^ (1 + κ) := by
        rw [← Real.rpow_mul hp.le]
        congr 1
        push_cast
        ring
      _ = _ := by rw [Real.rpow_add hp, Real.rpow_one]
  rw [hpow]
  change β / (B / β) ^ κ * (B / β * (B / β) ^ κ) = B
  field_simp

end SigmaModel

