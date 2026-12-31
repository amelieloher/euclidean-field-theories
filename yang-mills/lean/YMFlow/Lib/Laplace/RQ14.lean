module

public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import Mathlib.Topology.Algebra.Polynomial
public import YMFlow.Lib.Laplace.RQ3
public import YMFlow.Paper.Defs.S11Crit

/-!
# The coefficients of the block average from Laplace's expansion at a coarse field

`NiceExp K W L γ`: Laplace's expansion `-log laplaceIntV(exp B) = κ(β) + Σ_{h<4} β^{1-h}γ_h(B) + O(β^{-3})` for small
`B`, with smooth `γ_h` (what Laplace's method gives in the coordinates `V = exp B`). Inserting `B ↦ β^{-1/2}B` and
comparing with the expansion of `IsTorusBlockAverage` (`J = 4`) gives, by the uniqueness of expansions in `s = β^{-1/2}`,
`P_j(B) = Σ_{2h+1 ≤ j+2} taylorCoeff (j+2-2h) (s ↦ γ_h(sB))` for `j ≤ 4` (`ptor_eq`; B:45-53).

Taken from `YMFlow.M3.Proofs.Reproduction.Expand`, only the declarations
that the requested files need.
-/

@[expose] public section

noncomputable section

open Finset Set

namespace YMFlow.Lib.Laplace

variable {N : ℕ} {ε c : ℝ} {Cj : ℕ → ℝ} {L : ℕ+}

/-- **Laplace's expansion in the coordinates `V = exp B`** of the coarse field, with smooth coefficients. -/
def NiceExp (K : Construction N ε) {q : ℕ} (W : Fin (q + 1) → LocalAction N c Cj) (L : ℕ+)
    (γ : Fin 4 → Field (Torus L) (Lie N) → ℝ) : Prop :=
  (∀ h, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (γ h)) ∧
  ∃ c₀ : ℝ, 0 < c₀ ∧ c₀ ≤ K.δ₀ / 4 ∧ ∀ c' : ℝ, 0 < c' → c' ≤ c₀ →
    ∃ (r C β₀ : ℝ) (κ : ℝ → ℝ), 0 < r ∧ 0 < β₀ ∧ ∀ β : ℝ, β₀ ≤ β →
      ∀ B : Field (Torus L) (Lie N), ‖B‖ ≤ r →
        0 < laplaceIntV K W L c' β (expField B) ∧
        |-Real.log (laplaceIntV K W L c' β (expField B)) - κ β -
          ∑ h : Fin 4, β ^ ((1 : ℝ) - (h : ℕ)) * γ h B| ≤ C * β ^ (-3 : ℝ)

/-- `((s²)⁻¹)^x = s^{-2x}`. -/
theorem inv_sq_rpow {s : ℝ} (hs : 0 < s) (x : ℝ) : ((s ^ 2)⁻¹ : ℝ) ^ x = s ^ (-2 * x) := by
  rw [Real.inv_rpow (by positivity), ← Real.rpow_natCast s 2, ← Real.rpow_mul hs.le,
    ← Real.rpow_neg hs.le]
  ring_nf

theorem inv_sq_rpow_nat {s : ℝ} (hs : 0 < s) (x : ℝ) (n : ℕ) (hx : -2 * x = n) :
    ((s ^ 2)⁻¹ : ℝ) ^ x = s ^ n := by
  rw [inv_sq_rpow hs, hx, Real.rpow_natCast]

end YMFlow.Lib.Laplace
