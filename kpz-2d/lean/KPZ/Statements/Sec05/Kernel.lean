module

public import KPZ.Statements.Sec05.Basic

/-!
# Proposition 5.6: one factor per close pair at each end

Uses: Lemma 5.5 (`GaussianPairForm.Stmt`), Proposition 5.4 ((2.12), through the scaling in the
proof of Proposition 5.6).

Used by: Proposition 5.10 (Step 3 of the proof, with `t = T ≥ d²`, factors
`L(x) = Γ_{|x|∧λ}/Γ_λ`, `λ = √T`), Proposition 5.13 (Step 2 of the proof, with `t ≥ D ≥ d²`,
(5.13)).

Pure analysis: no noise, no flow.
-/

@[expose] public noncomputable section

open MeasureTheory
open scoped ENNReal

namespace KPZ

/-- **Proposition 5.6** (One factor per close pair at each end).

"For every `n ≥ 2` there are `u₀ > 0` and `C`, depending only on `n` and `η`, such that whenever
`u ≤ u₀`, `d² ≤ t ≤ 1` and `Z, X ∈ 𝕋_l^n`,
`p^w_t(Z, X) ≤ C p_t(X - Z) ∏_{1≤i<j≤n} Γ_{|z_i-z_j|∧√t} Γ_{|x_i-x_j|∧√t} / Γ_{√t}²`."

Differences of form:
* `p^w_t` is `attractedKernel` (the kernel of `½Δ + V` on `𝕋_l^n`, `V = ∑_{i<j} w^l(x_i - x_j)`),
  in `[0, ∞]`; the bound therefore also says that it is finite. `p_t(X - Z)` is
  `∏_i p^l_t(x_i - z_i)` (`torusHeat`), and `|z_i - z_j|` is the distance on `𝕋_l` (`torusNorm`).
* `u = u_R` in the weak range (`WeakCoupling η u₀ d v`); `1 ≤ l < ∞` (Section 5.1).
* Points of `𝕋_l^n` are points of `(ℝ²)^n`; both sides are periodic in each position. -/
def KernelCloseFactors.Stmt : Prop :=
  ∀ η : Mollifier, ∀ n : ℕ, 2 ≤ n → ∃ u₀ C : ℝ, 0 < u₀ ∧
    ∀ d v : ℝ, WeakCoupling η u₀ d v → ∀ l : ℝ≥0∞, 1 ≤ l → l < ⊤ →
    ∀ t : ℝ, d ^ 2 ≤ t → t ≤ 1 → ∀ Z X : Fin n → Plane,
      attractedKernel η d v l t Z X ≤ ENNReal.ofReal (C * torusHeat l t (X - Z) *
        ∏ i, ∏ j ∈ Finset.Ioi i,
          gammaFactor η d v (min (torusNorm l (Z i - Z j)) (Real.sqrt t)) *
            gammaFactor η d v (min (torusNorm l (X i - X j)) (Real.sqrt t)) /
            gammaFactor η d v (Real.sqrt t) ^ 2)

end KPZ
