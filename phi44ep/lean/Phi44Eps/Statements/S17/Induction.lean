module

public import Phi44Eps.Statements.S16.Noise
public import Phi44Eps.Defs.S17.Definitions

/-!
# Section 17.7: cost and inverse mobility are comparable (paper, lines 7363–7553)

Proposition 17.8, Theorem 17.9 and Corollary 17.10. The costs `N_r` are numbers in `[0,∞]`; the bounds here say in particular that they are finite.
-/

@[expose] public noncomputable section

open MeasureTheory Filter
open scoped ENNReal Matrix Topology

namespace Phi44Eps

/-- **Proposition 17.8, Upper junction** (`p.junc.upper`, line 7366). Paper: "Let `κ/2` be good for `T`, let `ℓ = ℓ_T(κ)` and `R = Λ^k ℓ`. Then
`N_R ≤ C(Λ^{αk} a_T(κ) + Λ⁻¹ sup_{4s₀ ≤ s ≤ R} N_s)`."

Form: `C` depends neither on `k` nor on `Λ` (the proof uses only absolute prefactors and `e.junc.cond`). `T ≤ R_max` as everywhere in the section. -/
def UpperJunction.Stmt : Prop :=
  ∀ K : GoodTorusConstants, ∃ C : ℝ, 0 < C ∧ ForJunctionSettings K fun J M Rmax =>
    ∀ T κ : ℝ, T ≤ Rmax → M.IsGoodRate J T (κ / 2) →
      let R := J.Λ ^ J.k * M.length (.ofReal T) κ
      M.cost R ≤ .ofReal C * (.ofReal (J.Λ ^ (M.α * J.k) * M.invMob (.ofReal T) κ) + .ofReal J.Λ⁻¹ * ⨆ s ∈ Set.Icc (4 * M.s₀) R, M.cost s)

/-- **Theorem 17.9, The cost is comparable to the annealed inverse mobility** (`t.junc`, line 7483). Paper: "There are absolute constants `C_⋆`, `Λ` and `C` such that for `4s₀ ≤ r ≤ T ≤ R_max`
`N_r ≤ C_⋆ ā_T(r/Λ)` (e.junc.main). If moreover `Cr ≤ T`, then `C_⋆⁻¹ N_r ≤ ā_T(r) ≤ C N_r` (e.junc.two)."

Form: `C_⋆ = e^{Λ/2}`, for all large `k` and `Λ`. The constant `C` of the second part depends neither on `k` nor on `Λ` (it comes from Lemma 16.9 and the growth of the cost); so a fraction of a
length that is chosen with it is chosen before `Λ` (line 7638). That `r/Λ`, and `r` in the second part, are lengths of the law `E_T`, so that `ā_T` is defined there, is asserted. -/
def CostInverseMobility.Stmt : Prop :=
  ∀ K : GoodTorusConstants, ∃ C : ℝ, 0 < C ∧ ForJunctionSettings K fun J M Rmax =>
    ∀ r T : ℝ, 4 * M.s₀ ≤ r → r ≤ T → T ≤ Rmax →
      (M.IsLength (.ofReal T) (r / J.Λ) ∧ M.cost r ≤ .ofReal (J.Cstar * M.invMobAt (.ofReal T) (r / J.Λ))) ∧
      (C * r ≤ T → M.IsLength (.ofReal T) r ∧ M.cost r ≤ .ofReal (J.Cstar * M.invMobAt (.ofReal T) r) ∧
        .ofReal (M.invMobAt (.ofReal T) r) ≤ .ofReal C * M.cost r)

/-- **Corollary 17.10, The lower junction at every rate** (`c.junc.rate`, line 7533). Paper: "Let `c > 0` be absolute, and let `Λ` be large depending on `c`. Then there is a
constant `C`, which depends on `c` and `Λ`, such that the following holds. Let `4s₀ ≤ s ≤ R ≤ R_max`, and let `κ ≥ c/(N_R R^α)` be a rate with `ℓ_R(κ) ≥ s`. For the base `(R,0)`, every `b ≥ 0` and every site `x₀`,
`E_R[ς_{s,x₀}(h_s)^{-1/2} |K_s^{1/2} E_R[∇U_b | h_s]|²] ≤ C (1 + log(R/s))^{12} |b|_*² / (a_R(κ) ā_R(s))`."

Form: `c` is chosen after `K` and `c₁` and before `k`, `Λ` (first row of the table, line 6830). The proof gives the constant `C C_⋆ Λ^{24}` with `C` depending on `c` only (lines 7550–7552, and
`Λ_s = Λ² + log(R/s) ≤ Λ² (1 + log(R/s))`). This dependence on `Λ` is written out. The condition on `κ` is
`c ≤ κ N_R R^α`. The left side is a lower integral, so it is asserted to be finite. -/
def LowerJunctionEveryRate.Stmt : Prop :=
  ∀ K : GoodTorusConstants, ∀ᶠ c₁ in 𝓝[>] (0 : ℝ), ∀ c : ℝ, 0 < c → ∃ C : ℝ, 0 < C ∧ ForJunctionSettings K fun J M Rmax =>
    ∀ s R κ : ℝ, 4 * M.s₀ ≤ s → s ≤ R → R ≤ Rmax → 0 < κ → .ofReal c ≤ .ofReal (κ * R ^ M.α) * M.cost R → s ≤ M.length (.ofReal R) κ →
      ∀ (b : M.Fld) (x₀ : TorusSite M.N), 0 ≤ b →
        ∫⁻ k, .ofReal (M.size s x₀ k ^ (-(1 / 2) : ℝ) * sqNorm (M.smooth s *ᵥ M.condGrad s (M.slowGrad (.ofReal R) 0 κ b) k)) ∂M.obsLaw s (.ofReal R) 0 ≤
          .ofReal (C * J.Cstar * J.Λ ^ 24 * (1 + Real.log (R / s)) ^ 12 * starNormSq (c₁ / 8) R x₀ b / (M.invMob (.ofReal R) κ * M.invMobAt (.ofReal R) s))

end Phi44Eps
