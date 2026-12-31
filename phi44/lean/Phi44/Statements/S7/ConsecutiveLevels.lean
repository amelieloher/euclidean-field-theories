module

public import Phi44.Defs.S7.Reference
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Proposition 7.2 (`p.levels`, paper line 730): consecutive levels
-/

@[expose] public section

open scoped Matrix

namespace Phi44

/-- **Proposition 7.2** (`p.levels`, paper lines 729–744, proof 688–730).

Paper: *There are an absolute constant `c > 0` and a constant `C(b)` such that the following holds for `1 ≤ m ≤ M`,
`ν ∈ [1/2, 2]`, `t ∈ (0, 1]` and all sites `x, y` at level `m`. If `m < M`, then for every site `y'` at level `m + 1`
(e.levels) `|(C_m⁻¹ - C'_{m-1}⁻¹)(x,y)| + |(Γ_m - Γ'_{m-1})(x,y)| + |(J_m - J'_{m-1})(x,y')|
≤ C(b) ℓ_m^{-c} (e^{-c|x-y|/b} + e^{-c|x-by'|/b})`. Further, (e.long)
`max_{x,y}|(C_m - C'_{m-1})(x,y)| + ‖P_m - P'_{m-1}‖ ≤ C(b) ℓ_m^{-c}`.*

Here a prime marks the matrices and tensors at level `m - 1` of the torus of side `L/b`, at the same `ν` and `t` (line 727):
their torus is the torus at level `m` (side `N`), so they are `refCov b (m-1) N ν t`, `refGamma b (m-1) N' ν t`,
`refJ b (m-1) N' ν t`, `quarticProfile b (m-1) N ν t`.

Form of the Lean statement.
* The norm `‖·‖` of `e.long` is `e.norm4` (line 724) with the rate `ϱ'` of Section 7.2, which satisfies `ϱ' ≤ c/2` for the rate
  `c` of `p.reference` (line 727). We state the bound for every `ϱ' ∈ (0, ϱ'₀]` with an absolute `ϱ'₀`, with `C(b)` chosen after
  `ϱ'` (it depends on `ϱ'`, which is an absolute constant of Section 7.2).
* The sum in `e.long` is split into two bounds with the same constant (equivalent up to the factor `2`).
* Tori and `m < M`: as in `GaussianReference.Stmt` (side `N` even; `m < M`: side `b N'` with `N'` even). -/
def ConsecutiveLevels.Stmt : Prop :=
  ∃ c > (0 : ℝ), ∃ ϱ'₀ > (0 : ℝ), ∀ ϱ' ∈ Set.Ioc (0 : ℝ) ϱ'₀, ∀ (b : ℕ) [NeZero b], 3 ≤ b → Odd b →
    ∃ Cb > (0 : ℝ),
      -- e.levels, `m < M`
      (∀ (N' : ℕ) [NeZero N'], Even N' → ∀ m : ℕ, 1 ≤ m → ∀ ν ∈ Set.Icc (1 / 2 : ℝ) 2, ∀ t ∈ Set.Ioc (0 : ℝ) 1,
        ∀ (x y : TorusSite (b * N')) (y' : TorusSite N'),
          |(refCov b m (b * N') ν t)⁻¹ x y - (refCov b (m - 1) (b * N') ν t)⁻¹ x y| +
              |refGamma b m N' ν t x y - refGamma b (m - 1) N' ν t x y| +
              |refJ b m N' ν t x y' - refJ b (m - 1) N' ν t x y'| ≤
            Cb * ((b : ℝ) ^ m) ^ (-c) *
              (Real.exp (-c * torusDist x y / b) + Real.exp (-c * torusDist x (scaleSite b y') / b))) ∧
      -- e.long
      ∀ (N : ℕ) [NeZero N], Even N → ∀ m : ℕ, 1 ≤ m → ∀ ν ∈ Set.Icc (1 / 2 : ℝ) 2, ∀ t ∈ Set.Ioc (0 : ℝ) 1,
        (∀ x y : TorusSite N, |refCov b m N ν t x y - refCov b (m - 1) N ν t x y| ≤ Cb * ((b : ℝ) ^ m) ^ (-c)) ∧
        norm4 ϱ' (fun ys => quarticProfile b m N ν t ys - quarticProfile b (m - 1) N ν t ys) ≤
          Cb * ((b : ℝ) ^ m) ^ (-c)

end Phi44
