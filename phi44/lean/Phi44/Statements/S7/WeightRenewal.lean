module

public import Phi44.Defs.S7.Capacity
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Topology.Order.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef

/-!
# Proposition 7.7 (`p.capacity`, paper line 1025): the weight is renewed
-/

@[expose] public section

open scoped Matrix Topology
open Filter

namespace Phi44

/-- **Proposition 7.7** (`p.capacity`, paper lines 1025–1040, proof 980–1126).

Paper: *Let the constants be as in Section 7.2, except that `ϱ' ∈ (0, ϱ)` may be any rate, with `b` large depending on it,
and let `ε_0` be small depending on `b` and `ϱ'`. Let `S`, `D`, `w` and `v_y` be as in Lemma 7.6, with `t ≤ b⁻²θ`, and `w̄` as
in `e.cap`. Then `D̄ = T((S + T*T)⁻¹ - (S + T*T + D)⁻¹)T*` satisfies (e.renewal) `D̄ ≥ 2γw̄ + (δ/2)Δ_{w̄}` and
`|D̄| ≤ (Λ/2)⟦w̄⟧_{2ϱ}`. With `C` depending on `ϱ'`, for every site `y` at level `m + 1`, (e.blockmean)
`b⁻⁴ ∑_{x ∈ □_y} w(x) ≤ C w̄(y)` and (e.columns)
`∑_{x,x'} w(x) e^{-ϱ'|x-x'|} e^{8ϱ|x'-by|/b} v_y(x')² ≤ C ⟦w̄⟧_{2ϱ}(y)`.*

Order of the constants: `ϱ`, `κ = γ/δ` (the proof fixes `γ/δ = 1/(16C)`, line 1158; any smaller ratio works, as the lower bound
is used only through `δ/(8C) ≥ 2γ`), `δ` (small depending on `ϱ`, `γ/δ`: `δ C(ϱ) ≤ c_N`, `δ ≤ 8c_N`), `Λ` (`Λ ≥ 2C(δ)`,
line 1186); any `ϱ' ∈ (0, ϱ)`; `C` depending on these and `ϱ'`; `b` large;
then a threshold `θ₀` for `θ` and a threshold for `ε_0`, both depending on `b` and `ϱ'`
only (lines 813, 1026: "`ε_0` small depending on `b` and `ϱ'`").
The proof uses `θ` and `ε_0` only through `t̄ ≤ θ + C(ϱ')b²ε_0` small (line 1062) and `t̄²` small (line 1126), so the two
thresholds can be chosen independently, each making its summand at most half the bound: the threshold of `ε_0` does not
depend on `θ ≤ θ₀`. (Nested `∀ᶠ θ, ∀ᶠ ε_0` would let it depend on `θ`, which is weaker than the paper.)
The constants `c₀`, `ζ` of Lemma 7.6 enter only the proof (it may take any admissible values) and not the
statement; `Λ'`, `ς` play no role.

Form of the Lean statement.
* `w̄ = capacityWeight b ϱ δ D w` with the cutoff `ι_y` and the constant `c` of `e.cap` fixed in `Defs/Capacity`
  (`blockCutoff`, `capacityConst = 1/1250`); `D̄ = renewedCurvature b S D`; `v_y` is column `y` of `columnMatrix b S D`.
* `S`, `D`, `w` as in `CoercivityWithMultiplier.Stmt`, including the hypothesis that `D` is symmetric (automatic in the
  paper). The mass is `t ∈ (0, b⁻²θ]` (`t ≤ 1` since `θ ≤ 1`).
* `⟦w̄⟧_{2ϱ}(y) = env (2ϱ) w̄ ![y]`, and the block `□_y` is `{x | inBlock b y x}`.
* The first two conclusions say that `S + T*T` and `S + T*T + D` are positive definite, so that the inverses read by
  `renewedCurvature` and `columnMatrix` are true inverses (by `CoercivityWithMultiplier.Stmt` with multiplier `1`,
  at `(D, w)` and at `(0, 0)`, for `ε_0` also below its threshold).
* The third conclusion, `CapacityAttained`, says that the infimum in `capacityWeight` is attained, so that `w̄` is the paper's
  minimum (it follows from `CapacityNormalization.Stmt`, whose hypotheses `e.curv` gives with `κδ ≥ 0`). -/
def WeightRenewal.Stmt : Prop :=
  ∀ᶠ ϱ in 𝓝[>] (0 : ℝ), ∀ᶠ κ in 𝓝[>] (0 : ℝ), ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ᶠ Λ in atTop,
  ∀ ϱ' ∈ Set.Ioo (0 : ℝ) ϱ, ∃ C > (0 : ℝ), ∀ᶠ (b : ℕ) in atTop,
  ∃ θ₀ ∈ Set.Ioc (0 : ℝ) (1 / 2), ∃ ε₀max > (0 : ℝ), ∀ θ ∈ Set.Ioc (0 : ℝ) θ₀, ∀ ε₀ ∈ Set.Ioc (0 : ℝ) ε₀max,
    ∀ [NeZero b], Odd b → ∀ (N' : ℕ) [NeZero N'], Even N' → ∀ m : ℕ,
    ∀ ν ∈ Set.Icc (1 / 2 : ℝ) 2, ∀ t ∈ Set.Ioc (0 : ℝ) (θ / (b : ℝ) ^ 2),
    ∀ S : Matrix (TorusSite (b * N')) (TorusSite (b * N')) ℝ, S.IsSymm → IsConvolution S →
    (∀ x y, |S x y - (refCov b m (b * N') ν t)⁻¹ x y| ≤ ε₀ * env ϱ' 1 ![x, y]) →
    ∀ (D : Matrix (TorusSite (b * N')) (TorusSite (b * N')) ℝ) (w : TorusField (b * N')),
      D.IsSymm → IsWeight w → CurvatureBounds (κ * δ) δ Λ ϱ D w →
      -- the two matrices inverted by `renewedCurvature` and `columnMatrix` are positive definite
      (S + (blockAvg b N')ᵀ * blockAvg b N').PosDef ∧
      (S + (blockAvg b N')ᵀ * blockAvg b N' + D).PosDef ∧
      CapacityAttained b ϱ δ D w ∧
      -- e.renewal
      FormLE ((2 * (κ * δ)) • Matrix.diagonal (capacityWeight b ϱ δ D w) +
          (δ / 2) • weightedLaplacian ϱ (capacityWeight b ϱ δ D w)) (renewedCurvature b S D) ∧
      (∀ y y' : TorusSite N', |renewedCurvature b S D y y'| ≤ Λ / 2 * env (2 * ϱ) (capacityWeight b ϱ δ D w) ![y, y']) ∧
      -- e.blockmean
      (∀ y : TorusSite N',
        ((b : ℝ) ^ 4)⁻¹ * ∑ x ∈ Finset.univ.filter (inBlock b y), w x ≤ C * capacityWeight b ϱ δ D w y) ∧
      -- e.columns
      ∀ y : TorusSite N',
        ∑ x, ∑ x', w x * Real.exp (-ϱ' * torusDist x x') * Real.exp (8 * ϱ * torusDist x' (scaleSite b y) / b) *
            columnMatrix b S D x' y ^ 2 ≤ C * env (2 * ϱ) (capacityWeight b ϱ δ D w) ![y]

end Phi44
