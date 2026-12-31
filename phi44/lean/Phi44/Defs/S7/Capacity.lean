module

public import Phi44.Defs.S7.Admissible
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Multipliers and the renewed weight (paper, Section 7.4, lines 949–1028)

* `IsMultiplier b c₀ ζ ρ` (`e.multiplier`, line 958): `ρ(x) = e^{ψ(x)} (1 + b/(1 + |x - x_0|))^{ζ'}` with
  `|ψ(x) - ψ(y)| ≤ c₀|x - y|/b`, `0 ≤ ζ' ≤ ζ` and a site `x_0`.
* `blockCutoff b y = ι_y` (line 1015): the paper takes any function with values in `[0, 1]`, equal to one at distance at most
  `b/4` from the block `□_y`, zero at distance at least `b` from it, with differences at most `C/b`. We fix one:
  `ι_y(x) = min(1, max(0, (b - d(x, □_y))/(3b/4)))`, `d` the Euclidean distance to the block; its differences are at most
  `4/(3b)`, since `d` changes by at most one between neighbours.
* `capacityConst = 1/1250`, the small absolute constant `c` of `e.cap` (line 1017). The paper needs `c` small only for
  `w̄ ≤ 1` (line 1020, with `u = 0`): for our `ι_y` the energy `⟨ι_y, (-Δ + b⁻²) ι_y⟩` is at most `1233 b²` (at most `(3b)⁴`
  sites in the support, at most `8·(3b)⁴` differences, each at most `4/(3b)`), so `w̄ ≤ 1233/1250 < 1`. The other
  constants (`γ/δ`, `Λ`, `C`) are chosen after `c` (lines 1158, 1186), so fixing `c` loses nothing.
* `capacityWeight ϱ δ b D w = w̄` (`e.cap`, line 1017), at level `m + 1` (side `N'`), from a matrix `D` and a weight `w` at
  level `m` (side `b N'`): `w̄(y) = (c/b²) min_u {⟨u, (D - δΔ_w) u⟩ + ⟨u - ι_y, (-Δ + b⁻²)(u - ι_y)⟩}`. The minimum is
  written as an infimum (a junk `0` where the objective is not bounded below). `CapacityAttained b ϱ δ D w` says that the
  infimum is attained at every `y`, so that it is the paper's minimum; `CapacityNormalization.Stmt` (background) states that
  this holds, with `0 ≤ w̄ ≤ 1233/1250`, when `D - δΔ_w ≥ 0` as a form (which `e.curv` gives, line 1056:
  "`D_+ = D - δΔ_w ≥ γw`").
  Every statement that reads `w̄` concludes `CapacityAttained`.
* `renewedCurvature b S D = D̄ = T((S + T*T)⁻¹ - (S + T*T + D)⁻¹)T*` (line 1028).
* `columnMatrix b S D = (S + T*T + D)⁻¹ T*`, whose column `y` is `v_y` (line 974).
-/

@[expose] public section

open scoped Matrix

namespace Phi44

variable (b : ℕ) [NeZero b] {N : ℕ} [NeZero N]

/-- A multiplier (`e.multiplier`, paper line 958): `ρ(x) = e^{ψ(x)} (1 + b/(1 + |x - x_0|))^{ζ'}` with
`|ψ(x) - ψ(y)| ≤ c₀|x - y|/b`, `0 ≤ ζ' ≤ ζ` and a site `x_0`. -/
def IsMultiplier (c₀ ζ : ℝ) (ρ : TorusField N) : Prop :=
  ∃ (ψ : TorusField N) (ζ' : ℝ) (x₀ : TorusSite N),
    (∀ x y, |ψ x - ψ y| ≤ c₀ * torusDist x y / b) ∧ 0 ≤ ζ' ∧ ζ' ≤ ζ ∧
    ∀ x, ρ x = Real.exp (ψ x) * (1 + b / (1 + torusDist x x₀)) ^ ζ'

/-- The Euclidean distance `d(x, □_y)` from a site `x` at level `m` (side `b N'`) to the block of the site `y` at level
`m + 1` (side `N'`). -/
noncomputable def distToBlock {N' : ℕ} (y : TorusSite N') (x : TorusSite (b * N')) : ℝ :=
  sInf ((fun x' => torusDist x x') '' {x' | inBlock b y x'})

/-- The cutoff `ι_y` of `e.cap` (paper line 1015): `min(1, max(0, (b - d(x, □_y))/(3b/4)))`; it is one at distance at most
`b/4` from the block, zero at distance at least `b`, and has differences at most `4/(3b)`. -/
noncomputable def blockCutoff {N' : ℕ} (y : TorusSite N') : TorusField (b * N') :=
  fun x => min 1 (max 0 ((b - distToBlock b y x) / (3 * b / 4)))

/-- The absolute constant `c` of `e.cap` (paper line 1017); see the module docstring. -/
noncomputable def capacityConst : ℝ := 1 / 1250

/-- The renewed weight `w̄` (`e.cap`, paper line 1029) at level `m + 1` (side `N'`) of a matrix `D` and a weight `w` at level
`m` (side `b N'`), with the rate `ϱ` of `Δ_w` and the constant `δ`:
`w̄(y) = (c/b²) min_u {⟨u, (D - δΔ_w) u⟩ + ⟨u - ι_y, (-Δ + b⁻²)(u - ι_y)⟩}`. -/
noncomputable def capacityWeight (ϱ δ : ℝ) {N' : ℕ} [NeZero N'] (D : Matrix (TorusSite (b * N')) (TorusSite (b * N')) ℝ)
    (w : TorusField (b * N')) : TorusField N' :=
  fun y => capacityConst / (b : ℝ) ^ 2 *
    ⨅ u : TorusField (b * N'),
      (u ⬝ᵥ ((D - δ • weightedLaplacian ϱ w) *ᵥ u) +
        (u - blockCutoff b y) ⬝ᵥ ((-laplacian (b * N') + ((b : ℝ) ^ 2)⁻¹ • 1) *ᵥ (u - blockCutoff b y)))

/-- The objective of `e.cap` (paper line 1017) at the site `y` and the trial field `u`:
`⟨u, (D - δΔ_w) u⟩ + ⟨u - ι_y, (-Δ + b⁻²)(u - ι_y)⟩`. -/
noncomputable def capacityObjective (ϱ δ : ℝ) {N' : ℕ} [NeZero N'] (D : Matrix (TorusSite (b * N')) (TorusSite (b * N')) ℝ)
    (w : TorusField (b * N')) (y : TorusSite N') (u : TorusField (b * N')) : ℝ :=
  u ⬝ᵥ ((D - δ • weightedLaplacian ϱ w) *ᵥ u) +
    (u - blockCutoff b y) ⬝ᵥ ((-laplacian (b * N') + ((b : ℝ) ^ 2)⁻¹ • 1) *ᵥ (u - blockCutoff b y))

/-- The minimum of `e.cap` is attained (paper line 1017 writes `min_u`; line 1056: "let `u_y` attain `E(ι_y)`"): for every
site `y` there is a minimiser `u` of the objective, and `w̄(y)` is `c/b²` times its value. Under this condition
`capacityWeight` is the paper's `w̄`. -/
def CapacityAttained (ϱ δ : ℝ) {N' : ℕ} [NeZero N'] (D : Matrix (TorusSite (b * N')) (TorusSite (b * N')) ℝ)
    (w : TorusField (b * N')) : Prop :=
  ∀ y : TorusSite N', ∃ u : TorusField (b * N'),
    (∀ v, capacityObjective b ϱ δ D w y u ≤ capacityObjective b ϱ δ D w y v) ∧
      capacityWeight b ϱ δ D w y = capacityConst / (b : ℝ) ^ 2 * capacityObjective b ϱ δ D w y u

/-- `D̄ = T((S + T*T)⁻¹ - (S + T*T + D)⁻¹)T*` (paper line 1028), a matrix at level `m + 1` (side `N'`). -/
noncomputable def renewedCurvature {N' : ℕ} [NeZero N'] (S D : Matrix (TorusSite (b * N')) (TorusSite (b * N')) ℝ) :
    Matrix (TorusSite N') (TorusSite N') ℝ :=
  blockAvg b N' * ((S + (blockAvg b N')ᵀ * blockAvg b N')⁻¹ - (S + (blockAvg b N')ᵀ * blockAvg b N' + D)⁻¹) *
    (blockAvg b N')ᵀ

/-- The matrix `(S + T*T + D)⁻¹ T*`, whose column `y` is `v_y` (paper line 974). -/
noncomputable def columnMatrix {N' : ℕ} [NeZero N'] (S D : Matrix (TorusSite (b * N')) (TorusSite (b * N')) ℝ) :
    Matrix (TorusSite (b * N')) (TorusSite N') ℝ :=
  (S + (blockAvg b N')ᵀ * blockAvg b N' + D)⁻¹ * (blockAvg b N')ᵀ

end Phi44
