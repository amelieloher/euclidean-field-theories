module

public import KPZ.Defs.TrialOperators

/-!
# Paper 1, Lemma 6.5: from polynomials to an expansion

Paper 1 (`paper-weak/sections/06-expansion.tex:261-269`, `l.coefficients`) isolates as a lemma the
passage from a family of polynomial approximations, indexed by the number `N` of recursion steps,
to an expansion of order `k` in the sense of Definition 6.2. In the combined paper the same argument is
carried out inside the proof of Theorem 6.4 (`KPZ.ObservationExpansion.Stmt`, files
`Proofs/Sec06/Expansion/{Interpolation,Successive,CoefficientLimit,LengthChoice,GaussianLimit}`),
for the observations only; here it is stated and proved for an arbitrary quantity.

The weak range "`u ≤ u⋆`" is encoded as `KPZ.WeakCoupling η u⋆ d v` with
`u = referenceCoupling η d v`, the disk-problem value; paper 1's `u_R` of (e.u) is the same number
in the weak range, and the printed hypothesis implies `KPZ.WeakCoupling` once `u⋆ ≤ v₁`
(`KPZ.Weak.weakCoupling_of_runningCoupling`, the bridge Theorems A and B of paper 1 use).
-/

@[expose] public noncomputable section

open MeasureTheory Filter
open scoped ENNReal Topology

namespace KPZ.Weak

/-- The set `{|y| > r}` of position tuples some coordinate of which is at torus distance more
than `r` from the origin, `|y| = max_b |y_b|` (paper 1, Lemma 6.5, last sentence). At `l = ⊤` the
torus distance is the Euclidean norm. -/
def farTuples (l : ℝ≥0∞) (n : ℕ) (r : ℝ) : Set (Fin n → Plane) :=
  {X | ∃ i, r < torusNorm l (X i)}

/-- **Lemma 6.5** (From polynomials to an expansion), paper 1,
`paper-weak/sections/06-expansion.tex:261-269`:

"Let `k ≥ 0` be an integer, `c > 0` and `C₀ ≥ 1`. Let `𝒳` be a number, or a signed measure on
`𝕋_L^n`, as in Definition 6.2. Suppose that for every integer `N ≥ 1` there are numbers, or signed
measures on `𝕋_L^n`, `𝒳_{N,0}, …, 𝒳_{N,k+1}`, not depending on `v`, and numbers, or signed
measures on `(ℝ²)^n`, `𝒳^∞_{N,0}, …, 𝒳^∞_{N,k+1}`, not depending on `v`, `ε` and `L`, such that
for `0 ≤ a ≤ k+1`:
(a) `‖𝒳 − ∑_{b=0}^{k+1} u^b 𝒳_{N,b}‖ ≤ C₀ N^{C₀} (u^{k+2} + e^{−cN})` if `u ≤ u⋆` and `uN ≤ c`;
(b) `‖𝒳_{N,a}‖ + ‖𝒳^∞_{N,a}‖ ≤ C₀ e^{C₀N}`;
(c) `‖𝒳_{N,a} − π_L 𝒳^∞_{N,a}‖ ≤ C₀ e^{−N}` if `ε ≤ e^{−C₀N}` and `L ≥ e^{C₀N}`.
Then `𝒳` has an expansion of order `k`, after decreasing `u⋆`, with `C` and `θ` depending only on
`k`, `c`, `C₀` and `u⋆`. Its coefficients and their limits are `𝒳_a(ε,L) = lim_N 𝒳_{N,a}` and
`𝒳_a(0,∞) = lim_N 𝒳^∞_{N,a}`. If moreover `|𝒳_{N,a}|` and `|𝒳^∞_{N,a}|` give mass at most
`C₀ e^{C₀N − r²/C₀}` to the set `{|y| > r}` for all `r > 0`, where `|y| = max_b |y_b|`, then the
coefficients and their limits satisfy `∫ e^{|y|²/C} d|𝒳_a|(y) ≤ C`."

Encoding (as in `KPZ.ObservationExpansion.Stmt`). Units `R = 1`: `d = ε`, `l = L`,
`u = referenceCoupling η d v`, and "`u ≤ u⋆`" is `WeakCoupling η u⋆ d v` (which also records
`0 < d ≤ 1`, `v > 0`). A signed measure on `𝕋_l^n` is a signed measure on `(ℝ²)^n` carried by the
half-open fundamental square (`IsProjectedMeasure l`), `π_l` is `map (projectPositions l)`, and
`‖·‖` is the total variation `weightedVariation 1`. A number is the case `n = 0`: a signed measure
on the one-point space `(ℝ²)^0` is its mass, with total variation its absolute value, and `π_l` is
the identity. The quantity is `X d l v`, the approximants are `Xf N d l a` (no `v`) and
`Xinf N a` (no `v`, `d`, `l`). The new `u⋆` is `u₁ ≤ u⋆`; the constants `u₁`, `C`, `θ` are chosen
before `n` and the data, so depend only on `η, k, c, C₀, u⋆`. The conclusion lists the three
inequalities of Definition 6.2 (`ExpansionError`, `ExpansionCoefficients`), that the coefficients
are measures on the torus, that they are the limits in total variation of the approximants, and
the Gaussian moment under the tail hypothesis. -/
def CoefficientsFromPolynomials.Stmt : Prop :=
  ∀ (η : Mollifier) (k : ℕ) (c C₀ uStar : ℝ), 0 < c → 1 ≤ C₀ → 0 < uStar →
  ∃ u₁ C θ : ℝ, 0 < u₁ ∧ u₁ ≤ uStar ∧ 0 < C ∧ 0 < θ ∧
  ∀ (n : ℕ) (X : ℝ → ℝ≥0∞ → ℝ → PositionMeasures n)
    (Xf : ℕ → ℝ → ℝ≥0∞ → ℕ → PositionMeasures n) (Xinf : ℕ → ℕ → PositionMeasures n),
    -- the approximants are signed measures on the torus
    (∀ N : ℕ, 1 ≤ N → ∀ a ≤ k + 1, ∀ d : ℝ, 0 < d → d ≤ 1 → ∀ l : ℝ≥0∞, 1 ≤ l → l < ⊤ →
      IsProjectedMeasure l (Xf N d l a)) →
    -- (a)
    (∀ N : ℕ, 1 ≤ N → ∀ d : ℝ, ∀ l : ℝ≥0∞, 1 ≤ l → l < ⊤ → ∀ v : ℝ, WeakCoupling η uStar d v →
      referenceCoupling η d v * N ≤ c →
      weightedVariation 1
          (X d l v - expansionPolynomial (k + 1) (referenceCoupling η d v) (Xf N d l)) ≤
        ENNReal.ofReal (C₀ * (N : ℝ) ^ C₀ *
          (referenceCoupling η d v ^ (k + 2) + Real.exp (-(c * N))))) →
    -- (b)
    (∀ N : ℕ, 1 ≤ N → ∀ a ≤ k + 1, ∀ d : ℝ, 0 < d → d ≤ 1 → ∀ l : ℝ≥0∞, 1 ≤ l → l < ⊤ →
      weightedVariation 1 (Xf N d l a) + weightedVariation 1 (Xinf N a) ≤
        ENNReal.ofReal (C₀ * Real.exp (C₀ * N))) →
    -- (c)
    (∀ N : ℕ, 1 ≤ N → ∀ a ≤ k + 1, ∀ d : ℝ, 0 < d → d ≤ Real.exp (-(C₀ * N)) →
      ∀ l : ℝ≥0∞, 1 ≤ l → l < ⊤ → Real.exp (C₀ * N) ≤ l.toReal →
      weightedVariation 1 (Xf N d l a - (Xinf N a).map (projectPositions l)) ≤
        ENNReal.ofReal (C₀ * Real.exp (-(N : ℝ)))) →
    ∃ (A : ℝ → ℝ≥0∞ → ℕ → PositionMeasures n) (B : ℕ → PositionMeasures n),
      -- the coefficients are measures on the torus, and the limits of the approximants
      (∀ d : ℝ, 0 < d → d ≤ 1 → ∀ l : ℝ≥0∞, 1 ≤ l → l < ⊤ → ∀ a ≤ k,
        IsProjectedMeasure l (A d l a) ∧
        Tendsto (fun N => weightedVariation 1 (Xf N d l a - A d l a)) atTop (𝓝 0)) ∧
      (∀ a ≤ k, Tendsto (fun N => weightedVariation 1 (Xinf N a - B a)) atTop (𝓝 0)) ∧
      -- the expansion of order k (Definition 6.2)
      (∀ d : ℝ, 0 < d → d ≤ 1 → ∀ l : ℝ≥0∞, 1 ≤ l → l < ⊤ →
        ExpansionCoefficients (weightedVariation 1) k C θ d l.toReal (A d l)
          (fun a => (B a).map (projectPositions l))) ∧
      (∀ d : ℝ, ∀ l : ℝ≥0∞, 1 ≤ l → l < ⊤ → ∀ v : ℝ, WeakCoupling η u₁ d v →
        ExpansionError (weightedVariation 1) k C (referenceCoupling η d v) (X d l v) (A d l)) ∧
      -- the Gaussian moment under the tail hypothesis
      ((∀ N : ℕ, 1 ≤ N → ∀ a ≤ k + 1, ∀ r : ℝ, 0 < r →
          (∀ d : ℝ, 0 < d → d ≤ 1 → ∀ l : ℝ≥0∞, 1 ≤ l → l < ⊤ →
            (Xf N d l a).totalVariation (farTuples l n r) ≤
              ENNReal.ofReal (C₀ * Real.exp (C₀ * N - r ^ 2 / C₀))) ∧
          (Xinf N a).totalVariation (farTuples ⊤ n r) ≤
            ENNReal.ofReal (C₀ * Real.exp (C₀ * N - r ^ 2 / C₀))) →
        ∀ a ≤ k,
          (∀ d : ℝ, 0 < d → d ≤ 1 → ∀ l : ℝ≥0∞, 1 ≤ l → l < ⊤ →
            ∫⁻ Y, ENNReal.ofReal (Real.exp ((⨆ i, torusNorm l (Y i)) ^ 2 / C))
              ∂(A d l a).totalVariation ≤ ENNReal.ofReal C) ∧
          ∫⁻ Y, ENNReal.ofReal (Real.exp ((⨆ i, torusNorm ⊤ (Y i)) ^ 2 / C))
            ∂(B a).totalVariation ≤ ENNReal.ofReal C)

end KPZ.Weak
