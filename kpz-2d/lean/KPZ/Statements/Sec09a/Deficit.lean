module

public import KPZ.Defs.Sec09a.Setting
public import KPZ.Statements.Window

/-!
# The free join (9.1) and Lemma 9.3

Conventions of all statements of Section 9 in this folder: the paper works
with the family `𝔖(u⋆)` on the plane, in units of `R_e`, with constants depending on `u⋆` and `η`.
Its proofs use the parameters only through the two-sided window `𝔉_±(C₀)` (Section 9.1,
Section 9.2). The statements are made for all `(d, v)` in `𝔉_±(Cw)` (`TwoSidedWindow Cw d v`) on the
plane (`l = ∞`), with constants depending on `Cw`, `η` and the named parameters. `Cw` names the
window constant, to keep `C₀` for the paper's own parameter of Lemma 9.4, Lemma 9.6,
Lemma 9.7. This is stronger than the paper, which follows by taking `Cw = Cw(u⋆, η)` with
`𝔖(u⋆) ⊆ 𝔉_±(Cw)`.

Order of quantifiers: `η`; `Cw` and the named parameters; the constants (`∃`); every probability
space `(Ω, P)` and regular white noise `ξ` on `ℝ × ℝ²`; then `d, v` and the rest. All quantities
(`A`, `γ̄`, `𝖣`, `Â`) are those of `ξ` under `P` at `(d, v)` (`Defs/Setting.lean`).

The noise is a regular white noise (`IsRegularWhiteNoise`): the proofs evaluate the noise at random
end points (sampled paths, cut positions, random densities, maximisers chosen from the noise), and
only a regular noise makes such evaluations independent of the version. Nothing is lost: every
white noise has a regular version with the same finite-dimensional laws
(`Foundations.RegularVersion`), and the laws of the heights, hence `A`, `γ̄`, `𝖣`, `Â`, are the
same for both (`Foundations.TwoEndedLaw`); the assembly of Theorem A(ii) passes to the regular
version once.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal

namespace KPZ

/-- **The free join (9.1)**, Section 9.1.

"We use the cuts and joins of Lemma 8.7 with fixed outer ends `x₀ = x`, `x_{k+1} = y` and
times `s = r₀ < ⋯ < r_{k+1} = t` independent of the noise, spaced at least two apart. One error `Ξ`
serves all inner positions. Jensen's inequality in the conditional mass formula, with any
probability density `q` on `(ℝ²)^k`, even a random one, gives
`𝔉_{s,t}(x,y) ≥ ∫ q (∑_{j=1}^{k+1} 𝔉_{r_{j-1},r_j}(x_{j-1},x_j) + log(q₀/q)) dx₁⋯dx_k + log Ξ`.
Here `q₀` is the free path density at the cuts."

Lean form: one random variable `Ξ > 0` serves all densities `q` at once (almost surely in the
noise, for every `q`), which is what "even a random one" means. `Ξ` is the ratio of Lemma 8.7;
its properties used with (9.1) (`E|log Ξ| ≤ Ck`, `P[|log Ξ| > z] ≤ Cke^{-z/k}`, Lemma 8.7
under (8.1)) are part of the statement, since `Ξ` is not named otherwise. The
inequality is stated for densities `q` for which the integrand is integrable (Jensen's inequality
needs it; Lean's integral of a non-integrable function is `0`). As in the paper, `log Ξ` is added
to the value of the integral, outside it: inside, Lean's integral of the constant over `(ℝ²)^k`
is `0`, which would make the statement false. Times
`r : Fin (k+2) → ℝ` with `r_j + 2 ≤ r_{j+1}`; the points `x_j` are `cutPositions x y z`,
`q₀ = bridgeCutDensity r x y` (the names of Section 8, `Sec08/Defs.lean`). The
window is `𝔉_±(Cw)`, where Lemma 8.7 applies. -/
def JensenJoin.Stmt : Prop :=
  ∀ η : Mollifier, ∀ Cw : ℝ, 1 ≤ Cw → ∃ C : ℝ, 0 < C ∧
  ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (ξ : NoiseSpace ⊤ → Ω → ℝ), IsRegularWhiteNoise ⊤ ξ P →
  ∀ d v : ℝ, TwoSidedWindow Cw d v →
  ∀ k : ℕ, 1 ≤ k → ∀ r : Fin (k + 2) → ℝ, (∀ j : Fin (k + 1), r j.castSucc + 2 ≤ r j.succ) →
  ∀ x y : Plane,
  ∃ Ξ : Ω → ℝ, Measurable Ξ ∧ (∀ ω, 0 < Ξ ω) ∧
    Integrable (fun ω => Real.log (Ξ ω)) P ∧
    (∫ ω, |Real.log (Ξ ω)| ∂P) ≤ C * k ∧
    (∀ z : ℝ, 0 ≤ z → P.real {ω | z < |Real.log (Ξ ω)|} ≤ C * k * Real.exp (-z / k)) ∧
    ∀ᵐ ω ∂P, ∀ q : (Fin k → Plane) → ℝ, Measurable q → (∀ z, 0 ≤ q z) → (∫ z, q z) = 1 →
      Integrable (fun z => q z *
        ((∑ j : Fin (k + 1), twoEndedHeight η d v ξ (r j.castSucc) (r j.succ)
            (cutPositions x y z j.castSucc) (cutPositions x y z j.succ) ω) +
          Real.log (bridgeCutDensity r x y z / q z))) →
      (∫ z, q z *
          ((∑ j : Fin (k + 1), twoEndedHeight η d v ξ (r j.castSucc) (r j.succ)
              (cutPositions x y z j.castSucc) (cutPositions x y z j.succ) ω) +
            Real.log (bridgeCutDensity r x y z / q z))) + Real.log (Ξ ω) ≤
        twoEndedHeight η d v ξ (r 0) (r (Fin.last (k + 1))) x y ω

/-- **Lemma 9.3** (The deficit).

"For real `s, t ≥ 2`, `E[𝔉_{s+t}] ≥ E[𝔉_s] + E[𝔉_t] - C`. Consequently the limit
`γ̄ = lim_{t→∞} t⁻¹ E[𝔉_t]` exists, `-C ≤ γ̄ ≤ 0`, and for real `s, t ≥ 2`
`-C ≤ 𝖣(t) ≤ Ct^{3/5}`, `𝖣(s+t) ≤ 𝖣(s) + 𝖣(t) + C`, `Â(s+t) ≤ C(Â(s) + Â(t))`."

Lean form: "the limit exists" is `Tendsto (t ↦ E[𝔉_t]/t) atTop (𝓝 γ̄)` with `γ̄ = velocity`, the
`limUnder` of the same function, so the existence of the limit is asserted here and not hidden in
the definition. Parameters: `(d, v) ∈ 𝔉_±(Cw)` on the plane (see the module docstring of this
file); `C` depends on `Cw` and `η`. -/
def Deficit.Stmt : Prop :=
  ∀ η : Mollifier, ∀ Cw : ℝ, 1 ≤ Cw → ∃ C : ℝ, 0 < C ∧
  ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (ξ : NoiseSpace ⊤ → Ω → ℝ), IsRegularWhiteNoise ⊤ ξ P →
  ∀ d v : ℝ, TwoSidedWindow Cw d v →
    (∀ s t : ℝ, 2 ≤ s → 2 ≤ t →
      meanHeight η d v P ξ s + meanHeight η d v P ξ t - C ≤ meanHeight η d v P ξ (s + t)) ∧
    Tendsto (fun t => meanHeight η d v P ξ t / t) atTop (𝓝 (velocity η d v P ξ)) ∧
    -C ≤ velocity η d v P ξ ∧ velocity η d v P ξ ≤ 0 ∧
    (∀ t : ℝ, 2 ≤ t → -C ≤ deficit η d v P ξ t ∧ deficit η d v P ξ t ≤ C * t ^ (3 / 5 : ℝ)) ∧
    (∀ s t : ℝ, 2 ≤ s → 2 ≤ t →
      deficit η d v P ξ (s + t) ≤ deficit η d v P ξ s + deficit η d v P ξ t + C) ∧
    ∀ s t : ℝ, 2 ≤ s → 2 ≤ t →
      hatGrowthSize η d v P ξ (s + t) ≤ C * (hatGrowthSize η d v P ξ s + hatGrowthSize η d v P ξ t)

/-- **The bound (9.3)** in the proof of Lemma 9.3. It is an intermediate statement, used in the
proofs of Lemma 9.3, Lemma 9.5 and Step 3 of the proof of Lemma 9.15.

"For `s ≥ 2` we bound the height simultaneously at all `x, y` by
`𝔉_{0,s}(x,y) ≤ E[𝔉_s] + CA(s)(V + log(2 + |x| + |y|))`, `E[e^V] ≤ C`."

Lean form: `V` is a measurable random variable with `e^V` integrable; the bound holds almost
surely, for all `x, y` at once (the two-ended height is continuous in `(x, y)` at every sample
point, `KPZ.Defs.Products`). -/
def VertexBound.Stmt : Prop :=
  ∀ η : Mollifier, ∀ Cw : ℝ, 1 ≤ Cw →
  ∃ C : ℝ, 0 < C ∧
  ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (ξ : NoiseSpace ⊤ → Ω → ℝ), IsRegularWhiteNoise ⊤ ξ P →
  ∀ d v : ℝ, TwoSidedWindow Cw d v →
  ∀ s : ℝ, 2 ≤ s →
  ∃ V : Ω → ℝ, Measurable V ∧ Integrable (fun ω => Real.exp (V ω)) P ∧
    (∫ ω, Real.exp (V ω) ∂P) ≤ C ∧
    ∀ᵐ ω ∂P, ∀ x y : Plane,
      twoEndedHeight η d v ξ 0 s x y ω ≤
        meanHeight η d v P ξ s +
          C * twoEndedGrowthSize η d v P ξ s * (V ω + Real.log (2 + ‖x‖ + ‖y‖))

end KPZ
