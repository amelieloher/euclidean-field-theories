module

public import KPZ.Defs.Sec09a.Level
public import Mathlib.Probability.Moments.Variance

/-!
# Levels: the bounds (9.10), Lemma 9.13, Lemma 9.14 and Lemma 9.15

Conventions as in `Sec09a/Deficit.lean`: parameters `(d, v) ∈ 𝔉_±(Cw)` on the plane, constants
depending on `Cw`, `η` and the named parameters. An `ε`-level is `IsLevel` (clauses (1)–(4) of
Definition 9.12) and `IsLevelBase` is clauses (1)–(3); see `Sec09a/Defs/Level.lean`.

"At every `ε`-level with `ε ≤ ε₀`" is stated for every `ε ∈ (0, ε₀]`. For Lemma 9.15, whose paper
form is "there is `ε > 0` such that at every `ε`-level", this is equivalent, since an `ε`-level is
an `ε''`-level for `ε ≤ ε'' ≤ 1` (Section 9.3); the Lean form spares the consumer that
monotonicity.

The noise is a regular white noise (`IsRegularWhiteNoise`). The proofs evaluate the noise at random
arguments (the sampled path, pairs chosen from the exterior noise, restricted masses at such
pairs), and only for a regular noise do such evaluations not depend on the version of the noise.
Nothing is lost: every white noise has a regular version with the same finite-dimensional laws
(`Foundations.RegularVersion`), and the laws of the heights are the same for both
(`Foundations.TwoEndedLaw`).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace KPZ

/-- **The bounds (9.10)**, Section 9.3.

"By clauses (1)–(2), Lemma 9.8 with `Λ = 256` and `α = ℓ/32` gives, for such
integers `u` [`4 ≤ u ≤ 6s̄`], `P[|𝔉_u - med 𝔉_u| > zb] ≤ 2e^{-cℓ min(z², z)}`,
`|E[𝔉_u] - γ̄u| ≤ 256b`, `sd[𝔉_u] ≤ Cb/√ℓ`."

Lean form: stated for `ε ≤ ε₁` ("It suffices to consider small `ε`", Section 9.3; the application of
Lemma 9.8 needs `α₀ ≤ ℓ/32 ≤ b/C`, which clauses (1)–(2) give for small `ε` since
`ℓ ≥ 1/ε` and `ℓ ≤ εb`), at every `IsLevelBase` (the paper uses clauses (1)–(2) and `s ≤ N`);
the first bound for every median `m`. -/
def LevelCap.Stmt : Prop :=
  ∀ η : Mollifier, ∀ Cw : ℝ, 1 ≤ Cw →
  ∃ ε₁ C c : ℝ, 0 < ε₁ ∧ 0 < C ∧ 0 < c ∧
  ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (ξ : NoiseSpace ⊤ → Ω → ℝ), IsRegularWhiteNoise ⊤ ξ P →
  ∀ ε : ℝ, ε ≤ ε₁ → ∀ (d v : ℝ) (N s a : ℕ) (b ℓ : ℝ), IsLevelBase η Cw ε P ξ d v N s a b ℓ →
  ∀ u : ℕ, 4 ≤ u → u ≤ 6 * levelSbar s ℓ →
    (∀ m : ℝ, 1 / 2 ≤ P.real {ω | twoEndedHeight η d v ξ 0 u 0 0 ω ≤ m} →
      1 / 2 ≤ P.real {ω | m ≤ twoEndedHeight η d v ξ 0 u 0 0 ω} →
      ∀ z : ℝ, 0 ≤ z →
        P.real {ω | z * b < |twoEndedHeight η d v ξ 0 u 0 0 ω - m|} ≤
          2 * Real.exp (-(c * ℓ * min (z ^ 2) z))) ∧
    |meanHeight η d v P ξ u - velocity η d v P ξ * u| ≤ 256 * b ∧
    Real.sqrt (variance (twoEndedHeight η d v ξ 0 u 0 0) P) ≤ C * b / Real.sqrt ℓ

/-- **The displacement bounds after (9.10)**, Section 9.3.

"For `u = s, s̄` choose `4^i ≤ ub < 4^{i+1}`. Clause (3) implies `u log(2 + 4^{-i}NA(N)) ≤ N`,
and clauses (2)–(3) give `log N + B_N u/N ≤ Cεb`. Thus by clause (1) and Lemma 9.6(ii),
`E_*[|Y_{k+u} - Y_k|²] ≤ Cub` for every admissible run in Lemma 9.5. These displacement bounds
use only the first three clauses."

Lean form: an admissible run is `IsCutRun N a' n'`; `E_*` with `k` uniform on the run is
`meanSquaredDisplacement`; integrability of each squared displacement is added. Stated
for `ε ≤ ε₁` (the application of Lemma 9.6(ii) and the bound `Â(3s̄) < 256b` need `ℓ` large). -/
def LevelDisplacement.Stmt : Prop :=
  ∀ η : Mollifier, ∀ Cw : ℝ, 1 ≤ Cw →
  ∃ ε₁ C : ℝ, 0 < ε₁ ∧ 0 < C ∧
  ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (ξ : NoiseSpace ⊤ → Ω → ℝ), IsRegularWhiteNoise ⊤ ξ P →
  ∀ ε : ℝ, ε ≤ ε₁ → ∀ (d v : ℝ) (N s a : ℕ) (b ℓ : ℝ), IsLevelBase η Cw ε P ξ d v N s a b ℓ →
  ∀ u : ℕ, (u = s ∨ u = levelSbar s ℓ) → ∀ a' n' : ℕ, IsCutRun N a' n' →
    (∀ k ∈ Finset.Ico a' (a' + n'),
      Integrable (fun p : Ω × Path => ‖p.2 ((k + u : ℕ) : ℝ) - p.2 k‖ ^ 2)
        (heightSampledLaw η d v P ξ N)) ∧
    meanSquaredDisplacement η d v P ξ N a' n' u ≤ C * u * b

/-- **Lemma 9.13** (Long flat ranges).

"Suppose that for every `δ ∈ (0, 1/100)`, every `α ∈ (0, 1)` and every `t_min` there are
parameters in `𝔖(u⋆)` and a real `t ≥ t_min` such that no maximiser of `Â(j)/j^δ` over the
integers `4 ≤ j ≤ t` lies in `[αt, t]`. Then for every `ε ∈ (0, 1]` there is an `ε`-level."

Lean form: the parameters in the hypothesis and in the conclusion are in `𝔉_±(Cw)`, and each comes
with a probability space and a regular white noise (existential in both places). A maximiser over
`4 ≤ j ≤ t` is `IsRatioMax … δ j t`, and "no maximiser in `[αt, t]`" is `j < αt` for every
maximiser. Proposition 9.17 uses the contrapositive: since Step 1 of its proof excludes
`ε`-levels for every regular white noise, the negated hypothesis gives `δ`, `α`, `t_min` uniform
over all parameters in `𝔉_±(Cw)` and all regular white noises. -/
def LongFlatRanges.Stmt : Prop :=
  ∀ η : Mollifier, ∀ Cw : ℝ, 1 ≤ Cw →
  (∀ δ : ℝ, 0 < δ → δ < 1 / 100 → ∀ α : ℝ, 0 < α → α < 1 → ∀ tmin : ℝ,
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (ξ : NoiseSpace ⊤ → Ω → ℝ), IsRegularWhiteNoise ⊤ ξ P ∧
    ∃ d v : ℝ, TwoSidedWindow Cw d v ∧ ∃ t : ℝ, tmin ≤ t ∧
      ∀ j : ℕ, IsRatioMax η d v P ξ δ j t → (j : ℝ) < α * t) →
  ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (ξ : NoiseSpace ⊤ → Ω → ℝ), IsRegularWhiteNoise ⊤ ξ P ∧
    ∃ (d v : ℝ) (N s a : ℕ) (b ℓ : ℝ), IsLevel η Cw ε P ξ d v N s a b ℓ

/-- **Lemma 9.14** (One attempt).

"There is `ε₀ > 0` such that at every `ε`-level with `ε ≤ ε₀` the following holds. If `x, y` lie
in one closed square of side `√(sb)/16` and `U` is the closed disk of radius `2ℓ√(sb)` about `x`,
then `P[𝔉^U_{0,s}(x,y) + log p_s(y-x) ≥ γ̄s + 0.085b] ≥ e^{-0.88ℓ}`."

Lean form.
* At every `IsLevelBase` (clauses (1)–(3)): stronger than the paper, which assumes an `ε`-level;
  the proof uses clauses (1)–(2), `s ≤ N` from clause (3), and (9.10), never clause (4).
* `𝔉^U_{0,s}(x,y) = log M^{[1,s-1]}_{δ_{(x,y)},U}` (Section 8.2), so the event is
  `e^{γ̄s + 0.085b}/p_s(y-x) ≤ M^{[1,s-1]}_{δ_{(x,y)},U}` in `ℝ≥0∞` (no logarithm of `0` or `∞`). -/
def OneAttempt.Stmt : Prop :=
  ∀ η : Mollifier, ∀ Cw : ℝ, 1 ≤ Cw →
  ∃ ε₀ : ℝ, 0 < ε₀ ∧
  ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (ξ : NoiseSpace ⊤ → Ω → ℝ), IsRegularWhiteNoise ⊤ ξ P →
  ∀ ε : ℝ, ε ≤ ε₀ → ∀ (d v : ℝ) (N s a : ℕ) (b ℓ : ℝ), IsLevelBase η Cw ε P ξ d v N s a b ℓ →
  ∀ c x y : Plane, x ∈ closedSquare c (Real.sqrt (s * b) / 16) →
    y ∈ closedSquare c (Real.sqrt (s * b) / 16) →
    Real.exp (-(0.88 * ℓ)) ≤ P.real {ω |
      ENNReal.ofReal (Real.exp (velocity η d v P ξ * s + 0.085 * b) / heatKernel s (y - x)) ≤
        restrictedMass η d v ξ (Set.Icc 1 ((s : ℝ) - 1)) 0 s
          (Kernel.const Ω (Measure.dirac (x, y))) (Metric.closedBall x (2 * ℓ * Real.sqrt (s * b)))
          ω}

/-- **Lemma 9.15** (Room for many attempts), with (9.14) (Section 9.3).

"For every `ε' > 0` there is `ε > 0` such that at every `ε`-level the following holds, with `k`
and the cuts as in (9.9). There are `n = ⌊e^{0.89ℓ}⌋` pairs of points `(x_j, y_j)`,
determined by `k` and the noise off `[k₂, k₃]`, such that `x_j` and `y_j` lie in one closed square
of side `√(sb)/16`, `|x_j - x_{j'}| > 4ℓ√(sb) + 1` for `j ≠ j'`, and
`E[min_{j ≤ n} 𝔉^ext(x_j, y_j)] ≥ E_*[𝔉^ext_*] - ε'b`."

Lean form.
* For every `ε ∈ (0, ε₀]` (module docstring).
* `k` is uniform on `levelRun N` (the integers of `[N/3, N/2]`), independent of everything else;
  the pairs are families `x k j`, `y k j` (`j < n`), each `Measurable` for the noise off the time
  slab `[k, k+s]`; expectations in `k` are `levelRunAverage`.
* `𝔉^ext = exteriorValue` takes real suprema over `ℝ²`. The conclusion adds that both suprema are
  bounded above almost surely at the chosen pairs (Step 3 of the proof of Lemma 9.15: "The maxima
  exist"), and the integrability of `min_j 𝔉^ext(x_j, y_j)` under `P` and of `𝔉^ext_*` under
  `P_*`. -/
def RoomForAttempts.Stmt : Prop :=
  ∀ η : Mollifier, ∀ Cw : ℝ, 1 ≤ Cw → ∀ ε' : ℝ, 0 < ε' →
  ∃ ε₀ : ℝ, 0 < ε₀ ∧
  ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (ξ : NoiseSpace ⊤ → Ω → ℝ), IsRegularWhiteNoise ⊤ ξ P →
  ∀ ε : ℝ, ε ≤ ε₀ → ∀ (d v : ℝ) (N s a : ℕ) (b ℓ : ℝ), IsLevel η Cw ε P ξ d v N s a b ℓ →
  ∃ x y : ℕ → Fin (levelAttempts ℓ) → Ω → Plane,
    (∀ k ∈ levelRun N, ∀ j,
      Measurable[noiseSigma ξ (timeSlab k ((k + s : ℕ) : ℝ))ᶜ] (x k j) ∧
      Measurable[noiseSigma ξ (timeSlab k ((k + s : ℕ) : ℝ))ᶜ] (y k j)) ∧
    (∀ k ∈ levelRun N, ∀ j ω, ∃ c : Plane,
      x k j ω ∈ closedSquare c (Real.sqrt (s * b) / 16) ∧
      y k j ω ∈ closedSquare c (Real.sqrt (s * b) / 16)) ∧
    (∀ k ∈ levelRun N, ∀ j j' ω, j ≠ j' → 4 * ℓ * Real.sqrt (s * b) + 1 < ‖x k j ω - x k j' ω‖) ∧
    (∀ k ∈ levelRun N, ∀ᵐ ω ∂P, ∀ j,
      BddAbove (Set.range fun x' : Plane =>
        freeHeight η d v ξ 0 ((k - levelSbar s ℓ : ℕ) : ℝ) 0 x' ω +
          freeHeight η d v ξ ((k - levelSbar s ℓ : ℕ) : ℝ) k x' (x k j ω) ω) ∧
      BddAbove (Set.range fun y' : Plane =>
        freeHeight η d v ξ ((k + s : ℕ) : ℝ) ((k + s + levelSbar s ℓ : ℕ) : ℝ) (y k j ω) y' ω +
          freeHeight η d v ξ ((k + s + levelSbar s ℓ : ℕ) : ℝ) N y' 0 ω)) ∧
    (∀ k ∈ levelRun N,
      Integrable
        (fun ω => ⨅ j, exteriorValue η d v ξ N k s (levelSbar s ℓ) (x k j ω) (y k j ω) ω) P ∧
      Integrable (sampledExteriorValue η d v ξ N k s (levelSbar s ℓ))
        (heightSampledLaw η d v P ξ N)) ∧
    levelRunAverage N (fun k => ∫ p, sampledExteriorValue η d v ξ N k s (levelSbar s ℓ) p
        ∂heightSampledLaw η d v P ξ N) - ε' * b ≤
      levelRunAverage N (fun k => ∫ ω,
        (⨅ j, exteriorValue η d v ξ N k s (levelSbar s ℓ) (x k j ω) (y k j ω) ω) ∂P)

end KPZ
