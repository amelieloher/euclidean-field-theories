module

public import KPZ.Statements.Sec05.Stopped
public import KPZ.Defs.StationaryLaw
public import Mathlib.MeasureTheory.Function.LpSeminorm.Defs

/-!
# Proposition 5.13 with its step (5.12)

Source: Section 5.4 (the norm `‖·‖_*`, Lemma 5.12), Proposition 5.13 and its proof; (5.12) is
Step 2 of that proof.

Uses.
* (5.12): Proposition 5.6, Lemmas 5.7, 5.9 and 5.12, Proposition 5.4. No noise, no flow: see
  `ContactSquare`.
* Proposition 5.13: (5.12), Lemma 5.8, Proposition 5.10 (orders `1`, `2`, `2p`), Corollary 5.3
  and Lemma 5.9 (Step 1 of its proof), stationarity.

Used by Proposition 5.15 (Step 3 of its proof, at `n + 2j + 2` positions, order `2p`, for the
measures `m̄_t`, through `comparisonDefect`).
-/

@[expose] public noncomputable section

open MeasureTheory
open scoped ENNReal

namespace KPZ

/-- The bounded measurable tests of `n` positions on `𝕋_l` with `|f| ≤ 1`.

The total variation of a finite signed measure `ν` on `𝕋_l^n` is `sup |∫f dν|` over these tests.
Section 5.1 (tests), Proposition 5.15 (`‖·‖_TV`). -/
def unitTests (l : ℝ≥0∞) (n : ℕ) : Set ((Fin n → Plane) → ℝ) :=
  {f | Measurable f ∧ IsPeriodicTest l f ∧ ∀ X, |f X| ≤ 1}

/-- The continuously differentiable tests of `n` positions on `𝕋_l` with `‖f‖_* ≤ 1`.

Section 5.4 (the norm `‖·‖_*`, `starNorm`), Proposition 5.13 ("`sup_{‖f‖_* ≤ 1}`"). -/
def starTests (l : ℝ≥0∞) (n : ℕ) : Set ((Fin n → Plane) → ℝ) :=
  {f | ContDiff ℝ 1 f ∧ IsPeriodicTest l f ∧ starNorm l f ≤ 1}

/-- The test `g(X)(w - w_D)(x_1 - x_2)` of `n + 2` positions, `w` and `w_D` periodised; the
positions
are numbered from `0`.

Used in the proof of Proposition 5.13 (`Δ_D = w - w_D`) and in its Step 2
(`φ(X) = g(X)Δ_D(x_1 - x_2)`). -/
def multiplierChange (η : Mollifier) (d v : ℝ) (l : ℝ≥0∞) (D : ℝ) {n : ℕ}
    (g : (Fin (n + 2) → Plane) → ℝ) (X : Fin (n + 2) → Plane) : ℝ :=
  g X * (torusPotential η d v l (X 0 - X 1) - periodize l (referenceMultiplier η d v D) (X 0 - X 1))

/-- The supremum inside Proposition 5.13, for `n + 2` positions and a measure `A`:
`sup_{‖f‖_* ≤ 1} |∫f(X)(w - w_D)(x_1 - x_2) A^{⊗(n+2)}(dX)|`, in `[0, ∞]`.

Step 3 of the proof of Proposition 5.15 defines `E_j(m̄_t)` as this supremum with `n+2j+2`
positions, measure `m̄_t` and cutoff `D_j`, and sets it to zero if `D_j < 2d` (for
`D < 2d`, `w_D = w` and it is `0`). -/
def comparisonDefect (η : Mollifier) (d v : ℝ) (l : ℝ≥0∞) (D : ℝ) (n : ℕ) (A : Measure Plane) :
    ℝ≥0∞ :=
  ⨆ f ∈ starTests l (n + 2), ‖∫ X, multiplierChange η d v l D f X ∂Measure.pi fun _ => A‖ₑ

open scoped ContDiff in
/-- **The suprema over tests are suprema over countable families** (an auxiliary statement).

Step 3 of the proof of Proposition 5.13: "The supremum may be taken over a countable dense family";
Step 1 of the proof of Proposition 5.15: "For total variation it suffices to test each coefficient
on a countable
family of smooth real `f` dense in the unit ball of continuous functions in supremum norm."
1. There are smooth `F_k ∈ unitTests l n` such that for all finite measures `A, B` on `(ℝ²)^n`
   `sup_{f ∈ unitTests} |∫f dA - ∫f dB| = sup_k |∫F_k dA - ∫F_k dB|`.
2. There are `F_k ∈ starTests l n` such that for every finite measure `A` and every bounded
   measurable weight `φ`, `sup_{f ∈ starTests} |∫fφ dA| = sup_k |∫F_kφ dA|`.

It gives the measurability, in `h`, in the noise and in time, of `comparisonDefect` of `m̄_t` and
of the
total variation in Proposition 5.15. -/
def CountableTests.Stmt : Prop :=
  ∀ (l : ℝ≥0∞) (n : ℕ), 0 < l → l < ⊤ →
    (∃ F : ℕ → (Fin n → Plane) → ℝ, (∀ k, F k ∈ unitTests l n ∧ ContDiff ℝ ∞ (F k)) ∧
      ∀ A B : Measure (Fin n → Plane), IsFiniteMeasure A → IsFiniteMeasure B →
        ⨆ f ∈ unitTests l n, ‖(∫ X, f X ∂A) - ∫ X, f X ∂B‖ₑ =
          ⨆ k, ‖(∫ X, F k X ∂A) - ∫ X, F k X ∂B‖ₑ) ∧
    ∃ F : ℕ → (Fin n → Plane) → ℝ, (∀ k, F k ∈ starTests l n) ∧
      ∀ A : Measure (Fin n → Plane), IsFiniteMeasure A →
      ∀ φ : (Fin n → Plane) → ℝ, Measurable φ → (∃ C, ∀ X, |φ X| ≤ C) →
        ⨆ f ∈ starTests l n, ‖∫ X, f X * φ X ∂A‖ₑ = ⨆ k, ‖∫ X, F k X * φ X ∂A‖ₑ

/-- **Intermediate result (5.12) in the proof of Proposition 5.13** (Step 2 of the proof,
"We estimate the square for a localised test").

"Take `ω ≤ 1` from Lemma 5.7 for `k = 2n-2`. Choose `a > 0` with `6na ≤ ω/16` ... Let `r = √D`,
`R₀ = D^{-a}` and `T = D^a`. For `D ≤ D₀(n,p,η)` small enough ... Let `g` be supported in
`B_{2R₀}^n` with `‖g‖_∞ ≤ 1` and `‖∇g‖_∞ ≤ CD^{-2a}`. Write `φ(X) = g(X)Δ_D(x_1 - x_2)` and take
`S = s + T` in Lemma 5.2 with `H_0` stationary. ... We show
`0 ≤ E[∫𝒫^w_{s,S}(φ⊗φ) dm̄_0^{⊗2n}] ... ≤ Cu²D^{ω/4}`."

The statement, for `n + 2` positions (`n ≥ 0`), `B` and `G₀`: there are `a, κ > 0` with
`24(n+2)a ≤ κ`, and `D₀, u₀ > 0`, `C`, such that the bound `C u² D^κ` holds for `2d ≤ D ≤ D₀`.

Differences of form:
* `κ = ω/4`; the choice `6na ≤ ω/16` is `24na ≤ κ`. It is part of the conclusion because Step 3
  of the proof sums the square roots `D^{κ/2}` of these bounds over at most `CD^{-6na}` mesh
  functions.
* The proof uses of `m̄_0 = m_S(H_0)` only that it is a random probability measure `A` with
  `E[R_h(A)] ≤ BΓ_h` for `d ≤ h ≤ 1` (Proposition 5.10 of order `1` at `S`). So the statement is
  made for every such `A`; the noise, the flow and `μ` do not enter. Proposition 5.13 applies it
  with `Ω = Height`, `P = μ`, `A(h) = m_{s+T}(h)` and `B` the constant of Proposition 5.10.
* The lower bound `0` belongs to Lemma 5.8, where it is stated; here the absolute value is
  bounded.
* `‖∇g‖` is the norm of the derivative for the sup norm of `Fin n → Plane`, at most `√(n+2)` times
  the Euclidean length used in `starNorm`; `G₀` is the constant of the partition of unity (Step 3
  of the proof). -/
def ContactSquare.Stmt : Prop :=
  ∀ η : Mollifier, ∀ n : ℕ, ∀ B G₀ : ℝ, ∃ a κ D₀ u₀ C : ℝ,
    0 < a ∧ 24 * (n + 2) * a ≤ κ ∧ 0 < D₀ ∧ 0 < u₀ ∧
    ∀ d v : ℝ, WeakCoupling η u₀ d v → ∀ l : ℝ≥0∞, 1 ≤ l → l < ⊤ →
    ∀ D s : ℝ, 2 * d ≤ D → D ≤ D₀ → 1 ≤ s → (s ≤ 2 ∨ l = 1) →
    ∀ g : (Fin (n + 2) → Plane) → ℝ, ContDiff ℝ 1 g → IsPeriodicTest l g → (∀ X, |g X| ≤ 1) →
      (∀ X, ‖fderiv ℝ g X‖ ≤ G₀ * D ^ (-(2 * a))) →
      (∀ X, g X ≠ 0 → ∀ i, torusNorm l (X i) ≤ 2 * D ^ (-a)) →
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (A : Ω → Measure Plane), Measurable A → (∀ᵐ ω ∂P, IsProbabilityMeasure (A ω)) →
      (∀ h : ℝ, d ≤ h → h ≤ 1 → ∫⁻ ω, ENNReal.ofReal (pairDensity η l h (A ω)) ∂P ≤
        ENNReal.ofReal (B * gammaFactor η d v h)) →
      let Q := fun ω => ∫ Z, attractedTransfer η d v l s (s + D ^ a)
        (tensorSquare (multiplierChange η d v l D g)) Z ∂Measure.pi fun _ => A ω
      Integrable Q P ∧ |∫ ω, Q ω ∂P| ≤ C * referenceCoupling η d v ^ 2 * D ^ κ

/-- **Proposition 5.13** (The coarse-graining step).

"For every `n ≥ 2` and `1 ≤ p < ∞` there are `σ, u₀ > 0` and `C`, depending only on `n`, `p` and
`η`, such
that the following holds whenever `u ≤ u₀` and `2d ≤ D ≤ 1/8`. Let `s ≥ 1`, and `s ≤ 2` unless
`l = 1`.
With `w_D` as in (5.6),
`‖sup_{‖f‖_* ≤ 1} |∫f(X)(w - w_D)(x_1 - x_2) m_s^{⊗n}(dX)|‖_{L^p(μ)} ≤ C u D^σ`."

Differences of form:
* The number of positions is `n + 2`, `n ≥ 0`. The supremum is `comparisonDefect`, in `[0, ∞]`.
* `u = u_R` in the weak range (`WeakCoupling η u₀ d v`); `1 ≤ l < ∞`; `w`, `w_D` periodised.
* The test norm `starNorm` uses the Euclidean length of the full gradient.
* The norm in `L^p(μ)` is Mathlib's `eLpNorm`, a lower Lebesgue integral: it is defined without
  measurability and does not assert it. The supremum is measurable in `h` by `CountableTests`
  (Step 3 of the proof: "The supremum may be taken over a countable dense family") with
  `MaximiserMeasurable`; a consumer that needs measurability takes it from there. -/
def MultiplierComparison.Stmt : Prop :=
  ∀ η : Mollifier, ∀ n : ℕ, ∀ p : ℝ, 1 ≤ p → ∃ σ u₀ C : ℝ, 0 < σ ∧ 0 < u₀ ∧
    ∀ d v : ℝ, WeakCoupling η u₀ d v → ∀ l : ℝ≥0∞, 1 ≤ l → l < ⊤ →
    ∀ μ : Measure Height, IsStationaryLaw η d v l μ →
    ∀ D s : ℝ, 2 * d ≤ D → D ≤ 1 / 8 → 1 ≤ s → (s ≤ 2 ∨ l = 1) →
      eLpNorm (fun h : Height => comparisonDefect η d v l D n (maximiser s h 0))
          (ENNReal.ofReal p) μ ≤
        ENNReal.ofReal (C * referenceCoupling η d v * D ^ σ)

end KPZ
