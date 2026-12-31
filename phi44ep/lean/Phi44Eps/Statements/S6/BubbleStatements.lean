module

public import Phi44Eps.Defs.Core.Running

/-!
# The running coupling against the bubble: statements (paper, Propositions 6.1, 6.2 and Lemma 6.8)

* `bubbleSum` is the bubble `∑ₓ G_R(x)²`, `bubble` the number `B_R` (e.bubble.def, line 1137).
* `CouplingBubble.Stmt`: Proposition 6.1. `BubbleGrowth.Stmt`: Proposition 6.2. `TwoPointMonotone.Stmt`: Lemma 6.8.

In all of them the free state that is read exists, and this is asserted (rule J of the core). For `g = ∞` the mass is `lam = -b`, and the hypothesis `g = ⊤ → lam < 0` is the
paper's `b > 0` (line 157). `cutSusceptibility ε g lam R < ⊤` is `χ_R < ∞`.
-/

@[expose] public section

open scoped ENNReal

namespace Phi44Eps

/-- The bubble `∑ₓ G_R(x)²` (line 1140). If `χ_R < ∞` the series converges, since `0 ≤ G_R(x) ≤ G_R(0)`. -/
noncomputable def bubbleSum (ε : ℝ) (g : ℝ≥0∞) (lam R : ℝ) : ℝ := ∑' x : Site, twoPoint (cutLaw ε g lam R 0) x ^ 2

/-- `B_R = 1/(3g) + ∑ₓ G_R(x)²`, where `1/(3g) = 0` if `g = ∞` (e.bubble.def, line 1137). For `g > 0` the inverse in `ℝ≥0∞` is finite, and it is `0` at `∞`. -/
noncomputable def bubble (ε : ℝ) (g : ℝ≥0∞) (lam R : ℝ) : ℝ := ((3 * g)⁻¹).toReal + bubbleSum ε g lam R

/-- In the Ising model `B_R` is the bubble. -/
theorem bubble_top (ε lam R : ℝ) : bubble ε ⊤ lam R = bubbleSum ε ⊤ lam R := by
  simp [bubble]

/-- For `g < ∞` the first term is `1/(3g)`. -/
theorem bubble_ofReal {g : ℝ} (hg : 0 < g) (ε lam R : ℝ) : bubble ε (ENNReal.ofReal g) lam R = 1 / (3 * g) + bubbleSum ε (ENNReal.ofReal g) lam R := by
  simp [bubble, ENNReal.toReal_inv, ENNReal.toReal_mul, hg.le, mul_comm]

/-- **Proposition 6.1, The coupling and the bubble** (`p.bubble`, line 1142). Paper: "Let `0 ≤ ε ≤ 1/5`, `0 < g ≤ ∞` and `0 < R < ∞`, and let `λ` (or `b`) be such that
`χ_R < ∞`. Then `1/24 ≤ R^{-ε} g_R B_R ≤ 2`."

Form. The first three clauses say that the numbers `g_R` and `B_R` are the paper's: the free state exists, `∑ₓ G_R(x)²` converges, and so does the sum of the fourth cumulants in
(e.gR). They are automatic for `χ_R < ∞` (Lemmas 5.7 and 5.8). Since `B_R ≥ 0`, the lower bound contains `g_R > 0` and `B_R > 0`. -/
def CouplingBubble.Stmt : Prop :=
  ∀ ε : ℝ, 0 ≤ ε → ε ≤ 1 / 5 → ∀ g : ℝ≥0∞, 0 < g → ∀ lam : ℝ, (g = ⊤ → lam < 0) → ∀ R : ℝ, 0 < R →
    cutSusceptibility ε g lam R < ⊤ →
      LatticeLawExists ε g lam (cutKernel ε R) 0 ∧
      Summable (fun x : Site => twoPoint (cutLaw ε g lam R 0) x ^ 2) ∧
      Summable (fun x : PinnedFamily Site 4 => jointCumulant (cutLaw ε g lam R 0) fun i φ => φ (x.1 i)) ∧
      1 / 24 ≤ R ^ (-ε) * runningCoupling ε g lam R * bubble ε g lam R ∧
      R ^ (-ε) * runningCoupling ε g lam R * bubble ε g lam R ≤ 2

/-- **Proposition 6.2, Growth of the bubble** (`p.bubblegrowth`, line 1151). Paper: "For all `y₀ > 0` and `θ > 0` there is a length `R₀(y₀,θ)` such that the following holds for
`0 ≤ ε ≤ 1/5`, `0 < g ≤ ∞` and every `λ` (or `b`). If `R ≥ R₀(y₀,θ)`, `χ_R < ∞` and `y_R ≥ y₀`, then `∑ₓ G_R(x)² ≥ 1/θ` and `g_R ≤ 2θR^ε`."

Form. `R₀` is chosen after `y₀` and `θ` and before `ε`, `g`, `λ` and `R`. A length is positive. The convergence of the bubble and the existence of the free state are asserted. -/
def BubbleGrowth.Stmt : Prop :=
  ∀ y₀ : ℝ, 0 < y₀ → ∀ θ : ℝ, 0 < θ → ∃ R₀ : ℝ, 0 < R₀ ∧
    ∀ ε : ℝ, 0 ≤ ε → ε ≤ 1 / 5 → ∀ g : ℝ≥0∞, 0 < g → ∀ lam : ℝ, (g = ⊤ → lam < 0) → ∀ R : ℝ, R₀ ≤ R →
      cutSusceptibility ε g lam R < ⊤ → y₀ ≤ runningMass ε g lam R →
        LatticeLawExists ε g lam (cutKernel ε R) 0 ∧
        Summable (fun x : Site => twoPoint (cutLaw ε g lam R 0) x ^ 2) ∧
        1 / θ ≤ bubbleSum ε g lam R ∧ runningCoupling ε g lam R ≤ 2 * θ * R ^ ε

/-- **Lemma 6.8, Monotonicity** (`l.bubble.mono`, line 1536). Paper: "Let `0 < R ≤ ∞`. The function `G_R(x)` does not increase if one of the numbers `|x₁|, |x₂|, |x₃|` increases, and
`G_R(x) ≥ G_R(le₁)` if `|x₁|+|x₂|+|x₃| ≤ l`. So for every integer `l ≥ 1`, `sup_{|x|_∞ ≥ l} G_R(x) ≤ (C/l³) ∑_{|x|_∞ ≤ l} G_R(x)`."

Form. `C` is absolute: it is chosen before `ε`, `g`, the mass, the cutoff and `l` (line 166). `0 < R ≤ ∞` is `IsCutoff ε D`. No finite susceptibility is assumed. In the first claim several of
the three numbers may increase at once, which follows by one change at a time. The supremum is written as a bound for every `x`. `box l` is `{|x|_∞ ≤ l}`. -/
def TwoPointMonotone.Stmt : Prop :=
  ∃ C : ℝ, ∀ ε : ℝ, 0 ≤ ε → ε ≤ 1 / 5 → ∀ g : ℝ≥0∞, 0 < g → ∀ lam : ℝ, (g = ⊤ → lam < 0) → ∀ D : Site → ℝ, IsCutoff ε D →
    LatticeLawExists ε g lam D 0 ∧
    (∀ x y : Site, (∀ i, |x i| ≤ |y i|) → twoPoint (latticeLaw ε g lam D 0) y ≤ twoPoint (latticeLaw ε g lam D 0) x) ∧
    (∀ (l : ℕ) (x : Site), ∑ i, |x i| ≤ (l : ℤ) →
      twoPoint (latticeLaw ε g lam D 0) (Pi.single 0 (l : ℤ)) ≤ twoPoint (latticeLaw ε g lam D 0) x) ∧
    ∀ (l : ℕ) (x : Site), 1 ≤ l → (l : ℝ) ≤ siteSupNorm x →
      twoPoint (latticeLaw ε g lam D 0) x ≤ C / (l : ℝ) ^ 3 * ∑ y ∈ box l, twoPoint (latticeLaw ε g lam D 0) y

end Phi44Eps
