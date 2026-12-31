module

public import Mathlib.Analysis.InnerProductSpace.Positive
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# b.edge

p.mass.cylinder uses an exponential moment estimate on a dense set of centred row polynomials
(L6573–L6578). u.s1415.planeform uses the bounded sequence of reflected norms and its
Cauchy–Schwarz inequality (L6599–L6604). u.s1415.edge uses moment roots, transverse
Cauchy–Schwarz and the dense-set estimate in each completed sector (L6606–L6616).
The users get positivity from the transfer or bond reflection, and density from polynomials.
The bound C may depend on the test; the rate ρ is common to all tests.
See roots and contraction_of_iterate.
-/

@[expose] public section

open Filter RCLike
open scoped InnerProductSpace Topology

namespace SigmaModel.Bg

universe u v

/-- Iterated Cauchy–Schwarz for u.s1415.planeform (L6599–L6604). -/
def EdgeIteration.Stmt : Prop :=
  ∀ (x : ℕ → ℝ) (M : ℝ), (∀ j, 0 ≤ x j) →
    (∀ j, x j ^ 2 ≤ x 0 * x (2 * j)) → (∀ j, x j ≤ M) → x 1 ≤ x 0

/-- Nonnegative, decreasing and log-convex moments and their root limit
for p.mass.cylinder and u.s1415.edge (L6573–L6578, L6606–L6616). -/
def EdgeMoments.Stmt : Prop :=
  ∀ (𝕜 : Type u) [RCLike 𝕜] (E : Type v)
    [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]
    (T : E →L[𝕜] E), T.IsPositive → ‖T‖ ≤ 1 →
    ∀ F : E, let a : ℕ → ℝ := fun j => re ⟪F, (T ^ j) F⟫_𝕜
      (∀ j, 0 ≤ a j) ∧ Antitone a ∧ (∀ j, a (j + 1) ^ 2 ≤ a j * a (j + 2)) ∧
      ∃ ρ ∈ Set.Icc (0 : ℝ) ‖T‖,
        Tendsto (fun j : ℕ => a (j + 1) ^ (1 / (j + 1 : ℝ))) atTop (𝓝 ρ)

/-- Cauchy–Schwarz for transverse translates in u.s1415.edge (L6606–L6609). -/
def EdgeCauchySchwarz.Stmt : Prop :=
  ∀ (𝕜 : Type u) [RCLike 𝕜] (E : Type v)
    [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]
    (T : E →L[𝕜] E), T.IsPositive → ‖T‖ ≤ 1 →
    ∀ j (F G : E), ‖⟪F, (T ^ j) G⟫_𝕜‖ ^ 2 ≤
      re ⟪F, (T ^ j) F⟫_𝕜 * re ⟪G, (T ^ j) G⟫_𝕜

/-- Dense-test bounds for p.mass.cylinder and u.s1415.edge (L6573–L6578, L6612–L6616). -/
def EdgeDenseBound.Stmt : Prop :=
  ∀ (𝕜 : Type u) [RCLike 𝕜] (E : Type v)
    [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]
    (T : E →L[𝕜] E), T.IsPositive → ‖T‖ ≤ 1 →
    ∀ (D : Set E) (ρ : ℝ), Dense D → 0 ≤ ρ →
      (∀ F ∈ D, ∃ C : ℝ, 0 ≤ C ∧
        ∀ j : ℕ, re ⟪F, (T ^ (j + 1)) F⟫_𝕜 ≤ C * ρ ^ (j + 1)) → ‖T‖ ≤ ρ

end SigmaModel.Bg
