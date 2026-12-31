module

public import SigmaModel.Defs.FormCalc.Operators
public import SigmaModel.Statements.Main

/-!
# l.range.tests and t.slow (L7353–L7396)

The shifted pairing is the existing `FormCalc.massPairing`. Tests before centring are functions
on the plane lifted to every legal period. The static variance argument for Theorem E uses
the relative-angle test with a constant trial at L6366–L6373.
-/

@[expose] public section

open MeasureTheory

namespace SigmaModel

/-- l.range.tests, L7355, L7370–L7383. At most a quarter of each eligible period suffices
for the common patch. Inputs are the stiffness grid and the side range in `CountWindow.Stmt`.
The order `h`, stiffness threshold and `ε` are fixed before the allowed `z`. -/
def RangeTestScale.Stmt : Prop :=
  ∀ (n L : ℕ), 3 ≤ n → 2 ≤ L → ∀ (H a Bstar : ℝ), 2 ≤ H → 0 < a → H ≤ Bstar →
    ∀ h : ℕ, 1 ≤ h → ∃ C₀ ε β₀ : ℝ, 2 ≤ C₀ ∧ 0 < ε ∧ H ≤ β₀ ∧
    ∀ (β z : ℝ), β₀ ≤ β → 0 ≤ z → z ≤ β / C₀ ^ 2 →
      let ξ := (rBeta n β ^ (-2 : ℤ) + z / β).sqrt⁻¹
      ∃ (j : ℕ) (B : ℝ),
        j + h + 2 ≤ gridTop n L H β ∧ IsRemaining n β ((L : ℝ) ^ j) B ∧
        Bstar ≤ B ∧ ε * ξ / L < (L : ℝ) ^ j ∧ (L : ℝ) ^ j ≤ ε * ξ ∧
        β / ξ ^ 2 ≤ β / (L : ℝ) ^ (2 * (j + h)) ∧
        40 * (L : ℝ) ^ (j + h) ≤ a * rBeta n β

/-- l.range.tests, L7360–L7368 and L7383. Use `RangeTestScale.Stmt`, the relative-angle
tests t.mass.angles, and agreement of the local directions l.mass.local.
Smooth local observables and their gradients are bounded on the compact spin products.
The representative tests on each torus are centred with respect to its own law. -/
def RangeTests.Stmt : Prop :=
  ∀ (n : ℕ), 3 ≤ n → ∀ a : ℝ, 0 < a →
    ∃ C₀ c C β₀ : ℝ, 2 ≤ C₀ ∧ 0 < c ∧ 0 < C ∧ 0 < β₀ ∧
    ∀ (β z : ℝ), β₀ ≤ β → 0 ≤ z → z ≤ β / C₀ ^ 2 →
      let ξ := (rBeta n β ^ (-2 : ℤ) + z / β).sqrt⁻¹
      ∃ F G : LocalFun (Site 0 0) n,
        F.sites.Nonempty ∧ G.sites.Nonempty ∧
        (∀ x ∈ F.sites, ∀ y ∈ G.sites, c * ξ ≤ siteDist x y) ∧
        (∀ x ∈ F.sites ∪ G.sites, ∀ y ∈ F.sites ∪ G.sites, (siteDist x y : ℝ) ≤ C * ξ) ∧
        ∀ (R : ℕ) [NeZero R], 3 ≤ R → a * rBeta n β ≤ R →
        let μ := torusLaw β R R n
        (∀ x ∈ F.sites ∪ G.sites, ∀ y ∈ F.sites ∪ G.sites,
          siteDist (toTorus R x) (toTorus R y) = siteDist x y) ∧
        ∃ FR GR : LocalFun (Site R R) n,
          FR.sites ⊆ F.sites.image (toTorus R) ∧ GR.sites ⊆ G.sites.image (toTorus R) ∧
          (∀ q, FR.val q = F.val (q ∘ toTorus R) - ∫ η, F.val (η ∘ toTorus R) ∂μ) ∧
          (∀ q, GR.val q = G.val (q ∘ toTorus R) - ∫ η, G.val (η ∘ toTorus R) ∂μ) ∧
          (∀ q, (FR.val q).im = 0 ∧ (GR.val q).im = 0) ∧
          (∀ (g : Amb n ≃ₗᵢ[ℝ] Amb n) q,
            FR.val (rotConfig g q) = FR.val q ∧ GR.val (rotConfig g q) = GR.val q) ∧
          (∫ q, ‖FR.val q‖ ^ 2 ∂μ) ≤ 1 ∧ (∫ q, ‖GR.val q‖ ^ 2 ∂μ) ≤ 1 ∧
          (∫ q, ∑ x, (‖FR.grad q x‖ ^ 2 + ‖GR.grad q x‖ ^ 2) ∂μ) ≤ C * β / ξ ^ 2 ∧
          ∀ v : ℝ, 0 ≤ v → v ≤ β / ξ ^ 2 →
            c ≤ (FormCalc.massPairing μ v (FormCalc.funCls μ GR.val)
              (FormCalc.funCls μ FR.val)).re

/-- t.slow, L444–L451, L7386–L7394. Take the constant trial in L6366–L6373 and use
the same scale selection as `RangeTestScale.Stmt` at zero shift. The fixed-β joint test
uses bounded local values and derivatives, so local convergence of Theorem A gives
the variance and energy bound on the plane. The span defining `gradGraph` contains its pair.
The constants are uniform in every period and in the periodic limit. -/
def PointSlowTests.Stmt : Prop :=
  ∀ (n : ℕ), 3 ≤ n → ∀ a : ℝ, 0 < a → ∃ c C β₀ : ℝ, 0 < c ∧ 0 < C ∧ 0 < β₀ ∧
    ∀ β : ℝ, β₀ ≤ β → ∀ (R : ℕ) (μ : Measure (Config (Site R R) n))
      [IsProbabilityMeasure μ], IsModelLaw n a β R μ →
      ∃ p : WithLp 2 (FunL2 μ × FormL2 μ),
        p ∈ gradGraph μ ∧ IsSOInvariant μ p.fst ∧ c ≤ varL2 μ p.fst ∧
        ‖p.snd‖ ^ 2 ≤ C / tBeta n β

end SigmaModel
