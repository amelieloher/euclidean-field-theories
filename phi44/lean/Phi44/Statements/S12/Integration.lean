module

public import Phi44.Defs.S12.Setup
public import Phi44.Defs.S9.TunedFlow
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Topology.Order.Basic

/-!
# The text statements (e.bochner) and (e.oneform): two integrations by parts (paper, lines 3839–3844, 4151–4155)
-/

@[expose] public section

open MeasureTheory Filter
open scoped Topology ENNReal ComplexConjugate

namespace Phi44

/-- **Text statement (e.bochner)** (paper lines 3839–3844): *the generator `ℒ_m` is nonpositive, and two integrations by parts give
the Bochner identity `‖ℒ_m f‖² = ‖∂_m² f‖² + E[⟨∂_m f, H_m'' ∂_m f⟩]`.* Used at line 5258 (for the function `f` of Lemma 12.8) and in
the proof of Lemma 12.2.

Setting: the levels `0 ≤ j ≤ M` of the tuned torus of depth `M` of a tuned flow `T : TunedFlow D g` (prefix as in
`ResponseComparison.Stmt`, without a constant). `f` lies in the
domain of the generator: weak gradient `v` and `ℒ_j f = h` (`IsWeakGenerator`). The second derivative `∂² f` exists in `L²` (first
part of the conclusion: this is how the paper uses the identity at line 5258), and the identity holds for every weak second
derivative `U` (rows of `U` are weak gradients of the components of `v`). The identity is between real numbers; all terms are
finite (`H_j''` is bounded, (S1)). -/
def BochnerIdentity.Stmt : Prop :=
  TunedSetup.Eventually fun D => ∀ᶠ g in 𝓝[>] (0 : ℝ), ∀ T : TunedFlow D g, ∀ M : ℕ, 1 ≤ M → ∀ j ≤ M,
      let μ := levelLaw D.b D.Q M (T.lam M) g j
      ∀ (f : TorusField (levelSide D.Q D.b M j) → ℂ)
        (v : TorusField (levelSide D.Q D.b M j) → TorusSite (levelSide D.Q D.b M j) → ℂ)
        (h : TorusField (levelSide D.Q D.b M j) → ℂ), IsWeakGenerator μ f v h →
        (∃ U : TorusField (levelSide D.Q D.b M j) → TorusSite (levelSide D.Q D.b M j) → TorusSite (levelSide D.Q D.b M j) → ℂ,
          ∀ x, IsWeakGrad μ (fun φ => v φ x) (fun φ y => U φ x y)) ∧
        ∀ U : TorusField (levelSide D.Q D.b M j) → TorusSite (levelSide D.Q D.b M j) → TorusSite (levelSide D.Q D.b M j) → ℂ,
          (∀ x, IsWeakGrad μ (fun φ => v φ x) (fun φ y => U φ x y)) →
          (sqNorm μ h).toReal =
            (∑ x, ∑ y, ∫⁻ φ, ‖U φ x y‖ₑ ^ 2 ∂μ).toReal +
              ∫ φ, (∑ x, ∑ y, conj (v φ x) * (hessian (flowEnergy D.b D.Q M (T.lam M) g j) φ x y : ℂ) * v φ y).re ∂μ

/-- **Text statement (e.oneform)** (paper lines 4151–4155): *let `∂_x^* = -∂_x + ∂_x H` be the adjoint of `∂_x` in `L²` of the law of
the spins, and let `v` be a vector field of the spins vanishing outside a set `S` of sites. Two integrations by parts with
`∂_u ∂_x^* = ∂_x^* ∂_u + H''(x, u)` give
`∑_{x,u∈S} ‖∂_u v(x)‖² + ⟨v, H'' v⟩ = ‖∑_{x∈S} ∂_x^* v(x)‖² + ½ ∑_{x,u∈S} ‖∂_u v(x) - ∂_x v(u)‖²`.*
Used in the proof of Lemma 12.5 and at lines 4541 and 5087.

Setting: every torus, bare mass and `g > 0`, `H = gibbsEnergy` (the proof uses no tuning). `∂_u v(x) = U φ x u` with the rows of
`U` weak gradients of the components of `v` (the convention of line 3839: `v` and `∂v` in `L²`). The identity is between real
numbers.

One could assume `(∂_x H) v(x) ∈ L²` and the
integrability of `⟨v, H'' v⟩`; the paper does not, and its uses (lines 4176, 4185–4202, 5087) have only `v, ∂v ∈ L²`. Both are
automatic for this quartic energy and are now part of the conclusion, so the statement is stronger and every term of the identity
is finite. Proof of the domain part: on a fixed torus `|∇H| ≥ c g|φ|³ - C` and `ΔH ≤ C(1 + |φ|²)`, so
`ΔH ≤ ε|∇H|² + C_ε`; integrating `∂_u(|v(x)|² ∂_u H)` by parts gives
`∫ |v(x)|² |∇H|² dμ = ∫ |v(x)|² ΔH dμ + 2 Re ∑_u ∫ conj v(x) ∂_u v(x) ∂_u H dμ`, and Young's inequality with cut-offs gives
`∫ |v(x)|² |∇H|² dμ ≤ C(‖v‖² + ‖∂v‖²)`; then `|H''| ≤ C(1 + |∇H|²)`. With these, the identity follows from the one for smooth
fields with compact support by cut-off and mollification. -/
def OneFormIdentity.Stmt : Prop :=
  ∀ (L : ℕ) [NeZero L] (mass g : ℝ), 0 < g →
    let μ := torusGibbs L mass g
    let H := gibbsEnergy L mass g
    ∀ (S : Finset (TorusSite L)) (v : TorusField L → TorusSite L → ℂ) (U : TorusField L → TorusSite L → TorusSite L → ℂ),
      (∀ φ, ∀ x ∉ S, v φ x = 0) →
      (∀ x, IsWeakGrad μ (fun φ => v φ x) (fun φ u => U φ x u)) →
        (∀ x, MemLp (fun φ => (sitePartial x H φ : ℂ) * v φ x) 2 μ) ∧
        Integrable (fun φ => ∑ x, ∑ u, conj (v φ x) * (hessian H φ x u : ℂ) * v φ u) μ ∧
        (∑ x ∈ S, ∑ u ∈ S, (∫⁻ φ, ‖U φ x u‖ₑ ^ 2 ∂μ).toReal) +
            ∫ φ, (∑ x, ∑ u, conj (v φ x) * (hessian H φ x u : ℂ) * v φ u).re ∂μ =
          (sqNorm μ fun φ => ∑ x ∈ S, (-U φ x x + (sitePartial x H φ : ℂ) * v φ x)).toReal +
            1 / 2 * ∑ x ∈ S, ∑ u ∈ S, (∫⁻ φ, ‖U φ x u - U φ u x‖ₑ ^ 2 ∂μ).toReal

end Phi44
