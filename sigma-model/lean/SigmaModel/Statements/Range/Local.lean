module

public import SigmaModel.Defs.Range.Local
public import SigmaModel.Statements.Bg.Oper.Spectrum

/-!
# p.range.local: the local approximation (P2:L6484–L6499)
-/

@[expose] public section

open MeasureTheory
open scoped NNReal

namespace SigmaModel

open Bg.Spectrum

/-- **Proposition p.range.local** (Local approximation), P2:L6492–L6499, with the setting L6484–L6490.

The law `μ` is a Gibbs law on a torus with sides at least three, on the plane (`t = w = 0`) or on a
cylinder, as in Lemma l.range.wave. This contains the torus law and every periodic plane limit. The
region `I` is finite and `N` is the set of its exterior neighbours. `F ∈ L²` is a function of the
spins in `A ⊆ I` (the set `A₀` of the paper), and `A` has distance at least `b ≥ 1` from the inner
boundary of `I`. `P` is the functional calculus of `ℒ`, `1_{[0,g)}(ℒ)F = 0` is `RelaxSpectralSupport`,
and `u = (ℒ+v)⁻¹F` is the calculus of `1_{[g,∞)}(r)/(r+v)`, so the inverse at zero is taken on the
spectral support of `F`. `X = Du` is `X_v`, and `δX = F - v u`.

There are a one-form `Y`, a two-form `T = dY` and a function `h = δY` such that `(Y, T, h)` is a limit,
in the joint graph norm of `δ` and `d`, of triples `(a, da, δa)` with `a` smooth in the spins of `I ∪ N`
and with labels in `I` (`rangeFormGraph`). So `Y` has labels in `I`, and it depends only on the spins of
`I ∪ N`; both are also stated for `Y` itself. The three terms of the estimate are those of L6495. The
factor `1/√2` gives the norm of two-forms of the paper, see `TwoFormL2`. The constants `C, c` are
numerical: they are chosen before all other data. -/
def RangeLocalApproximation.Stmt : Prop :=
  ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
  ∀ (n t w : ℕ), 3 ≤ n → (t = 0 ∨ 3 ≤ t) → (w = 0 ∨ 3 ≤ w) →
    ∀ (β : ℝ), 0 < β → ∀ (μ : Measure (Config (Site t w) n)) [IsProbabilityMeasure μ],
    Bg.IsGibbsLaw β μ → ∀ P, IsFormCalculus (gradGraph μ) P →
    ∀ (A I N : Finset (Site t w)) (b : ℝ), 1 ≤ b → RangeCollar A I b →
    (N : Set (Site t w)) = Bg.exteriorNeighbours I →
    ∀ (g v : ℝ), 0 ≤ g → g ≤ β → 0 ≤ v → 0 < g + v →
    ∀ (F : FunL2 μ), RangeSupported A F → ∫ q, F q ∂μ = 0 → RelaxSpectralSupport P g F →
    let u := P (fun r => if g ≤ (r : ℝ) then ((r : ℝ) + v)⁻¹ else 0) F
    ∃ X : FormL2 μ, WithLp.toLp 2 (u, X) ∈ gradGraph μ ∧
      Bg.GraphAdjoint (gradGraph μ) X (F - (v : ℂ) • u) ∧
      ∃ (Y : FormL2 μ) (T : TwoFormL2 μ) (h : FunL2 μ),
        (Y, T, h) ∈ rangeFormGraph μ I (I ∪ N) ∧
        Bg.GraphAdjoint (gradGraph μ) Y h ∧
        (∀ᵐ z ∂μ.prod Measure.count, z.2 ∉ I → Y z = 0) ∧
        (∃ a : I → Fin n → FunL2 μ, IsRangeComponents I Y a ∧ ∀ x i, RangeSupported (I ∪ N) (a x i)) ∧
        √(g + v) * ‖X - Y‖ + ‖(F - (v : ℂ) • u) - h‖ + ‖T‖ / √2 ≤
          C * Real.exp (-c * b / relaxHeatLength β g v) * ‖F‖

end SigmaModel
