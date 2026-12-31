module

public import Phi44.Defs.S12.Setup
public import Phi44.Defs.S9.TunedFlow
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Topology.Order.Basic

/-!
# Proposition 12.3 (`p.transfers`, paper line 4033): transfer of gradients
-/

@[expose] public section

open MeasureTheory Filter
open scoped Topology ENNReal Matrix

namespace Phi44

/-- **Proposition 12.3** (`p.transfers`, paper lines 4032–4047, proof 3977–4046).

Paper: *For `0 ≤ m ≤ M`, `-1 ≤ i ≤ m` and every function `F` of `φ_i`:
(T1) Transfer. For every function `f` of `φ_m`,
`|E[⟨∂_m f, (ℓ_i/ℓ_m) ∂_m E[F | φ_m] - E[B_{i,m} ∂_i F | φ_m]⟩]| ≤ C (g_i ‖∂_m f‖² + ‖ℒ_m f‖²)^{1/4} ‖∂_m f‖^{1/2} ‖∂_i F‖`.
(T2) Bounds at every field. Let `𝓜 = 𝓜(φ_i)` be an array at level `i`, and let `|log w(x, y) - log w(x, y')| ≤ c|y - y'|/ℓ_m`.
Then `|w E[𝒥_{i,m}^* 𝓜 | φ_m]|² ≤ C (ℓ_m/ℓ_i)² E[|w𝓜|² | φ_m]` and `var(F | φ_m) ≤ C (ℓ_m/ℓ_i)² E[|∂_i F|² | φ_m]`.*

Setting as in `TransferMeanSquare.Stmt` (the tuned torus of depth `M` of a tuned flow `T : TunedFlow D g`; link
family `J`, extended levels `e = i + 1`, `m = e + d`; the trivial case `i = m` is omitted). Objects:
* `E[F | φ_m] = condExpUp e (d + 1) F` and `E[· | φ_m]` of vector fields and arrays entry by entry; `E[𝒥_{i,m}^* 𝓜 | φ_m] = linkUp`;
  `var(F | φ_m) = condVarUp`, `E[|·|² | φ_m] = condSqUp` (all composed from the one-step laws, Markov property).
* `∂_i F` is a weak gradient `GF` of `F` in the law of `φ_i` (`IsWeakGrad`); `∂_m E[F | φ_m]` is the classical gradient (the
  conditional expectation is smooth); `∂_m f = v` and `ℒ_m f = hf` with `IsWeakGenerator` in the law of `φ_m`.
* `B_{i,m} = blockSum e (d + 1)`; `ℓ_i = extEll e`, `ℓ_m = extEll (e + (d + 1))`; `g_i = extCoupling g (T.coup M) e`
  (`g_{-1} = g`, `g_j` the coupling of the tuned torus).
* Arrays: rows in a finite type `κ`, columns the sites of the level; `w(x, y) > 0` with `y` on the original torus acts at the
  level `n` as `w(x, ℓ_n u)` (`weightAt`, line 4014); `|y - y'|` is the distance of the original torus. The entries of the array
  are in `L²` of the law of `φ_i` (`MemLp`; the convention of line 3839 for vector fields, and the case of every use: the arrays at
  lines 4252–4288 and 5264 are square-integrable derivatives or weighted derivatives). Added: it
  makes the entries measurable, and with it the integrals in `linkUp` (products of a link and the previous transfer) are true
  integrals at every field by `ReverseLinkDomain.Stmt` (applied row by row); `condSqUp` is a lower integral.
* Domains: the laws are the paper's (`FlowDomain.Stmt`); the iterated conditional expectations of
  functions of `φ_i` (`condExpUp`, `condExpUpField`, `condVarUp`) are true integrals at every field (`ChainDomination.Stmt`), those
  of `linkUp` by `ReverseLinkDomain.Stmt`.

Order of the constants: the setup; then `c` (the rate of the weights, chosen from the rate of one link) and
`C`; then `g`. Both are uniform in the weight, the array, the field, `F`, `f`, `i`, `m`, `M`.

Form of the Lean statement: norms of elements of `L²` are `√(… ).toReal` (finite); the bounds of (T2) are in `[0, ∞]`. -/
def TransferOfGradients.Stmt : Prop :=
  TunedSetup.Eventually fun D => ∃ c > (0 : ℝ), ∃ C > (0 : ℝ), ∀ᶠ g in 𝓝[>] (0 : ℝ), ∀ T : TunedFlow D g, ∀ M : ℕ, 1 ≤ M →
    let Ch := depthChain D.b D.Q M (T.lam M) g
    ∀ J : Ch.LinkFamily, Ch.IsLinkFamily J →
    ∀ (e d : ℕ) (h : e + (d + 1) ≤ M + 1),
      let ratio := Ch.extEll e / Ch.extEll (e + (d + 1))
      -- (T1)
      (∀ (F : TorusField (Ch.extSide e) → ℂ) (GF : TorusField (Ch.extSide e) → TorusSite (Ch.extSide e) → ℂ),
        IsWeakGrad (Ch.extLaw e) F GF →
        ∀ (f : TorusField (levelSide D.Q D.b M (e + d)) → ℂ)
          (v : TorusField (levelSide D.Q D.b M (e + d)) → TorusSite (levelSide D.Q D.b M (e + d)) → ℂ)
          (hf : TorusField (levelSide D.Q D.b M (e + d)) → ℂ),
        IsWeakGenerator (levelLaw D.b D.Q M (T.lam M) g (e + d)) f v hf →
          ‖l2InnerField (levelLaw D.b D.Q M (T.lam M) g (e + d)) v (fun φ y =>
              (ratio : ℂ) * classicalGrad (Ch.condExpUp e (d + 1) h F) φ y -
                Ch.condExpUpField e (d + 1) h
                  (fun ψ y' => ∑ x, (Ch.blockSum e (d + 1) h y' x : ℂ) * GF ψ x) φ y)‖ ≤
            C * (extCoupling g (T.coup M) e * (sqNormField (levelLaw D.b D.Q M (T.lam M) g (e + d)) v).toReal +
                (sqNorm (levelLaw D.b D.Q M (T.lam M) g (e + d)) hf).toReal) ^ (1 / 4 : ℝ) *
              (sqNormField (levelLaw D.b D.Q M (T.lam M) g (e + d)) v).toReal ^ (1 / 4 : ℝ) *
              Real.sqrt (sqNormField (Ch.extLaw e) GF).toReal) ∧
      -- (T2), arrays
      (∀ (κ : Type) [Fintype κ] (w : κ → TorusSite (levelSide D.Q D.b M 0) → ℝ), (∀ x y, 0 < w x y) →
        (∀ x y y', |Real.log (w x y) - Real.log (w x y')| ≤ c * torusDist y y' / Ch.extEll (e + (d + 1))) →
        ∀ Mr : TorusField (Ch.extSide e) → κ → TorusSite (Ch.extSide e) → ℂ,
          (∀ x u, MemLp (fun ψ => Mr ψ x u) 2 (Ch.extLaw e)) →
          ∀ φ : TorusField (levelSide D.Q D.b M (e + d)),
          ∑ x, ∑ y, ‖(Ch.weightAt w (e + (d + 1)) x y : ℂ) * Ch.linkUp J e (d + 1) h Mr φ x y‖ₑ ^ 2 ≤
            ENNReal.ofReal (C * ratio⁻¹ ^ 2) *
              Ch.condSqUp e (d + 1) h (fun ψ => ∑ x, ∑ u, ‖(Ch.weightAt w e x u : ℂ) * Mr ψ x u‖ₑ ^ 2) φ) ∧
      -- (T2), variance
      (∀ (F : TorusField (Ch.extSide e) → ℂ) (GF : TorusField (Ch.extSide e) → TorusSite (Ch.extSide e) → ℂ),
        IsWeakGrad (Ch.extLaw e) F GF → ∀ φ : TorusField (levelSide D.Q D.b M (e + d)),
          Ch.condVarUp e (d + 1) h F φ ≤
            ENNReal.ofReal (C * ratio⁻¹ ^ 2) * Ch.condSqUp e (d + 1) h (fun ψ => ∑ x, ‖GF ψ x‖ₑ ^ 2) φ)

end Phi44
