module

public import Phi44.Defs.S12.Setup
public import Phi44.Defs.S12.Forward
public import Phi44.Defs.S9.TunedFlow
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Topology.Order.Basic

/-!
# The text statements (e.liftlaw), (e.lift) and (e.chain) (paper, lines 3831–3870)
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter
open scoped Topology Matrix

namespace Phi44

/-- **Text statement (e.liftlaw)** (paper lines 3831–3835): *`φ_m = (ℓ_i/ℓ_m) B_{i,m} φ_i + ξ`, where `ξ` is a centred Gaussian
field independent of `φ_i`.*

For every chain (the statement concerns only the noises): the law of the field at the extended level `e + d` given `φ` at the
extended level `e` is the law of `A φ + ξ`, with `A = meanMap e d = (ℓ_i/ℓ_m) B_{i,m}` and `ξ` centred Gaussian with a positive
semidefinite covariance `S` that does not depend on `φ`; `S` is positive definite if `d ≥ 1` (`i < m`; the noise of the last step
has a positive definite covariance), so the law has a density, as Tweedie's formula at line 4054 uses. For
`d = 0` the law is the Dirac mass at `φ` and `S = 0`. -/
def LiftLaw.Stmt : Prop :=
  ∀ (C : ObservationChain) (e d : ℕ) (h : e + d ≤ C.M + 1),
    ∃ S : Matrix (TorusSite (C.extSide (e + d))) (TorusSite (C.extSide (e + d))) ℝ, S.PosSemidef ∧ (0 < d → S.PosDef) ∧
      ∀ φ, C.forwardLaw e d h φ = (multivariateGaussian 0 S).map fun ξ => C.meanMap e d h *ᵥ φ + WithLp.ofLp ξ

/-- **Text statement (e.lift)** (paper lines 3840–3844): *`(ℓ_m/ℓ_i) ∂_i E[f | φ_i] = B_{i,m}^* E[∂_m f | φ_i]`* for a function `f`
of `φ_m`.

Classical form. For every chain (the statement concerns only the Gaussian noises), `f` complex of class `C¹` with a derivative of
at most exponential growth (`HasExpGradientC`); the conditional expectation is the forward one (`condExpDown`), which is the
conditional expectation of the joint law by `ChainConsistency.Stmt`. The left side is a true derivative (differentiability is part
of the conclusion); both sides are evaluated at every field and every site `x` at the level `i`. Used for smooth local observables
and test functions (lines 4578, 4607). The paper's statement is for every `f` with a square-integrable weak gradient (convention
of line 3839); that form is `LiftGradient.Weak.Stmt`, which the uses at lines 4351, 4596, 5302, 5311 need (
the resolvents of Lemma 12.8 and the conditional expectations there need not be of class `HasExpGradientC`). -/
def LiftGradient.Stmt : Prop :=
  ∀ (C : ObservationChain) (e d : ℕ) (h : e + d ≤ C.M + 1) (f : TorusField (C.extSide (e + d)) → ℂ),
    HasExpGradientC f →
      Differentiable ℝ (C.condExpDown e d h f) ∧
      ∀ φ x, ((C.extEll (e + d) / C.extEll e : ℝ) : ℂ) * partialAt (C.condExpDown e d h f) x φ =
        ∑ y, (C.blockSum e d h y x : ℂ) * C.condExpDown e d h (partialAt f y) φ

/-- **Text statement (e.lift), weak form** (paper lines 3840–3844, with the convention of line 3839 that functions to which a
gradient is applied have square-integrable weak gradients): *`(ℓ_m/ℓ_i) ∂_i E[f | φ_i] = B_{i,m}^* E[∂_m f | φ_i]`* for every
function `f` of `φ_m`.

On the torus of depth `M` at every bare mass and `g > 0` (the chain `depthChain`, whose laws are those of `φ_i` and `φ_m`), for every
`f` with a weak gradient `v` in `L²` of the law of `φ_m` (`IsWeakGrad`): `E[f | φ_i] = condExpDown e d f` has the weak gradient
`(ℓ_i/ℓ_m) B_{i,m}^* E[v | φ_i]` in `L²` of the law of `φ_i`. Extended levels `e = i + 1`, `e + d = m + 1`; `d = 0` is the identity.
Also stated with `meanMap` (the same statement
with `meanMap = (ℓ_i/ℓ_m) B_{i,m}`; the paper's `B_{i,m}` is kept). Uses: line 4351 (proof of Lemma 12.8, `i = -1`, `m = j`, `f` the
resolvent), 4504 (by duality, with `ChainConsistency.Stmt` and integration by parts in the spins), 4522, 5222, 5231.

Why it is true: the classical form holds for smooth `f` with compact support; by `ChainConsistency.Stmt` and Jensen,
`f ↦ E[f | φ_i]` is a contraction from `L²` of the law of `φ_m` to `L²` of the law of `φ_i`, so the identity passes to limits in the
form domain (smooth functions with compact support are dense in it, the density being smooth and positive), and weak gradients are
closed. `condExpDown e d f φ` (and `condExpDown e d (v · y) φ`) is a true integral at every `φ` for `f ∈ L²` of the law of `φ_m`:
for `d ≥ 1` the forward law at `φ` is at most a finite multiple of the law of `φ_m` (`ForwardDomination.Stmt`);
for `d = 0` it is the Dirac mass at `φ`. The laws are the paper's at every bare mass and `g > 0` (`FlowDomain.Stmt`
). -/
def LiftGradient.Weak.Stmt : Prop :=
  ∀ (b Q M : ℕ) [NeZero b] [NeZero Q] (mass g : ℝ), 0 < g →
    let Ch := depthChain b Q M mass g
    ∀ (e d : ℕ) (h : e + d ≤ M + 1) (f : TorusField (Ch.extSide (e + d)) → ℂ)
      (v : TorusField (Ch.extSide (e + d)) → TorusSite (Ch.extSide (e + d)) → ℂ),
      IsWeakGrad (Ch.extLaw (e + d)) f v →
      IsWeakGrad (Ch.extLaw e) (Ch.condExpDown e d h f)
        (fun φ x => ((Ch.extEll e / Ch.extEll (e + d) : ℝ) : ℂ) *
          ∑ y, (Ch.blockSum e d h y x : ℂ) * Ch.condExpDown e d h (fun ψ => v ψ y) φ)

/-- **Text statement (e.chain)** (paper lines 3869–3870): *`∂_m E[F | φ_m] = E[𝒥_{i,m}^* ∂_i F | φ_m]`, `𝒥_{i,m} = 𝒥_i 𝒥_{i+1} ⋯ 𝒥_{m-1}`.*

Setting: the tuned torus of depth `M` of a tuned flow `T : TunedFlow D g` (`Defs/S9/TunedFlow.lean`; see
`ResponseComparison.Stmt`, same order of the constants; no constant occurs in the conclusion), and the link family `J`
(`IsLinkFamily`; it exists and is unique, `SpinLink.ExistsUnique.Stmt` with `64 + λ_M > 0` and `TransferMatrix.ExistsUnique.Stmt`). Indices as in `TransferMeanSquare.Stmt` (`e = i + 1`, `m = e + d`). `F` is any function of `φ_i`
with a square-integrable weak gradient `GF` (the standing assumption of line 3839; the uses at lines 4836 and 5264 apply it to
`W_R - W_{R'}`, which is only weakly differentiable). Conclusion: `E[F | φ_m] = condExpUp e (d + 1) F` is differentiable at every
field; it has the weak gradient `linkUp` applied to the array `GF` with one row, in `L²` of the law of `φ_m` (`IsWeakGrad`; added
for this: the marginal `L²` bound and the weak derivative that the uses at lines 4347, 4596, 5302 read, the
form-domain premise of `LiftGradient.Weak.Stmt`); and its classical gradient is that array at every field. The one-step
integrals of `condExpUp` are true integrals at every field by `ChainDomination.Stmt`, those of `linkUp` (products of a link and
the previous transfer) by `ReverseLinkDomain.Stmt`. -/
def ConditionalChainRule.Stmt : Prop :=
  TunedSetup.Eventually fun D => ∀ᶠ g in 𝓝[>] (0 : ℝ), ∀ T : TunedFlow D g, ∀ M : ℕ, 1 ≤ M →
    let Ch := depthChain D.b D.Q M (T.lam M) g
    ∀ J : Ch.LinkFamily, Ch.IsLinkFamily J →
    ∀ (e d : ℕ) (h : e + (d + 1) ≤ M + 1) (F : TorusField (Ch.extSide e) → ℂ)
      (GF : TorusField (Ch.extSide e) → TorusSite (Ch.extSide e) → ℂ), IsWeakGrad (Ch.extLaw e) F GF →
      Differentiable ℝ (Ch.condExpUp e (d + 1) h F) ∧
      IsWeakGrad (Ch.extLaw (e + (d + 1))) (Ch.condExpUp e (d + 1) h F)
        (fun ψ y => Ch.linkUp J e (d + 1) h (fun φ (_ : Unit) u => GF φ u) ψ () y) ∧
      ∀ (φ : TorusField (levelSide D.Q D.b M (e + d))) (y : TorusSite (levelSide D.Q D.b M (e + d))),
        classicalGrad (Ch.condExpUp e (d + 1) h F) φ y =
          Ch.linkUp J e (d + 1) h (fun ψ (_ : Unit) u => GF ψ u) φ () y

end Phi44
