module

public import Phi44.Defs.S12.Setup
public import Phi44.Defs.S12.Forward
public import Phi44.Defs.S9.TunedFlow
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Topology.Order.Basic

/-!
# Background statements of Section 12: existence, uniqueness and domains of the objects of the statements

The statements of Section 12 quantify over the objects with their characterizing properties (the response family, the solutions
of form equations, the links); the statements here say that the objects exist and are unique, so that no statement is vacuous
of form equations, the links); the statements here say that the objects exist and are unique, so that no statement is vacuous.
background: it follows from `TransferMatrix.ExistsUnique.Stmt` and an elementary property of the one-site
potential (`SpinLink.ExistsUnique.of_transferMatrix`, proved below).

Domains. The laws of the chain read literal formulas (`gibbsLaw`, `conditionalLaw`, `rgStep`); that they are the
paper's laws at every bare mass and `g > 0` is `FlowDomain.Stmt` (`Statements/Foundations/S8b/FlowDomain.lean`:
`HasGibbsDensity` of the spins, of the spins given `φ_0` and of every `e^{-H_m}`, `StepDomain` of every step). The conditional
expectations of Section 12 (`condExpUp`, `spinsTo`, `linkUp`, `condVarUp`) are iterated integrals at **every** field of the later
level; `ChainDomination.Stmt` says that the composed posteriors are probability measures dominated by a multiple of the law of
the earlier level, so that a conditional expectation of a function in `L¹` of the earlier law is a true integral at every field.
`ChainConsistency.Stmt` identifies them with the conditional expectations of the joint law. The integrals of the link transfers
`linkUp` (products of a link and the previous transfer) are true integrals at every field by `ReverseLinkDomain.Stmt`, and the
forward conditional expectations `condExpDown` by `ForwardDomination.Stmt`.
-/

@[expose] public section

open MeasureTheory Filter
open scoped ENNReal Topology

namespace Phi44

/-- **Background** (e.ZR, e.AR, lines 359–362, 218): on every torus, at every bare mass and `g > 0`, and for every momentum, the
wave `X` is in `L²` of the Gibbs law with `‖X‖ > 0` (so `α_R = Re⟨X, Z_R⟩/‖X‖²`, `responseCoeff`, reads a true reciprocal,
wave `X` is in `L²` of the Gibbs law with `‖X‖ > 0` (so `α_R = Re⟨X, Z_R⟩/‖X‖²`, `responseCoeff`, reads a true reciprocal),
and is unique: `𝒜_R` is unique, `Z_R` and its weak gradient are unique almost everywhere. -/
def ResponseFamily.ExistsUnique.Stmt : Prop :=
  ∀ (L : ℕ) [NeZero L] (mass g : ℝ), 0 < g → ∀ k : TorusSite L,
    MemLp (wave k) 2 (torusGibbs L mass g) ∧ 0 < sqNorm (torusGibbs L mass g) (wave k) ∧
    (∃ (A : ℝ → ℝ) (Z : ℝ → TorusField L → ℂ) (G : ℝ → TorusField L → TorusSite L → ℂ),
      IsResponseFamily (torusGibbs L mass g) (wave k) (waveCoeff k) A Z G) ∧
    ∀ (A A' : ℝ → ℝ) (Z Z' : ℝ → TorusField L → ℂ) (G G' : ℝ → TorusField L → TorusSite L → ℂ),
      IsResponseFamily (torusGibbs L mass g) (wave k) (waveCoeff k) A Z G →
      IsResponseFamily (torusGibbs L mass g) (wave k) (waveCoeff k) A' Z' G' → ∀ R : ℝ, 0 < R →
        A R = A' R ∧ Z R =ᵐ[torusGibbs L mass g] Z' R ∧
          ∀ x, (fun φ => G R φ x) =ᵐ[torusGibbs L mass g] fun φ => G' R φ x

/-- **Background** (lines 4305, 4323, 4365): the form resolvent `(-ℒ^⊥ + s)⁻¹ z` on the functions in the sector of a wave and
orthogonal to it (`sectorPerp`) exists and is unique, for every continuous energy `H` with a finite positive normaliser
(`HasGibbsDensity`), every wave `Y = wave k` in `L²` of the law, every `s > 0` and every datum `z ∈ L²`.

A wave outside `L²` is excluded: for one (one site, Cauchy law) the space of
the tests is not a subspace and no solution exists. With `Y ∈ L²` and the `L²` carrier of `sectorPerp`, the space is a closed
subspace of `L²` (the sector is closed since the law is equivalent to Lebesgue measure, which the shifts preserve; the pairing
with `Y` is continuous), and Lax–Milgram on its intersection with the form domain gives the claim; the datum need not lie in the
space (the equation then solves for its projection). -/
def FormResolvent.ExistsUnique.Stmt : Prop :=
  ∀ (N : ℕ) [NeZero N] (H : TorusField N → ℝ), Continuous H → HasGibbsDensity H →
    ∀ k : TorusSite N, MemLp (wave k) 2 (gibbsLaw H) →
    ∀ (s : ℝ), 0 < s → ∀ z : TorusField N → ℂ, MemLp z 2 (gibbsLaw H) →
      (∃ (f : TorusField N → ℂ) (G : TorusField N → TorusSite N → ℂ),
        IsFormResolvent (gibbsLaw H) (sectorPerp (gibbsLaw H) k) s z f G) ∧
      ∀ (f f' : TorusField N → ℂ) (G G' : TorusField N → TorusSite N → ℂ),
        IsFormResolvent (gibbsLaw H) (sectorPerp (gibbsLaw H) k) s z f G →
        IsFormResolvent (gibbsLaw H) (sectorPerp (gibbsLaw H) k) s z f' G' →
          f =ᵐ[gibbsLaw H] f' ∧ ∀ x, (fun φ => G φ x) =ᵐ[gibbsLaw H] fun φ => G' φ x

/-- **Lemma statement** (elementary; paper line 3863, "`𝒥_{-1}(x,x)` is `64` times the inverse of `∂_x^*∂_x + 64 + λ + 3gφ(x)²`"):
the one-site potential of the spins given `φ_0` is smooth with derivatives of polynomial growth (`HasPolyHigherDerivs` of
Section 7), and its Hessian `diag(64 + λ + 3gφ(x)²)` is at least `64 + λ` (`HessianGE`). A computation with a quartic
polynomial; it is what `TransferMatrix.ExistsUnique.Stmt` needs to give the spin link. -/
def SpinPotential.Regular.Stmt : Prop :=
  ∀ (L : ℕ) [NeZero L] (mass g : ℝ), 0 < g → ∀ φ₀ : TorusField L,
    HasPolyHigherDerivs (spinPotential L mass g φ₀) ∧ HessianGE (64 + mass) (spinPotential L mass g φ₀)

/-- **Existence and uniqueness of the spin link** (line 3863): the link `𝒥_{-1}` exists and is unique at every bare mass with
`64 + λ > 0` and every `g > 0`. At the tuned mass `λ ≥ -Cg` (line 3863, Theorem 8.15), so `64 + λ > 0` for `g` small: this is
all the paper uses (OPEN-QUESTIONS 23; the earlier text claimed every mass). Not a background: it follows from
`TransferMatrix.ExistsUnique.Stmt` (stated for `HasPolyHigherDerivs`, which contains this potential, and a
Hessian bounded below by a positive constant) and `SpinPotential.Regular.Stmt`, by `SpinLink.ExistsUnique.of_transferMatrix`. -/
def SpinLink.ExistsUnique.Stmt : Prop :=
  ∀ (L : ℕ) [NeZero L] (mass g : ℝ), 0 < g → 0 < 64 + mass →
    ∃! J : TorusField L → TorusField L → Matrix (TorusSite L) (TorusSite L) ℝ, IsSpinLink L mass g J

/-- The spin link from the transfer matrices of Section 7: at every `φ₀` the matrix `ℋ_W⁻¹(64 I)` exists and is unique, so the
family over `φ₀` exists and is unique. -/
theorem SpinLink.ExistsUnique.of_transferMatrix (hT : TransferMatrix.ExistsUnique.Stmt)
    (hW : SpinPotential.Regular.Stmt) : SpinLink.ExistsUnique.Stmt := by
  intro L _ mass g hg hm
  have h1 : ∀ φ₀ : TorusField L, ∃! J : TorusField L → Matrix (TorusSite L) (TorusSite L) ℝ,
      IsTransferMatrix (spinPotential L mass g φ₀) ((64 : ℝ) • (1 : Matrix (TorusSite L) (TorusSite L) ℝ)) J := by
    intro φ₀
    obtain ⟨hreg, hconv⟩ := hW L mass g hg φ₀
    exact (hT (TorusSite L) (TorusSite L) (spinPotential L mass g φ₀) (64 + mass) hm hreg hconv _).2
  exact ⟨fun φ₀ => (h1 φ₀).exists.choose, fun φ₀ => (h1 φ₀).exists.choose_spec,
    fun J' hJ' => funext fun φ₀ => (h1 φ₀).unique (hJ' φ₀) (h1 φ₀).exists.choose_spec⟩

/-- **Background** (lines 274–284, 396, the Markov chain `φ, φ_0, …, φ_M`): on the torus of depth `M` at every bare mass and
`g > 0`, the joint law of the fields at the extended levels `e` and `e + 1` is both the law of the level `e` followed by the forward
step (`stepForward`: `φ_0 = Bφ + ξ`, `φ_{j+1} = Tφ_j + ξ`) and the law of the level `e + 1` followed by the conditional law of the
level `e` given it (`stepLaw`). In particular the composition of `extLaw (e + 1)` with `stepLaw e` is `extLaw e`. With this,
`condExpUp` and `condExpDown` are the conditional expectations of the joint law. -/
def ChainConsistency.Stmt : Prop :=
  ∀ (b Q M : ℕ) [NeZero b] [NeZero Q] (mass g : ℝ), 0 < g → ∀ (e : ℕ) (h : e ≤ M),
    let Ch := depthChain b Q M mass g
    (Ch.extLaw e).bind (fun φ => (Ch.stepForward e h φ).map fun φ' => (φ, φ')) =
      (Ch.extLaw (e + 1)).bind (fun φ' => (Ch.stepLaw e h φ').map fun φ => (φ, φ'))

/-- **Background: the posteriors at every field** (lines 274–284, 396, 4028–4044). On the torus of depth
`M` at every bare mass and `g > 0`, for all extended levels `e < e + d + 1 ≤ M + 1` and **every** field `φ` of the later level,
the law of the field at the level `e` given `φ` (`stepLawUp`, the composition of the one-step conditional laws) is a probability
measure, and it is at most a finite multiple `K(φ)` of the law of the level `e`. So the conditional expectation given `φ` of a
function in `L¹` (`L²`) of the law of the level `e` is a true integral, at every field, and so are the one-step integrals of
`condExpUp`, `spinsTo`, `condVarUp` (functions of the earlier field alone). It says nothing on the products under the integrals
of `linkUp`; those are `ReverseLinkDomain.Stmt`.

Proof: the forward likelihoods `e^{-32⟨φ₀ - Bφ, B⁻¹(φ₀ - Bφ)⟩}` and `e^{-½|Tφ_j - φ_{j+1}|²}` are bounded by `1`, and the marginal
density of the later level is positive at every field; by Bayes the posterior density is at most the prior density divided by
that marginal density (times a constant), and the bound composes along the chain. The normalisers are finite and positive by
`FlowDomain.Stmt`. -/
def ChainDomination.Stmt : Prop :=
  ∀ (b Q M : ℕ) [NeZero b] [NeZero Q] (mass g : ℝ), 0 < g →
    let Ch := depthChain b Q M mass g
    ∀ (e d : ℕ) (h : e + (d + 1) ≤ M + 1) (φ : TorusField (Ch.extSide (e + (d + 1)))),
      IsProbabilityMeasure (Ch.stepLawUp e (d + 1) h φ) ∧
        ∃ K : ℝ≥0∞, K < ∞ ∧ Ch.stepLawUp e (d + 1) h φ ≤ K • Ch.extLaw e

/-- **Background: the forward laws at every field** (lines 274–284, 396, 3835–3846). On the torus of depth
`M` at every bare mass and `g > 0`, for all extended levels `e < e + d + 1 ≤ M + 1` and **every** field `φ` of the level `e`, the
law of the field at the later level `e + d + 1` given `φ` (`forwardLaw`, a Gaussian law `N(Aφ, S)` with `S` positive definite,
`LiftLaw.Stmt`) is a probability measure, and it is at most a finite multiple `K(φ)` of the law of the later level. So
`condExpDown e (d + 1) f φ` is a true integral at every field for `f` in `L¹` (`L²`) of the law of the later level, as the weak
lift `LiftGradient.Weak.Stmt` reads it (uses at lines 4351, 4596, 5302, 5311). The lag `0` is the Dirac mass at `φ` (no condition).

Proof: write the Gaussian density as `k_x(y) = c_S exp(-|y - Ax|²_{S⁻¹}/2)`. The density of the earlier level is
continuous and positive, at least `m_x > 0` on a closed ball `B_x` around `x`; by `ChainConsistency.Stmt` the later density is
at least `m_x ∫_{B_x} k_{x'}(y) dx'`. The logarithm of `k_{x+u}(y)/k_x(y)` is `⟨y - Ax, S⁻¹Au⟩ - |Au|²_{S⁻¹}/2`; its linear term
has mean zero over the symmetric ball, so Jensen gives `k_x(y) ≤ K(x) × (later density)(y)` uniformly in `y`. No bound uniform
in `x` is claimed. -/
def ForwardDomination.Stmt : Prop :=
  ∀ (b Q M : ℕ) [NeZero b] [NeZero Q] (mass g : ℝ), 0 < g →
    let Ch := depthChain b Q M mass g
    ∀ (e d : ℕ) (h : e + (d + 1) ≤ M + 1) (φ : TorusField (Ch.extSide e)),
      IsProbabilityMeasure (Ch.forwardLaw e (d + 1) h φ) ∧
        ∃ K : ℝ≥0∞, K < ∞ ∧ Ch.forwardLaw e (d + 1) h φ ≤ K • Ch.extLaw (e + (d + 1))

/-- **Background: the products under the link transfers** (lines 3859–3870, 3895, 4041–4044). On the tuned
torus of depth `M` of a tuned flow `T : TunedFlow D g` (setting and order of the constants of `ConditionalChainRule.Stmt`; no
constant occurs in the conclusion) with the link family `J`: for every array `Mr` with one row whose entries are in `L²` of the
law of the level `e`, for all `e < e + d + 1 ≤ M + 1`, **every** field `φ'` of the level `e + d + 1` and every site `y`, the product
`∑_u 𝒥(φ', φ)(u, y) (linkUp J e d Mr)(φ)(u)` under the last integral of `linkUp J e (d + 1) Mr φ'` is integrable for the law of the
level `e + d` given `φ'`. As `d` and `φ'` are arbitrary, every integral in the iteration `linkUp` is a true integral at every field
(the earlier reads are the same statement with a smaller `d`). One row suffices: `linkUp` acts on each row of an array
separately (`linkUp J e d Mr φ x = linkUp J e d (fun ψ _ u => Mr ψ x u) φ ()`, by induction on `d`), so an array with rows in a
finite type is covered row by row. `ChainDomination.Stmt` alone does not give it (it controls functions of the earlier field,
not their products with a link).

Proof: by induction on `d`, with the pointwise one-link bounds (`ConditionalLinkBounds.Stmt`, line 3895) and the
spin link bound `0 ≤ 𝒥_{-1} ≤ 64/(64 + λ_M)` (line 3861; `64 + λ_M > 0` for `g` small): the product is at most a constant times
`∑_u |linkUp J e d Mr φ u|`, which is in `L²` of the law of the level `e + d` (Jensen with `ChainConsistency.Stmt` at each step,
from the `L²` input), and the law given `φ'` is dominated by that law (`ChainDomination.Stmt` with lag `1`). -/
def ReverseLinkDomain.Stmt : Prop :=
  TunedSetup.Eventually fun D => ∀ᶠ g in 𝓝[>] (0 : ℝ), ∀ T : TunedFlow D g, ∀ M : ℕ, 1 ≤ M →
    let Ch := depthChain D.b D.Q M (T.lam M) g
    ∀ (J : Ch.LinkFamily), Ch.IsLinkFamily J →
    ∀ (e d : ℕ) (h : e + (d + 1) ≤ M + 1)
      (Mr : TorusField (Ch.extSide e) → TorusSite (Ch.extSide e) → ℂ),
      (∀ u, MemLp (fun ψ => Mr ψ u) 2 (Ch.extLaw e)) →
      ∀ (φ' : TorusField (Ch.extSide (e + (d + 1)))) (y : TorusSite (Ch.extSide (e + (d + 1)))),
        Integrable (fun φ => ∑ u, (J (e + d) φ' φ u y : ℂ) *
          Ch.linkUp J e d (by change e + d ≤ M + 1; omega) (fun ψ (_ : Unit) u' => Mr ψ u') φ () u)
          (Ch.stepLaw (e + d) (by change e + d ≤ M; omega) φ')

end Phi44
