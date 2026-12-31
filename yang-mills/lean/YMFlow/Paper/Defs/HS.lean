module

public import YMFlow.M1.Defs.Joint
public import YMFlow.M1.Defs.GaussPoly
public import YMFlow.M1.Defs.Common
public import YMFlow.M1.Defs.Gauge
public import YMFlow.M1.Defs.Torus

/-!
# The Helffer–Sjöstrand operator and the coarse-grained matrix

The paper, sections/02-construction.tex:103-222 (Subsection s.hs) and 01-results.tex:52-104, 120-192.

* The objects of Subsection s.hs (02:106-141) on **every finite set of links** (namespace `HS`, a finite
  type `ι` of links; 02:106, "a field is a family $U=(U_e)$ of elements of~$\SU$ indexed by a finite set of
  links, for instance by the links of a torus"; Lemma l.hs is applied to the
  free links, 09:133, 09:198): vectors, derivatives `∂_B F`, `Hess F(U)(B,B)` (02:106-108), the laws `μ`
  (`HS.IsLaw`, 02:110: a probability measure whose density with respect to Haar measure lies between two
  positive constants), vector fields, the divergence `∂*𝖷` and the exterior derivative `d𝖷` "defined
  in the sense of distributions" (02:110), the space `𝔡(μ)` and the energy (e.hsform) (02:110-115), the
  operator `H⁻¹` of the form (02:123), the weak gradient `∂F` of `F ∈ H¹` (02:131-136), the minima of
  (e.varmax) (02:131-140), (e.cgm), (e.wholeminimum), and the minimiser of (e.cgm), the link (02:178).
* The same objects on a torus, with their earlier names (`IsHSLaw`, `IsDivergence`, `IsExtDeriv`, `InFd`,
  `hsEnergy`, `hsCoupledMin`, `IsCoupledMinimiser`, `leastEnergy`, `leastEnergyIn`, `IsHSInverse`, …): each
  is the generic object at `ι = Link (Torus L)` (tests/ProbePDEFR3.lean checks the earlier bodies).
* The transition energies `τ = -log Ξ` (02:153-157) and `τ_{k,m}` (02:200), the conditional laws
  `μ_V`, `μ^{(k)}_V` (02:162, 02:202), the coarse-grained matrix `cgm_m(V)` ((e.wholeminimum) 01:72-79,
  (e.cgm) 02:164-169), its blocks, the coarse-grained coefficient `ā_m` ((e.measuremaxwell) 01:97-102),
  the transported kernel `K_m[V]` (01:168-174), the least energies `cgm_{*,m}`, `cgm^D_{m,R}` and
  `ν_{m,R}`, `ν*_m`, `𝐉_{m,R}` (01:120-124, 186-192).

Exterior derivative. A vector field `𝖷` is the one-form `B ↦ ⟨𝖷(U), B⟩`. In the frame of the vector
fields `R^e_A : U ↦ (A at e)·U` (the generators of `t ↦ e^{t(A at e)}U`), whose brackets are
`[R^e_A, R^f_B] = -δ_{ef} R^e_{[A,B]}`, the exterior derivative is
`d𝖷(R^e_A, R^f_B) = ∂_{A_e}⟨𝖷_f, B⟩ - ∂_{B_f}⟨𝖷_e, A⟩ + δ_{ef}⟨𝖷_e, [A,B]⟩`. In the sense of
distributions with respect to Haar measure (each `∂_{A_e}` is antisymmetric for Haar measure) this is
`IsExtDeriv`. Its components are taken in the orthonormal basis `lieBasis` of the Lie algebra, and
`|d𝖷|² = Σ_{a<b} d𝖷(a,b)²` is `twoNormSq`. The weak gradient (`HS.IsWeakGrad`) is defined in the same way.

Domains. The definitions are total. They are the paper's objects for a law `μ` with `IsHSLaw μ` (the
standing assumption of 02:110), which `IsHSInverse` contains and which every statement reading the
other objects asserts (Paper/Defs/Main.lean, `ObservedUpTo`).

Minima. `hsEnergy` is an infimum over the witnesses of the divergence and of the exterior derivative,
which are unique almost everywhere under `IsHSLaw μ`; it is `⊤` off `𝔡(μ)`. The least energies are
infima in `ℝ≥0∞`, exact in all cases; their constraint is the weak form `E[F ∂*𝖷] = 1` (because
the classical gradient of an `H¹` function depends on its version, and changing `F` on
a null set made the least energy `⊤`). They are the paper's minima when these are attained (Lemma l.hs:
the paper's minimum is for `F ∈ H¹` with `var F > 0` (02:135); the value `1/var F` of the least energy on
`F ∈ L²(μ)`, attained, is its extension, which the weak form makes possible). The coupled minimum of
(e.cgm) is a real `sInf`; it is the paper's minimum when `IsHSLaw μ` and `f ∈ L²(μ)` (then the set is
bounded below by `-var f` and the minimum is attained, Lemma l.hs 02:129-141); every statement which
reads `cgm` or `ā` asserts `Flow.TransRegular`, which gives this for the laws `μ^{(0)}_V`.
-/

@[expose] public section

noncomputable section

open MeasureTheory
open scoped ENNReal

namespace YMFlow

variable {N : ℕ} {L : ℕ+}

/-- `⟪X, [A, B]⟫ = -N⁻¹ Re tr(X (AB - BA))`, the inner product of the Lie algebra (01:52) with the
commutator. -/
def lieBracketPair (X A B : Lie N) : ℝ :=
  -((X.mat * (A.mat * B.mat - B.mat * A.mat)).trace).re / N

/-! ## The objects of Subsection s.hs on a finite set of links -/

namespace HS

/-- The product of the Haar probability measures over a finite set `ι` of links (02:110, "the product of
the Haar measures"); Core `haarField L` for the links of a torus. -/
def haar (ι : Type) [Fintype ι] (N : ℕ) : Measure (ι → SU N) :=
  Measure.pi fun _ => haarSU N

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- `e^{𝖷}U`, the field with the links `e^{𝖷_e}U_e` (02:106); Core `expMul` on a lattice. -/
def expMul (A : ι → Lie N) (U : ι → SU N) : ι → SU N := fun e => expSU (A e) * U e

/-- `∂_B F(U)`, the derivative of `t ↦ F(e^{tB}U)` at `t = 0` (02:106, "$\partial_{\mathsf X}F(U)$ is the
derivative of $F(e^{t\mathsf X}U)$ at $t=0$"). Mathlib's `deriv` is `0` where the function is not
differentiable; this is the paper's derivative where `t ↦ F(e^{tB}U)` is differentiable at `0`, which
every statement reading it asserts (smooth test functions in `IsExtDeriv`, `IsWeakGrad`;
`Flow.TransRegular` for the transition energies). -/
def vDeriv (F : (ι → SU N) → ℝ) (U : ι → SU N) (B : ι → Lie N) : ℝ :=
  deriv (fun t : ℝ => F (expMul (t • B) U)) 0

/-- `Hess F(U)(B,B)`, the second derivative of `t ↦ F(e^{tB}U)` at `t = 0` (02:108, "the Hessian
$\Hess F(U)(B,B)$ is the second derivative of $F(e^{tB}U)$ at $t=0$"). The paper's object where
`t ↦ F(e^{tB}U)` is twice differentiable near `0` (`C²` in `Flow.TransRegular`; Wilson's energy is
smooth). -/
def vHess (F : (ι → SU N) → ℝ) (U : ι → SU N) (B : ι → Lie N) : ℝ :=
  iteratedDeriv 2 (fun t : ℝ => F (expMul (t • B) U)) 0

/-- `‖B‖² = Σ_e |B_e|²` (02:106). -/
def vNormSq (B : ι → Lie N) : ℝ := ∑ e, ‖B e‖ ^ 2

/-- The classical gradient `∂F(U)` (02:106, "The gradient $\partial F(U)$ is the vector with
$\ip{\partial F(U)}{\mathsf X}=\partial_{\mathsf X}F(U)$"), link by link: the vector of the derivative
at `0` of `X ↦ F(e^{X at e}U)` (M1 `lieGrad` on a lattice). The paper's gradient where `F` is
differentiable; for `F ∈ H¹` the gradient is the weak one (`IsWeakGrad`). -/
def grad (F : (ι → SU N) → ℝ) (U : ι → SU N) (e : ι) : Lie N :=
  (InnerProductSpace.toDual ℝ (Lie N)).symm (fderiv ℝ (fun X : Lie N => F (expMul (Pi.single e X) U)) 0)

/-- `⟨∂F(U), 𝖷⟩ = Σ_e ⟪∂_eF(U), 𝖷_e⟫` (02:106), with the classical gradient `grad`. -/
def gradPair (F : (ι → SU N) → ℝ) (U : ι → SU N) (X : ι → Lie N) : ℝ :=
  ∑ e, inner ℝ (grad F U e) (X e)

/-- A smooth function of the field (02:110, "for all smooth~$F$"): `a ↦ F(e^{a}U)` is `C^∞` near `a = 0`
at every field `U` (as the Core's `IsCk ⊤ F univ` on a lattice; tests/ProbePDEFR3.lean). -/
def IsSmooth (F : (ι → SU N) → ℝ) : Prop :=
  ∀ U, ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun a : ι → Lie N => F (expMul a U)) 0

/-- The pairs of a link and an element of the fixed orthonormal basis of the Lie algebra. -/
abbrev VecIdx (ι : Type) (N : ℕ) : Type := ι × LieIdx N

/-- The vector `u_a` at the link `e`, for `(e, a)`. -/
def basisAt (a : VecIdx ι N) : ι → Lie N := Pi.single a.1 (lieBasis N a.2)

/-- A two-form, by its components on pairs of basis vectors at links. -/
abbrev TwoForm (ι : Type) (N : ℕ) : Type := VecIdx ι N → VecIdx ι N → ℝ

/-- `|G|² = Σ_{a<b} G(a,b)² = ½ Σ_{a,b} G(a,b)²` for an antisymmetric `G`. -/
def twoNormSq (G : TwoForm ι N) : ℝ := (1 / 2) * ∑ a, ∑ b, G a b ^ 2

/-- The pointwise inner product `½ Σ_{a,b} G(a,b) G'(a,b)` of two-forms. -/
def twoInner (G G' : TwoForm ι N) : ℝ := (1 / 2) * ∑ a, ∑ b, G a b * G' a b

section Laws

variable (μ : Measure (ι → SU N))

/-- `μ` is a law of the subsection s.hs (02:110, "Let $\mu$ be a probability measure on the fields
whose density~$w$ with respect to the product of the Haar measures satisfies $a\le w\le A$ for two
numbers $A\ge a>0$"; 01:56): a probability measure with a measurable density `w` with respect to
`haar ι N` and `a ≤ w ≤ A` everywhere (a density bounded almost everywhere has such a version). -/
def IsLaw : Prop :=
  IsProbabilityMeasure μ ∧ ∃ (w : (ι → SU N) → ℝ) (a A : ℝ), 0 < a ∧ Measurable w ∧
    (∀ U, a ≤ w U ∧ w U ≤ A) ∧ μ = (haar ι N).withDensity (fun U => ENNReal.ofReal (w U))

/-- `g` is the divergence `∂*𝖷` of the vector field `𝖷` (02:110, "A \emph{vector field} is a measurable
map~$\mathsf X$ from fields to vectors with $\E\|\mathsf X\|^2<\infty$. Its \emph{divergence} is the
function $\partial^*\mathsf X\in L^2(\mu)$ with $\E\ip{\partial F}{\mathsf X}=\E[F\,\partial^*\mathsf X]$
for all smooth~$F$, if there is such a function"): `𝖷 ∈ L²(μ)` (so that the left side is an integral of
an integrable function), `g ∈ L²(μ)`, and the identity. -/
def IsDivergence (X : (ι → SU N) → (ι → Lie N)) (g : (ι → SU N) → ℝ) : Prop :=
  MemLp X 2 μ ∧ MemLp g 2 μ ∧ ∀ F : (ι → SU N) → ℝ, IsSmooth F →
    ∫ U, gradPair F U (X U) ∂μ = ∫ U, F U * g U ∂μ

/-- `G` is the exterior derivative `d𝖷` in the sense of distributions (02:110), with respect to Haar
measure, in the frame `R^e_A` (module doc): `𝖷` and the components of `G` are Haar integrable (so that
both sides are integrals of integrable functions), and for every smooth `φ` and all `a = (e, A)`,
`b = (f, B)` of basis vectors at links,
`∫ G(a,b) φ = ∫ (-⟨𝖷_f,B⟩ ∂_{A_e}φ + ⟨𝖷_e,A⟩ ∂_{B_f}φ + δ_{ef}⟨𝖷_e,[A,B]⟩ φ)`. The right side is
antisymmetric in `a`, `b`, so `G` is an alternating two-form almost everywhere. -/
def IsExtDeriv (X : (ι → SU N) → (ι → Lie N)) (G : (ι → SU N) → TwoForm ι N) : Prop :=
  Integrable X (haar ι N) ∧ (∀ a b, Integrable (fun U => G U a b) (haar ι N)) ∧
  ∀ φ : (ι → SU N) → ℝ, IsSmooth φ → ∀ a b : VecIdx ι N,
    ∫ U, G U a b * φ U ∂(haar ι N) =
      ∫ U, (-(inner ℝ (X U b.1) (lieBasis N b.2)) * vDeriv φ U (basisAt a)
        + inner ℝ (X U a.1) (lieBasis N a.2) * vDeriv φ U (basisAt b)
        + (if a.1 = b.1 then lieBracketPair (X U a.1) (lieBasis N a.2) (lieBasis N b.2) else 0) *
          φ U) ∂(haar ι N)

/-- `𝖸` is the weak gradient `∂F` of `F` (02:106 and 02:131-136, "If $F\in H^1$, then … $\mathsf
X_F=\cH^{-1}\partial F$"; the classical gradient of an `H¹` function depends
on its version), in the sense of distributions with respect to Haar measure, in the frame `R^e_A` (module
doc; `∂_{A_e}` is antisymmetric for Haar measure, so `∫ ∂_{A_e}F φ = -∫ F ∂_{A_e}φ` for smooth `F`): `F`
and `𝖸` are Haar integrable, and for every smooth `φ` and every basis vector `a = (e, A)` at a link
`∫ ⟨𝖸_e, A⟩ φ = -∫ F ∂_{A_e}φ`. It is unique almost everywhere and does not change when `F` is changed on a
null set. `F ∈ H¹(μ)` (02:135) is `F ∈ L²(μ)` with a weak gradient `𝖸 ∈ L²(μ)`; then
`E⟨𝖸, 𝖷⟩ = E[F ∂*𝖷]` for `𝖷 ∈ 𝔡(μ)` under `IsLaw μ` (smooth functions are dense in `H¹`). For smooth `F`
the classical gradient `grad F` is a weak gradient. -/
def IsWeakGrad (F : (ι → SU N) → ℝ) (Y : (ι → SU N) → (ι → Lie N)) : Prop :=
  Integrable F (haar ι N) ∧ Integrable Y (haar ι N) ∧
  ∀ φ : (ι → SU N) → ℝ, IsSmooth φ → ∀ a : VecIdx ι N,
    ∫ U, inner ℝ (Y U a.1) (lieBasis N a.2) * φ U ∂(haar ι N) =
      -∫ U, F U * vDeriv φ U (basisAt a) ∂(haar ι N)

/-- `𝖷 ∈ 𝔡(μ)` (02:110): a vector field ("a measurable map~$\mathsf X$ from fields to vectors with
$\E\|\mathsf X\|^2<\infty$") whose divergence exists and whose exterior derivative is square
integrable. The paper's space under `IsLaw μ`. -/
def InFd (X : (ι → SU N) → (ι → Lie N)) : Prop :=
  Measurable X ∧ MemLp X 2 μ ∧ (∃ g, IsDivergence μ X g) ∧ ∃ G, IsExtDeriv X G ∧ MemLp G 2 μ

/-- The energy `⟨𝖷, H𝖷⟩ = E[|∂*𝖷|² + |d𝖷|²]` (e.hsform) (02:111-115) of `𝖷 ∈ 𝔡(μ)`, as an infimum
over the square integrable witnesses (module doc); `⊤` if `𝖷 ∉ 𝔡(μ)`. -/
def energy (X : (ι → SU N) → (ι → Lie N)) : ℝ≥0∞ :=
  ⨅ (g : (ι → SU N) → ℝ) (G : (ι → SU N) → TwoForm ι N)
    (_ : InFd μ X ∧ IsDivergence μ X g ∧ IsExtDeriv X G ∧ MemLp G 2 μ),
    ∫⁻ U, ENNReal.ofReal (g U ^ 2 + twoNormSq (G U)) ∂μ

/-- The values `⟨𝖷, H𝖷⟩ + 2 E[f ∂*𝖷]` of the vector fields `𝖷 ∈ 𝔡(μ)` (with square integrable
witnesses `g = ∂*𝖷`, `G = d𝖷`), the set minimised in (e.cgm) (02:167). -/
def coupledValues (f : (ι → SU N) → ℝ) : Set ℝ :=
  {r : ℝ | ∃ (X : (ι → SU N) → (ι → Lie N)) (g : (ι → SU N) → ℝ) (G : (ι → SU N) → TwoForm ι N),
    InFd μ X ∧ IsDivergence μ X g ∧ IsExtDeriv X G ∧ MemLp G 2 μ ∧
    r = ∫ U, (g U ^ 2 + twoNormSq (G U)) ∂μ + 2 * ∫ U, f U * g U ∂μ}

/-- `min_{𝖷 ∈ 𝔡(μ)} {⟨𝖷, H𝖷⟩ + 2 E[f ∂*𝖷]}`, the minimum in (e.varmax) with the sign reversed (02:133),
(e.cgm) (02:167) and (e.wholeminimum) (01:77) with `f = ∂_Bτ`. A real `sInf`: the paper's minimum
`-var f` when `IsLaw μ` and `f ∈ L²(μ)` (module doc; Lemma l.hs). -/
def coupledMin (f : (ι → SU N) → ℝ) : ℝ := sInf (coupledValues μ f)

/-- `𝖷` attains the minimum of (e.cgm) for the function `f` (02:178, "The minimum in~\eqref{e.cgm} is
attained at exactly one vector field~$\cJ_VB$, the \emph{link}", for `μ = μ_V`, `f = ∂_Bτ`; the
maximiser `𝖷_{-f}` of (e.varmax)), in the setting of the minimum: `μ` is a law of the subsection (`IsLaw`)
and `f ∈ L²(μ)` (Lemma l.hs, 02:131, "Let $f\in L^2(\mu)$"; without them the zero measure
made every `𝖷 = 0` a minimiser, tests/ReauditCoupledZero.lean); `𝖷 ∈ 𝔡(μ)` and its value is the least
element of `coupledValues`. Existence and uniqueness almost everywhere are statements of the paper
(p.exactstep, l.hs), not part of this property. -/
def IsCoupledMinimiser (f : (ι → SU N) → ℝ) (X : (ι → SU N) → (ι → Lie N)) : Prop :=
  IsLaw μ ∧ MemLp f 2 μ ∧
  ∃ (g : (ι → SU N) → ℝ) (G : (ι → SU N) → TwoForm ι N),
    InFd μ X ∧ IsDivergence μ X g ∧ IsExtDeriv X G ∧ MemLp G 2 μ ∧
    IsLeast (coupledValues μ f) (∫ U, (g U ^ 2 + twoNormSq (G U)) ∂μ + 2 * ∫ U, f U * g U ∂μ)

/-- `E_μ[∂_𝖷 F] = E_μ⟨∂F, 𝖷⟩` (01:56, 01:68) with the classical gradient: the paper's for smooth `F` (the
observables of Theorem F, Paper/Defs/Main.lean). For `F ∈ H¹` the least energies use the weak form
`E[F ∂*𝖷]` instead (`leastEnergy`); for smooth `F` and `𝖷 ∈ 𝔡(μ)` the two agree by the definition of the
divergence (tests/ProbePDEFR3.lean). -/
def meanGradPair (F : (ι → SU N) → ℝ) (X : (ι → SU N) → (ι → Lie N)) : ℝ :=
  ∫ U, gradPair F U (X U) ∂μ

/-- The least energy `min {⟨𝖷,H𝖷⟩ : 𝖷 ∈ 𝔡(μ), E_μ⟨∂F, 𝖷⟩ = 1}` (Lemma l.hs 02:136-140; 01:66-69,
01:120-124 for `F = ρ(U(p))`), in the weak form: the constraint is
`E_μ[F ∂*𝖷] = 1` for a divergence `∂*𝖷` of `𝖷`, which is `E_μ⟨∂F, 𝖷⟩` for `F ∈ H¹(μ)` (`IsWeakGrad`) and
reads no derivative of `F`, so `F` and a version of it which differs on a null set have the same least
energy (tests/ProbePDEFR3.lean). An infimum in `ℝ≥0∞` (`⊤` if no vector field satisfies the constraint).
The paper's minimum is for `F ∈ H¹(μ)` with `var_μ F > 0` (Lemma l.hs, 02:135); the value `1/var_μ F` on
energy. An infimum in `ℝ≥0∞` (`⊤` if no vector field satisfies the constraint).
`1/var_μ F`, finite, positive and attained at `𝖷_F/var F` (by (e.varmax) for the multiples of `𝖷`). -/
def leastEnergy (F : (ι → SU N) → ℝ) : ℝ≥0∞ :=
  ⨅ (X : (ι → SU N) → (ι → Lie N))
    (_ : InFd μ X ∧ ∃ g, IsDivergence μ X g ∧ ∫ U, F U * g U ∂μ = 1), energy μ X

/-- The least energy among the `𝖷 ∈ 𝔡(μ)` with `E_μ⟨∂F, 𝖷⟩ = 1` (in the weak form of `leastEnergy`) which
vanish outside the set `S` of links and depend only on the links of `S` (01:186, "which vanish outside
the internal links of $[-R,R]^4$ ... and depend only on these links"; 13:117), an infimum in `ℝ≥0∞`; the
paper's minimum under the conditions of `leastEnergy` when it is attained. -/
def leastEnergyIn (F : (ι → SU N) → ℝ) (S : Set ι) : ℝ≥0∞ :=
  ⨅ (X : (ι → SU N) → (ι → Lie N))
    (_ : InFd μ X ∧ (∀ U e, e ∉ S → X U e = 0) ∧
      (∀ U U' : ι → SU N, (∀ e ∈ S, U e = U' e) → X U = X U') ∧
      ∃ g, IsDivergence μ X g ∧ ∫ U, F U * g U ∂μ = 1),
    energy μ X

/-- `𝖷 = H⁻¹𝖸` for the self-adjoint operator `H` of the closed form (e.hsform) (02:123): `μ` is a law of
the subsection (`IsLaw`, under which `H` is defined and the form is coercive, 02:119-121), `𝖸` is
square integrable, `𝖷 ∈ 𝔡(μ)`, and for every `𝖹 ∈ 𝔡(μ)` the bilinear form
`E[∂*𝖷 ∂*𝖹 + ⟨d𝖷, d𝖹⟩]` equals `E⟨𝖸, 𝖹⟩`, for all witnesses of the divergences and of the exterior
`F ∈ L²(μ)` is its extension (weak form): when `IsLaw μ`, `F ∈ L²(μ)` and `var_μ F > 0` it is
`𝖷` is unique almost everywhere (the form is coercive). For `F ∈ H¹` the solution `𝖷_F = H⁻¹∂F` of l.hs
is `IsInverse μ 𝖸 𝖷` for a weak gradient `𝖸` of `F` (`IsWeakGrad`). -/
def IsInverse (Y X : (ι → SU N) → (ι → Lie N)) : Prop :=
  IsLaw μ ∧ MemLp Y 2 μ ∧ InFd μ X ∧ ∀ Z : (ι → SU N) → (ι → Lie N), InFd μ Z →
    ∀ gX GX gZ GZ, IsDivergence μ X gX → IsExtDeriv X GX → MemLp GX 2 μ →
      IsDivergence μ Z gZ → IsExtDeriv Z GZ → MemLp GZ 2 μ →
      ∫ U, (gX U * gZ U + twoInner (GX U) (GZ U)) ∂μ = ∫ U, ∑ e, inner ℝ (Y U e) (Z U e) ∂μ

end Laws

end HS

/-! ## The objects of Subsection s.hs on a torus (instances of `HS` at the links of the torus) -/

/-- `∂_B F(U)` on a torus (02:106): `HS.vDeriv` at the links of the torus. -/
def vDeriv (F : Field (Torus L) (SU N) → ℝ) (U : Field (Torus L) (SU N)) (B : Field (Torus L) (Lie N)) :
    ℝ :=
  HS.vDeriv F U B

/-- `Hess F(U)(B,B)` on a torus (02:108): `HS.vHess` at the links of the torus. -/
def vHess (F : Field (Torus L) (SU N) → ℝ) (U : Field (Torus L) (SU N)) (B : Field (Torus L) (Lie N)) :
    ℝ :=
  HS.vHess F U B

/-- `‖B‖² = Σ_e |B_e|²` (02:106) on a torus: `HS.vNormSq`. -/
def vNormSq (B : Field (Torus L) (Lie N)) : ℝ := HS.vNormSq B

/-- `⟨∂F(U), 𝖷⟩ = Σ_e ⟪∂_eF(U), 𝖷_e⟫` on a torus: `HS.gradPair` (its gradient is M1 `lieGrad`). -/
def gradPair (F : Field (Torus L) (SU N) → ℝ) (U : Field (Torus L) (SU N))
    (X : Field (Torus L) (Lie N)) : ℝ :=
  HS.gradPair F U X

/-- A smooth function of the field on a torus (02:110, "for all smooth~$F$"): the Core's `IsCk ⊤` on all
links. It is `HS.IsSmooth` at the links of the torus (tests/ProbePDEFR3.lean). -/
def IsSmoothT (F : Field (Torus L) (SU N) → ℝ) : Prop :=
  IsCk ((⊤ : ℕ∞) : WithTop ℕ∞) F Finset.univ

/-- The pairs of a link of the torus and an element of the fixed orthonormal basis of the Lie algebra. -/
abbrev LinkIdx (L : ℕ+) (N : ℕ) : Type := HS.VecIdx (Link (Torus L)) N

/-- The vector `u_a` at the link `e` of the torus, for `(e, a)`: `HS.basisAt`. -/
def basisAt (a : LinkIdx L N) : Field (Torus L) (Lie N) := HS.basisAt a

/-- A two-form on a torus, by its components on pairs of basis vectors at links. -/
abbrev TwoForm (L : ℕ+) (N : ℕ) : Type := HS.TwoForm (Link (Torus L)) N

/-- `|G|²` of a two-form on a torus: `HS.twoNormSq`. -/
def twoNormSq (G : TwoForm L N) : ℝ := HS.twoNormSq G

/-- The pointwise inner product of two-forms on a torus: `HS.twoInner`. -/
def twoInner (G G' : TwoForm L N) : ℝ := HS.twoInner G G'

section HSDefs

variable (μ : Measure (Field (Torus L) (SU N)))

/-- `μ` is a law of the subsection s.hs on a torus (02:110; 01:56): `HS.IsLaw`, with Haar measure
`HS.haar (Link (Torus L)) N = haarField L`. -/
def IsHSLaw : Prop := HS.IsLaw μ

/-- `g = ∂*𝖷` on a torus (02:110): `HS.IsDivergence`. -/
def IsDivergence (X : Field (Torus L) (SU N) → Field (Torus L) (Lie N))
    (g : Field (Torus L) (SU N) → ℝ) : Prop :=
  HS.IsDivergence μ X g

/-- `G = d𝖷` on a torus, in the sense of distributions with respect to `haarField L` (02:110):
`HS.IsExtDeriv`. -/
def IsExtDeriv (X : Field (Torus L) (SU N) → Field (Torus L) (Lie N))
    (G : Field (Torus L) (SU N) → TwoForm L N) : Prop :=
  HS.IsExtDeriv X G

/-- `𝖷 ∈ 𝔡(μ)` on a torus (02:110): `HS.InFd`. -/
def InFd (X : Field (Torus L) (SU N) → Field (Torus L) (Lie N)) : Prop := HS.InFd μ X

/-- The energy `⟨𝖷, H𝖷⟩` (e.hsform) on a torus: `HS.energy`. -/
def hsEnergy (X : Field (Torus L) (SU N) → Field (Torus L) (Lie N)) : ℝ≥0∞ := HS.energy μ X

/-- The set minimised in (e.cgm) (02:167) on a torus: `HS.coupledValues`. -/
def coupledValues (f : Field (Torus L) (SU N) → ℝ) : Set ℝ := HS.coupledValues μ f

/-- The minimum in (e.cgm) (02:167) and (e.wholeminimum) (01:77) on a torus: `HS.coupledMin`. -/
def hsCoupledMin (f : Field (Torus L) (SU N) → ℝ) : ℝ := HS.coupledMin μ f

/-- `𝖷` attains the minimum of (e.cgm) on a torus (02:178): `HS.IsCoupledMinimiser` (which contains
`IsHSLaw μ` and `f ∈ L²(μ)`). -/
def IsCoupledMinimiser (f : Field (Torus L) (SU N) → ℝ)
    (X : Field (Torus L) (SU N) → Field (Torus L) (Lie N)) : Prop :=
  HS.IsCoupledMinimiser μ f X

/-- `E_μ⟨∂F, 𝖷⟩` on a torus with the classical gradient (01:56, 01:68): `HS.meanGradPair`; the paper's
for smooth `F`. -/
def meanGradPair (F : Field (Torus L) (SU N) → ℝ)
    (X : Field (Torus L) (SU N) → Field (Torus L) (Lie N)) : ℝ :=
  HS.meanGradPair μ F X

/-- The least energy (Lemma l.hs 02:136-140; 01:66-69, 01:120-124) on a torus: `HS.leastEnergy`, with
derivatives which are square integrable (as in `energy`). Under these hypotheses -/
def leastEnergy (F : Field (Torus L) (SU N) → ℝ) : ℝ≥0∞ := HS.leastEnergy μ F

/-- The least energy among the vector fields of the set `S` of links of the torus (01:186; 13:117):
the weak constraint `E_μ[F ∂*𝖷] = 1`. -/
def leastEnergyIn (F : Field (Torus L) (SU N) → ℝ) (S : Set (Link (Torus L))) : ℝ≥0∞ :=
  HS.leastEnergyIn μ F S

/-- `𝖷 = H⁻¹𝖸` on a torus (02:123): `HS.IsInverse` (which contains `IsHSLaw μ`). -/
def IsHSInverse (Y X : Field (Torus L) (SU N) → Field (Torus L) (Lie N)) : Prop := HS.IsInverse μ Y X

end HSDefs


/-! ## Quadratic forms on vectors: blocks, matrices, restriction, operator norm -/

/-- The bilinear form of a quadratic form `Q` on vectors, `(Q(B+C) - Q(B) - Q(C))/2` (polarisation; the
paper's bilinear form when `Q` is a quadratic form, as `cgm_m(V)` is). -/
def bilinOf (Q : Field (Torus L) (Lie N) → ℝ) (B C : Field (Torus L) (Lie N)) : ℝ :=
  (Q (B + C) - Q B - Q C) / 2

/-- The number `Q(e,f)` of a quadratic form whose block at `(e,f)` is a multiple of the identity of the
Lie algebra (01:97, "the block of $\cgm_m(1)$ at $(e,f)$ is a multiple $\cgm_m(1)(e,f)$ of the
identity"): the trace of the block divided by the dimension `N² - 1 > 0` (`N ≥ 2`). It is that multiple
whenever the block is one, which the paper proves for `cgm_m(1)` (01:97). -/
def blockScalar (Q : Field (Torus L) (Lie N) → ℝ) (e f : Link (Torus L)) : ℝ :=
  (Fintype.card (LieIdx N) : ℝ)⁻¹ *
    ∑ a, bilinOf Q (atLink e (lieBasis N a)) (atLink f (lieBasis N a))

/-- The matrix of a quadratic form in the basis vectors at links. -/
def formMat (Q : Field (Torus L) (Lie N) → ℝ) : Matrix (LinkIdx L N) (LinkIdx L N) ℝ :=
  fun a b => bilinOf Q (basisAt a) (basisAt b)

/-- The operator norm in `ℓ²` (01:174, "$\|\cdot\|$ for the operator norm in~$\ell^2$"). -/
def matOpNorm {ι : Type} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℝ) : ℝ :=
  ‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) M‖

open Classical in
/-- `[M]_Y`: the restriction of a matrix to the links with both endpoints in the set `Y` of points
(01:174, "we write $[\,\cdot\,]_Y$ for the restriction of a matrix to the links with both endpoints
in~$Y$"), by zeros elsewhere. It is `restrictLinks (internalLinks Y)`, the form used by `TypicalAt`. -/
def restrictTo (Y : Set (Pt (Torus L))) (M : Matrix (LinkIdx L N) (LinkIdx L N) ℝ) :
    Matrix (LinkIdx L N) (LinkIdx L N) ℝ :=
  fun a b => if (a.1.1 ∈ Y ∧ a.1.tgt ∈ Y) ∧ (b.1.1 ∈ Y ∧ b.1.tgt ∈ Y) then M a b else 0

/-- The cube of side `s` with lower corner `a` in the torus: the points `x` with `x_i - a_i ∈
{0, …, s}` for every `i` (01:178, "every fixed cube~$Y$ of side at most …"). The side counts links, as
in 13:109 ("a cube of side two"), so the cube has `s + 1` points in each direction. For
`s = L - 1` it contains every point of the torus. Its links in `[·]_Y` (01:174) are its internal links
(13:6, "The \emph{internal links} of a cube are the links with both endpoints in it"),
`internalLinks (torusCube a s)`; for `s = L - 1` these are all links of the torus.
-/
def torusCube (a : Pt (Torus L)) (s : ℕ) : Set (Pt (Torus L)) :=
  {x | ∀ i, ((x i - a i : Torus L).val) ≤ s}

open Classical in
/-- The restriction of a matrix to a set `S` of links, by zeros elsewhere: `[M]_Y` of 01:174 for
`S = internalLinks Y`. -/
def restrictLinks (S : Set (Link (Torus L))) (M : Matrix (LinkIdx L N) (LinkIdx L N) ℝ) :
    Matrix (LinkIdx L N) (LinkIdx L N) ℝ :=
  fun a b => if a.1 ∈ S ∧ b.1 ∈ S then M a b else 0

/-- The cube `[-R, R]⁴` around the origin of the torus (01:186), for `2R + 1 < L` (then it does not
wrap around the torus). -/
def centredCubeT (R : ℕ) : Set (Pt (Torus L)) := {x | ∀ i, CoordAbs.cabs (x i) ≤ R}

/-- The internal links of a set `Y` of points, those with both endpoints in `Y` (01:186; 13:6). -/
def internalLinks (Y : Set (Pt (Torus L))) : Set (Link (Torus L)) := {e | e.1 ∈ Y ∧ e.tgt ∈ Y}

/-- The plaquette at the origin in the plane of `e_1` and `e_2` (01:120). -/
def plaq0 (L : ℕ+) : Plaq (Torus L) := (0, plane12)

/-- `F(U) = ρ(U(p))` for the plaquette `p` at the origin in the plane of `e_1`, `e_2` (01:120). -/
def plaqRho (U : Field (Torus L) (SU N)) : ℝ := rho (hol U (plaq0 L))

/-- `V[x,y]`, the ordered product of `V` along a fixed shortest path of links from `x` to `y` along the
coordinate directions, with the reverse path from `y` to `x` (01:170, "For two points $x$ and~$y$ we fix
a shortest path of links from $x$ to~$y$ along the coordinate directions, and we use the reverse path
from $y$ to~$x$"). The fixed choice: if `x ≤ y` in the lexicographic order of the coordinates
`(x_1.val, …, x_4.val)`, the path from `x` which changes the coordinates `x_1, …, x_4` in this order,
each by its representative of least absolute value (M1 `pathProd`); otherwise the reverse of the fixed
path from `y` to `x`, whose ordered product (with the inverse for a link traversed backwards) is the
inverse of the product along the path from `y`. Hence `V[y,x] = V[x,y]⁻¹` for `x ≠ y`
and `V[x,x] = 1`. -/
def transportProd (V : Field (Torus L) (SU N)) (x y : Pt (Torus L)) : SU N :=
  open Classical in
  if toLex (fun i => (x i).val) ≤ toLex (fun i => (y i).val) then
    pathProd V x (fun i => ZMod.valMinAbs (y i - x i))
  else (pathProd V y (fun i => ZMod.valMinAbs (x i - y i)))⁻¹

/-- The matrix of `K[V](e,f) = K^Λ(e,f) Ad_{V[x,y]}` (01:170-174) for a scalar kernel `K` on `ℤ⁴`,
summed over the periodic images (M1 `perKern`), in the basis vectors at links: the entry at
`((e,a),(f,b))` is `K^Λ(e,f) ⟪u_a, Ad_{V[x,y]} u_b⟫`, `x`, `y` the initial points of `e`, `f`. The
paper's matrix when the rows of `K` are summable and `K` is invariant under the translations of the
period (then `perKern` is the periodic kernel); both hold for `K_m` (Lemma l.km), and statements reading
`Flow.Ktransported` assert them (`Construction.KmDomain`, Paper/Defs/Coupling.lean). -/
def transportedKern (K : Link ℤ → Link ℤ → ℝ) (V : Field (Torus L) (SU N)) :
    Matrix (LinkIdx L N) (LinkIdx L N) ℝ :=
  fun a b => perKern L L K a.1 b.1 *
    inner ℝ (lieBasis N a.2) (adSU (transportProd V a.1.1 b.1.1) (lieBasis N b.2))

/-! ## Transition energies, conditional laws and the coarse-grained matrix of the flow -/

/-- The normaliser `z(γ) = ∫ exp(-γρ) dHaar` of the law of one noise variable (02:14, the Core's
`noiseLaw`); positive and finite, since `0 ≤ ρ ≤ 2`. -/
def noiseNorm (N : ℕ) (γ : ℝ) : ℝ := ∫ V, Real.exp (-γ * rho V) ∂(haarSU N)

namespace Flow

variable {ε : ℝ} {K : Construction N ε} (F : Flow K)

theorem def_of_le {k m : ℕ} (hm : F.Def m) (h : k ≤ m) : F.Def k :=
  ⟨le_trans h hm.1, fun i hi => hm.2 i (lt_of_lt_of_le hi h)⟩

/-- The transition energy `τ(U,V) = -log Ξ(U,V)` of the step from `U_m` (02:153-157, "$\tre\coloneqq
-\log\Xi$"), with the M1 `Flow.Xi`; `Ξ ≥ exp(-8β_m|Λ_{m+1}|) > 0` (02:162), so the logarithm is the
paper's. -/
def tauStep (m : ℕ) (hm1 : F.Def (m + 1)) (U : F.Fine m) (V : F.Coarse m) : ℝ :=
  -Real.log (F.Xi m hm1 U V)

/-- The transition density of `U_{m+1}` given `U_m = U`, with respect to the product of the Haar
measures: `Ξ(U,V) / z(β_m)^{|links|}` (02:157, "the transition density ... is $\Xi(U,\cdot\,)$ up to a
constant factor"; the factor is that of the noise law). -/
def transStep (m : ℕ) (hm1 : F.Def (m + 1)) (U : F.Fine m) (V : F.Coarse m) : ℝ :=
  F.Xi m hm1 U V / noiseNorm N (F.βs m) ^ Fintype.card (Link (Torus (F.side (m + 1))))

/-- The transition density `p_{k,m}(U,V)` of `U_m` given `U_k = U`, `k < m` (02:200, "Let $0\le k<m$
and let $U_m$ be defined"), by the Chapman–Kolmogorov recursion over the steps of the Markov chain
(02:200, "The fields $U_k,\ldots,U_m$ form a Markov chain"). -/
def transDens (k : ℕ) :
    (m : ℕ) → F.Def m → k < m → F.Fine k → Field (Torus (F.side m)) (SU N) → ℝ
  | 0, _, hk, _, _ => absurd hk (Nat.not_lt_zero k)
  | m + 1, hm, hk, U, V =>
      if h : k = m then F.transStep m hm (h ▸ U) V
      else ∫ W, transDens k m hm.prev (by omega) U W * F.transStep m hm W V ∂(haarField (F.side m))

/-- `τ_{k,m}(U,V) = -log p_{k,m}(U,V)` (02:200, "minus the logarithm of the transition density of~$U_m$
given $U_k=U$"), for `k < m`. `τ_{m-1,m}` differs from `tauStep` by a constant. The density is positive
(02:219), so the logarithm is the paper's. -/
def tauKM (k m : ℕ) (hm : F.Def m) (hk : k < m) (U : F.Fine k)
    (V : Field (Torus (F.side m)) (SU N)) : ℝ :=
  -Real.log (F.transDens k m hm hk U V)

/-- The law `μ^{(k)}_V` of `U_k` given `U_m = V` (02:202; 01:72 for `k = 0`): the law `μ_k` with the
density `p_{k,m}(·,V)`, normalised. Its density with respect to Haar measure is proportional to
`e^{-H_k(U) - τ_{k,m}(U,V)}`. For `k = m - 1` it is the law `μ_V` of 02:162. The paper's law when the
normaliser `ν(univ)` is positive and finite; the statements assert more, that it is a law of the
subsection s.hs (`IsHSLaw`, in `TransRegular`), as 02:162 and 02:219 prove. -/
def lawGiven (k m : ℕ) (hm : F.Def m) (hk : k < m) (V : Field (Torus (F.side m)) (SU N)) :
    Measure (F.Fine k) :=
  let ν := (F.law k (F.def_of_le hm hk.le)).withDensity
    (fun U => ENNReal.ofReal (F.transDens k m hm hk U V))
  (ν Set.univ)⁻¹ • ν

/-- The right side of (e.composed) (02:207-209):
`E^{(k)}_V[Hess_V τ_{k,m}(B,B)] + min_𝖷 {⟨𝖷,H^{(k)}_V𝖷⟩ + 2E^{(k)}_V[∂_Bτ_{k,m} ∂*𝖷]}`. For `k = 0`
this is (e.wholeminimum) (01:75-79), and for `k = m - 1` it is (e.cgm) (02:165-168) (the constant by
which `τ_{m-1,m}` and `-log Ξ` differ has no derivatives in `V`). The paper's object under
`TransRegular F k m hm hk`. -/
def cgmFrom (k m : ℕ) (hm : F.Def m) (hk : k < m) (V : Field (Torus (F.side m)) (SU N))
    (B : Field (Torus (F.side m)) (Lie N)) : ℝ :=
  ∫ U, vHess (fun V' => F.tauKM k m hm hk U V') V B ∂(F.lawGiven k m hm hk V) +
    hsCoupledMin (F.lawGiven k m hm hk V) (fun U => vDeriv (fun V' => F.tauKM k m hm hk U V') V B)

/-- **The coarse-grained matrix** `cgm_m(V)(B,B)` at scale `ℓ_m` (01:75-79, (e.wholeminimum), a
minimum over the variations of `U_0`), and `cgm_0(V) = Hess H_0(V)`, the Hessian of Wilson's energy
(01:79). The paper's object under `TransRegular F 0 m hm h` for `m > 0` (module doc), which every
statement reading it asserts (Paper/Defs/Main.lean, `ObservedUpTo`). -/
def cgm (m : ℕ) (hm : F.Def m) (V : Field (Torus (F.side m)) (SU N))
    (B : Field (Torus (F.side m)) (Lie N)) : ℝ :=
  if h : 0 < m then F.cgmFrom 0 m hm h V B else vHess (wilsonEnergy (F.side m) (F.βs 0)) V B

/-- The conditions under which `cgmFrom k m` is the paper's minimum, which the paper proves (02:162,
"$1\ge\Xi\ge\exp(-8\beta_m|\Lambda_{m+1}|)$"; 02:186, proof of p.exactstep: "$\tre$ is smooth in~$V$
with derivatives bounded uniformly in~$U$"; 02:219, proof of p.composed: "$\tre_{k,m}$ is smooth
in~$V$, we may differentiate under the expectation, and the density of~$\mu^{(k)}_V$ lies between two
positive constants"): the transition density `p_{k,m}(U,V)` is positive (so `τ_{k,m} = -log p_{k,m}`
is the paper's logarithm); for every `V` the law `μ^{(k)}_V` is a law of the subsection s.hs
(`IsHSLaw`; in particular its normaliser is positive and finite); and the transition energy `τ_{k,m}`
is regular in `V`: for every `U` it is `C²` in the links of the coarse torus (Core `IsCk 2`, so that
`Hess_V τ_{k,m}(B,B)` is a quadratic form and `∂_Bτ_{k,m}` is linear in `B`; then `cgm_m(V)` is a
quadratic form and `formMat` gives its matrix), along every line `t ↦ e^{tB}V` it is
`C²`, and its first two derivatives are measurable in `U` and bounded by `C‖B‖` and `C‖B‖²` uniformly
in `U` and `V` (so `∂_Bτ_{k,m} ∈ L²(μ^{(k)}_V)` and `Hess_V τ_{k,m}(B,B)` is integrable). -/
def TransRegular (k m : ℕ) (hm : F.Def m) (hk : k < m) : Prop :=
  (∀ (U : F.Fine k) (V : Field (Torus (F.side m)) (SU N)), 0 < F.transDens k m hm hk U V) ∧
  (∀ U : F.Fine k, IsCk 2 (fun V' => F.tauKM k m hm hk U V') Finset.univ) ∧
  (∀ V : Field (Torus (F.side m)) (SU N), IsHSLaw (F.lawGiven k m hm hk V)) ∧
  ∃ C : ℝ, ∀ (V : Field (Torus (F.side m)) (SU N)) (B : Field (Torus (F.side m)) (Lie N)),
    Measurable (fun U => vDeriv (fun V' => F.tauKM k m hm hk U V') V B) ∧
    Measurable (fun U => vHess (fun V' => F.tauKM k m hm hk U V') V B) ∧
    ∀ U : F.Fine k, ContDiff ℝ 2 (fun t : ℝ => F.tauKM k m hm hk U (expMul (t • B) V)) ∧
      |vDeriv (fun V' => F.tauKM k m hm hk U V') V B| ≤ C * Real.sqrt (vNormSq B) ∧
      |vHess (fun V' => F.tauKM k m hm hk U V') V B| ≤ C * vNormSq B

/-- **The coarse-grained coefficient** `ā_m = -½ Σ_x |x_1|² cgm_m(1)((0,2),(x,2))` ((e.measuremaxwell)
01:97-102): the sum over the points of the torus of `U_m`, `|x_1|` the distance of the first coordinate
from zero on the torus (Core `CoordAbs`), `(x,2)` the link in the direction `e_2` (index `1`), and
`cgm_m(1)(e,f)` the scalar of the block (`blockScalar`). The paper's number when `cgm_m` is (the
conditions of `cgm`); statements which take its logarithm or powers also assert `ā_m ≥ 3`
(01:178, "In the setting of Theorem~\ref{t.maxwellflow}"). -/
def abar (m : ℕ) (hm : F.Def m) : ℝ :=
  -(1 / 2) * ∑ x : Pt (Torus (F.side m)),
    ((CoordAbs.cabs (x 0) : ℕ) : ℝ) ^ 2 * blockScalar (F.cgm m hm 1) ((0 : Pt (Torus (F.side m))), 1) (x, 1)

/-- The least energy `cgm_{*,m}` (01:120-124): `min {⟨𝖷,H_m𝖷⟩ : 𝖷 ∈ 𝔡(μ_m), E_m[∂_𝖷 ρ(U(p))] = 1}`,
an infimum in `ℝ≥0∞` (`leastEnergy`, whose weak constraint `E_m[ρ(U(p)) ∂*𝖷] = 1` is this one, since
`ρ(U(p))` is smooth); the paper's number when `IsHSLaw μ_m`, and real when it is finite
(statements reading it assert `IsHSLaw μ_m` and `0 < cgm_{*,m} < ⊤`). -/
def cgmStar (m : ℕ) (hm : F.Def m) : ℝ≥0∞ := leastEnergy (F.law m hm) plaqRho

/-- The Dirichlet least energy `cgm^D_{m,R}` (01:186), for an integer `R ≥ 2` with `2R + 1 < L/ℓ_m`
(the domain, which statements reading it assert): the least energy among the `𝖷 ∈ 𝔡(μ_m)` with
`E_m[∂_𝖷 ρ(U(p))] = 1` (in the weak form of `leastEnergyIn`) which vanish outside the internal links of
`[-R,R]⁴` and depend only on these links. -/
def cgmDir (m : ℕ) (hm : F.Def m) (R : ℕ) : ℝ≥0∞ :=
  leastEnergyIn (F.law m hm) plaqRho (internalLinks (centredCubeT R))

/-- `ν_{m,R}(u) = ½ cgm^D_{m,R} u²` (01:190). The paper's when `cgm^D_{m,R} < ⊤` and `R` is in the domain
of `cgmDir`. -/
def nuDir (m : ℕ) (hm : F.Def m) (R : ℕ) (u : ℝ) : ℝ := (1 / 2) * (F.cgmDir m hm R).toReal * u ^ 2

/-- `ν*_m(v) = v² / (2 cgm_{*,m})` (01:190). The paper's object when `0 < cgm_{*,m} < ⊤`. -/
def nuStar (m : ℕ) (hm : F.Def m) (v : ℝ) : ℝ := v ^ 2 / (2 * (F.cgmStar m hm).toReal)

/-- The defect `𝐉_{m,R}(u,v) = ν_{m,R}(u) + ν*_m(v) - uv` (01:190), under the conditions of `nuDir` and
`nuStar`. -/
def Jdefect (m : ℕ) (hm : F.Def m) (R : ℕ) (u v : ℝ) : ℝ :=
  F.nuDir m hm R u + F.nuStar m hm v - u * v

/-- The matrix of `K_m[V]` on the torus of `U_m` (01:170-174), with `K_m` the M1 `Kseq` of the
construction's parameters. -/
def Ktransported (m : ℕ) (V : Field (Torus (F.side m)) (SU N)) :
    Matrix (LinkIdx (F.side m) N) (LinkIdx (F.side m) N) ℝ :=
  transportedKern (Kseq K.params m) V

end Flow

end YMFlow
