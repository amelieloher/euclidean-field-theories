module

public import YMFlow.M2.Statements.Common
public import YMFlow.Paper.Defs.S9
public import YMFlow.Paper.Defs.S6
public import YMFlow.M1.Statements.Covariance

/-!
# The linear model, l.km, l.maxwell

The statements of 16 nodes (the paper, Sections 2 and 6, and l.maxwell of Section 5),
one namespace `YMFlow.M2.<Name>` with a `def Stmt` per node.

## Section 2 and l.torusmoment

The nodes x.hsform (`HSForm`), x.hssquare (`HSSquare`), l.hs (`HSBound`), p.exactstep (`ExactStep`),
x.cgmupper (`CgmUpper`), p.composed (`Composed`) and l.torusmoment (`TorusMoment`)
(the paper, 02-construction.tex:103-235, 05-proofs.tex:34-91). Constants in the order of
their dependence. The objects of Subsection s.hs are those of `YMFlow.Paper.Defs.HS`
(generic in a finite type `ι` of links, and on the tori of a flow).

Conventions. `E f = ∫ f dμ`; `var f = ∫ (f - E f)² dμ` and `cov[F,f] = ∫ (F - E F)(f - E f) dμ`, written
out (no Mathlib variance), under `MemLp · 2 μ`. "`F ∈ H¹(μ)`" (02:136) is `MemLp F 2 μ` with a weak
gradient `HS.IsWeakGrad F Y` and `MemLp Y 2 μ`. "A gradient" (02:136) is the weak gradient of an
`L²(μ)` function. The witnesses of `∂*𝖷` and `d𝖷` are explicit arguments (`HS.IsDivergence`,
`HS.IsExtDeriv`), as in `HS.coupledValues`.

New definition: `HSForm.covDerivSq` (`|∇𝖷|²` of the Levi-Civita connection, 02:123-127), for the
Bochner formula, which no definition module defines; `TorusMoment.sbarKernel` (the kernel of the second
derivative at the flat field of the formal sum `Σ_i S̄_{m,1,i}`, 05:83-91).

## Section 6 and l.maxwell

The nodes l.quadratic (`QuadForm`), x.quadeven (`QuadEven`), l.curls (`Curls`), l.completion
(`Completion`), l.km (`KmAll`), l.lift (`LiftAll`), l.scaling (`ScalingAll`), x.maxwellsymbol
(`MaxwellSymbol`) and l.maxwell (`MaxwellCone`) (the paper, 06-linear.tex, 05-proofs.tex:211-225).
Constants in the order of their dependence (`N`, `ε`, the construction, then the constants of the
statement).

Objects: M1 `Kseq` (`K_m`), `Ghat` (`Ĝ_m`), `Jmulti` (`J_{m,j}`), `Jseq` (`J_m`), `Kern.transInv`
(`C_K`), `Kern.prime` (`K'`), `That` (`T̂_j`), `Form` and its norms; S6 `IsKinf`, `IsGhatInf`, `Jinf`,
`Jinfj`, `Form.symbol`, `PForm`, `Form.ConjInv`. "`m ∈ {0,…,∞}`" (06:291, 06:323, 06:450) is stated for
every finite `m` and for every kernel `K_∞` with `IsKinf` (the limit is unique, l.km (iv)).

New definitions (objects no definition module defines): `QuadForm.formNorm4` (`‖F‖_(4)` of a form, 06:85),
`QuadForm.formKern` (the real coefficient of a conjugation invariant form of degree two, 06:95),
`QuadEven.secondMoment`, `QuadEven.inversion` (`x ↦ -x`), `LiftAll.longliftOf`,
`ScalingAll.JFam` (the kernels `J_{m,j}`, `m ≤ ∞`),
`MaxwellSymbol.Iflat`, `MaxwellSymbol.Isym`, `MaxwellSymbol.Dsym` (06:513-537).
`J^*F` for a kernel `J` (06:450) is `formPullK` of `Common`.
`formPullK` had the same body).
-/

@[expose] public section

noncomputable section

namespace YMFlow

namespace M2

variable {N : ℕ}

section Section2

open MeasureTheory Filter Topology
open scoped ENNReal

/-! ## x.hsform (02:106-127) -/

namespace HSForm

/-- **`|∇𝖷|²(U)`**, the squared norm of the covariant derivative of a vector field for the Levi-Civita
connection `∇` of the bi-invariant metric (02:123-125, "where $\nabla$ is the Levi-Civita connection").
In the orthonormal frame `R_a = R^e_A : U ↦ (A at e)·U` (`a = (e, A)` a link and a basis vector,
`HS.basisAt`; the frame of `HS.IsExtDeriv`), whose brackets are `[R^e_A, R^f_B] = -δ_{ef} R^e_{[A,B]}`
and whose inner products are constant, Koszul's formula and the ad-invariance of the inner product give
`∇_{R_a} R_b = ½[R_a, R_b]`. So for `𝖷 = Σ_b 𝖷^b R_b`, `𝖷^b = ⟨𝖷_e, B⟩`, the component `c = (f, C)` of
`∇_{R_a}𝖷` is `∂_a 𝖷^c - ½ δ_{ef} ⟨[A, 𝖷_e], C⟩`, and `|∇𝖷|² = Σ_{a,c} (∇_{R_a}𝖷)^c ²`. The derivative
`∂_a` is `HS.vDeriv` along `t ↦ e^{t(A at e)}U`; `⟨[A, 𝖷_e], C⟩` is `lieBracketPair C A 𝖷_e`. The
paper's object for smooth `𝖷` (where the derivatives exist), the only use (`HSForm.Bochner`). -/
def covDerivSq {ι : Type} [Fintype ι] [DecidableEq ι] (X : (ι → SU N) → (ι → Lie N))
    (U : ι → SU N) : ℝ :=
  ∑ a : HS.VecIdx ι N, ∑ c : HS.VecIdx ι N,
    (HS.vDeriv (fun V => inner ℝ (X V c.1) (lieBasis N c.2)) U (HS.basisAt a) -
      (if a.1 = c.1 then (1 / 2 : ℝ) * lieBracketPair (lieBasis N c.2) (lieBasis N a.2) (X U a.1)
        else 0)) ^ 2

/-- Part (a) of x.hsform (02:117, "The divergence and the exterior derivative are closed operators"):
for a law `μ` of the subsection, the graphs of `∂*` and of `d` are closed in `L²(μ) × L²(μ)`. Hence the
energy (e.hsform) is a closed form on `𝔡(μ)` (02:117). -/
def Closed (N : ℕ) : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (μ : Measure (ι → SU N)), HS.IsLaw μ →
    (∀ (Xs : ℕ → (ι → SU N) → (ι → Lie N)) (gs : ℕ → (ι → SU N) → ℝ)
        (X : (ι → SU N) → (ι → Lie N)) (g : (ι → SU N) → ℝ),
      (∀ n, HS.IsDivergence μ (Xs n) (gs n)) → MemLp X 2 μ → MemLp g 2 μ →
      Tendsto (fun n => eLpNorm (Xs n - X) 2 μ) atTop (𝓝 0) →
      Tendsto (fun n => eLpNorm (gs n - g) 2 μ) atTop (𝓝 0) → HS.IsDivergence μ X g) ∧
    ∀ (Xs : ℕ → (ι → SU N) → (ι → Lie N)) (Gs : ℕ → (ι → SU N) → HS.TwoForm ι N)
        (X : (ι → SU N) → (ι → Lie N)) (G : (ι → SU N) → HS.TwoForm ι N),
      (∀ n, HS.IsExtDeriv (Xs n) (Gs n)) → (∀ n, MemLp (Gs n) 2 μ) → MemLp X 2 μ → MemLp G 2 μ →
      Tendsto (fun n => eLpNorm (Xs n - X) 2 μ) atTop (𝓝 0) →
      Tendsto (fun n => eLpNorm (Gs n - G) 2 μ) atTop (𝓝 0) → HS.IsExtDeriv X G

/-- Part (b) of x.hsform (02:117, "It is densely defined"): `𝔡(μ)` is dense in the square integrable
vector fields. -/
def Dense (N : ℕ) : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (μ : Measure (ι → SU N)), HS.IsLaw μ →
    ∀ X : (ι → SU N) → (ι → Lie N), MemLp X 2 μ → ∀ δ : ℝ, 0 < δ →
      ∃ Z : (ι → SU N) → (ι → Lie N), HS.InFd μ Z ∧ eLpNorm (X - Z) 2 μ < ENNReal.ofReal δ

/-- Part (c) of x.hsform (02:119, "The energy is at least $c\,\E\|\mathsf X\|^2$, where $c>0$ depends only
on $N$ and~$A/a$"): for every bound `r` of the ratio `A/a` of the density bounds there is `c > 0`,
uniform in the finite set `ι` of links, with `c E‖𝖷‖² ≤ ⟨𝖷, H𝖷⟩` on `𝔡(μ)`. -/
def Coercive (N : ℕ) : Prop :=
  ∀ r : ℝ, 1 ≤ r → ∃ c : ℝ, 0 < c ∧
    ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (μ : Measure (ι → SU N)) (w : (ι → SU N) → ℝ)
      (a A : ℝ), IsProbabilityMeasure μ → 0 < a → A ≤ r * a → Measurable w →
      (∀ U, a ≤ w U ∧ w U ≤ A) → μ = (HS.haar ι N).withDensity (fun U => ENNReal.ofReal (w U)) →
      ∀ X : (ι → SU N) → (ι → Lie N), HS.InFd μ X →
        ENNReal.ofReal (c * ∫ U, HS.vNormSq (X U) ∂μ) ≤ HS.energy μ X

/-- Part (d) of x.hsform (02:121, "Hence $\E\|\mathsf Y\|^2\le2A\,(aN^2)^{-1}\,\E|\mathrm d\mathsf X|^2$"):
the squared distance in `L²(μ)` of `𝖷 ∈ 𝔡(μ)` from the gradients (the infimum over the smooth `u`, whose
gradients are dense among the gradients) is at most `2A(aN²)⁻¹ E|d𝖷|²`, written without division. -/
def Hodge (N : ℕ) : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (μ : Measure (ι → SU N)) (w : (ι → SU N) → ℝ)
    (a A : ℝ), IsProbabilityMeasure μ → 0 < a → Measurable w →
    (∀ U, a ≤ w U ∧ w U ≤ A) → μ = (HS.haar ι N).withDensity (fun U => ENNReal.ofReal (w U)) →
    ∀ (X : (ι → SU N) → (ι → Lie N)) (G : (ι → SU N) → HS.TwoForm ι N),
      HS.InFd μ X → HS.IsExtDeriv X G → MemLp G 2 μ →
        ENNReal.ofReal (a * (N : ℝ) ^ 2) *
            (⨅ (u : (ι → SU N) → ℝ) (_ : HS.IsSmooth u),
              ∫⁻ U, ENNReal.ofReal (HS.vNormSq (X U - HS.grad u U)) ∂μ) ≤
          ENNReal.ofReal (2 * A) * ∫⁻ U, ENNReal.ofReal (HS.twoNormSq (G U)) ∂μ

/-- Part (e) of x.hsform (02:123, "The self-adjoint operator~$\cH$ of the form~\eqref{e.hsform}"): by
(a)-(c) the operator `H` of the closed coercive form is invertible; for every square integrable `𝖸`
the field `H⁻¹𝖸` exists (`HS.IsInverse`) and is unique almost everywhere. -/
def Inverse (N : ℕ) : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (μ : Measure (ι → SU N)), HS.IsLaw μ →
    ∀ Y : (ι → SU N) → (ι → Lie N), MemLp Y 2 μ →
      (∃ X, HS.IsInverse μ Y X) ∧
      ∀ X X' : (ι → SU N) → (ι → Lie N), HS.IsInverse μ Y X → HS.IsInverse μ Y X' → X =ᵐ[μ] X'

/-- Part (f) of x.hsform (02:123-127, Bochner's formula): if the density is `e^{-H}` with a smooth `H`,
then every smooth vector field `𝖷` lies in `𝔡(μ)` and
`⟨𝖷, H𝖷⟩ = E[|∇𝖷|² + Hess H(𝖷,𝖷) + (N²/2)‖𝖷‖²]`; `Hess H(𝖷,𝖷)(U)` is `HS.vHess H U (𝖷 U)` (02:108,
the curve `t ↦ e^{tB}U` is a geodesic). A smooth vector field: its components in the frame are smooth. -/
def Bochner (N : ℕ) : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (μ : Measure (ι → SU N)) (H : (ι → SU N) → ℝ),
    HS.IsSmooth H → IsProbabilityMeasure μ →
    μ = (HS.haar ι N).withDensity (fun U => ENNReal.ofReal (Real.exp (-H U))) →
    ∀ X : (ι → SU N) → (ι → Lie N),
      (∀ a : HS.VecIdx ι N, HS.IsSmooth (fun U => inner ℝ (X U a.1) (lieBasis N a.2))) →
        HS.InFd μ X ∧
        HS.energy μ X = ENNReal.ofReal (∫ U, (covDerivSq X U + HS.vHess H U (X U) +
          (N : ℝ) ^ 2 / 2 * HS.vNormSq (X U)) ∂μ)

/-- Part (g) of x.hsform (02:106, 02:110, 02:136, background of the subsection): a smooth function is in
`H¹(μ)`, and its classical gradient (`HS.grad`) is its weak gradient. -/
def Smooth (N : ℕ) : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (μ : Measure (ι → SU N)), HS.IsLaw μ →
    ∀ F : (ι → SU N) → ℝ, HS.IsSmooth F →
      MemLp F 2 μ ∧ MemLp (HS.grad F) 2 μ ∧ HS.IsWeakGrad F (HS.grad F)

/-- **x.hsform** (02:106-127, running text of Subsection s.hs; no paper number).

Clause map:
* 02:117 "The divergence and the exterior derivative are closed operators, so~\eqref{e.hsform} is a closed
  quadratic form on~$\fd(\mu)$" → `Closed` (closed graphs in `L²(μ)`; the closedness of the form follows).
* 02:117 "It is densely defined" → `Dense`.
* 02:119 "The energy is at least $c\,\E\|\mathsf X\|^2$, where $c>0$ depends only on $N$ and~$A/a$" →
  `Coercive` (`∀ r ≥ A/a, ∃ c`, uniform in `ι`).
* 02:121 "$\E\|\mathsf Y\|^2\le2A\,(aN^2)^{-1}\,\E|\mathrm d\mathsf X|^2$", `𝖸` the part of `𝖷` orthogonal
  to the gradients (its norm is the distance from the gradients, 02:121) → `Hodge`.
* 02:123 "The self-adjoint operator~$\cH$ of the form" → `Inverse` (`H⁻¹𝖸` exists, unique a.e.).
* 02:123-127 Bochner's formula for `w = e^{-H}`, `H` smooth, smooth `𝖷` → `Bochner`, with the new
  definition `covDerivSq`. The operator identity `H = ∇*_μ∇ + Hess H + N²/2` is the polarisation of the
  form identity and is not stated separately.
* 02:106, 02:136 (smooth functions are in `H¹`, with their classical gradient) → `Smooth`.
Differences: the laws are those of `HS.IsLaw` (02:110), with explicit density bounds where the constants
read them. Users: l.hs, x.hssquare, p.exactstep; M6 (13:119 closed form and `c'`, 13:270, 13:366 Bochner). -/
def Stmt (N : ℕ) : Prop :=
  Closed N ∧ Dense N ∧ Coercive N ∧ Hodge N ∧ Inverse N ∧ Bochner N ∧ Smooth N

end HSForm

/-! ## x.hssquare (02:143-151, proof of l.hs) -/

namespace HSSquare

/-- **x.hssquare** (02:143-151, the proof of Lemma l.hs; no paper number). Let `μ` be a law of the
subsection and `f ∈ L²(μ)`.
* 02:145 "there is $u\in H^1$ with $\E\ip{\partial u}{\partial v}=\E[(f-\E f)v]$ for all $v\in H^1$, and
  $\mathsf X_f\coloneqq\partial u$ satisfies $\partial^*\mathsf X_f=f-\E f$ and $\mathrm d\mathsf X_f=0$" →
  the first conjunct: `u ∈ L²(μ)` with weak gradient `𝖷_f ∈ L²(μ)`, the variational equation for every
  `v ∈ H¹(μ)`, `𝖷_f ∈ 𝔡(μ)`, `∂*𝖷_f = f - E f`, `d𝖷_f = 0`.
* 02:145-148 "Since $\E[\partial^*\mathsf X]=0$, for every $\mathsf X\in\fd(\mu)$
  $\var f-2\E[f\partial^*\mathsf X]+\ip{\mathsf X}{\cH\mathsf X}=\E[(\partial^*\mathsf X-f+\E f)^2]+\E|\mathrm
  d\mathsf X|^2$" → the second conjunct, for all square integrable witnesses `g = ∂*𝖷`, `G = d𝖷`.
* "with equality at $\mathsf X_f$" follows from the first conjunct (`g = f - E f`, `G = 0`).
Differences: none. Users: l.hs; M6 x.cubeproblem (13:117-143: the representation of the functional by
`𝖷_F` and `‖𝖷_f - 𝖷‖²_H = E[|∂*𝖷 - f|² + |d𝖷|²]`), l.movingmoments, l.quadtransfer. -/
def Stmt (N : ℕ) : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (μ : Measure (ι → SU N)), HS.IsLaw μ →
    ∀ f : (ι → SU N) → ℝ, MemLp f 2 μ →
      (∃ (u : (ι → SU N) → ℝ) (Xf : (ι → SU N) → (ι → Lie N)),
        MemLp u 2 μ ∧ HS.IsWeakGrad u Xf ∧ MemLp Xf 2 μ ∧
        (∀ (v : (ι → SU N) → ℝ) (Yv : (ι → SU N) → (ι → Lie N)),
          MemLp v 2 μ → HS.IsWeakGrad v Yv → MemLp Yv 2 μ →
            ∫ U, ∑ e, inner ℝ (Xf U e) (Yv U e) ∂μ = ∫ U, (f U - ∫ U', f U' ∂μ) * v U ∂μ) ∧
        HS.InFd μ Xf ∧ HS.IsDivergence μ Xf (fun U => f U - ∫ U', f U' ∂μ) ∧ HS.IsExtDeriv Xf 0) ∧
      ∀ (X : (ι → SU N) → (ι → Lie N)) (g : (ι → SU N) → ℝ) (G : (ι → SU N) → HS.TwoForm ι N),
        HS.InFd μ X → HS.IsDivergence μ X g → HS.IsExtDeriv X G → MemLp G 2 μ →
          ∫ U, g U ∂μ = 0 ∧
          (∫ U, (f U - ∫ U', f U' ∂μ) ^ 2 ∂μ) - 2 * ∫ U, f U * g U ∂μ +
              ∫ U, (g U ^ 2 + HS.twoNormSq (G U)) ∂μ =
            ∫ U, (g U - f U + ∫ U', f U' ∂μ) ^ 2 ∂μ + ∫ U, HS.twoNormSq (G U) ∂μ

end HSSquare

/-! ## l.hs (02:129-141) -/

namespace HSBound

/-- **Lemma l.hs** (Variances as energies, 02:129-141). Let `μ` be a law of the subsection and
`f ∈ L²(μ)`. There is `𝖷_f` such that:
* 02:131-136 "The maximum in~\eqref{e.varmax} is attained at exactly one~$\mathsf X_f$. It is a gradient,
  and $\partial^*\mathsf X_f=f-\E f$" → `𝖷_f` is the weak gradient of an `L²(μ)` function, `𝖷_f ∈ 𝔡(μ)`,
  `∂*𝖷_f = f - E f`, `d𝖷_f = 0`; `var f` is the greatest of the values `2E[f∂*𝖷] - ⟨𝖷,H𝖷⟩` (over
  `𝖷 ∈ 𝔡(μ)` and square integrable witnesses), it is the value at `𝖷_f`, and every maximiser is `𝖷_f`
  almost everywhere.
* The same with `-𝖷` in place of `𝖷`, the form in which p.exactstep (02:187) and p.composed (02:225) use
  (e.varmax): `-var f` is the least of `HS.coupledValues μ f` (so `HS.coupledMin μ f = -var f`), attained
  at `-𝖷_f` (`HS.IsCoupledMinimiser`), and every minimiser is `-𝖷_f` almost everywhere.
* 02:136 "If $F\in H^1$, then $\cov[F,f]=\E\ip{\partial F}{\mathsf X_f}$" → for every `F ∈ H¹(μ)` with
  weak gradient `𝖸`.
  For smooth `F` (02:106, `H¹` with the classical gradient) the same with `HS.meanGradPair`, the form of
  t.expansion (05:193-195), which has no edge to x.hsform.
* 02:136 "and $\mathsf X_F=\cH^{-1}\partial F$" → if `f ∈ H¹(μ)` with weak gradient `𝖸_f`, then
  `HS.IsInverse μ 𝖸_f 𝖷_f`, and every `𝖷` with `HS.IsInverse μ 𝖸_f 𝖷` is `𝖷_f` almost everywhere; the same
  for smooth `f` with `HS.grad f` (x.fvariance, 05:138, "the solution $\cH_m^{-1}\partial F$").
* 02:136-140 "If moreover $\var F>0$, then $\frac1{\var F}=\min\{\ldots\}$, and the minimum is attained at
  $\mathsf X_F/\var F$" → for `var f > 0`: `HS.leastEnergy μ f = 1/var f`, and `𝖷_f/var f` is in `𝔡(μ)`,
  satisfies the constraint with the divergence `(f - E f)/var f` and has the energy `1/var f`; every
  admissible `𝖷` of energy `1/var f` is `𝖷_f/var f` almost everywhere (05:138, "attained exactly at").
Differences: the least energy is `HS.leastEnergy` (constraint `E[f ∂*𝖷] = 1`, which is
`E⟨∂f, 𝖷⟩ = 1` for `f ∈ H¹`), stated for every `f ∈ L²(μ)` with `var f > 0`, which contains the paper's
`F ∈ H¹`. Users: p.exactstep, p.composed, t.expansion (01:66, 05:193-195), x.fvariance (05:136-138). -/
def Stmt (N : ℕ) : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (μ : Measure (ι → SU N)), HS.IsLaw μ →
    ∀ f : (ι → SU N) → ℝ, MemLp f 2 μ →
      let Ef : ℝ := ∫ U, f U ∂μ
      let varf : ℝ := ∫ U, (f U - Ef) ^ 2 ∂μ
      ∃ Xf : (ι → SU N) → (ι → Lie N),
        (∃ u : (ι → SU N) → ℝ, MemLp u 2 μ ∧ HS.IsWeakGrad u Xf) ∧
        HS.InFd μ Xf ∧ HS.IsDivergence μ Xf (fun U => f U - Ef) ∧ HS.IsExtDeriv Xf 0 ∧
        -- (e.varmax): the maximum, its value at `𝖷_f`, and uniqueness
        IsGreatest {r : ℝ | ∃ (X : (ι → SU N) → (ι → Lie N)) (g : (ι → SU N) → ℝ)
            (G : (ι → SU N) → HS.TwoForm ι N), HS.InFd μ X ∧ HS.IsDivergence μ X g ∧
            HS.IsExtDeriv X G ∧ MemLp G 2 μ ∧
            r = 2 * ∫ U, f U * g U ∂μ - ∫ U, (g U ^ 2 + HS.twoNormSq (G U)) ∂μ} varf ∧
        2 * ∫ U, f U * (f U - Ef) ∂μ - ∫ U, ((f U - Ef) ^ 2 + HS.twoNormSq (0 : HS.TwoForm ι N)) ∂μ =
          varf ∧
        (∀ (X : (ι → SU N) → (ι → Lie N)) (g : (ι → SU N) → ℝ) (G : (ι → SU N) → HS.TwoForm ι N),
          HS.InFd μ X → HS.IsDivergence μ X g → HS.IsExtDeriv X G → MemLp G 2 μ →
          2 * ∫ U, f U * g U ∂μ - ∫ U, (g U ^ 2 + HS.twoNormSq (G U)) ∂μ = varf → X =ᵐ[μ] Xf) ∧
        -- the same with `-𝖷` in place of `𝖷`: the minimum of (e.cgm)
        IsLeast (HS.coupledValues μ f) (-varf) ∧ HS.coupledMin μ f = -varf ∧
        HS.IsCoupledMinimiser μ f (-Xf) ∧
        (∀ X : (ι → SU N) → (ι → Lie N), HS.IsCoupledMinimiser μ f X → X =ᵐ[μ] -Xf) ∧
        -- covariances
        (∀ (F : (ι → SU N) → ℝ) (Y : (ι → SU N) → (ι → Lie N)),
          MemLp F 2 μ → HS.IsWeakGrad F Y → MemLp Y 2 μ →
            ∫ U, (F U - ∫ U', F U' ∂μ) * (f U - Ef) ∂μ = ∫ U, ∑ e, inner ℝ (Y U e) (Xf U e) ∂μ) ∧
        -- the same for smooth `F` with the classical gradient
        (∀ F : (ι → SU N) → ℝ, HS.IsSmooth F →
          ∫ U, (F U - ∫ U', F U' ∂μ) * (f U - Ef) ∂μ = HS.meanGradPair μ F Xf) ∧
        -- `𝖷_f = H⁻¹∂f` for `f ∈ H¹`, and for smooth `f`
        (∀ Yf : (ι → SU N) → (ι → Lie N), HS.IsWeakGrad f Yf → MemLp Yf 2 μ →
          HS.IsInverse μ Yf Xf ∧ ∀ X, HS.IsInverse μ Yf X → X =ᵐ[μ] Xf) ∧
        (HS.IsSmooth f →
          HS.IsInverse μ (HS.grad f) Xf ∧ ∀ X, HS.IsInverse μ (HS.grad f) X → X =ᵐ[μ] Xf) ∧
        -- the least energy, attained exactly at `𝖷_f / var f`
        (0 < varf →
          HS.leastEnergy μ f = ENNReal.ofReal (1 / varf) ∧
          HS.InFd μ (fun U => varf⁻¹ • Xf U) ∧
          HS.IsDivergence μ (fun U => varf⁻¹ • Xf U) (fun U => varf⁻¹ * (f U - Ef)) ∧
          ∫ U, f U * (varf⁻¹ * (f U - Ef)) ∂μ = 1 ∧
          HS.energy μ (fun U => varf⁻¹ • Xf U) = ENNReal.ofReal (1 / varf) ∧
          ∀ X : (ι → SU N) → (ι → Lie N), HS.InFd μ X →
            (∃ g, HS.IsDivergence μ X g ∧ ∫ U, f U * g U ∂μ = 1) →
            HS.energy μ X = ENNReal.ofReal (1 / varf) → X =ᵐ[μ] fun U => varf⁻¹ • Xf U)

end HSBound

/-! ## p.exactstep (02:153-189) -/

namespace ExactStep

/-- **Proposition p.exactstep** (The exact step, 02:171-183), with the facts of the preceding paragraph
(02:153-162) and of its proof (02:186). Let `U_{m+1}` be defined (`F.Def (m + 1)`), `μ_V` the law of `U_m`
given `U_{m+1} = V` (`F.lawGiven m (m+1)`) and `τ = τ_{m,m+1}` (`F.tauKM m (m+1)`, which differs from
`-log Ξ` by a constant, so it has the same derivatives in `V`).

Clause map:
* 02:162 "$1\ge\Xi\ge\exp(-8\beta_m|\Lambda_{m+1}|)$" → first conjunct (`|Λ|` the number of points).
* (e.outputdensity) 02:160 → second conjunct, with a positive constant.
* 02:162 "the law~$\mu_V$ ... has a density proportional to $e^{-H_m(U)-\tre(U,V)}$, which lies between
  two positive constants" and 02:186 "$\tre$ is smooth in~$V$ with derivatives bounded uniformly in~$U$"
  → `F.TransRegular m (m+1)` (it contains `IsHSLaw μ_V`), the smoothness of `τ(U,·)`, and its
  derivatives of every order `j` in the exponential chart `a ↦ τ(U, e^a V)` at `a = 0` bounded by `C_j`
  uniformly in `U` and `V` (the form p.composed uses at 02:219 to differentiate under the expectation).
* 02:174 "Then $H_{m+1}$ is smooth" → `IsSmoothT (F.energyAt (m+1))`.
* (e.exactstep) 02:175-177 → `Hess H_{m+1}(V)(B,B) = cgm_{m+1}(V)(B,B)`, the right side (e.cgm) being
  `F.cgmFrom m (m+1)`.
* 02:178-182 "The minimum in~\eqref{e.cgm} is attained at exactly one vector field~$\cJ_VB$ ... It is a
  gradient, $\partial^*\cJ_VB=-\partial_B\tre+\E_V[\partial_B\tre]$, and for every $F\in H^1$
  \eqref{e.link}" → for every `V`, `B` a field `J` which is a minimiser (`HS.IsCoupledMinimiser` for
  `f = ∂_Bτ`), unique almost everywhere, a weak gradient, with that divergence, and
  `d/dt E_{e^{tB}V}[G]|_{t=0} = E_V⟨∂G, J⟩` (`HasDerivAt`) for every `G ∈ H¹(μ_V)`.
Differences: "the link" is a predicate (any minimiser; unique a.e.), not a choice. Users: p.composed;
M1 p.large.tail, l.pointwise; 01:226, 04:356 (the link). -/
def Stmt (N : ℕ) (ε : ℝ) (K : Construction N ε) : Prop :=
  ∀ (F : Flow K) (m : ℕ) (hm1 : F.Def (m + 1)),
    let hk : m < m + 1 := Nat.lt_succ_self m
    let hm : F.Def m := F.def_of_le hm1 (Nat.le_succ m)
    (∀ (U : F.Fine m) (V : F.Coarse m),
      Real.exp (-(8 * F.βs m * (Fintype.card (Pt (Torus (F.side (m + 1)))) : ℝ))) ≤ F.Xi m hm1 U V ∧
        F.Xi m hm1 U V ≤ 1) ∧
    (∃ z : ℝ, 0 < z ∧ ∀ V : F.Coarse m,
      Real.exp (-F.energyAt (m + 1) hm1 V) =
        z * ∫ U, Real.exp (-F.energyAt m hm U) * F.Xi m hm1 U V ∂(haarField (F.side m))) ∧
    F.TransRegular m (m + 1) hm1 hk ∧
    (∀ U : F.Fine m, IsSmoothT (fun V' => F.tauKM m (m + 1) hm1 hk U V')) ∧
    (∀ j : ℕ, ∃ Cj : ℝ, ∀ (U : F.Fine m) (V : F.Coarse m),
      ‖iteratedFDeriv ℝ j (fun a : Field (Torus (F.side (m + 1))) (Lie N) =>
          F.tauKM m (m + 1) hm1 hk U (HS.expMul a V)) 0‖ ≤ Cj) ∧
    IsSmoothT (F.energyAt (m + 1) hm1) ∧
    (∀ (V : F.Coarse m) (B : Field (Torus (F.side (m + 1))) (Lie N)),
      vHess (F.energyAt (m + 1) hm1) V B = F.cgmFrom m (m + 1) hm1 hk V B) ∧
    ∀ (V : F.Coarse m) (B : Field (Torus (F.side (m + 1))) (Lie N)),
      let μV := F.lawGiven m (m + 1) hm1 hk V
      let score : F.Fine m → ℝ := fun U => vDeriv (fun V' => F.tauKM m (m + 1) hm1 hk U V') V B
      ∃ J : F.Fine m → Field (Torus (F.side m)) (Lie N),
        HS.IsCoupledMinimiser μV score J ∧
        (∀ J' : F.Fine m → Field (Torus (F.side m)) (Lie N),
          HS.IsCoupledMinimiser μV score J' → J' =ᵐ[μV] J) ∧
        (∃ u : F.Fine m → ℝ, MemLp u 2 μV ∧ HS.IsWeakGrad u J) ∧
        HS.IsDivergence μV J (fun U => -score U + ∫ U', score U' ∂μV) ∧
        ∀ (G : F.Fine m → ℝ) (Y : F.Fine m → Field (Torus (F.side m)) (Lie N)),
          MemLp G 2 μV → HS.IsWeakGrad G Y → MemLp Y 2 μV →
            HasDerivAt (fun t : ℝ => ∫ U, G U ∂(F.lawGiven m (m + 1) hm1 hk (HS.expMul (t • B) V)))
              (∫ U, ∑ e, inner ℝ (Y U e) (J U e) ∂μV) 0

end ExactStep

/-! ## x.cgmupper (02:191-198) -/

namespace CgmUpper

/-- **x.cgmupper** (An upper bound, 02:191-198; running text). Let `U_{m+1}` be defined.
* The setting in which (e.cgm) is the paper's number (a real `sInf` of
  `HS.coupledValues` is `0` for the zero measure, which has no minimiser), from p.exactstep (edge, 02:162,
  186, 178): `F.TransRegular m (m+1)` (`μ_V` is a law of the subsection; `τ(U,·)` is `C²`, also along every
  line `t ↦ e^{tB}V`, with measurable bounded first two derivatives), the minimum is attained (02:178, a
  minimiser `HS.IsCoupledMinimiser`, which contains `∂_Bτ ∈ L²(μ_V)`), and `Hess_Vτ(B,B)` is
  `μ_V`-integrable (the mean in (e.cgm)).
* 02:193 "The minimum in~\eqref{e.cgm} is at most zero" → `HS.coupledMin μ_V (∂_Bτ) ≤ 0` (
  faithful, the value `0` at `𝖷 = 0`).
* 02:196 "Hence $\Hess_V\tre(B,B)\le\beta_m\|B\|^2$" → for every fine field `U`.
* (e.cgmupper) 02:197 "$\cgm_{m+1}(V)(B,B)\le\beta_m\|B\|^2$ for every field~$V$, uniformly in the volume"
  → for the right side (e.cgm) (`F.cgmFrom m (m+1)`), with the constant `β_m` (no volume dependence).
Differences: the form of 02:229-231 for the whole minimum `F.cgm (m+1)` follows with p.composed and
is not repeated (no hypothesis from another node). User: M6 t.cubeenergy (13:451). -/
def Stmt (N : ℕ) (ε : ℝ) (K : Construction N ε) : Prop :=
  ∀ (F : Flow K) (m : ℕ) (hm1 : F.Def (m + 1)) (V : F.Coarse m)
    (B : Field (Torus (F.side (m + 1))) (Lie N)),
    let hk : m < m + 1 := Nat.lt_succ_self m
    F.TransRegular m (m + 1) hm1 hk ∧
    (∃ J : F.Fine m → Field (Torus (F.side m)) (Lie N),
      HS.IsCoupledMinimiser (F.lawGiven m (m + 1) hm1 hk V)
        (fun U => vDeriv (fun V' => F.tauKM m (m + 1) hm1 hk U V') V B) J) ∧
    MeasureTheory.Integrable (fun U => vHess (fun V' => F.tauKM m (m + 1) hm1 hk U V') V B)
      (F.lawGiven m (m + 1) hm1 hk V) ∧
    HS.coupledMin (F.lawGiven m (m + 1) hm1 hk V)
        (fun U => vDeriv (fun V' => F.tauKM m (m + 1) hm1 hk U V') V B) ≤ 0 ∧
    (∀ U : F.Fine m, vHess (fun V' => F.tauKM m (m + 1) hm1 hk U V') V B ≤ F.βs m * vNormSq B) ∧
    F.cgmFrom m (m + 1) hm1 hk V B ≤ F.βs m * vNormSq B

end CgmUpper

/-! ## p.composed (02:200-229) -/

namespace Composed

/-- **Proposition p.composed** (Several steps, 02:204-212), with the facts of its proof (02:219).
Clause map:
* 02:207 "Then $\tre_{k,m}$ is smooth in~$V$" → `IsSmoothT` of `τ_{k,m}(U,·)` for every `U`.
* 02:219 "we may differentiate under the expectation, and the density of~$\mu^{(k)}_V$ lies between two
  positive constants" (with 02:186) → `F.TransRegular k m`.
* (e.composed) 02:207-209 → `Hess H_m(V)(B,B) = F.cgmFrom k m V B` for all `V`, `B`.
* 02:211 "In particular, for $k=0$ the coarse-grained matrix $\cgm_m(V)=\Hess H_m(V)$" → for
  `F.cgm m` at every level (`m = 0` by definition).
* 02:211-212 "The whole right side of~\eqref{e.composed} equals the whole right side of~\eqref{e.cgm} for
  the single step from~$U_{m-1}$" → `F.cgmFrom k m = F.cgmFrom (m-1) m`.
* 02:162, 186, 219 (the `ObservedUpTo` clauses at every level) → `M2.ObservedAll K`.
Users: t.maxwellflow, t.flow, c.clock, t.expansion (`ObservedAll`), l.torusmoment (`cgm_m(1) = Hess H_m(1)`);
M5, M6. -/
def Stmt (N : ℕ) (ε : ℝ) (K : Construction N ε) : Prop :=
  (∀ (F : Flow K) (k m : ℕ) (hm : F.Def m) (hk : k < m),
    F.TransRegular k m hm hk ∧
    (∀ U : F.Fine k, IsSmoothT (fun V' => F.tauKM k m hm hk U V')) ∧
    (∀ (V : Field (Torus (F.side m)) (SU N)) (B : Field (Torus (F.side m)) (Lie N)),
      vHess (F.energyAt m hm) V B = F.cgmFrom k m hm hk V B ∧
      F.cgmFrom k m hm hk V B = F.cgmFrom (m - 1) m hm (Nat.sub_one_lt_of_lt hk) V B)) ∧
  (∀ (F : Flow K) (m : ℕ) (hm : F.Def m) (V : Field (Torus (F.side m)) (SU N))
    (B : Field (Torus (F.side m)) (Lie N)), F.cgm m hm V B = vHess (F.energyAt m hm) V B) ∧
  ObservedAll K

end Composed

/-! ## l.torusmoment (05:34-91) -/

namespace TorusMoment

/-- The scalar kernel of the second derivative at the flat field of `S̄_m` on `ℤ⁴` (05:46, "The second
derivative of~$\bar S_m$ at the flat field on~$\Z^4$"): `S̄_m` regarded as the formal sum of its terms on
`ℤ⁴` (04:16; `Flow.sbarTerm` at the scale `s = 1`, `U = exp A`), differentiated term by term
at `A = 0` (M1 `dirDeriv`), and its scalar part (Core `scalarPart`, as Core `LocalTerms.kernel`). The
paper's kernel when the termwise derivatives are summable, which `Stmt` asserts. -/
def sbarKernel {ε : ℝ} {K : Construction N ε} (F : Flow K) (m : ℕ) (hm : F.Def m) : Kern :=
  scalarPart fun e e' X Y => ∑' i, dirDeriv (F.sbarTerm m hm 1 i) 0 ![e, e'] ![X, Y]

/-- **Lemma l.torusmoment** (The coarse-grained coefficient on the torus, 05:38-46). There are `c, C > 0`
(depending only on `N` and the construction) such that for every flow and every level `m` where `U_m`
is defined:
* "$\bar a_0=\beta$" → `F.abar 0 = F.βs 0`;
* (e.pererror) → `|ā_m - β_m| ≤ C β_m exp(-c (L/ℓ_m)/(1 + (log β_m)²))`, `L/ℓ_m = F.side m`;
* "For every $j\ge0$ the right side is at most $C(N,j)\beta_m^{-j}$" → `∀ j, ∃ C_j` (after `c, C`), and
  hence `|ā_m - β_m| ≤ C_j β_m^{-j}`;
* "The second derivative of~$\bar S_m$ at the flat field on~$\Z^4$ has the Maxwell coefficient~$\beta_m$"
  → the termwise second derivatives of the terms of `S̄_m` at `A = 0` are absolutely summable, the terms
  are `C²` along slices at `A = 0`, and `(sbarKernel F m).HasMaxwell β_m` (M1 `Kern.HasMaxwell`).
* The objects of the moment are the paper's (05:49-51, 05:86-90), per
  level: `F.TransRegular 0 m` for `m ≥ 1` (02:219, so `F.cgm m` is the paper's minimum); every block of
  `cgm_m(1)` is a real multiple of the identity (05:51, Schur's lemma), the multiple being `blockScalar`
  (so `ā_m` reads the paper's numbers `cgm_m(1)(e,f)`); and the termwise second derivative of `S̄_m` on
  `ℤ⁴` acts in the same way on each component, with the coefficient `sbarKernel` (05:86-90).
Differences: `ā_m` is `F.abar`, defined through `F.cgm m (1)`; that it is the paper's
coefficient is p.composed (`ObservedAll`), not a hypothesis here. The scalar blocks of each single term
`a_X(θ_z ·)` (13:26, M5 l.localmatrix, which reuses the argument) are not stated: they follow from M1
`Commutant`. Users: t.maxwellflow, c.clock, x.remainder, p.onestep, p.contraction, x.fvariance (in the form
`∃ C, ∀ F m`). -/
def Stmt (N : ℕ) (ε : ℝ) (K : Construction N ε) : Prop :=
  ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
    (∀ (F : Flow K) (h0 : F.Def 0), F.abar 0 h0 = F.βs 0) ∧
    (∀ (F : Flow K) (m : ℕ) (hm : F.Def m),
      |F.abar m hm - F.βs m| ≤
        C * F.βs m * Real.exp (-(c * ((F.side m : ℕ) : ℝ) / (1 + Real.log (F.βs m) ^ 2)))) ∧
    (∀ j : ℕ, ∃ Cj : ℝ, 0 < Cj ∧ ∀ (F : Flow K) (m : ℕ) (hm : F.Def m),
      C * F.βs m * Real.exp (-(c * ((F.side m : ℕ) : ℝ) / (1 + Real.log (F.βs m) ^ 2))) ≤
          Cj * F.βs m ^ (-(j : ℝ)) ∧
        |F.abar m hm - F.βs m| ≤ Cj * F.βs m ^ (-(j : ℝ))) ∧
    ∀ (F : Flow K) (m : ℕ) (hm : F.Def m),
      (∀ h : 0 < m, F.TransRegular 0 m hm h) ∧
      (∀ (e e' : Link (Torus (F.side m))) (X Y : Lie N),
        bilinOf (F.cgm m hm 1) (atLink e X) (atLink e' Y) =
          blockScalar (F.cgm m hm 1) e e' * inner ℝ X Y) ∧
      (∀ i, SmoothSlicesAt 2 (F.sbarTerm m hm 1 i) 0) ∧
      (∀ (e e' : Link ℤ) (X Y : Lie N),
        Summable fun i => |dirDeriv (F.sbarTerm m hm 1 i) 0 ![e, e'] ![X, Y]|) ∧
      (∀ (e e' : Link ℤ) (X Y : Lie N),
        ∑' i, dirDeriv (F.sbarTerm m hm 1 i) 0 ![e, e'] ![X, Y] =
          sbarKernel F m hm e e' * inner ℝ X Y) ∧
      (sbarKernel F m hm).HasMaxwell (F.βs m)

end TorusMoment

end Section2

section Section6

open MeasureTheory Matrix
open scoped ENNReal NNReal ComplexOrder MatrixOrder


/-! ## l.quadratic (06:81-101) -/

namespace QuadForm

/-- **`‖F‖_(4)`** of a form of degree two (06:85, "$\|F\|_{(4)}\coloneqq\sup_e\sum_{e'}(1+|e-e'|)^4\,
|F(e,e')|$"), `|F(e,e')|` the operator norm of the bilinear coefficient (as in M1 `Form.wnorm`), in
`[0,∞]`. For a scalar kernel it is M1 `Kern.norm4`. -/
def formNorm4 (F : Form N 2) : ℝ≥0∞ :=
  ⨆ e : Link ℤ, ∑' e' : Link ℤ,
    ENNReal.ofReal ((1 + (ldist e e' : ℝ)) ^ 4) * (‖F ![e, e']‖₊ : ℝ≥0∞)

/-- **The real coefficient** `k(e,e')` of a form of degree two (06:10, "all operators of this section
act in the same way on each component of a field"; 06:95, "Since the Lie algebra is irreducible, $F$ acts
in the same way on each component"): the scalar part (Core `scalarPart`, the average of `F(e,e')[t_a,t_a]`
over an orthonormal basis). For a form invariant under conjugation by constants,
`F(e,e')[X,Y] = k(e,e')⟨X,Y⟩` (a statement, `Stmt`); the Maxwell coefficient `π(F)` of the form is that of
`k` (M1 `Kern.HasMaxwell`), as for local actions (`LocalAction.HasMaxwell`, Core `LocalTerms.kernel`). -/
def formKern (F : Form N 2) : Kern :=
  scalarPart fun e e' X Y => F ![e, e'] ![X, Y]

/-- **Lemma l.quadratic** (Quadratic forms, 06:81-91) and the remark 06:103.
Clause map:
* 06:83 "Let $F$ be a symmetric quadratic form which vanishes on gradients and is invariant under
  translations, the symmetries of~$\Z^4$ and conjugation by constants, and suppose that
  $\|F\|_{(4)}<\infty$" → `F : Form N 2` with `IsSymm`, `VanishesOnGrad`, `TransInv`, `SymInv`,
  `ConjInv`, `formNorm4 F ≠ ⊤`.
* 06:95 (proof) "$F$ acts in the same way on each component" → `F(e,e')[X,Y] = k(e,e')⟨X,Y⟩`.
* "Then its Maxwell coefficient $\pi(F)$ satisfies $|\pi(F)|\le C\|F\|_{(4)}$,
  $|\hat F(k)-\pi(F)\hat K_0(k)|\le C\|F\|_{(4)}|k|^4$" → the Maxwell coefficient exists (`∃ π`), and every
  Maxwell coefficient (it is unique) satisfies both bounds, for every real `k`.
* 06:103 "For every $\nu>0$ we have $\|F\|_{(4)}\le C(\nu)\|F\|_\nu$" → second conjunct.
* The same for scalar kernels (M1 `Quadratic.Stmt`, cited, not restated) → third conjunct: the kernels of
  local actions (`LocalAction.HasMaxwell`, Core `LocalTerms.kernel`) are scalar, and so is `formKern F`.
Differences: the form is Lie valued. `C` is fixed before `F` (shape `N`). Users: p.onestep, l.torusmoment, l.curls, l.scaling, l.flowseries, t.contraction,
x.pertstep, x.pertconv. -/
def Stmt (N : ℕ) : Prop :=
  (∃ C : ℝ, 0 < C ∧ ∀ F : Form N 2, F.IsSymm → F.VanishesOnGrad → F.TransInv → F.SymInv →
    F.ConjInv → formNorm4 F ≠ ⊤ →
      (∀ (e e' : Link ℤ) (X Y : Lie N), F ![e, e'] ![X, Y] = formKern F e e' * inner ℝ X Y) ∧
      (∃ π : ℝ, (formKern F).HasMaxwell π) ∧
      ∀ π : ℝ, (formKern F).HasMaxwell π → |π| ≤ C * (formNorm4 F).toReal ∧
        ∀ k : Dir → ℝ, mnorm ((formKern F).symbolK k - (π : ℂ) • symbolK0 k) ≤
          C * (formNorm4 F).toReal * kEuc k ^ 4) ∧
  (∀ ν : ℝ, 0 < ν → ∃ Cν : ℝ, 0 < Cν ∧ ∀ F : Form N 2, formNorm4 F ≤ ENNReal.ofReal Cν * F.wnorm ν) ∧
  _root_.YMFlow.Quadratic.Stmt

end QuadForm

/-! ## x.quadeven (06:93-101, from the proof of l.quadratic) -/

namespace QuadEven

/-- The second moment `sup_e Σ_{e'} (1 + |e - e'|)² |F(e,e')|` of a form of degree two, in `[0,∞]`
("or a finite second moment"). -/
def secondMoment (F : Form N 2) : ℝ≥0∞ :=
  ⨆ e : Link ℤ, ∑' e' : Link ℤ,
    ENNReal.ofReal ((1 + (ldist e e' : ℝ)) ^ 2) * (‖F ![e, e']‖₊ : ℝ≥0∞)

/-- The inversion `x ↦ -x` of `ℤ⁴` (06:96, "The reflection $x\mapsto-x$ reverses every link"): the point
symmetry with the identity permutation and all four reflections. -/
def inversion : PointSym := (1, fun _ => true)

/-- **x.quadeven** (06:93-101, the proof of l.quadratic, as l.curls uses it at 06:373-374: "which holds if
$F$ is invariant under $x\mapsto-x$, by the proof of Lemma~\ref{l.quadratic}").
A translation invariant form `F` of degree two which vanishes on gradients, is invariant under `x ↦ -x`
(M1 `Form.pull`), and has `‖F‖_ν < ∞` for some `ν > 0` or a finite second moment, satisfies
`|F̂(k,-k)| ≤ C|k|²` for all real `k`, with `C` depending on `F`: the symbol `F̂(k_1,k_2)` (S6
`Form.symbol`, `k_2 = -k` given, `k_1 = k`) on every pair of vectors `v_1, v_2 ∈ ℂ⁴` and every pair of
elements of the Lie algebra (componentwise; no conjugation invariance).
Differences: the bound is stated for all `k` (it is the near-zero bound of 06:374, and away from zero
`F̂` is bounded). User: l.curls. -/
def Stmt (N : ℕ) : Prop :=
  ∀ F : Form N 2, F.TransInv → F.VanishesOnGrad → F.pull inversion = F →
    ((∃ ν : ℝ, 0 < ν ∧ F.wnorm ν ≠ ⊤) ∨ secondMoment F ≠ ⊤) →
    ∃ C : ℝ, ∀ (k : Dir → ℝ) (v : Fin 2 → Dir → ℂ) (Xs : Fin 2 → Lie N),
      ‖Form.symbol (l := 1) F (fun _ => -k) v Xs‖ ≤ C * kEuc k ^ 2 * (∏ s, ‖v s‖) * ∏ s, ‖Xs s‖

end QuadEven

/-! ## l.curls (06:371-422) -/

namespace Curls

/-- **Lemma l.curls** (Factorisation through the curl, 06:371-378). The degree is written `l + 1` with
`l ≥ 1` (the paper's `l ≥ 2`), so that the symbol `F̂` (S6 `Form.symbol`) applies.
Clause map:
* "Let $l\ge2$ and $\nu>0$, and let $F$ be a translation invariant form of degree~$l$ with
  $\|F\|_\nu<\infty$ which vanishes on gradients" → `TransInv`, `wnorm ν ≠ ⊤`, `VanishesOnGrad`.
* "If $l=2$, suppose also that $|\hat F(k,-k)|\le C|k|^2$ near $k=0$, which holds if $F$ is invariant under
  $x\mapsto-x$, by the proof of Lemma~\ref{l.quadratic}" → for degree two, `F` invariant under `x ↦ -x`
  (M1 `Form.pull`, `QuadEven.inversion`; the case x.quadeven supplies) or `∃ C' ρ > 0` with the bound for
  `|k| < ρ`, on all vectors and Lie elements (the form of x.quadeven).
* "Then there is a translation invariant form~$\mathcal F$ of degree~$l$ in plaquette fields, depending
  linearly on~$F$, with $F(A_1,\ldots,A_l)=\mathcal F(\curl A_1,\ldots,\curl A_l)$ for finitely supported
  $A_s$, and $\|\mathcal F\|_{\nu'}\le C\|F\|_\nu$, where $\nu'>0$ and~$C$ depend only on $l$ and~$\nu$" →
  a family over `N` of linear maps `Φ`, chosen before `ν` (the construction 06:380-422 is one formula with
  integer coefficients in position space, independent of the rate; P3 l.actions chooses its map before `ν`);
  `∃ ν' C` before `N` (they do not depend on `N`); `PForm.TransInv`, `PForm.Factorises`, the norm bound.
  `Φ` is linear on all forms: the paper's map is linear on the subspace of the forms of the hypotheses (for
  some rate) and extends.
* "If $F$ has real coefficients or is invariant under conjugation by constants, then so is~$\mathcal F$" →
  `ConjInv` is inherited; real coefficients are automatic (the forms are real valued).
Users: l.completion, l.scaling. -/
def Stmt : Prop :=
  ∀ l : ℕ, 1 ≤ l → ∃ Φ : (N : ℕ) → (Form N (l + 1) →ₗ[ℝ] PForm N (l + 1)),
    ∀ ν : ℝ, 0 < ν → ∃ ν' C : ℝ, 0 < ν' ∧ 0 < C ∧ ∀ (N : ℕ) (F : Form N (l + 1)),
      F.TransInv → F.wnorm ν ≠ ⊤ → F.VanishesOnGrad →
        (l = 1 → F.pull QuadEven.inversion = F ∨ ∃ C' ρ : ℝ, 0 < ρ ∧ ∀ k : Dir → ℝ, kEuc k < ρ →
          ∀ (v : Fin (l + 1) → Dir → ℂ) (Xs : Fin (l + 1) → Lie N),
            ‖Form.symbol F (fun _ => -k) v Xs‖ ≤ C' * kEuc k ^ 2 * (∏ s, ‖v s‖) * ∏ s, ‖Xs s‖) →
        (Φ N F).TransInv ∧ PForm.Factorises F (Φ N F) ∧
        (Φ N F).wnorm ν' ≤ ENNReal.ofReal C * F.wnorm ν ∧ (F.ConjInv → (Φ N F).ConjInv)

end Curls

/-! ## l.completion (06:424-444) -/

namespace Completion

/-- **Lemma l.completion** (Local actions with given derivatives, 06:426-431).
Clause map:
* "Let $l\ge2$ and $\nu>0$, and let $F$ be a symmetric form of degree~$l$ with $\|F\|_\nu<\infty$ which
  vanishes on gradients and is invariant under translations, the symmetries of~$\Z^4$ and conjugation by
  constants" → the hypotheses on `F : Form N l`.
* "There is a local action~$W$, depending linearly on~$F$" → a linear map `A` from forms to families
  `(a_X)`, chosen before `ν` (as `Φ` of l.curls; P3 l.actions chooses its map before `ν`; linear on all
  forms, by extension from the subspace of the hypotheses), and a `LocalAction` (Paper `Perturbative`: local terms which are gauge invariant, smooth,
  invariant under the symmetries, vanish at the flat field) whose family is `A F`.
* "whose derivatives of the orders $1,\ldots,l-1$ at the flat field vanish and whose derivative of order~$l$
  is~$F$" → M1 `coverForm` (the termwise derivatives of the formal sum), absolutely summable
  (`CoverFormSummable`) for the orders `1, …, l`.
* "Its functions~$a_X$ can be chosen such that
  $\sum_X\exp(\nu'd(X))\,\|a_X\|_{C^j}\le C(N,l,j,\nu)\,\|F\|_\nu$ for every~$j$, with
  $\nu'=\nu'(N,l,\nu)>0$" → the constants of the type `LocalAction N ν' (C_j ‖F‖_ν)` (the bound of Core
  `LocalTerms.summable`, with `d(X)` the Core's `dOrigin`), `ν'` and `C_j` fixed before `F`.
User: l.actions (P3). -/
def Stmt (N : ℕ) : Prop :=
  ∀ l : ℕ, ∀ hl : 2 ≤ l, ∃ A : Form N l →ₗ[ℝ] (Finset (Link ℤ) → Field ℤ (SU N) → ℝ),
    ∀ ν : ℝ, 0 < ν → ∃ ν' : ℝ, 0 < ν' ∧ ∃ Cs : ℕ → ℝ, (∀ j, 0 < Cs j) ∧
      ∀ F : Form N l, F.IsSymm → F.wnorm ν ≠ ⊤ → F.VanishesOnGrad → F.TransInv → F.SymInv →
        F.ConjInv →
        ∃ W : LocalAction N ν' (fun j => Cs j * (F.wnorm ν).toReal),
          W.a = A F ∧
          (∀ (k : ℕ), 1 ≤ k → k ≤ l → ∀ es : Fin k → Link ℤ, CoverFormSummable W.a k es) ∧
          (∀ (k : ℕ) (hk : 1 ≤ k), k < l → coverForm W.a k hk = 0) ∧
          coverForm W.a l (le_trans one_le_two hl) = F

end Completion

/-! ## l.km (06:204-262) -/

namespace KmAll

/-- Parts (i) and (ii) of l.km, and the domain of the linear model, for one kernel `Kk` (the form `K_m`,
`m ≤ ∞`) and the symbol `G` of its operator `G_m` (`Ĝ_m`, or `Ĝ_∞`), with the constants `c, ν, C`:
* (i) where `|h(k)|² ≠ 0`: `C_m = ΠĜ_mΠ` (`Kern.transInv`), `c|h|⁻² ≤ Ĝ_m ≤ C|h|⁻²` (Loewner order),
  `|Ĝ_m - |h|⁻²| ≤ C`;
* (ii) (e.class) with `η = c` and the rate `ν` (`InClass`), the decay `|K_m(e,e')| ≤ Ce^{-3ν|e-e'|}`
  (06:256), `cK̂_0 ≤ K̂_m ≤ CK̂_0` (06:229) and `|K̂_m - K̂_0| ≤ C|k|⁴` for every real `k`, an analytic
  extension `Kc` of `Ǩ_m` (M1 `checkMat`) to the strip `|Im k_α| < 4ν` bounded by `C`, together with the
  `2π`-periodic analytic extension `Kh` of `K̂_m` (as M1 `Analytic` part (d); `K̂_m = e^{ik/2}Ǩ_m e^{-ik/2}`
  entrywise, so the two are equivalent up to the constant), invariance under the symmetries of `ℤ⁴`,
  Maxwell coefficient one;
* the domain (the clauses of `KmDomain`): summable rows, `C_m` integrable on `[-π,π]⁴`, and
  `C_m h = 0`, `C_mK̂_m = K̂_mC_m = Π` at `k ≠ 0` of `[-π,π]⁴`. -/
def Body (c ν C : ℝ) (Kk : Kern) (G : (Dir → ℝ) → Matrix Dir Dir ℂ) : Prop :=
  (∀ k : Dir → ℝ, hsq k ≠ 0 →
    Kk.transInv k = piK k * G k * piK k ∧
    (c : ℂ) • (((hsq k : ℂ)⁻¹) • (1 : Matrix Dir Dir ℂ)) ≤ G k ∧
    G k ≤ (C : ℂ) • (((hsq k : ℂ)⁻¹) • (1 : Matrix Dir Dir ℂ)) ∧
    mnorm (G k - ((hsq k : ℂ)⁻¹) • (1 : Matrix Dir Dir ℂ)) ≤ C) ∧
  InClass c ν Kk ∧
  (∀ e e' : Link ℤ, |Kk e e'| ≤ C * Real.exp (-(3 * ν * (ldist e e' : ℝ)))) ∧
  (∀ k : Dir → ℝ, (c : ℂ) • symbolK0 k ≤ Kk.symbolK k ∧ Kk.symbolK k ≤ (C : ℂ) • symbolK0 k ∧
    mnorm (Kk.symbolK k - symbolK0 k) ≤ C * kEuc k ^ 4) ∧
  (∃ Kc Kh : (Dir → ℂ) → Matrix Dir Dir ℂ,
    _root_.YMFlow.Analytic.HoloOn Kc (stripS (4 * ν)) ∧
    _root_.YMFlow.Analytic.HoloOn Kh (stripS (4 * ν)) ∧
    (∀ k ∈ stripS (4 * ν), mnorm (Kc k) ≤ C ∧ mnorm (Kh k) ≤ C) ∧
    (∀ α : Dir, ∀ k ∈ stripS (4 * ν),
      Kh (_root_.YMFlow.Analytic.shift2pi α k) = Kh k) ∧
    ∀ k : Dir → ℝ, Kh (realK k) = Kk.symbolK k ∧
      Kc (realK k) = checkMat (Kk.symbolK k) (realK k)) ∧
  Kk.SymInv ∧ Kk.HasMaxwell 1 ∧
  (∀ e : Link ℤ, Summable (Kk e)) ∧
  (∀ i i' : Dir, IntegrableOn (fun k => Kk.transInv k i i') kbox) ∧
  ∀ k ∈ kbox, k ≠ 0 →
    Kk.transInv k *ᵥ hvec k = 0 ∧ Kk.transInv k * Kk.symbolK k = piK k ∧
      Kk.symbolK k * Kk.transInv k = piK k

/-- **Lemma l.km** (The forms `K_m`, 06:208-220).
Clause map (`p = K.params`, `K_m = Kseq p m`, `Ĝ_m = Ghat b r m`):
* "There are $c,\nu>0$ and~$C$ such that the following holds for all $m,n\ge0$" → `∃ c ν C` (with `c ≤ 1`,
  since (e.class) is defined for `η ≤ 1`), then `∀ m n`.
* (i), (ii) → `Body c ν C K_m Ĝ_m`; "$|\hat G_{m+n}-\hat G_m|\le Cb^{-2m}$" where `|h|² ≠ 0`.
* (iii) "$\|K_{m+n}-K_m\|_\nu\le Cb^{-m}$" → M1 `Kern.wnorm ν` of the difference.
* (iv) "The limit $K_\infty$ satisfies (i) and~(ii), with the limit~$\hat G_\infty$ of the symbols~$\hat
  G_m$, and $(K_\infty)'=K_\infty$" → the limits exist (S6 `IsKinf`, `IsGhatInf`), and for **every** pair of
  limits: `Body c ν C K_∞ Ĝ_∞`, `K_∞' = K_∞` (M1 `Kern.prime`), and the rates
  `‖K_m - K_∞‖_ν ≤ Cb^{-m}`, `|Ĝ_∞ - Ĝ_m| ≤ Cb^{-2m}` (the limits of (iii) and (i)). `K_∞` is unique.
  `Ĝ_∞` is unique only where every `Ĝ_m` is the paper's value (`IsGhatInf` reads `G` only at the `k` with
  `∀ m, InDm b m k`; at `k = 0` any value is a limit): the second conjunct puts
  every `k` with `|h(k)|² ≠ 0` in this domain, so `Ĝ_∞` is unique there, and `Body` and the rates read
  `G` only there.
* `K.KmDomain` (read by x.covexp, 05:17-21) → first conjunct.
* The domain of `Ĝ_m` (06:206, 06:231-240): for every `m`, every real `k`
  with `|h(k)|² ≠ 0` is in M1's `𝒟_m` (`InDm`: no denominator `D_z(k)` of `Ĝ_m` vanishes) → second
  conjunct.
Differences: the claims of (ii) on the symbol (Loewner bounds, decay `3ν`) are those of the proof
(06:229, 06:256) which the users quote as (ii) (05:134, 09:458, 11:297, 13:191, 13:240). Users: x.covexp,
x.sigma, p.onestep, p.local, t.contraction, l.smoothing, l.thirdstep, l.slope, l.localcoeff, x.pertstep,
x.pertconv, x.pertlimits, x.critfield, x.halving, x.detinterp, x.blocksymbols, l.flowseries, l.lift,
l.scaling, x.maxwellsymbol, l.maxwell; M3, M5, M6 (the same limit for each). -/
def Stmt (N : ℕ) (ε : ℝ) (K : Construction N ε) : Prop :=
  K.KmDomain ∧
  (∀ (m : ℕ) (k : Dir → ℝ), hsq k ≠ 0 → InDm K.b m (realK k)) ∧
  ∃ c ν C : ℝ, 0 < c ∧ c ≤ 1 ∧ 0 < ν ∧ 0 < C ∧
    (∀ m n : ℕ,
      Body c ν C (Kseq K.params m) (fun k => Ghat K.b K.r m (realK k)) ∧
      (∀ k : Dir → ℝ, hsq k ≠ 0 →
        mnorm (Ghat K.b K.r (m + n) (realK k) - Ghat K.b K.r m (realK k)) ≤
          C * ((K.b : ℝ)⁻¹) ^ (2 * m)) ∧
      (Kseq K.params (m + n) - Kseq K.params m).wnorm ν ≤ ENNReal.ofReal (C * ((K.b : ℝ)⁻¹) ^ m)) ∧
    (∃ Kinf : Kern, IsKinf K.params Kinf) ∧
    (∃ G : (Dir → ℝ) → Matrix Dir Dir ℂ, IsGhatInf K.params G) ∧
    ∀ (Kinf : Kern) (G : (Dir → ℝ) → Matrix Dir Dir ℂ), IsKinf K.params Kinf → IsGhatInf K.params G →
      Body c ν C Kinf G ∧ Kinf.prime K.params = Kinf ∧
      ∀ m : ℕ, (Kseq K.params m - Kinf).wnorm ν ≤ ENNReal.ofReal (C * ((K.b : ℝ)⁻¹) ^ m) ∧
        ∀ k : Dir → ℝ, hsq k ≠ 0 →
          mnorm (G k - Ghat K.b K.r m (realK k)) ≤ C * ((K.b : ℝ)⁻¹) ^ (2 * m)

end KmAll

/-! ## l.lift (06:321-353) -/

namespace LiftAll

/-- The right side of (e.longlift) for the forms `Km` (`K_m`, with the transverse inverse `C_m`) and `Kmj`
(`K_{m+j}`): `C_m(k) T̂_j(k)* K̂_{m+j}(ℓ_jk) B̂(ℓ_jk)`. For `Km = Kseq p m`, `Kmj = Kseq p (m+j)` it is M1
`Lift.longlift p m j`; for `m = ∞` both are `K_∞`. -/
def longliftOf (p : BlockParams) (Km Kmj : Kern) (j : ℕ) (B : Field ℤ ℝ) (k : Dir → ℝ) : Dir → ℂ :=
  Km.transInv k *ᵥ ((That p.b p.r j (realK k))ᴴ *ᵥ
    (Kmj.symbolK (((p.b : ℝ) ^ j) • k) *ᵥ fourierField B (((p.b : ℝ) ^ j) • k)))

/-- The conclusions (i)-(iii) of l.lift for the forms `Km`, `Kmj` and the kernel `Jmj` (`J_{m,j}`), with
the constants `c, C`; the body of M1 `Lift.Body` with these objects in place of `K_m`, `K_{m+j}`,
`J_{m,j}` (for finite `m` it is `Lift.Body p c C m j`). -/
def BodyOf (p : BlockParams) (c C : ℝ) (Km Kmj Jmj : Kern) (j : ℕ) : Prop :=
  (∀ B : Link ℤ →₀ ℝ, ∃ (A : Field ℤ ℝ) (ψ : Pt ℤ → ℝ),
    Memℓ2 A ∧ (∀ φ : Pt ℤ →₀ ℝ, l2inner A (gradFin φ) = 0) ∧
    Jmj.act ⇑B = A + grad ψ ∧
    (∀ i : Dir, IntegrableOn (fun k => longliftOf p Km Kmj j B k i) kbox) ∧
    (∀ e : Link ℤ, A e = ((2 * Real.pi) ^ 4)⁻¹ *
      (∫ k in kbox, ewave k e.1 * longliftOf p Km Kmj j B k e.2).re) ∧
    (∀ e : Link ℤ, |A e| ≤ C * ((p.b : ℝ)⁻¹) ^ j * ∑ f ∈ B.support, |B f|) ∧
    ∀ (x : Pt ℤ) (i i' : Dir),
      |A (x + unit i', i) - A (x, i)| ≤ C * ((p.b : ℝ)⁻¹) ^ (2 * j) * ∑ f ∈ B.support, |B f|) ∧
  ∀ e f : Link ℤ, |Jmj e f| ≤
    C ^ j * Real.exp (-(c * (pdist e.1 (coarseZ (p.b ^ j) f.1) : ℝ) / (p.b : ℝ) ^ j))

/-- **Lemma l.lift** (Long steps, 06:321-333) for `m ∈ {0,1,…,∞}`.
Clause map: "Let $m\in\{0,1,\ldots,\infty\}$, $j\ge0$, and let $B$ be a finitely supported field at scale
$\ell_{m+j}$" → `∀ j`, every finite `m` (`J_{m,j} = Jmulti`), and every `K_∞` with `IsKinf`
(`J_{∞,j} = J_∞^j`, S6 `Jinfj`; `C_∞` and `K_{∞+j}` from `K_∞`), every finitely supported `B`; (i), (ii),
(iii) → `BodyOf` (as M1 `Lift.Body`: `A = ΠJ_{m,j}B` given by its properties, (e.longlift) as the Fourier
inversion formula with integrable entries). One pair `c, C` for all `m ≤ ∞`.
Differences: none beyond those of M1 `Lift` (recorded there). Users: l.scaling, x.pertlimits, x.thirdgauge,
x.halving. -/
def Stmt (N : ℕ) (ε : ℝ) (K : Construction N ε) : Prop :=
  ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ j : ℕ,
    (∀ m : ℕ, BodyOf K.params c C (Kseq K.params m) (Kseq K.params (m + j)) (Jmulti K.params m j) j) ∧
    ∀ Kinf : Kern, IsKinf K.params Kinf → BodyOf K.params c C Kinf Kinf (Jinfj K.params Kinf j) j

end LiftAll

/-! ## l.scaling (06:446-507) -/

namespace ScalingAll

/-- The coefficient sums of `J^*F` converge absolutely (06:453, "The assumptions on~$F$ in each part imply
that the sums which define $J_{m,j}^*F$ converge absolutely"). -/
def AbsConv (J : Kern) {l : ℕ} (F : Form N l) : Prop :=
  ∀ fs : Fin l → Link ℤ, Summable fun es : Fin l → Link ℤ => ‖(∏ s, J (es s) (fs s)) • F es‖

/-- The kernels `J_{m,j}`, `m ∈ {0,1,…,∞}` (06:289-291, 06:450): M1 `Jmulti p m j` for finite `m`, and
`J_∞^j` (S6 `Jinfj`) for every `K_∞` with `IsKinf`. -/
def JFam (p : BlockParams) (j : ℕ) : Set Kern :=
  {J | (∃ m : ℕ, J = Jmulti p m j) ∨ ∃ Kinf : Kern, IsKinf p Kinf ∧ J = Jinfj p Kinf j}

/-- Part (i) of l.scaling (06:455-456): degree `l + 1 ≥ 3`, `F` translation invariant, vanishing on
gradients, `‖F‖_ν < ∞` ⇒ absolute convergence, `J^*_{m,j}F` translation invariant and vanishing on gradients
(the Fourier transform of `J^*F` is the paper's only for a translation invariant
form, and its users x.pertconv, 08:360-388, and t.contraction, 10:373-385, apply the lemma again to `J^*F`),
`‖J^*_{m,j}F‖_{ν'} ≤ Ce^{-cj}‖F‖_ν`, and the Fourier transform (S6 `Form.symbol`, on all vectors and Lie
elements) at most `Cb^{j(4-2(l+1))}‖F‖_ν`. -/
def PartI (N : ℕ) (p : BlockParams) : Prop :=
  ∀ l : ℕ, 2 ≤ l → ∀ ν : ℝ, 0 < ν → ∃ c ν' C : ℝ, 0 < c ∧ 0 < ν' ∧ 0 < C ∧
    ∀ (j : ℕ) (J : Kern), J ∈ JFam p j → ∀ F : Form N (l + 1), F.TransInv → F.VanishesOnGrad →
      F.wnorm ν ≠ ⊤ →
        AbsConv J F ∧ (formPullK J F).TransInv ∧ (formPullK J F).VanishesOnGrad ∧
        (formPullK J F).wnorm ν' ≤ ENNReal.ofReal (C * Real.exp (-(c * j))) * F.wnorm ν ∧
        ∀ (ks : Fin l → Dir → ℝ) (v : Fin (l + 1) → Dir → ℂ) (Xs : Fin (l + 1) → Lie N),
          ‖Form.symbol (formPullK J F) ks v Xs‖ ≤
            C * ((p.b : ℝ)⁻¹) ^ (j * (2 * (l + 1) - 4)) * (F.wnorm ν).toReal *
              (∏ s, ‖v s‖) * ∏ s, ‖Xs s‖

/-- Part (ii) of l.scaling under `‖F‖_ν < ∞` (06:457): degree two, `F` symmetric, invariant under
translations, the symmetries of `ℤ⁴` and conjugation by constants, vanishing on gradients ⇒ `J^*F` has
these properties, a finite norm at the rate `ν'` and the same Maxwell coefficient as `F`, and if that
coefficient vanishes, `‖J^*_{m,j}F‖_{ν'} ≤ Ce^{-cj}‖F‖_ν`. The symbol bound under `‖F‖_ν < ∞` is
`PartII4` (`‖F‖_(4) ≤ C(ν)‖F‖_ν`, l.quadratic 06:103). -/
def PartII (N : ℕ) (p : BlockParams) : Prop :=
  ∀ ν : ℝ, 0 < ν → ∃ c ν' C : ℝ, 0 < c ∧ 0 < ν' ∧ 0 < C ∧
    ∀ (j : ℕ) (J : Kern), J ∈ JFam p j → ∀ F : Form N 2, F.IsSymm → F.TransInv → F.SymInv →
      F.ConjInv → F.VanishesOnGrad → F.wnorm ν ≠ ⊤ →
        AbsConv J F ∧ (formPullK J F).IsSymm ∧ (formPullK J F).TransInv ∧ (formPullK J F).SymInv ∧
        (formPullK J F).ConjInv ∧ (formPullK J F).VanishesOnGrad ∧ (formPullK J F).wnorm ν' ≠ ⊤ ∧
        (∀ π : ℝ, (QuadForm.formKern F).HasMaxwell π →
          (QuadForm.formKern (formPullK J F)).HasMaxwell π) ∧
        ((QuadForm.formKern F).HasMaxwell 0 →
          (formPullK J F).wnorm ν' ≤ ENNReal.ofReal (C * Real.exp (-(c * j))) * F.wnorm ν)

/-- Part (ii) of l.scaling under `‖F‖_(4) < ∞` only (06:457, last sentence): the same Maxwell coefficient,
and if it vanishes, the symbol of `J^*_{m,j}F` is at most `Cb^{-2j}|k|⁴‖F‖_(4)`, "with $C$ depending only
on~$N$" (fixed before everything else).
The inherited properties (06:457 "Then $J_{m,j}^*F$ has these properties",
06:502 "The other properties are inherited directly", and the exponential bound of `J`): `J^*F` is
symmetric, invariant under translations, the symmetries of `ℤ⁴` and conjugation by constants, vanishes on
gradients and has `‖J^*F‖_(4) < ∞`. They make the Maxwell coefficient and the symbol of `J^*F` (read
through `QuadForm.formKern`, which takes a trace, and `HasMaxwell`, which tests the rows at the origin) the
paper's objects for the inputs with `‖F‖_(4) < ∞` only, for which `PartII` is not available.
Note for t.contraction (06:457): where 10:375 uses them
("By Lemma~\ref{l.scaling}(ii) the form $J_m^*F_m$ satisfies the assumptions as well"), they are now also
here; they still follow from `PartII` at the rate `ν = c(log β_m)^{-2}` of 10:352 with `QuadForm` (second
conjunct). `PartII4` serves the bounds uniform in `m` (10:385-389). -/
def PartII4 (N : ℕ) (p : BlockParams) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ (j : ℕ) (J : Kern), J ∈ JFam p j → ∀ F : Form N 2, F.IsSymm → F.TransInv →
    F.SymInv → F.ConjInv → F.VanishesOnGrad → QuadForm.formNorm4 F ≠ ⊤ →
      AbsConv J F ∧ (formPullK J F).IsSymm ∧ (formPullK J F).TransInv ∧ (formPullK J F).SymInv ∧
      (formPullK J F).ConjInv ∧ (formPullK J F).VanishesOnGrad ∧ QuadForm.formNorm4 (formPullK J F) ≠ ⊤ ∧
      (∀ π : ℝ, (QuadForm.formKern F).HasMaxwell π → (QuadForm.formKern (formPullK J F)).HasMaxwell π) ∧
      ((QuadForm.formKern F).HasMaxwell 0 → ∀ k : Dir → ℝ,
        mnorm ((QuadForm.formKern (formPullK J F)).symbolK k) ≤
          C * ((p.b : ℝ)⁻¹) ^ (2 * j) * kEuc k ^ 4 * (QuadForm.formNorm4 F).toReal)

/-- Part (iii) of l.scaling (06:459-462), for `m ≤ ∞` (M1 `ScalingConst` for finite `m`): absolute
convergence when `Σ exp(ν max_i|e_i|)|F| < ∞`, and if this sum is at most one and `F` vanishes on
gradients, `|J^*_{m,j}F(f_1,…,f_l)| ≤ Cb^{-jl}` and `Σ exp(ν' max_i|f_i|)|J^*_{m,j}F| ≤ Ce^{-cj}`. -/
def PartIII (N : ℕ) (p : BlockParams) : Prop :=
  ∀ l : ℕ, 1 ≤ l → ∀ ν : ℝ, 0 < ν → ∃ c ν' C : ℝ, 0 < c ∧ 0 < ν' ∧ 0 < C ∧
    ∀ (j : ℕ) (J : Kern), J ∈ JFam p j → ∀ F : Form N l,
      (F.onorm ν ≠ ⊤ → AbsConv J F) ∧
      (F.VanishesOnGrad → F.onorm ν ≤ 1 →
        (∀ fs : Fin l → Link ℤ, ‖formPullK J F fs‖ ≤ C * ((p.b : ℝ)⁻¹) ^ (j * l)) ∧
        (formPullK J F).onorm ν' ≤ ENNReal.ofReal (C * Real.exp (-(c * j))))

/-- Part (iv) of l.scaling (06:464): `|J_m(e,f) - J_∞(e,f)| ≤ Cb^{-m}e^{-c|e-bf|}`, and for `‖F‖_ν < ∞`
absolute convergence and `‖J_m^*F - J_∞^*F‖_{ν'} ≤ Cb^{-m}‖F‖_ν` (one step, M1 `Jseq`, S6 `Jinf`). -/
def PartIV (N : ℕ) (p : BlockParams) : Prop :=
  ∀ l : ℕ, 1 ≤ l → ∀ ν : ℝ, 0 < ν → ∃ c ν' C : ℝ, 0 < c ∧ 0 < ν' ∧ 0 < C ∧
    ∀ Kinf : Kern, IsKinf p Kinf → ∀ m : ℕ,
      (∀ e f : Link ℤ, |Jseq p m e f - Jinf p Kinf e f| ≤
        C * ((p.b : ℝ)⁻¹) ^ m * Real.exp (-(c * (pdist e.1 (coarseZ p.b f.1) : ℝ)))) ∧
      ∀ F : Form N l, F.wnorm ν ≠ ⊤ →
        AbsConv (Jseq p m) F ∧ AbsConv (Jinf p Kinf) F ∧
        (formPullK (Jseq p m) F - formPullK (Jinf p Kinf) F).wnorm ν' ≤
          ENNReal.ofReal (C * ((p.b : ℝ)⁻¹) ^ m) * F.wnorm ν

/-- **Lemma l.scaling** (Scaling, 06:446-466) for `m ∈ {0,1,…,∞}`.
Clause map: "There are $c,\nu'>0$ and~$C$, depending only on $N$, $l$ and~$\nu$" → in each part `∃ c ν' C`
after `l` and `ν` (and after the construction); the standing hypothesis "$F$ vanishes on gradients" in
(i)-(iii); (i) → `PartI`; (ii) → `PartII` (under `‖F‖_ν < ∞`) and `PartII4` (the inherited properties with
`‖J^*F‖_(4) < ∞`, the Maxwell coefficient and the symbol bound, under `‖F‖_(4) < ∞`, with `C`
depending only on `N`); (iii) → `PartIII`; (iv) → `PartIV`.
The kernels `J_{m,j}`, `m ≤ ∞`: `JFam`. "converge absolutely" → `AbsConv` in each part.
Differences: in (ii) the list of inherited properties includes the vanishing on gradients (the standing
hypothesis), which the users need to apply l.quadratic to `J^*F` and which follows from `J` mapping
gradients to gradients (l.fluctuation, M1 `Fluctuation`); (iv) is stated without the hypothesis that `F`
vanishes on gradients (its proof, 06:506, does not use it). The Maxwell coefficient of a form is that of
`QuadForm.formKern` (l.quadratic). Users: p.perturbative ((i), (ii), (iv), via x.pertconv,
which has the edge; 08:360-388), p.local ((iii)), t.contraction ((ii)), x.pertconv, l.localcoeff ((iv)),
l.manysteps ((iii); M1 `ManySteps`, finite `m` only: M1 `Scaling`, contained in `PartIII`). -/
def Stmt (N : ℕ) (ε : ℝ) (K : Construction N ε) : Prop :=
  PartI N K.params ∧ PartII N K.params ∧ PartII4 N K.params ∧ PartIII N K.params ∧ PartIV N K.params

end ScalingAll

/-! ## x.maxwellsymbol (06:529-539) -/

namespace MaxwellSymbol

/-- `𝓘(k) = (k_1² + k_2²)|k|⁻² e^{-|k|²}` (06:519), Euclidean `|k|`; its periodisation enters `D_m`. -/
def Iflat (k : Dir → ℝ) : ℝ :=
  ((k 0) ^ 2 + (k 1) ^ 2) / (∑ i, k i ^ 2) * Real.exp (-(∑ i, k i ^ 2))

/-- `𝓘_m = ȟ_2²(Ĝ_m)_{11} + ȟ_1²(Ĝ_m)_{22}` (06:516), at real momenta (M1 `hcheck`, `Ghat`; the
directions `e_1`, `e_2` are the indices `0`, `1`). -/
def Isym (p : BlockParams) (m : ℕ) (k : Dir → ℝ) : ℂ :=
  hcheck (realK k) 1 ^ 2 * Ghat p.b p.r m (realK k) 0 0 +
    hcheck (realK k) 0 ^ 2 * Ghat p.b p.r m (realK k) 1 1

/-- `D_m = 𝓘_m - Σ_{n ∈ ℤ⁴} 𝓘(· + 2πn)` (06:535). -/
def Dsym (p : BlockParams) (m : ℕ) (k : Dir → ℝ) : ℂ :=
  Isym p m k - ∑' n : Pt ℤ, ((Iflat fun i => k i + 2 * Real.pi * n i : ℝ) : ℂ)

/-- **x.maxwellsymbol** (Step 3 of the proof of l.maxwell, 06:529-539, with the analytic structure of
Step 3 of l.km): "with $I_m$, $I$ and $D_m=I_m-\sum_nI(\cdot+2\pi n)$, we have
$|\partial^\alpha D_m(k)|\le C(N)|k|^{-3}$ for $|\alpha|\le5$, all~$m$, and $k\in[-\pi,\pi]^4\setminus\{0\}$" →
`∃ C`, the periodisation converges absolutely, and for all `m` and `k ∈ [-π,π]⁴ \ {0}`: `D_m` is `C⁵` at
`k` and its derivatives of orders `i ≤ 5` (Mathlib `iteratedFDeriv`, equivalent to the partial
derivatives up to a factor depending on `i`) are at most `C|k|⁻³`.
Also from Step 3 (06:537, "$|\partial D_m|\le C|k|^{2-i}+C$", and 06:535, "a periodic function"): the
finer bound `C(1 + |k|^{2-i})`, which Step 4 uses on the sphere `|k| = ε` (06:543, order `≤ 4`, `Cε^{-2}`;
the bound `C|k|⁻³` alone gives boundary terms `O(1)` there), and the `2π`-periodicity of `D_m` in every
direction (06:541, the boundary terms at `k_4 = ±π` cancel). The convergence and the periodicity are stated
off the poles `k ∈ 2πℤ⁴` (`|h(k)|² ≠ 0`): at a pole `𝓘` and `Ĝ_m` are
Lean's values of a division by zero, not the paper's. The faces `k_4 = ±π` of Step 4 are off the poles.
User: l.maxwell. -/
def Stmt (N : ℕ) (ε : ℝ) (K : Construction N ε) : Prop :=
  ∃ C : ℝ, 0 < C ∧
    (∀ k : Dir → ℝ, hsq k ≠ 0 →
      Summable fun n : Pt ℤ => Iflat fun i => k i + 2 * Real.pi * n i) ∧
    (∀ (m : ℕ) (k : Dir → ℝ) (α : Dir), hsq k ≠ 0 →
      Dsym K.params m (k + Pi.single α (2 * Real.pi)) = Dsym K.params m k) ∧
    ∀ m : ℕ, ∀ k ∈ kbox, k ≠ 0 →
      ContDiffAt ℝ 5 (Dsym K.params m) k ∧
      ∀ i : ℕ, i ≤ 5 → ‖iteratedFDeriv ℝ i (Dsym K.params m) k‖ ≤ C * kEuc k ^ (-3 : ℤ) ∧
        ‖iteratedFDeriv ℝ i (Dsym K.params m) k‖ ≤ C * (1 + kEuc k ^ ((2 : ℤ) - i))

end MaxwellSymbol

/-! ## l.maxwell (05:211-225; proof 06:509-551) -/

namespace MaxwellCone

/-- The lower bound in a cone of l.maxwell (05:222-224): there are `0 < ε_* ≤ 1/8` and `R_*` such that for
all `m`, all real `R ≥ R_*`, every plaquette `p` in the plane of `e_1`, `e_2` and every `x ∈ ℤ⁴` with
`|x_i| ≤ ε_*R` (`i ≤ 3`) and `|x_4 - R| ≤ ε_*R`, `E[(curl A)(p)(curl A)(p+x)] ≥ 1/(4π²R⁴)`; the covariance
is M1 `curlCov` of the covariance kernel of `C_m` (as in M1 `Maxwell`). -/
def Cone (N : ℕ) (ε : ℝ) (K : Construction N ε) : Prop :=
  ∃ εs Rs : ℝ, 0 < εs ∧ εs ≤ 1 / 8 ∧ 0 < Rs ∧
    ∀ (m : ℕ) (R : ℝ), Rs ≤ R → ∀ y x : Pt ℤ,
      (∀ i : Dir, i ≠ 3 → |(x i : ℝ)| ≤ εs * R) → |(x 3 : ℝ) - R| ≤ εs * R →
        1 / (4 * Real.pi ^ 2 * R ^ 4) ≤
          curlCov (covKernel (Kseq K.params m).transInv) (y, plane12) (y + x, plane12)

/-- The covariance of the curls at `p` and `p + x`, `p` in the plane of `e_1`, `e_2`, is the Fourier pairing
`⟨curl*1_p, C_m curl*1_{p+x}⟩` (06:514, Step 1 of the proof of l.maxwell: "By~\eqref{e.legendre},
polarisation and Lemma~\ref{l.km}(i), the covariance of $(\curl A)(p)$ and $(\curl A)(p+x)$ is ..."), for
every `x ∈ ℤ⁴`; M1 `Maxwell` states it only for `x = Re_4`. The form in which 13:390-393 (M6
l.separatedtest, "The number $\ip{f_p}{C_mf_{p+x}}$ is the covariance ...") reads the cone. -/
def Pairing (N : ℕ) (ε : ℝ) (K : Construction N ε) : Prop :=
  ∀ (m : ℕ) (y x : Pt ℤ),
    curlCov (covKernel (Kseq K.params m).transInv) (y, plane12) (y + x, plane12) =
      fourierPair (Kseq K.params m).transInv (curlTest (y, plane12)) (curlTest (y + x, plane12))

/-- **Lemma l.maxwell** (Maxwell covariance at large distance, 05:215-225).
Clause map: the first sentence ("$|\E[(\curl A)(p)(\curl A)(p+Re_4)]-1/(\pi^2R^4)|\le C/R^5$ ... for all
$m\ge0$ and all integers $R\ge1$") is M1 `Maxwell.Stmt` (cited, not restated); the second sentence (the cone
lower bound) → `Cone`, with real `R ≥ R_*` (the paper's `R` is not required to be an integer).
Also: `K.KmDomain` (first conjunct; l.km, so that the Fourier
integrals of `covKernel C_m` are the paper's covariance, 06:514), and `Pairing` (06:514; user 13:390-393).
Users: t.xi.cov (P7, 05:233-237); M6 l.separatedtest (13:390-393). -/
def Stmt (N : ℕ) (ε : ℝ) (K : Construction N ε) : Prop :=
  K.KmDomain ∧ _root_.YMFlow.Maxwell.Stmt N ε K ∧ Cone N ε K ∧ Pairing N ε K

end MaxwellCone

end Section6

end M2

end YMFlow
