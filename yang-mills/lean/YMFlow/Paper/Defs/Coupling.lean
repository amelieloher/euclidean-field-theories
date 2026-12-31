module

public import YMFlow.Paper.Defs.HS
public import YMFlow.Paper.Defs.Perturbative

/-!
# The running coupling and the covariances of local functions

The paper, sections/01-results.tex:120-153, 211-218 and 05-proofs.tex:10-30, 112-162.

* `σ_m` by (e.sigma) (05:125-128): `σ_m² = (N²-1)/2 · E[(curl A)(p)²]²` for the real Gaussian field
  with energy `½⟨A, K_m A⟩`, i.e. M1 `gammaM … m 0`. It is the standard deviation of `½|(curl A)(p)|²`
  in the linear model with coefficient one (01:127-129), and `σ_m = v̄_{m,0}^{1/2}` by (e.covleading).
* The coefficients `v̄_{m,j}` of (e.covexp) are characterised by their property (`IsCovExpansion`);
  the formulas (e.normalising) give `c_m`, `c'_m` from them and from `s_m`, `s'_m` (`normalisingC`,
  `normalisingC'`); Section 1 characterises `c_m`, `c'_m` by the expansion of `1/g_m`
  (`IsNormalising`, 01:138-142, "the only ones for which"), and says that `σ_m`, `c_m`, `c'_m` converge
  (`CouplingNumbersConverge`, 01:142).
* `1/g_m = σ_m cgm_{*,m}^{1/2} + c_m + c'_m/(σ_m cgm_{*,m}^{1/2})` ((e.gm) 01:133-136), for given
  sequences `c_m`, `c'_m`.
* Local functions of Theorem t.expansion and the number `v_{m,0}` (01:213-217).

The characterising predicates contain the paper's setting: the exit data (`ExitSetting`), the levels
`m ≤ M` defined, the law of `U_m` a law of the subsection s.hs, and the domain of the formulas they read
(`KmDomain` for `σ_m` and the covariance `C_m` of the linear model, `0 < σ_m`, `0 < cgm_{*,m} < ⊤`, local
functions with integrable products), so that no trivial object satisfies them.
-/

@[expose] public section

noncomputable section

open MeasureTheory
open scoped ENNReal

namespace YMFlow

variable {N : ℕ} {ε : ℝ}

/-- **The domain of the linear model** at every scale (Lemma l.km, 06:208-220; its M1 forms
Statements/Kernels.lean, `KmStrip` (4.12) and `Legendre` (4.4)): for every `m` the form `K_m` (M1 `Kseq`)
is in the class (e.class) with some `0 < η ≤ 1` and rate `ν > 0` (M1 `InClass`: symmetric, invariant
under the translations, `‖K_m‖_ν ≤ η⁻¹`, `η‖curl A‖² ≤ ⟨A,K_mA⟩ ≤ η⁻¹‖curl A‖²`); its rows are summable
(so that the periodic kernel `K_m^{Λ_m}`, M1 `perKern`, a `tsum`, is the paper's sum over the periodic
images, 01:174); the entries of its transverse inverse `C_m(k)` (M1 `Kern.transInv`) are integrable on
`[-π,π]⁴` (so that the Fourier integrals of `covKernel`, read by `σ_m` and `quadCov`, are the paper's);
and for `k ≠ 0` in `[-π,π]⁴` (where `h(k) ≠ 0`) `C_m(k)` vanishes on `h(k)` and inverts `K̂_m(k)` on its
complement, `C_m K̂_m = K̂_m C_m = Π` (06:31, "the matrix which vanishes on~$h(k)$ and inverts $\hat K(k)$
on its complement"), so that M1's formula is the paper's transverse inverse. The paper proves all of
it (l.km(i), (ii); the transverse inverse and (e.legendre), 06:31-35). Statements reading `perKern` of
`K_m` (`Flow.Ktransported`), `σ_m`, the covariance `C_m` or `quadCov` assert it.
-/
def Construction.KmDomain (K : Construction N ε) : Prop :=
  ∀ m : ℕ,
    (∃ η ν : ℝ, 0 < η ∧ η ≤ 1 ∧ 0 < ν ∧ InClass η ν (Kseq K.params m)) ∧
    (∀ e : Link ℤ, Summable (Kseq K.params m e)) ∧
    (∀ i i' : Dir, MeasureTheory.IntegrableOn (fun k => (Kseq K.params m).transInv k i i') kbox) ∧
    ∀ k ∈ kbox, k ≠ 0 →
      Matrix.mulVec ((Kseq K.params m).transInv k) (hvec k) = 0 ∧
      (Kseq K.params m).transInv k * (Kseq K.params m).symbolK k = piK k ∧
      (Kseq K.params m).symbolK k * (Kseq K.params m).transInv k = piK k

/-- `σ_m² = (N²-1)/2 · E[(curl A)(p)²]²` ((e.sigma) 05:125-128), with `E[(curl A)(p)²] = γ_m(0)` for the
real centred Gaussian field with energy `½⟨A, K_m A⟩` (covariance the transverse inverse `C_m`; M1
`gammaM`), `p` the plaquette at the origin in the plane of `e_1`, `e_2`. -/
def Construction.sigmaSq (K : Construction N ε) (m : ℕ) : ℝ :=
  ((N : ℝ) ^ 2 - 1) / 2 * gammaM K.params m 0 ^ 2

/-- `σ_m = (σ_m²)^{1/2}` ((e.normalising) 05:118), the paper's number under `KmDomain`; the paper proves
`σ_m > 0` (01:126, 05:120), which every statement dividing by it asserts. -/
def Construction.sigma (K : Construction N ε) (m : ℕ) : ℝ := Real.sqrt (K.sigmaSq m)

/-- A smooth gauge invariant function of finitely many links of `ℤ⁴` (01:213, Theorem t.expansion; 05:12,
(e.covexp)): it depends only on the links of a finite set `X`, is smooth in them (Core `IsCk ⊤`), and is
gauge invariant. -/
def IsLocalObs (F : Field ℤ (SU N) → ℝ) : Prop :=
  ∃ X : Finset (Link ℤ), DependsOn F (X : Set (Link ℤ)) ∧ IsCk ((⊤ : ℕ∞) : WithTop ℕ∞) F X ∧ GaugeInv F

/-- The function on the torus of side `L`: `F` evaluated at the periodic extension of the field
(01:213, "evaluated at the periodic extension of the field"). -/
def torusObs (L : ℕ+) (F : Field ℤ (SU N) → ℝ) (U : Field (Torus L) (SU N)) : ℝ := F (periodic L U)

/-- The gradient `∂F` of a function on the torus, as a vector field. -/
def gradField {L : ℕ+} (F : Field (Torus L) (SU N) → ℝ) :
    Field (Torus L) (SU N) → Field (Torus L) (Lie N) :=
  fun U e => lieGrad F U e

/-- The coefficients `D²F(1)[u_a at e, u_b at f]` of the second derivative at the flat field of a
function of the links of the finite set `X` (Core `derivX`), `0` off `X`. -/
def quadCoeff (F : Field ℤ (SU N) → ℝ) (X : Finset (Link ℤ)) (e f : Link ℤ) (a b : LieIdx N) : ℝ :=
  if he : e ∈ X then if hf : f ∈ X then
    derivX F X 1 2 ![Pi.single ⟨e, he⟩ (lieBasis N a), Pi.single ⟨f, hf⟩ (lieBasis N b)]
  else 0 else 0

/-- `Cov[½D²F(1)[A,A], ½D²F'(1)[A,A]]` for the Gaussian field `A` whose components in the basis are
independent with the covariance `C_m` (the linear model with coefficient one at the scale `ℓ_m`;
01:217, "The number $v_{m,0}$ is the covariance of the quadratic parts of $F$ and~$F'$"; (e.covleading)
05:17-20): by Wick's rule `½ Σ P(α,β) C(β,γ) P'(γ,δ) C(δ,α)`, with `C((e,a),(f,b)) = δ_{ab} C_m(e,f)`,
the sums over the links of the finite sets `X`, `X'` on which `F`, `F'` depend (the paper's number when
`F`, `F'` depend only on the links of `X`, `X'`; links of `X` on which `F` does not depend have zero
coefficients), and when `C_m` is the paper's covariance (`KmDomain`, which statements reading `quadCov`
assert). The quadratic parts vanish on gradients (01:217), so the covariance does not depend on the
gradient part of `A`. -/
def Construction.quadCov (K : Construction N ε) (m : ℕ) (F F' : Field ℤ (SU N) → ℝ)
    (X X' : Finset (Link ℤ)) : ℝ :=
  (1 / 2) * ∑ e ∈ X, ∑ f ∈ X, ∑ g ∈ X', ∑ h ∈ X', ∑ a : LieIdx N, ∑ b : LieIdx N,
    quadCoeff F X e f a b * covKernel (Kseq K.params m).transInv f g *
      quadCoeff F' X' g h b a * covKernel (Kseq K.params m).transInv h e

namespace Flow

variable {K : Construction N ε} (F : Flow K)

/-- `1/g_m = σ_m cgm_{*,m}^{1/2} + c_m + c'_m/(σ_m cgm_{*,m}^{1/2})` ((e.gm) 01:133-136), for sequences
`c_m`, `c'_m`. The paper's number when `0 < σ_m` and `0 < cgm_{*,m} < ⊤` (then `cgm_{*,m}` is real and
positive), which every statement reading it asserts. -/
def gInv (cs cs' : ℕ → ℝ) (m : ℕ) (hm : F.Def m) : ℝ :=
  K.sigma m * Real.sqrt (F.cgmStar m hm).toReal + cs m +
    cs' m / (K.sigma m * Real.sqrt (F.cgmStar m hm).toReal)

/-- The coupling `g_m` at scale `ℓ_m` (01:133-136), under the conditions of `gInv` and `1/g_m > 0` (the
paper's coupling is positive, 05:158), which every statement reading it asserts. -/
def gm (cs cs' : ℕ → ℝ) (m : ℕ) (hm : F.Def m) : ℝ := 1 / F.gInv cs cs' m hm

end Flow

/-- `c_m`, `c'_m` are the normalising numbers of Section 1 (01:138-141, "The numbers $c_m$ and~$c'_m$
are the only ones for which, for each fixed~$m$, as $\beta\to\infty$ and uniformly in the allowed
sides~$L$, $1/g_m=\beta-m\kappa\log b-\frac{51}{121}\frac{m\kappa^2\log b}\beta+O_m(\beta^{-2})$"), for
the exit data `δ`, `j`, in the paper's setting: `(δ, j)` are exit data (`ExitSetting` for some `β̄`), and
for every `m` there are `C` and `β₀` such that for every `β ≥ β₀`, the exit level `M ≥ m`, every allowed
side and every history, `U_m` is defined, its law is a law of the subsection s.hs, `0 < σ_m`,
`0 < cgm_{*,m} < ⊤` (the domain of (e.gm)), and the bound holds (uniformly also in the histories, which
the paper does not name because the bound holds for all of them); `σ_m` is read under `KmDomain`. The
uniqueness ("the only ones") is a statement of the paper (05:186-190), not part of this property. -/
def Construction.IsNormalising (K : Construction N ε) (δ : ℝ) (j : ℕ) (cs cs' : ℕ → ℝ) : Prop :=
  (∃ βbar : ℝ, K.ExitSetting δ j βbar) ∧ K.KmDomain ∧
  ∀ m : ℕ, ∃ C β₀ : ℝ, ∀ β : ℝ, β₀ ≤ β → ∀ M : ℕ, K.IsExitLevel δ β M → m ≤ M →
    ∀ F : Flow K, F.IsExitFlow j β M → ∃ hm : F.Def m,
      (IsHSLaw (F.law m hm) ∧ 0 < K.sigma m ∧ 0 < F.cgmStar m hm ∧ F.cgmStar m hm < ⊤) ∧
      |F.gInv cs cs' m hm - (β - m * kappa N * Real.log K.b -
        51 / 121 * (m * kappa N ^ 2 * Real.log K.b) / β)| ≤ C * β ^ (-2 : ℤ)

/-- The numbers `σ_m`, `c_m` and `c'_m` converge as `m → ∞` (01:142, "The numbers $\sigma_m$, $c_m$ and
$c'_m$ depend only on $N$, on the block average and on~$m$, they converge as $m\to\infty$"), with
`σ_m` read under `KmDomain`. -/
def Construction.CouplingNumbersConverge (K : Construction N ε) (cs cs' : ℕ → ℝ) : Prop :=
  K.KmDomain ∧ (∃ s : ℝ, Filter.Tendsto K.sigma Filter.atTop (nhds s)) ∧
  (∃ c : ℝ, Filter.Tendsto cs Filter.atTop (nhds c)) ∧
  ∃ c' : ℝ, Filter.Tendsto cs' Filter.atTop (nhds c')

/-- The coefficients `v̄_{m,0}, …, v̄_{m,q}` of (e.covexp) (05:12-16) for the smooth gauge invariant local
functions `F`, `F'` and the exit data `δ`, `j`, `β̄` (`ExitSetting`): they do not depend on `β` and `L`
(they are indexed by `m` alone), they converge as `m → ∞`, and for every `β ≥ β̄`, the exit level `M`,
every allowed side, every history and every `m ≤ M`, `U_m` is defined, its law is a probability measure
and `F`, `F'` and `FF'` (at the periodic extension) are integrable for it (05:12-16, "$\cov_m$";
these are the conditions under which `covM` is the covariance; the law of the flow is a
probability measure by construction, here it is stated), and
`|β_m² cov_m[F,F'] - Σ_{i≤q} v̄_{m,i} β_m^{-i}| ≤ C β_m^{-q-1}` (`cov_m` is M1 `covM`). The coefficients
are characterised by this property (an asymptotic expansion in `β_m⁻¹` at each fixed `m`). That `v̄_{m,0}`
is the covariance of the quadratic parts ((e.covleading), `quadCov`) and that the constant does not
depend on `δ` (05:27) are statements of the paper, not part of this property. -/
def Construction.IsCovExpansion (K : Construction N ε) (δ : ℝ) (j : ℕ) (βbar : ℝ)
    (F F' : Field ℤ (SU N) → ℝ) (q : ℕ) (vbar : ℕ → ℕ → ℝ) : Prop :=
  K.ExitSetting δ j βbar ∧ IsLocalObs F ∧ IsLocalObs F' ∧
  (∀ i, i ≤ q → ∃ lim : ℝ, Filter.Tendsto (fun m => vbar m i) Filter.atTop (nhds lim)) ∧
  ∃ C : ℝ, ∀ β : ℝ, βbar ≤ β → ∀ M : ℕ, K.IsExitLevel δ β M →
    ∀ Fl : Flow K, Fl.IsExitFlow j β M → ∀ m, m ≤ M → ∃ hm : Fl.Def m,
      (IsProbabilityMeasure (Fl.law m hm) ∧ Integrable (torusObs (Fl.side m) F) (Fl.law m hm) ∧
        Integrable (torusObs (Fl.side m) F') (Fl.law m hm) ∧
        Integrable (fun U => torusObs (Fl.side m) F U * torusObs (Fl.side m) F' U) (Fl.law m hm)) ∧
      |Fl.βs m ^ 2 * covM Fl m hm F F' - ∑ i ∈ Finset.range (q + 1), vbar m i * Fl.βs m ^ (-(i : ℤ))| ≤
        C * Fl.βs m ^ (-((q : ℤ) + 1))

/-- `ρ(U(p))` for the plaquette `p` at the origin in the plane of `e_1`, `e_2`, on `ℤ⁴` (M1 `plaqFn 0`). -/
abbrev plaqRhoZ : Field ℤ (SU N) → ℝ := plaqFn 0

/-- `c_m = s_m + v̄_{m,1}/(2v̄_{m,0})` ((e.normalising) 05:116-119), from the coefficients `v̄` of
(e.covexp) for `F = F' = ρ(U(p))` and the numbers `a_{m,h}` of p.perturbative. The paper's number when
`v̄_{m,0} > 0` (05:120, "$\bar v_{m,0}$ has a positive lower bound"), which statements reading it
assert. -/
def normalisingC (N b : ℕ) (a : ℕ → ℕ → ℝ) (vbar : ℕ → ℕ → ℝ) (m : ℕ) : ℝ :=
  sSeq N b a m + vbar m 1 / (2 * vbar m 0)

/-- `c'_m = s'_m - 3v̄_{m,1}²/(8v̄_{m,0}²) + v̄_{m,2}/(2v̄_{m,0})` ((e.normalising) 05:116-119), under the
condition `v̄_{m,0} > 0` of `normalisingC`. -/
def normalisingC' (N b : ℕ) (a : ℕ → ℕ → ℝ) (vbar : ℕ → ℕ → ℝ) (m : ℕ) : ℝ :=
  sSeq' N b a m - 3 * vbar m 1 ^ 2 / (8 * vbar m 0 ^ 2) + vbar m 2 / (2 * vbar m 0)

end YMFlow
