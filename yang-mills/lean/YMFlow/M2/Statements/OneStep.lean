module

public import YMFlow.M2.Statements.Flow
public import YMFlow.Paper.Defs.S10
public import YMFlow.Paper.Defs.Formal
public import YMFlow.M1.Statements.Step
public import YMFlow.M1.Statements.Compare

/-!
# M2 statements: the energy at every scale, one step, the comparison

Sections 4, 7 and 9 of the paper (`04-energy.tex`, `07-large.tex`, `09-onestep.tex`): twelve nodes,
one namespace `YMFlow.M2.<Name>` and one `Stmt` each (shape `N ε K`), in the order of the paper's proof:

| node | namespace | paper |
|---|---|---|
| t.energy | `Energy` | Theorem 4.2, 04:74-82 |
| l.start | `Start` | Lemma 4.5, 04:161-164 |
| p.onestep | `OneStep` | Proposition 4.6, 04:170-183 |
| l.smallball | `SmallBall` | Lemma 7.6, 07:352-361 |
| l.gaussaverage | `GaussAverage` | Lemma 9.1, 09:27-35 |
| x.gaussequation | `GaussEquation` | 09:110-146 |
| l.byparts | `BypartsP` | Lemma 9.3, 09:150-157 |
| l.hsequation | `HSEquation` | Lemma 9.4, 09:206-217 |
| l.polynomials | `Polynomials` | Lemma 9.5, 09:249-257 |
| p.comparison | `Comparison` | Proposition 9.6, 09:299-307 |
| l.onevent | `OnEvent` | Lemma 9.7, 09:311-317 |
| x.jensen | `JensenP` | (e.jensen), 09:181-186 |

**Conventions.**
* *The data of Section 9* (09:13-20): `c`, `C_j`, `q`, actions
  `W F m hm : Fin (q+1) → LocalAction N c Cj` depending on the flow and the level, and `u`, with
  `M2.OneStepDataWith K q W u CW CR` (`u ≥ 1/2`, part (ii) of d.admissible for `K = D²W_0(1)` with the constant
  `CW`, and the remainder `𝓡` of (e.data) of order `u` with the constants `CR D ε₁` of d.order).
  `c`, `C_j`, `q`, `u`, `CW`, `CR` are universally quantified before every
  constant, which may depend on them ("the constants depend only on N, q and the constants in Definition d.order
  for 𝓡", 09:15-16), and the actions `W` after the constants, so that one constant serves all data with these
  bounds. `M2.oneStepData_iff` gives `OneStepDataWith` from `OneStepData`. At a level `m` with `U_{m+1}` defined (`hm1 : F.Def (m+1)`) the data are `W F m hm1.prev`.
* *The objects of the data* (09:22): on the tori, `Γ = torusGamma K (W 0) (side (m+1)) (side m)`
  (`Γ^Λ`), `J = jmapT … (W 0).kernel` (`J^Λ`, applied by `applyJT`), `Y_j = torusYj K W H j`, `𝓡 =
  remainderR`, the expectation over `Z` = M1 `gaussExpT Γ`; on `ℤ⁴` `PsiDerivZ` and `remGaussTerm`
  with `(W 0).kernel.jmap`, `.gamma`, `.prime` and a realisation `(P, Z)` of the Gaussian field
  (M1 `IsCentredGaussianField`, for every realisation). `H : HaarChart N` is the exponential chart (the density
  `υ`); every chart is allowed.
* *The setting of (e.event)* (09:51-63) is M1 `EventSetting F m hm1 c₁ χ₀ D` (the cube `Y` with centre `o`,
  the event `𝒰`, the gauge `g`, the fields `B = S.Bfld`, `A = S.Afld`, the cutoff `χ`, `⟨f⟩ = S.avg f`), the
  true conditional law, which does not depend on the data; `c₁` (`LogRadius`) and the cutoff `χ₀`
  (`CutoffSpec`) are fixed objects, quantified before the thresholds. `‖·‖_{p,𝒰}` is
  `normPU (F.law (m+1) hm1) S.𝒰 p`.
* *Constants*: the paper's `ε` is `ε₁`; thresholds `β_m ≥ C(…)` are `∃ A₀`
  after the parameters they depend on; the floors on `β_m` are `C₀`.
* Sums of derivatives on `ℤ⁴` are `tsum`s; each statement asserts in its conclusion the smoothness,
  summability and integrability under which they are the paper's.
* *Domains*: every conditional average
  `⟨g⟩` of a statement is a genuine conditional expectation (`AvgIntegrable`), every argument of `‖·‖_{p,𝒰}` is
  a.e. measurable for the law of `U_{m+1}` on `𝒰`, every covariance `gaussCovT` is the paper's
  (`GaussCovDomain`), the double sum of `remGaussTerm` is the expectation of the sum (`RemGaussAbsSummable`,
  as `OnestepSummable` in Common), and the squared derivatives of l.gaussaverage are a.e. measurable. These are
  conclusions, not hypotheses.

**Interface.** p.onestep concludes `M2.OnestepOfOrder` (`(e.onestep)` of order `u+1/2`), which is exactly the
second hypothesis of p.contraction (P5); with `onestepDerivZ` and `OnestepSummable` it is in `Common` (job
M2INT, merged with P5's `FlowOnestepOfOrder`).
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace YMFlow

namespace M2

variable {N : ℕ} {ε : ℝ}

/-! ## New definitions -/

/-- `cov[g(Z), h(Z)]` for the centred Gaussian field `Z` on a torus with covariance `Γ` on each component
(M1 `gaussExpT`): `E[gh] - E[g]E[h]`; the covariance with respect to `Z` for given `B` of 09:254. The paper's
when `Γ` is positive semidefinite and `g`, `h`, `gh` are integrable. -/
def gaussCovT {L : ℕ+} (Γ : Link (Torus L) → Link (Torus L) → ℝ) (g h : Field (Torus L) (Lie N) → ℝ) :
    ℝ :=
  gaussExpT (N := N) Γ (fun Z => g Z * h Z) - gaussExpT (N := N) Γ g * gaussExpT (N := N) Γ h

/-- A coarse field on a torus, supported in the cube `Y` of radius `R`, "regarded" as a field on `ℤ⁴`
(09:297, 09:322-325, 09:385-389): its values on the links of the cube with centre `o` (a lift of the centre of
`Y`) and radius `R` in `ℤ⁴`, zero elsewhere. For `2R+1` less than the side this is the cube `Y`. -/
def cubeLift {L : ℕ+} (o : Pt ℤ) (R : ℕ) (B : Field (Torus L) (Lie N)) : Field ℤ (Lie N) :=
  fun e => if InCube o R e.1 ∧ InCube o R e.tgt then B (projLink L e) else 0

/-- A point of the cube of side `d` with corner `o` of a torus (07:356, "a cube `Y` of side at most
`(log β_m)^D`"): `o + z` with `0 ≤ z_α ≤ d`. The side counts the links along an edge, so the cube has
`(d+1)^4` points and at most `4(d+1)^4` links (07:390). Every integer side is allowed;
the centred cube of radius `R` of M1 `InCubeT` is the cube with corner `o - R` and side `2R`. -/
def InCubeSideT {L : ℕ+} (o : Pt (Torus L)) (d : ℕ) (x : Pt (Torus L)) : Prop :=
  ∃ z : Pt ℤ, (∀ α, 0 ≤ z α ∧ z α ≤ (d : ℤ)) ∧ x = o + proj L z

/-- A link of the cube of side `d` with corner `o` (`InCubeSideT`): both endpoints in the cube. -/
def LinkOfCubeSideT {L : ℕ+} (o : Pt (Torus L)) (d : ℕ) (e : Link (Torus L)) : Prop :=
  InCubeSideT o d e.1 ∧ InCubeSideT o d e.tgt

/-- **The covariance `gaussCovT Γ g h` is the paper's** (09:144, 09:254): `Γ` is
positive semidefinite (`CovPSDT`, so that the law of the coordinates is the Gaussian one, not Mathlib's
fallback), and `g`, `h` and `gh` are integrable for this law. Without it `gaussCovT Γ g g` is `0` when `g` and
`g²` are not integrable (probe M2A4A). -/
def GaussCovDomain {L : ℕ+} (Γ : Link (Torus L) → Link (Torus L) → ℝ) (g h : Field (Torus L) (Lie N) → ℝ) :
    Prop :=
  CovPSDT N Γ ∧ Integrable (fun x => g (fieldOfCoord x)) (multivariateGaussian 0 (covMatT (N := N) Γ)) ∧
    Integrable (fun x => h (fieldOfCoord x)) (multivariateGaussian 0 (covMatT (N := N) Γ)) ∧
    Integrable (fun x => g (fieldOfCoord x) * h (fieldOfCoord x)) (multivariateGaussian 0 (covMatT (N := N) Γ))

/-- **The average `⟨g⟩(V)` is a genuine conditional expectation at `V`** (
09:104, `⟨f⟩ = E[χ f(A,B) | U_{m+1}]`): the integrand `χ g(A, B)` of M1 `EventSetting.avg` is integrable for the
conditional law `P̃_V` (M1 `condLaw`). -/
def AvgIntegrable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {K : Construction N ε} {F : Flow K}
    {m : ℕ} {hm1 : F.Def (m + 1)} {c₁ : ℝ} {χ₀ : ℝ → ℝ} {D : ℝ} (S : EventSetting F m hm1 c₁ χ₀ D)
    (g : Field (Torus (F.side m)) (Lie N) → Field (Torus (F.side (m + 1))) (Lie N) → E)
    (V : Field (Torus (F.side (m + 1))) (SU N)) : Prop :=
  Integrable (fun p => S.chi p.1 V • g (S.Afld p.1 V) (S.Bfld V)) (F.condLaw m hm1 V)

/-- **The expectation of the derivative of `B ↦ E[𝓡(JB+Z)]` is that of the sum** (
04:185, 09:40; the clause of `OnestepSummable` in Common): the integrals of the absolute values of the
summands `Π_r J(e'_r, e_r) D^l𝔯_i(JB+Z)(e')[X]` of `remGaussTerm` are summable over `(i, e')`. With the
integrability of each summand the sum of the expectations is then the expectation of the sum (Mathlib
`hasSum_integral_of_summable_integral_norm`). -/
def RemGaussAbsSummable {K : Construction N ε} (F : Flow K) (m : ℕ) (hm : F.Def m) {c : ℝ} {Cj : ℕ → ℝ}
    {q : ℕ} (W : Fin (q + 1) → LocalAction N c Cj) {Ω₀ : Type} [MeasurableSpace Ω₀] (P : Measure Ω₀)
    (Z : Ω₀ → Field ℤ (Lie N)) (J : Kern) {l : ℕ} (B : Field ℤ (Lie N)) (es : Fin l → Link ℤ)
    (Xs : Fin l → Lie N) : Prop :=
  Summable fun p : F.RemIdx m q × (Fin l → Link ℤ) =>
    ∫ ω, |(∏ r, J (p.2 r) (es r)) * dirDeriv (F.remTerm m hm q W p.1) (J.act B + Z ω) p.2 Xs| ∂P

/-- `(∂_{e'}∂_e f)(X, B)` contracted in the basis, `Σ_a ⟨t_a, ∂_{e',t_a}(∂_e f)(X, B)⟩` (as M1 `interpDiv`): the
scalar which `Γ(e,e')` multiplies in the derivative of `f^ϑ` in `ϑ` (09:121). -/
def gradDiv {Lc Lf : ℕ+} (f : Field (Torus Lf) (Lie N) → Field (Torus Lc) (Lie N) → ℝ)
    (e e' : Link (Torus Lf)) (X : Field (Torus Lf) (Lie N)) (B : Field (Torus Lc) (Lie N)) : ℝ :=
  ∑ a, inner ℝ (lieBasis N a)
    (fderiv ℝ (fun Y : Lie N => coordGrad (fun A' => f A' B) (X + atLink e' Y) e) 0 (lieBasis N a))

/-- **The divergence for the law of `JB + Z`** (09:133, 09:137-139; 02:110 "defined in the same way for the law of
$JB+Z$"): at a coarse field `B`, with `Z` the centred Gaussian field of covariance `Γ` on
each component (M1 `gaussExpT`, coordinates `x`), `g` is the divergence `∂*𝖷` of the vector field `𝖷` on the fine
fields which vanish on `𝒯`, for the metric `⟨·,Γ⁻¹·⟩`: `𝖷` vanishes on `𝒯`, `𝖷(JB+Z)` and `g(JB+Z)` are square
integrable, and `E[Σ_{e∉𝒯} ⟨∂_eF, 𝖷_e⟩] = E[F g]` for every test function `F` (`C¹` with `F` and its derivative
bounded). For this metric the gradient of `F` is `Γ∂F` and `⟨Γ∂F, 𝖷⟩_{Γ⁻¹} = Σ_e ⟨∂_eF, 𝖷_e⟩`. -/
def GaussDiv {Lc Lf : ℕ+} (b : ℕ) (Γ : Link (Torus Lf) → Link (Torus Lf) → ℝ)
    (J : Link (Torus Lf) → Link (Torus Lc) → ℝ) (B : Field (Torus Lc) (Lie N))
    (X : Field (Torus Lf) (Lie N) → Field (Torus Lf) (Lie N)) (g : Field (Torus Lf) (Lie N) → ℝ) : Prop :=
  (∀ A e, inTreeT b e → X A e = 0) ∧
    MemLp (fun x => X (applyJT J B + fieldOfCoord x)) 2 (multivariateGaussian 0 (covMatT (N := N) Γ)) ∧
    MemLp (fun x => g (applyJT J B + fieldOfCoord x)) 2 (multivariateGaussian 0 (covMatT (N := N) Γ)) ∧
    ∀ F : Field (Torus Lf) (Lie N) → ℝ, ContDiff ℝ 1 F → (∃ C : ℝ, ∀ A, |F A| ≤ C ∧ ‖fderiv ℝ F A‖ ≤ C) →
      ∫ x, ∑ e : FreeT b Lf, inner ℝ (coordGrad F (applyJT J B + fieldOfCoord x) e.1)
          (X (applyJT J B + fieldOfCoord x) e.1) ∂(multivariateGaussian 0 (covMatT (N := N) Γ)) =
        ∫ x, F (applyJT J B + fieldOfCoord x) * g (applyJT J B + fieldOfCoord x)
          ∂(multivariateGaussian 0 (covMatT (N := N) Γ))

/-- **The exterior derivative of `Γ⁻¹𝖷` for the law of `JB + Z`** (09:133, "its exterior derivative vanishes";
02:110, in the sense of distributions). With `M = Γ⁻¹` on the free links (M1 `stepMatT`,
whose inverse is `Γ^Λ`), the one-form `ω = M𝖷`, `ω_a = Σ_{e'∉𝒯} M(e,e')⟨𝖷_{e'}, u_α⟩` for `a = (e, α)`, and the
score `s = M(A - JB)` of the Gaussian density: the components `G(a,a')` are integrable and
`E[G(a,a') φ] = E[ω_a(∂_{a'}φ - φ s_{a'}) - ω_{a'}(∂_aφ - φ s_a)]` for every test function `φ` (as in `GaussDiv`),
i.e. `G(a,a') = ∂_aω_{a'} - ∂_{a'}ω_a` weakly (the convention of `HS.IsExtDeriv`). -/
def GaussExtDeriv {Lc Lf : ℕ+} (b : ℕ) (Γ : Link (Torus Lf) → Link (Torus Lf) → ℝ)
    (M : Matrix (FreeT b Lf) (FreeT b Lf) ℝ) (J : Link (Torus Lf) → Link (Torus Lc) → ℝ)
    (B : Field (Torus Lc) (Lie N)) (X : Field (Torus Lf) (Lie N) → Field (Torus Lf) (Lie N))
    (G : Field (Torus Lf) (Lie N) → FreeT b Lf × LieIdx N → FreeT b Lf × LieIdx N → ℝ) : Prop :=
  let ω : Field (Torus Lf) (Lie N) → FreeT b Lf × LieIdx N → ℝ := fun A a =>
    ∑ e' : FreeT b Lf, M a.1 e' * inner ℝ (X A e'.1) (lieBasis N a.2)
  let sc : Field (Torus Lf) (Lie N) → FreeT b Lf × LieIdx N → ℝ := fun A a =>
    ∑ e' : FreeT b Lf, M a.1 e' * inner ℝ ((A - applyJT J B) e'.1) (lieBasis N a.2)
  let dφ : (Field (Torus Lf) (Lie N) → ℝ) → Field (Torus Lf) (Lie N) → FreeT b Lf × LieIdx N → ℝ :=
    fun φ A a => inner ℝ (coordGrad φ A a.1.1) (lieBasis N a.2)
  (∀ a a', Integrable (fun x => G (applyJT J B + fieldOfCoord x) a a')
    (multivariateGaussian 0 (covMatT (N := N) Γ))) ∧
  ∀ φ : Field (Torus Lf) (Lie N) → ℝ, ContDiff ℝ 1 φ → (∃ C : ℝ, ∀ A, |φ A| ≤ C ∧ ‖fderiv ℝ φ A‖ ≤ C) →
    ∀ a a' : FreeT b Lf × LieIdx N,
      ∫ x, G (applyJT J B + fieldOfCoord x) a a' * φ (applyJT J B + fieldOfCoord x)
          ∂(multivariateGaussian 0 (covMatT (N := N) Γ)) =
        ∫ x, (ω (applyJT J B + fieldOfCoord x) a *
              (dφ φ (applyJT J B + fieldOfCoord x) a' -
                φ (applyJT J B + fieldOfCoord x) * sc (applyJT J B + fieldOfCoord x) a') -
            ω (applyJT J B + fieldOfCoord x) a' *
              (dφ φ (applyJT J B + fieldOfCoord x) a -
                φ (applyJT J B + fieldOfCoord x) * sc (applyJT J B + fieldOfCoord x) a))
          ∂(multivariateGaussian 0 (covMatT (N := N) Γ))

/-- **The form domain `𝔡` of the law of `JB + Z`** (09:133, "so it lies in the space~$\fd$ of Section~\ref{s.hs},
defined in the same way for the law of $JB+Z$"; 02:110): a vector field on the free links
whose divergence exists (`GaussDiv`, which includes `𝖷 ∈ L²`) and the exterior derivative of `Γ⁻¹𝖷` is square
integrable (`GaussExtDeriv`). -/
def GaussFd {Lc Lf : ℕ+} (b : ℕ) (Γ : Link (Torus Lf) → Link (Torus Lf) → ℝ)
    (M : Matrix (FreeT b Lf) (FreeT b Lf) ℝ) (J : Link (Torus Lf) → Link (Torus Lc) → ℝ)
    (B : Field (Torus Lc) (Lie N)) (X : Field (Torus Lf) (Lie N) → Field (Torus Lf) (Lie N)) : Prop :=
  (∃ g, GaussDiv b Γ J B X g) ∧ ∃ G, GaussExtDeriv b Γ M J B X G ∧
    MemLp (fun x => G (applyJT J B + fieldOfCoord x)) 2 (multivariateGaussian 0 (covMatT (N := N) Γ))

/-! ## Theorem 4.2 -/

namespace Energy

/-- **t.energy, first claim** (04:76, "For every `q ≥ 1` the remainders `𝓡_m` are of order `q+1`"): for every
perturbative flow `Fd` of order `q` (p.perturbative; `q ≥ 1` is part of `Fd.isFlow`), the remainders
(e.remainder) of its actions are of order `q+1` (d.order `RemaindersOfOrder`; with
`dataOfOrder_of_remainders` this is `M2.DataOfOrder` of order `q+1`). Constants after `Fd`.
Difference: the order is `q+1`, as the paper says (04:76, 04:241-248), not "(q+1)/2"; the review
M2DA2 asks to restore it. -/
def Orders (N : ℕ) (ε : ℝ) (K : Construction N ε) : Prop :=
  ∀ (q : ℕ) (Fd : PertFlow K q), RemaindersOfOrder K q Fd.W ((q : ℝ) + 1)

/-- **t.energy, (e.betaflow)** (04:77-80): there is `C(N, q)` (after `Fd`) such that
`|β_{m+1} - β_m - Σ_{h=1}^q a_{m,h} β_m^{1-h}| ≤ C β_m^{-q}` whenever `U_{m+1}` is defined. -/
def BetaFlow (N : ℕ) (ε : ℝ) (K : Construction N ε) : Prop :=
  ∀ (q : ℕ) (Fd : PertFlow K q), ∃ C : ℝ, ∀ (F : Flow K) (m : ℕ), F.Def (m + 1) →
    |F.βs (m + 1) - F.βs m - ∑ h ∈ Finset.Icc 1 q, Fd.a m h * F.βs m ^ ((1 : ℝ) - h)| ≤
      C * F.βs m ^ (-(q : ℝ))

/-- **Theorem 4.2 (t.energy)** (04:74-82), both claims. Clause map: "for every `q ≥ 1`" — `∀ q, ∀ Fd`;
"the remainders are of order `q+1`" — `Orders`; (e.betaflow) "whenever `U_{m+1}` is defined" — `BetaFlow`;
"the constants do not depend on `n`, `L`, `β`, `m`" (04:84) — `∃ C` before `F`, `m`. The proof reads a flow at
`q+1` and `FlowUnique` (04:244-248), so it uses p.perturbative, not only `Fd`. -/
def Stmt (N : ℕ) (ε : ℝ) (K : Construction N ε) : Prop := Orders N ε K ∧ BetaFlow N ε K

end Energy

/-! ## Lemma 4.5 -/

namespace Start

/-- **Lemma 4.5 (l.start)** (04:161-164, proof 09:419-453): "For every `q ≥ 1` the remainders `𝓡_m` are of
order `1/2`": for every perturbative flow `Fd` of order `q`, `RemaindersOfOrder K q Fd.W (1/2)`. The proof applies
p.comparison to the data `q = 0`, `W_0 = W̃_m`, `u = 1`, `n = 0` (09:424-426). -/
def Stmt (N : ℕ) (ε : ℝ) (K : Construction N ε) : Prop :=
  ∀ (q : ℕ) (Fd : PertFlow K q), RemaindersOfOrder K q Fd.W (1 / 2)

end Start

/-! ## Proposition 4.6 -/

namespace OneStep

/-- **Proposition 4.6 (p.onestep)** (04:170-183, proof 09:455-500). Clause map: "the remainders are of order
`u` for some `1/2 ≤ u ≤ q + 1/2`" — the hypotheses on `u` and `RemaindersOfOrder K q Fd.W u` for a perturbative
flow `Fd` of order `q`; `λ_m` (e.lambdam) — `Flow.lambdaSeq q Fd.a m`; "the functions (e.onestep) of the fields
at scale `ℓ_{m+1}` are of order `u+1/2`" — `OnestepOfOrder K q Fd.a Fd.W (u + 1/2)` (derivatives of orders
1-3 on `ℤ⁴`, the expectation taken of the derivatives, 04:185; norm with `β_m`, 04:66). -/
def Stmt (N : ℕ) (ε : ℝ) (K : Construction N ε) : Prop :=
  ∀ (q : ℕ) (Fd : PertFlow K q) (u : ℝ), 1 / 2 ≤ u → u ≤ (q : ℝ) + 1 / 2 →
    RemaindersOfOrder K q Fd.W u → OnestepOfOrder K q Fd.a Fd.W (u + 1 / 2)

end OneStep

/-! ## Lemma 7.6 -/

namespace SmallBall

/-- **Lemma 7.6 (l.smallball)** (07:352-361). Clause map: "for every `D ≥ 1` there are `D'` and `C̄`
depending only on `N` and `D`" — `∀ D ≥ 1, ∃ Cbar` (after the construction and `c₁`), with `D' = 6D+9`
("One may take `D' = 6D+9`", 07:360; the form p.comparison uses, 09:392); "if `m ≥ 1` and `β_m ≥ C̄`"; "a cube
`Y` of side at most `(log β_m)^D` in the torus of `U_m`" — the cube with corner `o` and any integer side `d`,
`d ≤ (log β_m)^D` (`LinkOfCubeSideT`; the side counts the links of an edge, 07:390;
the cubes of M1 `LinkOfCubeT` have even sides only); "a field `B` on the links of `Y` with
`|B_e| ≤ (log β_m)^D`"; "with probability at least `exp(-(log β_m)^{D'})` there is `g` with
`|β_m^{1/2} log(gU_m)_e - B_e| ≤ β_m^{-D}` for every link `e` of `Y`" — the event `E` below has
`F.law m hm E ≥ exp(-(log β_m)^{6D+9})`; "the event that a gauge transformation `g` with the required property
exists is closed" (07:394) — `IsClosed E`, and `E` is measurable. Difference: "log" is the logarithm of the
second fact of Statement 2.8 (07:380), so the event also asks `|(gU_m)_e| < c₁` for a radius `c₁` of
`LogRadius`; without it `logSU` (a total function) would admit far fields. For `β_m ≥ C̄` the field bound forces
`|(gU_m)_e| ≤ c₁/2` on `E`, so `E` is closed with this condition. The centred cubes of p.comparison (09:389) are
the cubes with corner `o - R` and side `2R`. -/
def Stmt (N : ℕ) (ε : ℝ) (K : Construction N ε) : Prop :=
  ∀ c₁ : ℝ, LogRadius N c₁ → ∀ D : ℝ, 1 ≤ D → ∃ Cbar : ℝ,
    ∀ (F : Flow K) (m : ℕ) (hm : F.Def m), 1 ≤ m → Cbar ≤ F.βs m →
    ∀ (o : Pt (Torus (F.side m))) (d : ℕ), (d : ℝ) ≤ Real.log (F.βs m) ^ D →
    ∀ B : Field (Torus (F.side m)) (Lie N),
      (∀ e, LinkOfCubeSideT o d e → ‖B e‖ ≤ Real.log (F.βs m) ^ D) →
      let E : Set (Field (Torus (F.side m)) (SU N)) :=
        {U | ∃ g : Gauge (Torus (F.side m)) N, ∀ e, LinkOfCubeSideT o d e →
          absSU (gaugeAct g U e) < c₁ ∧
            ‖F.βs m ^ ((1 : ℝ) / 2) • logSU (gaugeAct g U e) - B e‖ ≤ F.βs m ^ (-D)}
      IsClosed E ∧ MeasurableSet E ∧
        ENNReal.ofReal (Real.exp (-(Real.log (F.βs m) ^ (6 * D + 9)))) ≤ F.law m hm E

end SmallBall

/-! ## Lemma 9.1 -/

namespace GaussAverage

/-- **l.gaussaverage, (e.gaussaverage) on `ℤ⁴`** (09:27-34): for `D ≥ 1`, `ε₁ > 0` there is `C(D, ε₁)` such
that for every level, every field `A` of `ℤ⁴` with `|A| ≤ (log β_m)^D` and every centred Gaussian field `X`
(any covariance; M1 `IsCentredGaussianField` on a probability space) with `E|X_e|² ≤ D`: the terms of `𝓡` are
`C³` along the slices at `A + X(ω)` and their derivatives are summable there (so the derivative is genuine),
the size of each derivative is an a.e. measurable function of `ω` (so that its `L²` norm is the paper's
), and for `1 ≤ j ≤ 3` (`j+1`, `j < 3`) and every `e₁`,
`Σ_{e₂…} (1 + diam)^D ‖∂_{e₁}⋯𝓡(A+X)‖_{L²} ≤ C β_m^{-u+ε₁}`, the size of a derivative its largest
coefficient in the basis (`coordDerivMax`, 04:61). -/
def PartZ (N : ℕ) (ε : ℝ) (K : Construction N ε) : Prop :=
  ∀ (c : ℝ) (Cj : ℕ → ℝ) (q : ℕ) (u CW : ℝ) (CR : ℝ → ℝ → ℝ),
    ∀ D : ℝ, 1 ≤ D → ∀ ε₁ : ℝ, 0 < ε₁ → ∃ C : ℝ,
    ∀ W : (F : Flow K) → (m : ℕ) → F.Def m → Fin (q + 1) → LocalAction N c Cj,
    OneStepDataWith K q W u CW CR →
    ∀ (F : Flow K) (m : ℕ) (hm : F.Def m) (A : Field ℤ (Lie N)),
      (∀ e, ‖A e‖ ≤ Real.log (F.βs m) ^ D) →
      ∀ (Ω₀ : Type) [MeasurableSpace Ω₀] (P : Measure Ω₀) (X : Ω₀ → Field ℤ (Lie N))
        (Γ : Link ℤ × LieIdx N → Link ℤ × LieIdx N → ℝ), IsCentredGaussianField P X Γ →
        (∀ e, ∫⁻ ω, ‖X ω e‖ₑ ^ 2 ∂P ≤ ENNReal.ofReal D) →
        (∀ (ω : Ω₀) (i : F.RemIdx m q), SmoothSlicesAt 3 (F.remTerm m hm q (W F m hm) i) (A + X ω)) ∧
        (∀ (ω : Ω₀), ∀ j ∈ Finset.range 3, ∀ (es : Fin (j + 1) → Link ℤ) (Xs : Fin (j + 1) → Lie N),
          Summable fun i => |dirDeriv (F.remTerm m hm q (W F m hm) i) (A + X ω) es Xs|) ∧
        (∀ j ∈ Finset.range 3, ∀ (es : Fin (j + 1) → Link ℤ), AEMeasurable (fun ω =>
          coordDerivMax (fun Xs => ∑' i, dirDeriv (F.remTerm m hm q (W F m hm) i) (A + X ω) es Xs)) P) ∧
        ∀ j ∈ Finset.range 3, ∀ e₁ : Link ℤ,
          ∑' es : Fin j → Link ℤ,
            ENNReal.ofReal ((1 + (tupleDiam (Fin.cons e₁ es : Fin (j + 1) → Link ℤ) : ℝ)) ^ D) *
              (∫⁻ ω, coordDerivMax (fun Xs => ∑' i, dirDeriv (F.remTerm m hm q (W F m hm) i) (A + X ω)
                (Fin.cons e₁ es : Fin (j + 1) → Link ℤ) Xs) ^ (2 : ℝ) ∂P) ^ ((1 : ℝ) / 2) ≤
            ENNReal.ofReal (C * F.βs m ^ (-u + ε₁))

/-- **l.gaussaverage, (e.gaussaverage) on the torus `Λ_m`** (09:28, "a field on `ℤ⁴` or on `Λ_m`"): the same
for the function `𝓡` (e.data) of the fields of the torus (`remainderR`, its derivatives with respect to links
of the torus, `M1 dirDeriv`, distances of the torus) and a centred Gaussian vector of the coordinates with any
positive semidefinite covariance `Sg` with `E|X_e|² = Σ_a Sg((e,a),(e,a)) ≤ D`, the size of each derivative an
a.e. measurable function of the coordinates. -/
def PartT (N : ℕ) (ε : ℝ) (K : Construction N ε) : Prop :=
  ∀ (c : ℝ) (Cj : ℕ → ℝ) (q : ℕ) (u CW : ℝ) (CR : ℝ → ℝ → ℝ),
    ∀ D : ℝ, 1 ≤ D → ∀ ε₁ : ℝ, 0 < ε₁ → ∃ C : ℝ,
    ∀ W : (F : Flow K) → (m : ℕ) → F.Def m → Fin (q + 1) → LocalAction N c Cj,
    OneStepDataWith K q W u CW CR →
    ∀ (F : Flow K) (m : ℕ) (hm : F.Def m) (A : Field (Torus (F.side m)) (Lie N)),
      (∀ e, ‖A e‖ ≤ Real.log (F.βs m) ^ D) →
      ∀ Sg : Matrix (Link (Torus (F.side m)) × LieIdx N) (Link (Torus (F.side m)) × LieIdx N) ℝ,
        Sg.PosSemidef → (∀ e, ∑ a, Sg (e, a) (e, a) ≤ D) →
        (∀ x, SmoothSlicesAt 3 (remainderR F m hm (W F m hm)) (A + fieldOfCoord x)) ∧
        (∀ j ∈ Finset.range 3, ∀ es : Fin (j + 1) → Link (Torus (F.side m)), AEMeasurable (fun x =>
          coordDerivMax (fun Xs => dirDeriv (remainderR F m hm (W F m hm)) (A + fieldOfCoord x) es Xs))
          (multivariateGaussian 0 Sg)) ∧
        ∀ j ∈ Finset.range 3, ∀ e₁ : Link (Torus (F.side m)),
          ∑ es : Fin j → Link (Torus (F.side m)),
            ENNReal.ofReal
                ((1 + (tupleDiam (Fin.cons e₁ es : Fin (j + 1) → Link (Torus (F.side m))) : ℝ)) ^ D) *
              (∫⁻ x, coordDerivMax (fun Xs => dirDeriv (remainderR F m hm (W F m hm))
                (A + fieldOfCoord x) (Fin.cons e₁ es : Fin (j + 1) → Link (Torus (F.side m))) Xs) ^ (2 : ℝ)
                ∂(multivariateGaussian 0 Sg)) ^ ((1 : ℝ) / 2) ≤
            ENNReal.ofReal (C * F.βs m ^ (-u + ε₁))

/-- **l.gaussaverage, last claim** (09:34): "the functions `B ↦ E[𝓡(JB+Z)]` of coarse fields are of order
`u`": on `ℤ⁴`, with `J = (W 0).kernel.jmap` and `Z` realised by `(P, Z)` with covariance `(W 0).kernel.gamma`
on each component, the derivatives `Σ_i Σ_{e'} Π J(e'_r,e_r) E[D^l𝔯_i(JB+Z)]` (`remGaussTerm`, as in
`PsiDerivZ`) are the paper's at the fields of the norm (rows of `J` summable against `B`, the terms of `𝓡`
`C³` along the slices at every `JB + Z(ω)`, their derivatives integrable, the double sum absolutely summable,
and the integrals of the absolute values of its summands summable, so that the expectation is that of the sum,
04:185) and their norm with `β_m` is at most `C β_m^{-u+ε₁}` whenever
`U_{m+1}` is defined (d.order for functions at scale `ℓ_{m+1}`, 04:63-66). The Gaussian field `Z` of the data
exists (09:21, "We denote by `Γ`, `J`, `Z` and `K'` the objects defined after (e.linearstep) for `K`"
): a realisation `(P, Z)` with covariance `(W 0).kernel.gamma` on each component, for the
general kernel `K = D²W_0(1)` (M1 Covariance gives one for `K_m` only), so that the bounds for every
realisation are not empty (l.start, 09:424). -/
def PartAvg (N : ℕ) (ε : ℝ) (K : Construction N ε) : Prop :=
  ∀ (c : ℝ) (Cj : ℕ → ℝ) (q : ℕ) (u CW : ℝ) (CR : ℝ → ℝ → ℝ),
    ∀ D : ℝ, 1 ≤ D → ∀ ε₁ : ℝ, 0 < ε₁ → ∃ C : ℝ,
    ∀ W : (F : Flow K) → (m : ℕ) → F.Def m → Fin (q + 1) → LocalAction N c Cj,
    OneStepDataWith K q W u CW CR →
    ∀ (F : Flow K) (m : ℕ) (hm1 : F.Def (m + 1)),
      (∃ (Ω₀ : Type) (_ : MeasurableSpace Ω₀) (P : Measure Ω₀) (Z : Ω₀ → Field ℤ (Lie N)),
        IsCentredGaussianField P Z (scalarCov ((W F m hm1.prev 0).kernel.gamma K.params))) ∧
      ∀ (Ω₀ : Type) [MeasurableSpace Ω₀] (P : Measure Ω₀) (Z : Ω₀ → Field ℤ (Lie N)),
      IsCentredGaussianField P Z (scalarCov ((W F m hm1.prev 0).kernel.gamma K.params)) →
      (∀ B : Field ℤ (Lie N), (∀ e, ‖B e‖ ≤ Real.log (F.βs m) ^ D) →
        (∀ e, Summable fun f => ‖(W F m hm1.prev 0).kernel.jmap K.params e f • B f‖) ∧
        (∀ (i : F.RemIdx m q) (ω : Ω₀), SmoothSlicesAt 3 (F.remTerm m hm1.prev q (W F m hm1.prev) i)
          (((W F m hm1.prev 0).kernel.jmap K.params).act B + Z ω)) ∧
        ∀ j ∈ Finset.range 3, ∀ (es : Fin (j + 1) → Link ℤ) (Xs : Fin (j + 1) → Lie N),
          (∀ (i : F.RemIdx m q) (e' : Fin (j + 1) → Link ℤ), Integrable (fun ω =>
            dirDeriv (F.remTerm m hm1.prev q (W F m hm1.prev) i)
              (((W F m hm1.prev 0).kernel.jmap K.params).act B + Z ω) e' Xs) P) ∧
          (Summable fun p : F.RemIdx m q × (Fin (j + 1) → Link ℤ) =>
            |remGaussTerm F m hm1.prev (W F m hm1.prev) P Z ((W F m hm1.prev 0).kernel.jmap K.params)
              B es Xs p.1 p.2|) ∧
          RemGaussAbsSummable F m hm1.prev (W F m hm1.prev) P Z ((W F m hm1.prev 0).kernel.jmap K.params)
            B es Xs) ∧
      normDOf (fun _ B es => coordDerivMax fun Xs => ∑' p : F.RemIdx m q × (Fin _ → Link ℤ),
          remGaussTerm F m hm1.prev (W F m hm1.prev) P Z ((W F m hm1.prev 0).kernel.jmap K.params)
            B es Xs p.1 p.2) (F.βs m) D ≤ ENNReal.ofReal (C * F.βs m ^ (-u + ε₁))

/-- **Lemma 9.1 (l.gaussaverage)** (09:27-35): (e.gaussaverage) on `ℤ⁴` and on the torus, and the order of
`B ↦ E[𝓡(JB+Z)]`. Constants `C(D, ε)` after the data (09:20). -/
def Stmt (N : ℕ) (ε : ℝ) (K : Construction N ε) : Prop := PartZ N ε K ∧ PartT N ε K ∧ PartAvg N ε K

end GaussAverage

/-! ## The Gaussian equation (09:110-146) -/

namespace GaussEquation

/-- **x.gaussequation, the Gaussian law** (09:22-24, 09:110): for every local action `W_0` whose kernel
`K = D²W_0(1)` has the bounds of part (ii) of d.admissible (any constant; with part (i), given by the type, `K`
is of the class (e.class), 09:20), and every level with `U_{m+1}` defined, the matrix `M^Λ` of the step on the
free links of the fine torus (M1 `stepMatT`) is positive definite, so that `Γ^Λ = (M^Λ)⁻¹` is a genuine inverse
and the metric `⟨·,Γ⁻¹·⟩` of 09:110 exists, and the covariance `Γ^Λ` is
positive semidefinite (`CovPSDT`), so that M1 `gaussExpT Γ` and the objects of S9 are expectations of the
Gaussian field `Z` (Lemma l.fluctuation(vi)). `Γ^Λ` and `J^Λ` vanish on the links of `𝒯` by definition (M1
`gammaT`, `jmapT`). -/
def PartPSD (N : ℕ) (ε : ℝ) (K : Construction N ε) : Prop :=
  ∀ (c : ℝ) (Cj : ℕ → ℝ) (W0 : LocalAction N c Cj) (C : ℝ), SecondDerivBounds W0.toLocalTerms C →
    ∀ (F : Flow K) (m : ℕ), F.Def (m + 1) →
      (stepMatT K.params (F.side (m + 1)) (F.side m) W0.kernel).PosDef ∧
        CovPSDT N (torusGamma K W0 (F.side (m + 1)) (F.side m))

/-- **x.gaussequation, (e.interpolation) and `𝖷^f = Γ∂φ_f`** (09:110-133). Clause map: `f` "a measurable
function of a fine field which vanishes on `𝒯` and of a coarse field, with two continuous derivatives in the
fine field, … grow at most polynomially" (09:110) — measurability and M1 `InterpHyp`. Conclusions (the sums run
over the free links; `Γ^Λ`, `J^Λ` vanish on `𝒯`):
* *the domain of `𝖷^f`* (09:133, "It grows at most polynomially, so it lies in the space `𝔡`"):
  for every free `e`, `f_{[e]}` (`fBracket`) is jointly measurable and `C¹` in the fine
  field, and it and its derivative grow at most polynomially on the fields which vanish on `𝒯`. Both are read
  through M1 `zeroTree`, as in `InterpHyp`: `f` is a function of the fields which vanish on `𝒯`, and off them
  the gradients of `f` are Mathlib's default. This is what l.hsequation needs to apply l.byparts to
  `G f_{[e]}` (09:220, M1 `Byparts.FunHyp`);
for every `A` which vanishes on `𝒯` and every `B`:
* the integrals are genuine: `f` and `∂_e f` at the argument of `f^ϑ` (`thetaArg`) are integrable for the
  Gaussian law at every `0 ≤ ϑ ≤ 1`, and `ϑ ↦ (∂_e f)^ϑ` (`gradTheta`) is integrable on `[0,1]` (09:112-117); so
  are the second derivatives `(∂_{e'}∂_e f)` (`gradDiv`) and `D_{e'}∂_e f` at that
  argument, and `ϑ ↦ ϑ E[D_{e'}∂_e f(ϑA + (1-ϑ)JB + (1-ϑ²)^{1/2}Z, B)]` on `[0,1]` (09:121-123), the linear maps
  entry by entry in the basis `lieBasis` (equivalent, the Lie algebra being finite dimensional);
* the derivative in `ϑ` (09:119-121): for `0 < ϑ < 1`,
  `d/dϑ f^ϑ = Σ_e (A-JB)_e·(∂_e f)^ϑ - ϑ Σ_{e,e'} Γ(e,e') (∂_{e'}∂_e f)^ϑ` (`gradDiv`);
* the derivative in `A_{e'}` under the two integrals (09:122-123): `X ↦ f_{[e]}(A + X 1_{e'}, B)` has at `0` the
  derivative `∫_0^1 ϑ E[D_{e'}(∂_e f)(ϑA + (1-ϑ)JB + (1-ϑ²)^{1/2}Z, B)] dϑ` (a linear map of the Lie algebra,
  `gaussExpV`), so the divergence term is a genuine derivative, `∂_{e'}f_{[e]} = Σ_a ⟨t_a, ∂_{e',t_a} f_{[e]}⟩`;
* the exterior derivative of `𝖷^f` vanishes (09:133): its form `Γ⁻¹𝖷^f = (f_{[e]})_e` is closed,
  `∂_{e',Y}⟨X, f_{[e]}⟩ = ∂_{e,X}⟨Y, f_{[e']}⟩`;
* `φ_f` (`phiF`) is a genuine integral (09:133) and `∂_eφ_f = f_{[e]}` for `e ∉ 𝒯` (09:131), i.e.
  `𝖷^f = Γ∂φ_f` is a gradient for the metric `⟨·,Γ⁻¹·⟩` (`XfField` is `Σ_{e'} Γ(e,e') f_{[e']}` by definition);
* (e.interpolation): `f(A,B) - E[f(JB+Z,B)] = Σ_e (A-JB)_e·f_{[e]} - Σ_{e,e'} Γ(e,e') ∂_{e'}f_{[e]}`. This is
  also "the divergence of `𝖷^f` is `f - E[f(JB+Z,B)]`" (09:133), since `⟨Γ⁻¹(A-JB), Γ g⟩ = ⟨A-JB, g⟩` on the
  free links.
The membership of `𝖷^f` in the form domain of the Gaussian law, its divergence, its exterior derivative, the
equation `𝓗_G𝖷^f = Γ∂f` (09:133) and the integration by parts for a general vector field (09:137-139) are
`PartHS` (running-text claims are stated without a user). -/
def PartInterp (N : ℕ) (ε : ℝ) (K : Construction N ε) : Prop :=
  ∀ (c : ℝ) (Cj : ℕ → ℝ) (W0 : LocalAction N c Cj) (C : ℝ), SecondDerivBounds W0.toLocalTerms C →
    ∀ (F : Flow K) (m : ℕ), F.Def (m + 1) →
    let Γ := torusGamma K W0 (F.side (m + 1)) (F.side m)
    let J := jmapT K.params (F.side (m + 1)) (F.side m) W0.kernel
    let μ := multivariateGaussian 0 (covMatT (N := N) Γ)
    ∀ f : Field (Torus (F.side m)) (Lie N) → Field (Torus (F.side (m + 1))) (Lie N) → ℝ,
      Measurable (fun x : Field (Torus (F.side m)) (Lie N) × Field (Torus (F.side (m + 1))) (Lie N) =>
        f x.1 x.2) → InterpHyp F m f →
      (∀ e : FreeT K.b (F.side m),
        Measurable (fun x : Field (Torus (F.side m)) (Lie N) × Field (Torus (F.side (m + 1))) (Lie N) =>
          fBracket Γ J f e.1 (zeroTree K.b x.1) x.2) ∧
        ∀ B : Field (Torus (F.side (m + 1))) (Lie N),
          ContDiff ℝ 1 (fun A => fBracket Γ J f e.1 (zeroTree K.b A) B) ∧
          ∃ (C' : ℝ) (k : ℕ), ∀ A : Field (Torus (F.side m)) (Lie N), (∀ e'', inTreeT K.b e'' → A e'' = 0) →
            ‖fBracket Γ J f e.1 A B‖ ≤ C' * (1 + ‖A‖) ^ k ∧
              ‖fderiv ℝ (fun A' => fBracket Γ J f e.1 (zeroTree K.b A') B) A‖ ≤ C' * (1 + ‖A‖) ^ k) ∧
      ∀ (A : Field (Torus (F.side m)) (Lie N)) (B : Field (Torus (F.side (m + 1))) (Lie N)),
        (∀ e, inTreeT K.b e → A e = 0) →
        (∀ ϑ ∈ Set.Icc (0 : ℝ) 1, Integrable (fun x => f (thetaArg J ϑ A B (fieldOfCoord x)) B) μ ∧
          ∀ e : FreeT K.b (F.side m),
            Integrable (fun x => coordGrad (fun A' => f A' B) (thetaArg J ϑ A B (fieldOfCoord x)) e.1) μ) ∧
        (∀ e : FreeT K.b (F.side m), IntervalIntegrable (fun ϑ => gradTheta Γ J f e.1 ϑ A B) volume 0 1) ∧
        (∀ ϑ ∈ Set.Icc (0 : ℝ) 1, ∀ e e' : FreeT K.b (F.side m),
          Integrable (fun x => gradDiv f e.1 e'.1 (thetaArg J ϑ A B (fieldOfCoord x)) B) μ ∧
            ∀ a a' : LieIdx N, Integrable (fun x => inner ℝ (lieBasis N a') (fderiv ℝ (fun X : Lie N =>
              coordGrad (fun A' => f A' B) (thetaArg J ϑ A B (fieldOfCoord x) + atLink e'.1 X) e.1) 0
                (lieBasis N a))) μ) ∧
        (∀ (e e' : FreeT K.b (F.side m)) (a a' : LieIdx N), IntervalIntegrable (fun ϑ => ϑ *
          inner ℝ (lieBasis N a') (gaussExpV Γ (fun Z => fderiv ℝ (fun X : Lie N =>
            coordGrad (fun A' => f A' B) (thetaArg J ϑ A B Z + atLink e'.1 X) e.1) 0) (lieBasis N a)))
          volume 0 1) ∧
        (∀ ϑ ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt (fun t => fTheta Γ J f t A B)
          ((∑ e : FreeT K.b (F.side m), inner ℝ ((A - applyJT J B) e.1) (gradTheta Γ J f e.1 ϑ A B)) -
            ϑ * ∑ e : FreeT K.b (F.side m), ∑ e' : FreeT K.b (F.side m),
              Γ e.1 e'.1 * gaussExpT Γ (fun Z => gradDiv f e.1 e'.1 (thetaArg J ϑ A B Z) B)) ϑ) ∧
        (∀ e e' : FreeT K.b (F.side m),
          HasFDerivAt (fun X : Lie N => fBracket Γ J f e.1 (A + atLink e'.1 X) B)
            (∫ ϑ in (0 : ℝ)..1, ϑ • gaussExpV Γ (fun Z => fderiv ℝ (fun X : Lie N =>
              coordGrad (fun A' => f A' B) (thetaArg J ϑ A B Z + atLink e'.1 X) e.1) 0)) 0) ∧
        (∀ (e e' : FreeT K.b (F.side m)) (X Y : Lie N),
          inner ℝ (fderiv ℝ (fun Z : Lie N => fBracket Γ J f e.1 (A + atLink e'.1 Z) B) 0 Y) X =
            inner ℝ (fderiv ℝ (fun Z : Lie N => fBracket Γ J f e'.1 (A + atLink e.1 Z) B) 0 X) Y) ∧
        IntervalIntegrable (fun ϑ => (fTheta Γ J f ϑ A B - fTheta Γ J f 0 A B) / ϑ) volume 0 1 ∧
        (∀ e : FreeT K.b (F.side m),
          DifferentiableAt ℝ (fun X : Lie N => phiF Γ J f (A + atLink e.1 X) B) 0 ∧
            coordGrad (fun A' => phiF Γ J f A' B) A e.1 = fBracket Γ J f e.1 A B) ∧
        f A B - gaussExpT Γ (fun Z => f (applyJT J B + Z) B) =
          (∑ e : FreeT K.b (F.side m), inner ℝ ((A - applyJT J B) e.1) (fBracket Γ J f e.1 A B)) -
            ∑ e : FreeT K.b (F.side m), ∑ e' : FreeT K.b (F.side m), Γ e.1 e'.1 *
              ∑ a, inner ℝ (lieBasis N a)
                (fderiv ℝ (fun X : Lie N => fBracket Γ J f e.1 (A + atLink e'.1 X) B) 0 (lieBasis N a))

/-- **x.gaussequation, (e.covformula)** (09:135-146): for two functions `f`, `G` as in (e.interpolation)
("for a second such function `G`", 09:134) and every coarse field `B`,
`cov[f(JB+Z,B), G(JB+Z,B)] = E[(𝓜_G f)(JB+Z,B)]`, with `𝓜_G f = Σ_{e,e'} Γ(e,e') f_{[e]}·∂_{e'}G` (`MG`),
the expectation over `Z` (M1 `gaussExpT`, covariance `gaussCovT`). Both sides are the paper's:
the covariance is in its domain (`GaussCovDomain`: `Γ` positive semidefinite, `f`, `G` and
`fG` integrable) and `𝓜_G f` is integrable for the Gaussian law. -/
def PartCov (N : ℕ) (ε : ℝ) (K : Construction N ε) : Prop :=
  ∀ (c : ℝ) (Cj : ℕ → ℝ) (W0 : LocalAction N c Cj) (C : ℝ), SecondDerivBounds W0.toLocalTerms C →
    ∀ (F : Flow K) (m : ℕ), F.Def (m + 1) →
    let Γ := torusGamma K W0 (F.side (m + 1)) (F.side m)
    let J := jmapT K.params (F.side (m + 1)) (F.side m) W0.kernel
    ∀ f G : Field (Torus (F.side m)) (Lie N) → Field (Torus (F.side (m + 1))) (Lie N) → ℝ,
      Measurable (fun x : Field (Torus (F.side m)) (Lie N) × Field (Torus (F.side (m + 1))) (Lie N) =>
        f x.1 x.2) → InterpHyp F m f →
      Measurable (fun x : Field (Torus (F.side m)) (Lie N) × Field (Torus (F.side (m + 1))) (Lie N) =>
        G x.1 x.2) → InterpHyp F m G →
      ∀ B : Field (Torus (F.side (m + 1))) (Lie N),
        GaussCovDomain Γ (fun Z => f (applyJT J B + Z) B) (fun Z => G (applyJT J B + Z) B) ∧
        Integrable (fun x => MG Γ J G f (applyJT J B + fieldOfCoord x) B)
          (multivariateGaussian 0 (covMatT (N := N) Γ)) ∧
        gaussCovT Γ (fun Z => f (applyJT J B + Z) B) (fun Z => G (applyJT J B + Z) B) =
          gaussExpT Γ (fun Z => MG Γ J G f (applyJT J B + Z) B)

/-- **x.gaussequation, the Helffer-Sjöstrand equation of the Gaussian law** (09:133-139),
for the law of `JB+Z` at every coarse field `B` and the metric `⟨·,Γ⁻¹·⟩` (`Γ⁻¹ = M^Λ`, M1 `stepMatT`):
* for `f` as in (e.interpolation): `𝖷^f` (`XfField`) lies in the form domain `𝔡` of this law (`GaussFd`), its
  divergence is `f - E[f(JB+Z,B)]` and the exterior derivative of `Γ⁻¹𝖷^f` vanishes (09:133, "Hence $\mathsf X^f$
  is the gradient of~$\phi_f$ … its exterior derivative vanishes. It grows at most polynomially, so it lies in the
  space~$\fd$ … the divergence of~$\mathsf X^f$ is therefore $f-\E[f(JB+Z,B)]$"); and `𝓗_G𝖷^f = Γ∂f` in the weak
  form of 02:150 ("testing the form (e.hsform) of the Gaussian law with $\mathsf X^f$", 09:133): the form
  (e.hsform) at `(𝖷^f, 𝖸)` is `E[∂*𝖷^f ∂*𝖸] + E⟨d𝖷^f, d𝖸⟩ = E[(f - E f)∂*𝖸]`, and it equals `E[Σ_e ⟨∂_e f, 𝖸_e⟩]`
  for every `𝖸 ∈ 𝔡` with divergence `∂*𝖸`;
* (09:137-139) for a vector field `𝖷` and a function `G` of the fine field, `C¹` on the fields which vanish on `𝒯`
  (read through M1 `zeroTree`) and growing at most polynomially with their first derivatives,
  `E[G(⟨Γ⁻¹(A-JB), 𝖷⟩ - Σ_e ∂_e·𝖷_e)] = E[Σ_e ⟨∂_eG, 𝖷_e⟩]` over `A = JB + Z`, both integrands integrable
  (`∂_e·𝖷_e = Σ_α ⟨u_α, ∂_{e,u_α}𝖷_e⟩`). -/
def PartHS (N : ℕ) (ε : ℝ) (K : Construction N ε) : Prop :=
  ∀ (c : ℝ) (Cj : ℕ → ℝ) (W0 : LocalAction N c Cj) (C : ℝ), SecondDerivBounds W0.toLocalTerms C →
    ∀ (F : Flow K) (m : ℕ), F.Def (m + 1) →
    let Γ := torusGamma K W0 (F.side (m + 1)) (F.side m)
    let M := stepMatT K.params (F.side (m + 1)) (F.side m) W0.kernel
    let J := jmapT K.params (F.side (m + 1)) (F.side m) W0.kernel
    let μ := multivariateGaussian 0 (covMatT (N := N) Γ)
    (∀ f : Field (Torus (F.side m)) (Lie N) → Field (Torus (F.side (m + 1))) (Lie N) → ℝ,
      Measurable (fun x : Field (Torus (F.side m)) (Lie N) × Field (Torus (F.side (m + 1))) (Lie N) =>
        f x.1 x.2) → InterpHyp F m f → ∀ B : Field (Torus (F.side (m + 1))) (Lie N),
        GaussFd K.b Γ M J B (fun A => XfField Γ J f A B) ∧
        GaussDiv K.b Γ J B (fun A => XfField Γ J f A B)
          (fun A => f A B - gaussExpT Γ (fun Z => f (applyJT J B + Z) B)) ∧
        GaussExtDeriv K.b Γ M J B (fun A => XfField Γ J f A B) (fun _ _ _ => 0) ∧
        ∀ (Y : Field (Torus (F.side m)) (Lie N) → Field (Torus (F.side m)) (Lie N))
          (g : Field (Torus (F.side m)) (Lie N) → ℝ), GaussFd K.b Γ M J B Y → GaussDiv K.b Γ J B Y g →
          ∫ x, (f (applyJT J B + fieldOfCoord x) B - gaussExpT Γ (fun Z => f (applyJT J B + Z) B)) *
              g (applyJT J B + fieldOfCoord x) ∂μ =
            ∫ x, ∑ e : FreeT K.b (F.side m), inner ℝ
              (coordGrad (fun A' => f A' B) (applyJT J B + fieldOfCoord x) e.1)
              (Y (applyJT J B + fieldOfCoord x) e.1) ∂μ) ∧
    ∀ (X : Field (Torus (F.side m)) (Lie N) → Field (Torus (F.side m)) (Lie N))
      (G : Field (Torus (F.side m)) (Lie N) → ℝ),
      ContDiff ℝ 1 (fun A => X (zeroTree K.b A)) → ContDiff ℝ 1 (fun A => G (zeroTree K.b A)) →
      (∃ (C' : ℝ) (k : ℕ), ∀ A : Field (Torus (F.side m)) (Lie N), (∀ e, inTreeT K.b e → A e = 0) →
        ‖X A‖ ≤ C' * (1 + ‖A‖) ^ k ∧ ‖fderiv ℝ (fun A' => X (zeroTree K.b A')) A‖ ≤ C' * (1 + ‖A‖) ^ k ∧
          |G A| ≤ C' * (1 + ‖A‖) ^ k ∧ ‖fderiv ℝ (fun A' => G (zeroTree K.b A')) A‖ ≤ C' * (1 + ‖A‖) ^ k) →
      ∀ B : Field (Torus (F.side (m + 1))) (Lie N),
        let lhs : Field (Torus (F.side m)) (Lie N) → ℝ := fun A => G A *
          ((∑ e : FreeT K.b (F.side m), ∑ e' : FreeT K.b (F.side m),
              M e e' * inner ℝ ((A - applyJT J B) e'.1) (X A e.1)) -
            ∑ e : FreeT K.b (F.side m), ∑ a, inner ℝ (lieBasis N a)
              (fderiv ℝ (fun Y : Lie N => X (A + atLink e.1 Y) e.1) 0 (lieBasis N a)))
        let rhs : Field (Torus (F.side m)) (Lie N) → ℝ := fun A =>
          ∑ e : FreeT K.b (F.side m), inner ℝ (coordGrad G A e.1) (X A e.1)
        Integrable (fun x => lhs (applyJT J B + fieldOfCoord x)) μ ∧
          Integrable (fun x => rhs (applyJT J B + fieldOfCoord x)) μ ∧
          ∫ x, lhs (applyJT J B + fieldOfCoord x) ∂μ = ∫ x, rhs (applyJT J B + fieldOfCoord x) ∂μ

/-- **x.gaussequation** (09:110-146, running text): the Gaussian law, (e.interpolation) with `𝖷^f = Γ∂φ_f`,
(e.covformula), and the form domain, `𝓗_G𝖷^f = Γ∂f` and the integration by parts (`PartHS`). The kernel
enters only through `W_0`; the users apply it to `W F m hm1.prev 0` of `OneStepDataWith`. M1 Interpolation is
(e.interpolation) for `K̃_m` only. -/
def Stmt (N : ℕ) (ε : ℝ) (K : Construction N ε) : Prop :=
  PartPSD N ε K ∧ PartInterp N ε K ∧ PartCov N ε K ∧ PartHS N ε K

end GaussEquation

/-! ## Jensen's inequality (e.jensen) -/

namespace JensenP

/-- **x.jensen, the inequality** (09:182-185): in every setting (e.event) and for every
measurable `X ≥ 0` of `((U_m, ω), U_{m+1})` and `p ≥ 1`,
`‖E[X | U_{m+1}]‖^p_{p,𝒰} ≤ P[𝒰]⁻¹ E[X^p 1_𝒰]`: the conditional expectation is M1 `condAvgNN` (the true
conditional law), `‖·‖^p_{p,𝒰}` the `L^p(P[·|𝒰])` norm to the power `p`, and the expectation is under the law
`fullJoint` of the triple. M1 Jensen.Identity is the equality for `p = 1`. -/
def Ineq (N : ℕ) (ε : ℝ) (K : Construction N ε) : Prop :=
  ∀ (c₁ : ℝ) (χ₀ : ℝ → ℝ) (D : ℝ) (F : Flow K) (m : ℕ) (hm1 : F.Def (m + 1))
    (S : EventSetting F m hm1 c₁ χ₀ D)
    (X : (F.Fine m × Ω (F.side (m + 1))) × F.Coarse m → ℝ≥0∞), Measurable X →
    ∀ p : ℝ, 1 ≤ p →
      (∫⁻ V in S.𝒰, F.condAvgNN m hm1 (fun q => X (q, V)) V ^ p ∂(F.law (m + 1) hm1)) /
          F.law (m + 1) hm1 S.𝒰 ≤
        (∫⁻ x in Prod.snd ⁻¹' S.𝒰, X x ^ p ∂(F.fullJoint m hm1)) / F.law (m + 1) hm1 S.𝒰

/-- **x.jensen for the gradient** (09:185-186): for `X = |∇(H_m - S_m)(U_m)_e|` (the gradient of
Definition 2.7, M1 `lieGrad`), `‖E[X | U_{m+1}]‖^p_{p,𝒰} ≤ C exp((log β_m)^D - (log β_m)^{D'})` for every
`D' ≥ 1` with `C(p, D')` chosen before the setting (the paper's case is `D' = D + 1`, `C(D,p)`; the proof uses
(e.smoothenergy) with a larger exponent and `P[𝒰] ≥ exp(-(log β_m)^D)`, as M1 Jensen.PartB for `p = 1`). -/
def PartGrad (N : ℕ) (ε : ℝ) (K : Construction N ε) : Prop :=
  ∀ p : ℝ, 1 ≤ p → ∀ D' : ℝ, 1 ≤ D' → ∃ C : ℝ, ∀ (c₁ : ℝ) (χ₀ : ℝ → ℝ) (D : ℝ) (F : Flow K) (m : ℕ)
    (hm1 : F.Def (m + 1)) (S : EventSetting F m hm1 c₁ χ₀ D) (e : Link (Torus (F.side m))),
    (∫⁻ V in S.𝒰, F.condAvgNN m hm1
        (fun q => ‖lieGrad (fun U => F.energyAt m hm1.prev U - F.S m hm1.prev U) q.1 e‖ₑ) V ^ p
        ∂(F.law (m + 1) hm1)) / F.law (m + 1) hm1 S.𝒰 ≤
      ENNReal.ofReal (C * Real.exp (Real.log (F.βs m) ^ D - Real.log (F.βs m) ^ D'))

/-- **x.jensen for the event of l.smallfine** (09:184-186): for `c₁`, `χ₀`, `D ≥ 6` there is a threshold `A₀`
(that of l.smallfine) such that for `β_m ≥ A₀`, every `p ≥ 1` and every setting, with `X` the indicator of the
event `𝒰 ∩ {|A_e| > (log β_m)^{2D+7} for some e}` (M1 `bad`),
`‖E[X | U_{m+1}]‖^p_{p,𝒰} ≤ exp((log β_m)^D - (log β_m)^{D+1})` (the paper's `C(D,p)` is `1`). -/
def PartBad (N : ℕ) (ε : ℝ) (K : Construction N ε) : Prop :=
  ∀ c₁ : ℝ, LogRadius N c₁ → ∀ (χ₀ : ℝ → ℝ) (D : ℝ), 6 ≤ D → ∃ A₀ : ℝ, ∀ p : ℝ, 1 ≤ p →
    ∀ (F : Flow K) (m : ℕ) (hm1 : F.Def (m + 1)) (S : EventSetting F m hm1 c₁ χ₀ D), A₀ ≤ F.βs m →
      (∫⁻ V in S.𝒰, F.condAvgNN m hm1
          (fun q => S.bad.indicator (fun _ => (1 : ℝ≥0∞)) (q.1, V)) V ^ p ∂(F.law (m + 1) hm1)) /
          F.law (m + 1) hm1 S.𝒰 ≤
        ENNReal.ofReal (Real.exp (Real.log (F.βs m) ^ D - Real.log (F.βs m) ^ (D + 1)))

/-- **x.jensen** (09:181-186): the inequality for every `X ≥ 0` and the two bounds. M1
Jensen is `p = 1`. Users: l.byparts (Step 3), l.polynomials (last claim), l.onevent (Step 5), l.backstep
(Step 4, the inequality for `(1-χ)|P(B)|`). -/
def Stmt (N : ℕ) (ε : ℝ) (K : Construction N ε) : Prop :=
  Ineq N ε K ∧ PartGrad N ε K ∧ PartBad N ε K

end JensenP

/-! ## Lemma 9.3 -/

namespace BypartsP

/-- **Lemma 9.3 (l.byparts)** (09:150-157). Clause map: the data (09:13-20) — `OneStepDataWith`; the chart `H`, `c₁`,
`χ₀`, the setting (e.event) with `D ≥ 6` — M1 `EventSetting`; "Let `n ≥ 0`, `p ≥ 1` and `ε > 0`"; "`e ∉ 𝒯` a
fine link with `|e - bo| ≤ (log β_m)^5`"; "`f` a function of a fine field which vanishes on `𝒯` and of a coarse
field, continuously differentiable in the fine field", "`F` a number with `|f| ≤ F` and `|∂_{e'}f| ≤ F` for
every `e'` at all fields with `|A|, |B| ≤ 2(log β_m)^{2D+7}`" — M1 `Byparts.FunHyp S f Fb` (jointly Borel;
`e' ∉ 𝒯`, `A` vanishing on `𝒯`); "If `β_m ≥ C(D,n,p,ε)`" — `∃ A₀` after these (and the data, `H`, `c₁`, `χ₀`);
(e.byparts): `‖⟨(A-JB)_e f⟩ - Σ_{e'} Γ(e,e')⟨∂_{e'}f - f ∂_{e'}(Σ_{j=1}^n s^jY_j + 𝓡)⟩‖_{p,𝒰} ≤ F β_m^{-(n+1)/2+ε}`,
the vector norm of the `𝔰𝔲(N)`-valued function (09:47, components suppressed), the sum over the free links.
The averages are genuine conditional expectations on `𝒰` (`AvgIntegrable`) and the argument of the norm is a.e.
measurable for the law of `U_{m+1}` on `𝒰` (09:104-106).
M1 Byparts is the case `n = 0`, `p = 1`, `𝓡 = 0`, `K = K̃_m`. -/
def Stmt (N : ℕ) (ε : ℝ) (K : Construction N ε) : Prop :=
  ∀ (c : ℝ) (Cj : ℕ → ℝ) (q : ℕ) (u CW : ℝ) (CR : ℝ → ℝ → ℝ),
    ∀ H : HaarChart N, ∀ c₁ : ℝ, LogRadius N c₁ → ∀ χ₀ : ℝ → ℝ, CutoffSpec χ₀ →
    ∀ D : ℝ, 6 ≤ D → ∀ (n : ℕ) (p : ℝ), 1 ≤ p → ∀ ε₁ : ℝ, 0 < ε₁ → ∃ A₀ : ℝ,
    ∀ W : (F : Flow K) → (m : ℕ) → F.Def m → Fin (q + 1) → LocalAction N c Cj,
    OneStepDataWith K q W u CW CR →
    ∀ (F : Flow K) (m : ℕ) (hm1 : F.Def (m + 1)) (S : EventSetting F m hm1 c₁ χ₀ D), A₀ ≤ F.βs m →
      let Γ := torusGamma K (W F m hm1.prev 0) (F.side (m + 1)) (F.side m)
      let J := jmapT K.params (F.side (m + 1)) (F.side m) (W F m hm1.prev 0).kernel
      let Y : ℕ → Field (Torus (F.side m)) (Lie N) → Field (Torus (F.side (m + 1))) (Lie N) → ℝ :=
        fun j => torusYj K (W F m hm1.prev) H j
      let R := remainderR F m hm1.prev (W F m hm1.prev)
      ∀ e : Link (Torus (F.side m)), ¬ inTreeT K.b e →
        (pdist e.1 (coarsePt (F.side_succ hm1) S.o) : ℝ) ≤ Real.log (F.βs m) ^ 5 →
        ∀ (f : Field (Torus (F.side m)) (Lie N) → Field (Torus (F.side (m + 1))) (Lie N) → ℝ) (Fb : ℝ),
          _root_.YMFlow.Byparts.FunHyp S f Fb →
          let g₁ : Field (Torus (F.side m)) (Lie N) → Field (Torus (F.side (m + 1))) (Lie N) → Lie N :=
            fun A B => f A B • (A e - applyJT J B e)
          let g₂ : FreeT K.b (F.side m) → Field (Torus (F.side m)) (Lie N) →
              Field (Torus (F.side (m + 1))) (Lie N) → Lie N := fun e' A B =>
            coordGrad (fun A' => f A' B) A e'.1 -
              f A B • coordGrad (fun A' => ∑ j ∈ Finset.Icc 1 n, S.s ^ j * Y j A' B + R A') A e'.1
          let Φ : Field (Torus (F.side (m + 1))) (SU N) → ℝ := fun V =>
            ‖S.avg g₁ V - ∑ e' : FreeT K.b (F.side m), Γ e e'.1 • S.avg (g₂ e') V‖
          (∀ V ∈ S.𝒰, AvgIntegrable S g₁ V ∧ ∀ e' : FreeT K.b (F.side m), AvgIntegrable S (g₂ e') V) ∧
          AEMeasurable Φ ((F.law (m + 1) hm1).restrict S.𝒰) ∧
          normPU (F.law (m + 1) hm1) S.𝒰 p Φ ≤ ENNReal.ofReal (Fb * F.βs m ^ (-((n : ℝ) + 1) / 2 + ε₁))

end BypartsP

/-! ## Lemma 9.4 -/

namespace HSEquation

/-- **Lemma 9.4 (l.hsequation)** (09:206-217). Clause map: "Let `n ≥ 0`, `w ≥ 0`, `p ≥ 1` and `ε > 0`"; "`f` as
in (e.interpolation)" — measurable and M1 `InterpHyp`; `F_e` (09:204) — `FeSup` with
`ρ = 2(log β_m)^{2D+7}`; "`Σ_e F_e ≤ C(ε')β_m^{-w+ε'}` for every `ε' > 0`" — the function `Cf`; "the sum of `F_e`
over the links with `|e - bo| > (log β_m)^5` is smaller than every power of `β_m^{-1}`" — the function `Cfar`
(`≤ Cfar(v) β_m^{-v}` for every `v`); "`G` measurable, continuously differentiable in the fine field, with
`|G| ≤ G₀`, `|∂_{e'}G| ≤ G₀` at the fields with `|A|,|B| ≤ 2(log β_m)^{2D+7}`" — M1 `Byparts.FunHyp S G G₀`;
"If `β_m` is larger than a constant which depends on `D`, `n`, `p`, `ε` and the constants in the hypothesis,
then (e.hsequation) with `C` depending on the same quantities" — `∃ A₀ C` after `Cf`, `Cfar` (and the data,
`H`, `c₁`, `χ₀`); (e.hsequation): `‖⟨G(f - E[f(JB+Z,B)])⟩ - ⟨𝖷^f·∂G⟩ + ⟨G 𝖷^f·∂(Σ_{j=1}^n s^jY_j + 𝓡)⟩‖_{p,𝒰}
≤ C G₀ β_m^{-w-(n+1)/2+ε}`, with `𝖷^f·∂G = MG Γ J G f`. The sums over `e` run over the free links. The
objects are the paper's: `E[f(JB+Z,B)]` is a Gaussian expectation (`CovPSDT`,
`f(JB+·,B)` integrable for every `B`), the three averages are genuine conditional expectations on `𝒰`
(`AvgIntegrable`), and the argument of the norm is a.e. measurable for the law of `U_{m+1}` on `𝒰`. -/
def Stmt (N : ℕ) (ε : ℝ) (K : Construction N ε) : Prop :=
  ∀ (c : ℝ) (Cj : ℕ → ℝ) (q : ℕ) (u CW : ℝ) (CR : ℝ → ℝ → ℝ),
    ∀ H : HaarChart N, ∀ c₁ : ℝ, LogRadius N c₁ → ∀ χ₀ : ℝ → ℝ, CutoffSpec χ₀ →
    ∀ D : ℝ, 6 ≤ D → ∀ (n : ℕ) (w : ℝ), 0 ≤ w → ∀ p : ℝ, 1 ≤ p → ∀ ε₁ : ℝ, 0 < ε₁ →
    ∀ Cf Cfar : ℝ → ℝ, ∃ A₀ C : ℝ,
    ∀ W : (F : Flow K) → (m : ℕ) → F.Def m → Fin (q + 1) → LocalAction N c Cj,
    OneStepDataWith K q W u CW CR →
    ∀ (F : Flow K) (m : ℕ) (hm1 : F.Def (m + 1)) (S : EventSetting F m hm1 c₁ χ₀ D), A₀ ≤ F.βs m →
      let Γ := torusGamma K (W F m hm1.prev 0) (F.side (m + 1)) (F.side m)
      let J := jmapT K.params (F.side (m + 1)) (F.side m) (W F m hm1.prev 0).kernel
      let Y : ℕ → Field (Torus (F.side m)) (Lie N) → Field (Torus (F.side (m + 1))) (Lie N) → ℝ :=
        fun j => torusYj K (W F m hm1.prev) H j
      let R := remainderR F m hm1.prev (W F m hm1.prev)
      let ρ := 2 * Real.log (F.βs m) ^ (2 * D + 7)
      ∀ f : Field (Torus (F.side m)) (Lie N) → Field (Torus (F.side (m + 1))) (Lie N) → ℝ,
        Measurable (fun x : Field (Torus (F.side m)) (Lie N) × Field (Torus (F.side (m + 1))) (Lie N) =>
          f x.1 x.2) → InterpHyp F m f →
        (∀ ε' : ℝ, 0 < ε' → ∑ e : FreeT K.b (F.side m), FeSup K.b Γ J f ρ e.1 ≤
          ENNReal.ofReal (Cf ε' * F.βs m ^ (-w + ε'))) →
        (∀ v : ℝ, ∑ e ∈ Finset.univ.filter (fun e : FreeT K.b (F.side m) =>
            Real.log (F.βs m) ^ 5 < (pdist e.1.1 (coarsePt (F.side_succ hm1) S.o) : ℝ)),
            FeSup K.b Γ J f ρ e.1 ≤ ENNReal.ofReal (Cfar v * F.βs m ^ (-v))) →
        ∀ (G : Field (Torus (F.side m)) (Lie N) → Field (Torus (F.side (m + 1))) (Lie N) → ℝ) (G₀ : ℝ),
          _root_.YMFlow.Byparts.FunHyp S G G₀ →
          let g₁ : Field (Torus (F.side m)) (Lie N) → Field (Torus (F.side (m + 1))) (Lie N) → ℝ :=
            fun A B => G A B * (f A B - gaussExpT Γ (fun Z => f (applyJT J B + Z) B))
          let g₃ : Field (Torus (F.side m)) (Lie N) → Field (Torus (F.side (m + 1))) (Lie N) → ℝ :=
            fun A B => G A B * MG Γ J (fun A' _ => ∑ j ∈ Finset.Icc 1 n, S.s ^ j * Y j A' B + R A') f A B
          let Φ : Field (Torus (F.side (m + 1))) (SU N) → ℝ := fun V =>
            S.avg g₁ V - S.avg (MG Γ J G f) V + S.avg g₃ V
          (CovPSDT N Γ ∧ ∀ B : Field (Torus (F.side (m + 1))) (Lie N),
            Integrable (fun x => f (applyJT J B + fieldOfCoord x) B)
              (multivariateGaussian 0 (covMatT (N := N) Γ))) ∧
          (∀ V ∈ S.𝒰, AvgIntegrable S g₁ V ∧ AvgIntegrable S (MG Γ J G f) V ∧ AvgIntegrable S g₃ V) ∧
          AEMeasurable Φ ((F.law (m + 1) hm1).restrict S.𝒰) ∧
          normPU (F.law (m + 1) hm1) S.𝒰 p Φ ≤
            ENNReal.ofReal (C * G₀ * F.βs m ^ (-w - ((n : ℝ) + 1) / 2 + ε₁))

end HSEquation

/-! ## Lemma 9.5 -/

namespace Polynomials

/-- **l.polynomials, the expansion** (09:249-255). Clause map: the data and the setting (e.event) as in
l.byparts; "`ν > 0`, `d, n ≥ 0`, `f` a polynomial of degree at most `d` which is local at `𝒴` with rate `ν`"
(09:243-245) — M1 `MvPolynomial (LocalVar …)`, `totalDegree`, `IsLocalAt`, `AdmissibleCentres` (nonempty, at most
three points of `Y` within `(log β_m)^4` of `o`); `v = min{u+1/2, (n+1)/2}`; "for all `p ≥ 1` and `ε > 0`" with
`C(D, ν, d, n, p, ε)`, and the floor `β_m ≥ C₀(D, ν, d)` (the paper has none); (e.polynomials):
`‖⟨f⟩ - Σ_{j=0}^n s^j⟨f⟩_j + cov[f(JB+Z,B), 𝓡(JB+Z)]‖_{p,𝒰} ≤ C β_m^{-v+ε}` with `⟨f⟩_j` the formal averages
(e.formalaverage) on the torus (`formalAvgT` with `Γ^Λ`, `J^Λ`, `Y_j`) at `B = S.Bfld V`, the covariance with
respect to `Z` for given `B` (`gaussCovT`). The conclusion also asserts the conditions under which the objects
are the paper's: `⟨f⟩_j`, `j ≤ n` (`FormalIntegrable`, 09:233 "for polynomials `f` all expectations are
finite"), the covariance at every coarse field (`GaussCovDomain`, which contains `CovPSDT`), the average `⟨f⟩`
on `𝒰` (`AvgIntegrable`), and the a.e. measurability of the argument of the norm.
  The empty set of centres (09:243, "at most three points") with a polynomial of degree zero is
covered: the conclusion does not depend on `𝒴`, and a constant which is local at `∅` is local at `{o}` (probe in
the tests). -/
def PartPoly (N : ℕ) (ε : ℝ) (K : Construction N ε) : Prop :=
  ∀ (c : ℝ) (Cj : ℕ → ℝ) (q : ℕ) (u CW : ℝ) (CR : ℝ → ℝ → ℝ),
    ∀ H : HaarChart N, ∀ c₁ : ℝ, LogRadius N c₁ → ∀ χ₀ : ℝ → ℝ, CutoffSpec χ₀ →
    ∀ D : ℝ, 6 ≤ D → ∀ ν : ℝ, 0 < ν → ∀ d : ℕ, ∃ C₀ : ℝ,
    ∀ (n : ℕ) (p : ℝ), 1 ≤ p → ∀ ε₁ : ℝ, 0 < ε₁ → ∃ C : ℝ,
    ∀ W : (F : Flow K) → (m : ℕ) → F.Def m → Fin (q + 1) → LocalAction N c Cj,
    OneStepDataWith K q W u CW CR →
    ∀ (F : Flow K) (m : ℕ) (hm1 : F.Def (m + 1)) (S : EventSetting F m hm1 c₁ χ₀ D)
      (𝒴 : Finset (Pt (Torus (F.side (m + 1)))))
      (f : MvPolynomial (LocalVar K.b (F.side (m + 1)) (F.side m) N) ℝ),
      C₀ ≤ F.βs m → AdmissibleCentres S.o S.RY (F.βs m) 𝒴 → f.totalDegree ≤ d →
      IsLocalAt (F.side_succ hm1) f 𝒴 ν →
      let Γ := torusGamma K (W F m hm1.prev 0) (F.side (m + 1)) (F.side m)
      let J := jmapT K.params (F.side (m + 1)) (F.side m) (W F m hm1.prev 0).kernel
      let Y : ℕ → Field (Torus (F.side m)) (Lie N) → Field (Torus (F.side (m + 1))) (Lie N) → ℝ :=
        fun j => torusYj K (W F m hm1.prev) H j
      let R := remainderR F m hm1.prev (W F m hm1.prev)
      let Φ : Field (Torus (F.side (m + 1))) (SU N) → ℝ := fun V =>
        S.avg (localEval f) V -
          ∑ j ∈ Finset.range (n + 1), S.s ^ j * formalAvgT Γ J Y (localEval f) j (S.Bfld V) +
          gaussCovT Γ (fun Z => localEval f (applyJT J (S.Bfld V) + Z) (S.Bfld V))
            (fun Z => R (applyJT J (S.Bfld V) + Z))
      (∀ B, FormalIntegrable Γ J Y (localEval f) n B) ∧
      (∀ B, GaussCovDomain Γ (fun Z => localEval f (applyJT J B + Z) B) (fun Z => R (applyJT J B + Z))) ∧
      (∀ V ∈ S.𝒰, AvgIntegrable S (localEval f) V) ∧
      AEMeasurable Φ ((F.law (m + 1) hm1).restrict S.𝒰) ∧
      normPU (F.law (m + 1) hm1) S.𝒰 p Φ ≤
        ENNReal.ofReal (C * F.βs m ^ (-min (u + 1 / 2) (((n : ℝ) + 1) / 2) + ε₁))

/-- **l.polynomials, the covariance** (09:255-256): "it is at most `C β_m^{-u+ε}` on `𝒰`": for `V ∈ 𝒰` and
`B = S.Bfld V`, the covariance is the paper's (`GaussCovDomain`) and
`|cov[f(JB+Z,B), 𝓡(JB+Z)]| ≤ C β_m^{-u+ε₁}`, with `C(D, ν, d, ε)` above the floor `C₀(D, ν, d)`. The empty set of
centres at degree zero is covered as in `PartPoly`. Users: l.onevent (Step 4), l.backstep (Step 3, "its bound
for the covariance"). -/
def PartCov (N : ℕ) (ε : ℝ) (K : Construction N ε) : Prop :=
  ∀ (c : ℝ) (Cj : ℕ → ℝ) (q : ℕ) (u CW : ℝ) (CR : ℝ → ℝ → ℝ),
    ∀ c₁ : ℝ, LogRadius N c₁ → ∀ χ₀ : ℝ → ℝ, CutoffSpec χ₀ →
    ∀ D : ℝ, 6 ≤ D → ∀ ν : ℝ, 0 < ν → ∀ d : ℕ, ∃ C₀ : ℝ, ∀ ε₁ : ℝ, 0 < ε₁ → ∃ C : ℝ,
    ∀ W : (F : Flow K) → (m : ℕ) → F.Def m → Fin (q + 1) → LocalAction N c Cj,
    OneStepDataWith K q W u CW CR →
    ∀ (F : Flow K) (m : ℕ) (hm1 : F.Def (m + 1)) (S : EventSetting F m hm1 c₁ χ₀ D)
      (𝒴 : Finset (Pt (Torus (F.side (m + 1)))))
      (f : MvPolynomial (LocalVar K.b (F.side (m + 1)) (F.side m) N) ℝ),
      C₀ ≤ F.βs m → AdmissibleCentres S.o S.RY (F.βs m) 𝒴 → f.totalDegree ≤ d →
      IsLocalAt (F.side_succ hm1) f 𝒴 ν →
      let Γ := torusGamma K (W F m hm1.prev 0) (F.side (m + 1)) (F.side m)
      let J := jmapT K.params (F.side (m + 1)) (F.side m) (W F m hm1.prev 0).kernel
      let R := remainderR F m hm1.prev (W F m hm1.prev)
      ∀ V ∈ S.𝒰,
        GaussCovDomain Γ (fun Z => localEval f (applyJT J (S.Bfld V) + Z) (S.Bfld V))
          (fun Z => R (applyJT J (S.Bfld V) + Z)) ∧
        |gaussCovT Γ (fun Z => localEval f (applyJT J (S.Bfld V) + Z) (S.Bfld V))
          (fun Z => R (applyJT J (S.Bfld V) + Z))| ≤ C * F.βs m ^ (-u + ε₁)

/-- **l.polynomials, the last claim** (09:256-257): "`‖⟨1⟩ - 1‖_{p,𝒰}` is smaller than every power of
`β_m^{-1}`": above a floor `A₀(D)`, for every `p ≥ 1` and every `v` there is `C` with
`‖⟨1⟩ - 1‖_{p,𝒰} ≤ C β_m^{-v}`; `⟨1⟩` is a genuine conditional expectation on `𝒰` and the argument of the norm is
a.e. measurable. `⟨1⟩` does not depend on the data. M1 PolyZero.PartOne is
`p = 1`. -/
def PartOne (N : ℕ) (ε : ℝ) (K : Construction N ε) : Prop :=
  ∀ c₁ : ℝ, LogRadius N c₁ → ∀ χ₀ : ℝ → ℝ, CutoffSpec χ₀ → ∀ D : ℝ, 6 ≤ D → ∃ A₀ : ℝ,
    ∀ p : ℝ, 1 ≤ p → ∀ v : ℝ, ∃ C : ℝ,
    ∀ (F : Flow K) (m : ℕ) (hm1 : F.Def (m + 1)) (S : EventSetting F m hm1 c₁ χ₀ D), A₀ ≤ F.βs m →
      (∀ V ∈ S.𝒰, AvgIntegrable S (fun _ _ => (1 : ℝ)) V) ∧
      AEMeasurable (fun V => S.avg (fun _ _ => (1 : ℝ)) V - 1) ((F.law (m + 1) hm1).restrict S.𝒰) ∧
      normPU (F.law (m + 1) hm1) S.𝒰 p (fun V => S.avg (fun _ _ => (1 : ℝ)) V - 1) ≤
        ENNReal.ofReal (C * F.βs m ^ (-v))

/-- **Lemma 9.5 (l.polynomials)** (09:249-257): the expansion, the bound for the covariance and the last claim.
M1 PolyZero is the order zero (`n = 0`, `𝓡 = 0`, `p = 1`). -/
def Stmt (N : ℕ) (ε : ℝ) (K : Construction N ε) : Prop :=
  PartPoly N ε K ∧ PartCov N ε K ∧ PartOne N ε K

end Polynomials

/-! ## Lemma 9.7 -/

namespace OnEvent

/-- **Lemma 9.7 (l.onevent)** (09:311-317). Clause map: "under the hypotheses of p.comparison" — the data,
`H`, `n`; "`Y`, `𝒰`, `g` and `B` as in (e.event)" — M1 `EventSetting` (`D ≥ 6`, 09:51); "`1 ≤ j ≤ 3`, links
`e_1, …, e_j` of `Y` within distance `(log β_m)^4` of `o`"; "for all `p ≥ 1` and `ε > 0`" with `C(D,n,p,ε)` and
the floor `β_m ≥ C₀(D,n,p,ε)`; `‖∂_{e_1}⋯∂_{e_j}Ψ(B)‖_{p,𝒰} ≤ C β_m^{-v+ε}` with `Ψ` the
function (e.comparison) on `ℤ⁴` (09:297; `PsiDerivZ`, every realisation `(P, Z)` of `Z`) at the coarse
field `B` supported in `Y`, regarded as a field of `ℤ⁴` (`cubeLift` around any lift `o'` of `o`; `Ψ` is
invariant under the translations of `ℤ⁴`), the links of `Y` lifted around `o'`; the size of the derivative in
each direction of the basis (equivalent to `coordDerivMax` up to a factor depending on `N`). The conclusion also
asserts, at the fields `B(V)`, `V ∈ 𝒰`, what makes the derivatives the paper's, as p.comparison does at its fields
namely: the cover terms of `S̄_{m+1}` and the terms of `𝓡` (at every
`JB + Z(ω)`) are `C³` along the slices, the sums of `PsiDerivZ` converge absolutely (`PsiDerivSummable`), and the
expectation in its last sum is that of the sum (`RemGaussAbsSummable`); and the argument of the norm is a.e.
measurable for the law of `U_{m+1}` on `𝒰`. -/
def Stmt (N : ℕ) (ε : ℝ) (K : Construction N ε) : Prop :=
  ∀ (c : ℝ) (Cj : ℕ → ℝ) (q : ℕ) (u CW : ℝ) (CR : ℝ → ℝ → ℝ),
    ∀ (H : HaarChart N) (n : ℕ),
    ∀ c₁ : ℝ, LogRadius N c₁ → ∀ χ₀ : ℝ → ℝ, CutoffSpec χ₀ →
    ∀ D : ℝ, 6 ≤ D → ∀ p : ℝ, 1 ≤ p → ∀ ε₁ : ℝ, 0 < ε₁ → ∃ C₀ C : ℝ,
    ∀ W : (F : Flow K) → (m : ℕ) → F.Def m → Fin (q + 1) → LocalAction N c Cj,
    OneStepDataWith K q W u CW CR →
    ∀ (F : Flow K) (m : ℕ) (hm1 : F.Def (m + 1)) (S : EventSetting F m hm1 c₁ χ₀ D), C₀ ≤ F.βs m →
    ∀ (Ω₀ : Type) [MeasurableSpace Ω₀] (P : Measure Ω₀) (Z : Ω₀ → Field ℤ (Lie N)),
      IsCentredGaussianField P Z (scalarCov ((W F m hm1.prev 0).kernel.gamma K.params)) →
    ∀ o' : Pt ℤ, proj (F.side (m + 1)) o' = S.o →
    ∀ j ∈ Finset.range 3, ∀ es : Fin (j + 1) → Link ℤ,
      (∀ i, InCube o' S.RY (es i).1 ∧ InCube o' S.RY (es i).tgt ∧
        (pdist (es i).1 o' : ℝ) ≤ Real.log (F.βs m) ^ 4) →
      (∀ V ∈ S.𝒰,
        (∀ i, SmoothSlicesAt 3 (F.sbarTerm (m + 1) hm1 (F.βs m ^ (-(1 : ℝ) / 2)) i)
          (cubeLift o' S.RY (S.Bfld V))) ∧
        (∀ (i : F.RemIdx m q) (ω : Ω₀), SmoothSlicesAt 3 (F.remTerm m hm1.prev q (W F m hm1.prev) i)
          (((W F m hm1.prev 0).kernel.jmap K.params).act (cubeLift o' S.RY (S.Bfld V)) + Z ω)) ∧
        ∀ Xs : Fin (j + 1) → Lie N,
          PsiDerivSummable F m hm1 (W F m hm1.prev) H n P Z (cubeLift o' S.RY (S.Bfld V)) es Xs ∧
          RemGaussAbsSummable F m hm1.prev (W F m hm1.prev) P Z ((W F m hm1.prev 0).kernel.jmap K.params)
            (cubeLift o' S.RY (S.Bfld V)) es Xs) ∧
      ∀ as : Fin (j + 1) → LieIdx N,
        AEMeasurable (fun V => PsiDerivZ F m hm1 (W F m hm1.prev) H n P Z (cubeLift o' S.RY (S.Bfld V)) es
            (fun i => lieBasis N (as i))) ((F.law (m + 1) hm1).restrict S.𝒰) ∧
        normPU (F.law (m + 1) hm1) S.𝒰 p (fun V =>
          PsiDerivZ F m hm1 (W F m hm1.prev) H n P Z (cubeLift o' S.RY (S.Bfld V)) es
            (fun i => lieBasis N (as i))) ≤
          ENNReal.ofReal (C * F.βs m ^ (-min (u + 1 / 2) (((n : ℝ) + 1) / 2) + ε₁))

end OnEvent

/-! ## Proposition 9.6 -/

namespace Comparison

/-- **Proposition 9.6 (p.comparison)** (09:299-307). Clause map: "`W_0, …, W_q` and `𝓡` as in (e.data), where
`𝓡` is of order `u ≥ 1/2`" — `OneStepDataWith K q W u CW CR` (its constants before `C`); "let `n ≥ 0`"; "the functions (e.comparison) of the fields at
scale `ℓ_{m+1}` are of order `min{u+1/2, (n+1)/2}`" — for all `D ≥ 1`, `ε₁ > 0` one `C` (depending on `N`, `q`,
`n`, `D`, `ε` and the data's constants, all quantified before it) such that whenever `U_{m+1}` is defined, for
every realisation `(P, Z)` of the Gaussian field `Z` on `ℤ⁴` (covariance `(W 0).kernel.gamma`), the norm
(e.norm) with `β_m` of `Ψ` (`psiNormD`: `K'`, `J`, `Z`, `P_j` on `ℤ⁴`, 09:297) is at most
`C β_m^{-v+ε₁}`; at the fields of the norm the cover terms of `S̄_{m+1}` and the terms of `𝓡` are `C³` along
the slices (at every `JB + Z(ω)` for the latter) and the sums of `PsiDerivZ` converge absolutely
(`PsiDerivSummable`), and the expectation in the last sum of `PsiDerivZ` is that of the sum
(`RemGaussAbsSummable`), so the derivatives are the paper's. The chart `H`
(the density `υ` in `P_j`) is any. -/
def Stmt (N : ℕ) (ε : ℝ) (K : Construction N ε) : Prop :=
  ∀ (c : ℝ) (Cj : ℕ → ℝ) (q : ℕ) (u CW : ℝ) (CR : ℝ → ℝ → ℝ),
    ∀ (H : HaarChart N) (n : ℕ),
    ∀ D : ℝ, 1 ≤ D → ∀ ε₁ : ℝ, 0 < ε₁ → ∃ C : ℝ,
    ∀ W : (F : Flow K) → (m : ℕ) → F.Def m → Fin (q + 1) → LocalAction N c Cj,
    OneStepDataWith K q W u CW CR →
    ∀ (F : Flow K) (m : ℕ) (hm1 : F.Def (m + 1))
      (Ω₀ : Type) [MeasurableSpace Ω₀] (P : Measure Ω₀) (Z : Ω₀ → Field ℤ (Lie N)),
      IsCentredGaussianField P Z (scalarCov ((W F m hm1.prev 0).kernel.gamma K.params)) →
      (∀ B : Field ℤ (Lie N), (∀ e, ‖B e‖ ≤ Real.log (F.βs m) ^ D) →
        (∀ i, SmoothSlicesAt 3 (F.sbarTerm (m + 1) hm1 (F.βs m ^ (-(1 : ℝ) / 2)) i) B) ∧
        (∀ (i : F.RemIdx m q) (ω : Ω₀), SmoothSlicesAt 3 (F.remTerm m hm1.prev q (W F m hm1.prev) i)
          (((W F m hm1.prev 0).kernel.jmap K.params).act B + Z ω)) ∧
        ∀ j ∈ Finset.range 3, ∀ (es : Fin (j + 1) → Link ℤ) (Xs : Fin (j + 1) → Lie N),
          PsiDerivSummable F m hm1 (W F m hm1.prev) H n P Z B es Xs ∧
          RemGaussAbsSummable F m hm1.prev (W F m hm1.prev) P Z ((W F m hm1.prev 0).kernel.jmap K.params)
            B es Xs) ∧
      psiNormD F m hm1 (W F m hm1.prev) H n P Z D ≤
        ENNReal.ofReal (C * F.βs m ^ (-min (u + 1 / 2) (((n : ℝ) + 1) / 2) + ε₁))

end Comparison

end M2

end YMFlow
