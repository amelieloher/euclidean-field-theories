module

public import YMFlow.M2.Statements.Heat
public import YMFlow.Paper.Defs.S6

/-!
# M2: the perturbative flow (Section 3, the analytic part of Section 8, l.betaexp, l.localcoeff)

The statements of the 15 nodes of the perturbative flow: p.perturbative (split into x.pertstep,
x.pertconv, x.pertlimits), p.coefficients, x.gaugeobs, l.actions, l.laplace (split into x.laplaceradius and
x.laplaceasymp), l.output, l.flowseries, x.jetform, l.betaexp and l.localcoeff. The paper is
cited here by `file:line` (`03:` for `03-perturbative.tex` and so on).

**Conventions**. Forms of the derivative normalisation (M1 `Form`, `coverForm`, `GprimeZ`):
`D^lW(1)` and `G'_{h,l}` are the symmetric `l`-linear forms whose diagonal is `l!` times the homogeneous
part of degree `l`. The fixed tree `𝒯` is M1's `inTree`, whose links join points of one cell
`by + {0,…,b-1}⁴`: it is the tree which Section 11 chooses (11:30-31), so the clause "do not depend on the
choice of the tree" of l.output and p.perturbative is not stated (there is one tree). It is (deliberately
NOT TAKEN): the paper asserts it at 08:244, 08:338 (and of `K'` at 03:37, 06:133), and its only reader is
11:32, which moves from the tree of Section 8 to a tree whose links join points of the cell; every M2 statement
uses M1's `inTree` (or `inTreeT`), which is already such a tree, so no M2 statement compares two trees. M3
reads 𝒯 only through this tree (B:17, B:29, B:422) and proves its own independence of the gauge condition
(B:33), not from l.output. The chart `H` of Haar
measure (M1 `HaarChart`) enters only through the Taylor coefficients at `0` of `log υ` (`logUpsilonNeg`);
statements quantify over it.

**Shared clauses** (new definitions below, each with its paper lines): `M2.PertLevel` (part (ii) of
p.perturbative at one level, with the domain of the block average), `M2.Reproduces` (part (iii) at one level),
`M2.coupCoeff` (the numbers `a^{(h)}_{m,i}` of 08:309-311), `M2.IsJetChange` ((e.change), 08:317-320, for one
chart), `M2.jetComb` (its right side, the jet form of part (iii), 08:311-316),
`M2.seriesForms` (the coefficient forms of the series (e.series) on `ℤ⁴`), `M2.constTerm`, `M2.nonConst`
(12:13). The norm of mixed kernels with one slot fixed is P2's `kernANorm` with the positions `posZ`
(`Statements/Heat`, here P2; the other reading `mixedNorm` of (e.formnorm) takes the supremum
over a slot and its colour, P2's with the supremum over the link and the full coefficient size, as 06:16;
P2's is kept). The parity of polynomials is `ZPolyParity` (`Common`).

**Strengthened statements.** Only conclusions were
added; no hypothesis, and no change of the forms that M2R0 fixed (`FlowSeries.PartII`, `LocalCoeff` up to its
symmetry). x.laplaceradius, x.laplaceasymp and l.laplace conclude the chart and the logarithms at their radius
(`LaplaceRadius.Chart`); x.laplaceradius also the second derivative of `Φ` (`LaplaceRadius.Hessian`);
`LaplaceAsymp.Body` the domain of the cumulants (`CovPSDT`, `FormalIntegrable`); `Laplace.RegionBody` `β₀ > 0`;
l.output the absolute convergence of its sums (`HeatConvZ`); x.jetform the numbers `a^{(h)}_i`
(`JetForm.PartCoup`); x.pertstep the Maxwell equation (e.amh) (`PertStep.PartAmh`); l.localcoeff the
convergence of the sums which define `P_{i,j}` (`LocalCoeff.StepConv`).
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology
open scoped ENNReal

namespace YMFlow

namespace M2

variable {N : ℕ} {ε : ℝ}


/-! ## New definitions for the perturbative flow -/

/-- **Part (ii) of p.perturbative at one level `m`** (03:80-81; 08:323, "Suppose that $W_{m,0},\ldots,
W_{m,q}$ are local actions with the properties in~(ii)"): the second derivative of `W_0` at the flat field
is `K_m` on each component (M1 `Kseq`), its Maxwell coefficient is one, those of `W_h`, `h ≥ 1`, vanish;
and the domain of the block average (03:58, "such that the second derivative $K$ of $W_0$ at the flat field
satisfies the bounds in part~(ii) of Definition~\ref{d.admissible}"): the bounds of Core `SecondDerivBounds`
with some constant. The first three conjuncts are the `m`-th clause (ii) of `IsPerturbativeFlow`, the
fourth follows from its clause (iv). The fourth is not implied by the first: Core `SecondDerivBounds` takes
the rate `c` of the local terms as its lower constant, so it also bounds the rate of the given actions (and
`IsTorusBlockAverage`, hence (iii), contains it). -/
def PertLevel {c : ℝ} {Cj : ℕ → ℝ} (K : Construction N ε) (q m : ℕ)
    (W : Fin (q + 1) → LocalAction N c Cj) : Prop :=
  (∀ e e' X Y, (W 0).hessian e e' X Y = Kseq K.params m e e' * inner ℝ X Y) ∧
    (W 0).HasMaxwell 1 ∧ (∀ h : Fin (q + 1), (h : ℕ) ≠ 0 → (W h).HasMaxwell 0) ∧
    ∃ C : ℝ, SecondDerivBounds (W 0).toLocalTerms C

/-- **Part (iii) of p.perturbative at one level** (03:82-84): the block average with parameter `β` of
`Σ_h β^{1-h} W_h` has, up to the order `β^{-q-1/2}`, the coefficients of the expansion of
`Σ_h (β')^{1-h} W'_h(exp(β^{-1/2}B))`, `β' = β + Σ_{h=1}^q a_h β^{1-h}`. It is the `m`-th clause (iii) of
`IsPerturbativeFlow` with `W = W_m`, `a = a_m`, `W' = W_{m+1}`, the actions `W'` with their own constants. -/
def Reproduces {c : ℝ} {Cj : ℕ → ℝ} (K : Construction N ε) (q : ℕ) (W : Fin (q + 1) → LocalAction N c Cj)
    (a : ℕ → ℝ) {c' : ℝ} {Cj' : ℕ → ℝ} (W' : Fin (q + 1) → LocalAction N c' Cj') : Prop :=
  ∃ P : ℕ → (l : ℕ) → Form N l, IsBlockAverage K W P ∧
    ∀ j, j ≤ 2 * q + 1 → ∀ (l : ℕ) (es : Fin l → Link ℤ) (Xs : Fin l → Lie N),
      P j l es Xs = finCoeff (reproducedCoeff a W' j) l es Xs

/-- **The numbers `a^{(h)}_{i}`** (08:309-311): the coefficients of
`(1 + Σ_{i'=1}^q a_{i'} x^{i'})^{1-h} = Σ_{i ≥ 0} a^{(h)}_i x^i`, as Taylor coefficients at `x = 0`
(`taylorCoeff`). The base is `1` at `x = 0`, so the function is smooth near `0` and the coefficients
are those of the power series. -/
def coupCoeff (q : ℕ) (a : ℕ → ℝ) (h i : ℕ) : ℝ :=
  taylorCoeff i fun x : ℝ => (1 + ∑ i' ∈ Finset.Icc 1 q, a i' * x ^ i') ^ ((1 : ℤ) - h)

/-- **The equations (e.change)** (08:317-320): for the quadratic form `Kq` (the `K` of l.graphs), the input
forms `G h l = G_{m,h,l}`, the numbers `a` and the next forms `G' h l = G_{m+1,h,l}`,
`G'_{m,h,l} = Σ_{i=0}^h a^{(h-i)}_i G_{m+1,h-i,l}` for every pair `(h,l)` with `l ≥ 2` and weight
`l - 2 + 2h ≤ 2q + 1` (the pair `(0,2)` included, where it reads `K' = G_{m+1,0,2}`), with `G'_{m,h,l}` the
forms `GprimeZ` on `ℤ⁴` (08:176, 08:107) for the chart `H` of Haar measure. Users quantify the chart. -/
def IsJetChange (K : Construction N ε) (H : HaarChart N) (q : ℕ) (Kq : Kern) (G : ℕ → (l : ℕ) → Form N l)
    (a : ℕ → ℝ) (G' : ℕ → (l : ℕ) → Form N l) : Prop :=
  ∀ h l : ℕ, 2 ≤ l → l + 2 * h ≤ 2 * q + 3 →
    GprimeZ K H q Kq G h l = ∑ i ∈ Finset.range (h + 1), coupCoeff q a (h - i) i • G' (h - i) l

/-- **The jet combination of (e.change)** (08:311-316): the form of degree `l` of the coefficient of
`β^{-j/2}` in `Σ_h (β')^{1-h} W'_h(exp(β^{-1/2}B))`, for the forms `G h l = D^lW'_h(1)` and the numbers `a`:
`Σ_{i=0}^{H} a^{(H-i)}_i G_{H-i,l}` with `H = (j + 2 - l)/2` (the degree-`l` part of `W'_h` carries
`β^{1-h-l/2}`, so `j = l - 2 + 2h`, 08:315-316), if `1 ≤ l ≤ j + 2` and `j + 2 - l` is even, and `0`
otherwise. -/
def jetComb (q : ℕ) (a : ℕ → ℝ) (G : ℕ → (l : ℕ) → Form N l) (j l : ℕ) : Form N l :=
  if 1 ≤ l ∧ l ≤ j + 2 ∧ (j + 2 - l) % 2 = 0 then
    ∑ i ∈ Finset.range ((j + 2 - l) / 2 + 1), coupCoeff q a ((j + 2 - l) / 2 - i) i • G ((j + 2 - l) / 2 - i) l
  else 0

/-- **The coefficient forms of the series (e.series) on `ℤ⁴`** (03:66-72, 08:104-110, 08:202): the form of
degree `l` of the coefficient `P_j` in the convention of `IsBlockAverage`
(`P_j(B) = Σ_l (1/l!) P_{j,l}(B,…,B)`): `G'_{h,l}` with `l = j + 2 - 2h` (`GprimeZ`, which includes
`G'_{0,2} = K'` and `G'_{0,1} = 0`), and `0` in the other degrees (degree `0`: the series is normalised at
`B = 0`, 08:102; degrees above `j + 2` or of the other parity, 08:104). -/
def seriesForms (K : Construction N ε) (H : HaarChart N) (q : ℕ) (Kq : Kern)
    (G : ℕ → (l : ℕ) → Form N l) (j l : ℕ) : Form N l :=
  if 1 ≤ l ∧ l ≤ j + 2 ∧ (j + 2 - l) % 2 = 0 then GprimeZ K H q Kq G ((j + 2 - l) / 2) l else 0

/-- The constant term `P(0) = P^{(0)}` of a polynomial on `ℤ⁴` (12:13), the kernel of degree `0`. -/
def constTerm (P : ZPoly N) : ℝ := P 0 Fin.elim0

/-- `P - P(0)`: the polynomial without its constant term (12:13, 12:285). -/
def nonConst (P : ZPoly N) : ZPoly N := fun d => if d = 0 then 0 else P d

/-! ## x.gaugeobs -/

namespace GaugeDiff

/-- **The derivatives of a local action are gauge invariant up to every order** (08:34, "The derivatives
of a local action have this property for every~$n$, because $W(\exp(A^\phi))=W(\exp(A))$"), for every
family of local terms (Core `LocalTerms`: smooth gauge invariant `a_X` with part (i) of d.admissible),
the forms `D^lW(1)` being M1 `coverForm` (`l ≥ 1`). -/
def PartLocal (N : ℕ) : Prop :=
  ∀ (c : ℝ) (Cj : ℕ → ℝ) (W : LocalTerms N c Cj) (n : ℕ), 1 ≤ n →
    GaugeInvUpTo n fun l => if hl : 1 ≤ l then coverForm W.a l hl else 0

/-- **The observation** (08:36-40, "Let $F_1,\ldots,F_n$ and $\tilde F_1,\ldots,\tilde F_n$ be gauge
invariant up to order~$n$, with $F_l=\tilde F_l$ for $l<n$. Then $F_n-\tilde F_n$ vanishes on
gradients."): `GaugeInvUpTo` (S8) of both families, equality in the degrees `1 ≤ l < n`, conclusion
M1 `Form.VanishesOnGrad`. -/
def PartObs (N : ℕ) : Prop :=
  ∀ n : ℕ, 1 ≤ n → ∀ F F' : (l : ℕ) → Form N l, GaugeInvUpTo n F → GaugeInvUpTo n F' →
    (∀ l, 1 ≤ l → l < n → F l = F' l) → (F n - F' n).VanishesOnGrad

/-- **x.gaugeobs** (08:32-40; shape N). Clause map: 08:34 → `PartLocal`; 08:36-40 → `PartObs`.
Difference: `PartLocal` (the sentence before the observation) is a part, since every user of the
observation (l.actions 08:53, x.pertconv 08:350, l.output 08:297) applies it to derivatives of local
actions. -/
def Stmt (N : ℕ) : Prop := PartLocal N ∧ PartObs N

end GaugeDiff

/-! ## l.actions -/

namespace Actions

/-- **Lemma l.actions** (08:42-50; shape N). Clause map:
* "Let $n\ge2$ and $\nu>0$" → `∀ n, 2 ≤ n`, then `∀ ν > 0` after the choice of the map (below);
* "$F_l$ a symmetric form of degree $l$ with $\|F_l\|_\nu<\infty$ which is invariant under translations,
  the symmetries of $\Z^4$ and conjugation by constants" → M1 `Form.IsSymm`, `Form.TransInv`,
  `Form.SymInv`, `Form.ConjInv`, `Form.wnorm ν ≠ ⊤`, for `2 ≤ l ≤ n`;
* "the forms $0,F_2,\ldots,F_n$ are gauge invariant up to order $n$" → `GaugeInvUpTo n` of the family
  with `0` in degree `1`;
* "a local action $W$, depending linearly on $(F_2,\ldots,F_n)$" → one linear map `Φ` from families of forms
  to families `a_X`, chosen before `ν` ("a single coherent linear construction across the
  rates"), which depends only on the degrees `2 ≤ l ≤ n`; its value is the family of a `LocalAction`;
* "$D^lW(1)=F_l$ for $2\le l\le n$" → M1 `coverForm (Φ F) l = F l`;
* "for some $\nu'=\nu'(N,n,\nu)>0$ and every $j$, $\sum_X e^{\nu'd(X)}\|a_X\|_{C^j}\le C(N,n,\nu,j)
  \max_l\|F_l\|_\nu$" → `ν'` after `ν`, `C j` before `F`, the `LocalAction` with the rate `ν'` and the
  constants `C j · max_l ‖F_l‖_ν` (Core `LocalTerms.summable`).
The map is linear on all families (a linear map on the subspace of admissible families extends). -/
def Stmt (N : ℕ) : Prop :=
  ∀ n : ℕ, 2 ≤ n →
    ∃ Φ : ((l : ℕ) → Form N l) →ₗ[ℝ] (Finset (Link ℤ) → Field ℤ (SU N) → ℝ),
      (∀ F F' : (l : ℕ) → Form N l, (∀ l, 2 ≤ l → l ≤ n → F l = F' l) → Φ F = Φ F') ∧
      ∀ ν : ℝ, 0 < ν → ∃ ν' : ℝ, 0 < ν' ∧ ∃ C : ℕ → ℝ, ∀ F : (l : ℕ) → Form N l,
        (∀ l, 2 ≤ l → l ≤ n → (F l).IsSymm ∧ (F l).TransInv ∧ (F l).SymInv ∧ (F l).ConjInv ∧
          (F l).wnorm ν ≠ ⊤) →
        GaugeInvUpTo n (fun l => if l = 1 then 0 else F l) →
        (∃ W : LocalAction N ν' (fun j => C j * (⨆ l ∈ Finset.Icc 2 n, (F l).wnorm ν).toReal),
            W.a = Φ F) ∧
          ∀ (l : ℕ) (hl : 1 ≤ l), 2 ≤ l → l ≤ n → coverForm (Φ F) l hl = F l

end Actions

/-! ## x.jetform -/

namespace JetForm

/-- The coefficient forms (DES8A item 3, "jet form"): the coefficient form of degree `l` of the coefficient
of `β^{-j/2}` in the expansion of `Σ_h (β')^{1-h} W'_h(exp(β^{-1/2}B))` (`finCoeff` of
`reproducedCoeff`) is the jet combination `jetComb` of the forms `D^lW'_h(1)` (M1 `coverForm` through S9
`actionForms`, which is `0` for `h > q`). -/
def PartCoeff (N : ℕ) : Prop :=
  ∀ (q : ℕ) (c : ℝ) (Cj : ℕ → ℝ) (a : ℕ → ℝ) (W' : Fin (q + 1) → LocalAction N c Cj) (j l : ℕ)
    (es : Fin l → Link ℤ) (Xs : Fin l → Lie N),
    finCoeff (reproducedCoeff a W' j) l es Xs = jetComb q a (actionForms W') j l es Xs

/-- The function form (DES8A item 3; read by p.comparison, 09:466-472, "have the same expansion in powers
of~$\beta_m^{-1/2}$"): the coefficient of `β^{-j/2}` is the polynomial
`B ↦ Σ_{l=0}^{j+2} (1/l!) (jetComb …)_l(B, …, B)` on finitely supported fields (M1 `Form.evalFin`). -/
def PartValue (N : ℕ) : Prop :=
  ∀ (q : ℕ) (c : ℝ) (Cj : ℕ → ℝ) (a : ℕ → ℝ) (W' : Fin (q + 1) → LocalAction N c Cj) (j : ℕ)
    (B : Link ℤ →₀ Lie N),
    reproducedCoeff a W' j B =
      ∑ l ∈ Finset.range (j + 3), ((l.factorial : ℝ))⁻¹ * (jetComb q a (actionForms W') j l).evalFin fun _ => B

/-- The numbers `a^{(h)}_i` (08:311, "Then $a^{(h)}_{m,0}=1$, $a^{(0)}_{m,i}=a_{m,i}$ for $1\le i\le q$, and
$a^{(h)}_{m,i}$ is a polynomial in $a_{m,1},\ldots,a_{m,i}$ for $i\le q$"):
`coupCoeff q a h 0 = 1`; `coupCoeff q a 0 i = a i` for `1 ≤ i ≤ q`; and for `i ≤ q` one real polynomial `p`
in the variables `X_k ↦ a_{k+1}`, `k < i`, the same for all sequences `a`. x.pertconv reads the continuity
of these polynomials in the numbers (08:364-371). -/
def PartCoup : Prop :=
  (∀ (q : ℕ) (a : ℕ → ℝ) (h : ℕ), coupCoeff q a h 0 = 1) ∧
    (∀ (q : ℕ) (a : ℕ → ℝ) (i : ℕ), 1 ≤ i → i ≤ q → coupCoeff q a 0 i = a i) ∧
    ∀ q h i : ℕ, i ≤ q → ∃ p : MvPolynomial (Fin i) ℝ, ∀ a : ℕ → ℝ,
      coupCoeff q a h i = MvPolynomial.eval (fun k : Fin i => a ((k : ℕ) + 1)) p

/-- **x.jetform** (08:307-320, Step 1 of the proof of p.perturbative: "We insert this and the Taylor
expansions of the actions into the sum in part~(iii)…"; DES8A item 3; shape N). Clause map: 08:309-313
(`(β')^{1-h} = β^{1-h} Σ_i a^{(h)}_i β^{-i}`) → `coupCoeff`; 08:311 (the values and the polynomial dependence
of `a^{(h)}_i`) → `PartCoup`; 08:315-316 (the part of degree `l` with
`β^{1-h-l/2}` has the order `β^{-j/2}`, `j = l-2+2h`) → `jetComb`; the coefficient forms → `PartCoeff`; the
coefficients as functions of `B` → `PartValue`. For every `q`, `a`, and local actions with any constants
(the bounds of the type make the sums converge and the Taylor expansion termwise); in degree `1` both sides
vanish (M1 DerivNorm, gauge invariance), in degree `0` both vanish (`W'(1) - W'(1) = 0`). -/
def Stmt (N : ℕ) : Prop := PartCoeff N ∧ PartValue N ∧ PartCoup

end JetForm

/-! ## x.laplaceradius, x.laplaceasymp, l.laplace -/

namespace LaplaceRadius

/-- **The chart and the logarithms at the radius `ε₀`** (08:141-142, "We take $\eps_0\le\delta_0/4$ so small
that moreover every $V\in\SU$ with $|V|\le\eps_0$ has exactly one logarithm of norm at most~$2\eps_0$. The
region of integration in the coordinates~$A$ …"; "the Haar chart and the Laplace domain at
radius ε₀"): a chart of Haar measure (M1 `HaarChart`) whose ball contains
the closed ball of radius `2ε₀` (so the coordinates `A` with `|A_e| ≤ 2ε₀` of the region carry the density
`υ = J/J(0)`, and the logarithm below is the chart's inverse, `HaarChart.inv_left`), and for every radius
`0 < r ≤ ε₀` every `V` with `|V| ≤ r` has exactly one logarithm of norm at most `2r` (the regions `𝒱_r` of
the users, `r ≤ ε₀`). Both clauses pass to every smaller `ε₀`. -/
def Chart (N : ℕ) (ε₀ : ℝ) : Prop :=
  (∃ H : HaarChart N, 2 * ε₀ < H.r) ∧
    ∀ r : ℝ, 0 < r → r ≤ ε₀ → ∀ V : SU N, absSU V ≤ r → ∃! X : Lie N, ‖X‖ ≤ 2 * r ∧ expSU X = V

/-- **The second derivative of `Φ` at the radius `ε₀`** (08:140-141, "the second derivative in~$A$ of
$\Phi(\exp(A),\exp(B))$ is $\Gamma^{-1}$ there … By Schur's test there is $\eps_0>0$, independent
of~$\Lambda$, such that the second derivative in~$A$ is at least $\nf12\Gamma^{-1}$ if $|A|\le2\eps_0$ and
$|B|\le2\eps_0$"): for local actions `W_0` with the bounds `c`, `C_j` and
`C₂`, every torus (coarse side `L_c`, fine side `b L_c`), fine fields `A` which vanish on `𝒯`, coarse fields
`B` with `|A|, |B| ≤ 2ε₀`, and every direction `D` which vanishes on `𝒯`: `t ↦ Φ(exp(A + tD), exp B)` (
`torusPhi`) is `C²` at `t = 0`, and its second derivative there is at least `½⟨D, Γ^{-1}D⟩`, with `Γ^{-1}` the
matrix `M^Λ` of the free links (M1 `stepMatT`, the compression of `K^Λ + T̄*T̄`, 08:77-79; `Γ^Λ = (M^Λ)^{-1}`,
M1 `gammaT`), acting in the same way on each component (the inner product of `Lie N`). -/
def Hessian (K : Construction N ε) (c : ℝ) (Cj : ℕ → ℝ) (C₂ ε₀ : ℝ) : Prop :=
  ∀ W0 : LocalAction N c Cj, SecondDerivBounds W0.toLocalTerms C₂ →
    ∀ (Lc : ℕ+) (A D : Field (Torus (K.fineSide Lc)) (Lie N)) (B : Field (Torus Lc) (Lie N)),
      (∀ e, inTreeT K.b e → A e = 0) → (∀ e, inTreeT K.b e → D e = 0) →
      (∀ e, ‖A e‖ ≤ 2 * ε₀) → (∀ f, ‖B f‖ ≤ 2 * ε₀) →
      ContDiffAt ℝ 2 (fun t : ℝ => torusPhi K W0 (expField (A + t • D)) (expField B)) 0 ∧
        (1 / 2 : ℝ) * ∑ e : FreeT K.params.b (K.fineSide Lc), ∑ e' : FreeT K.params.b (K.fineSide Lc),
            stepMatT K.params Lc (K.fineSide Lc) W0.kernel e e' * inner ℝ (D e.1) (D e'.1) ≤
          iteratedDeriv 2 (fun t : ℝ => torusPhi K W0 (expField (A + t • D)) (expField B)) 0

/-- **x.laplaceradius** (Step 1 of the proof of l.laplace, 08:140-147; shape NεK). For the bounds `c`, `C_j`
of part (i) of d.admissible and a constant `C₂` of part (ii) there is a radius `ε₀ > 0` (
depending only on `N`, the construction and these bounds, not on the torus, the order `q` or the actions)
with:
* `ε₀ ≤ δ₀/4` and every `V ∈ SU(N)` with `|V| ≤ ε₀` has exactly one logarithm of norm at most `2ε₀`
  (08:145, Core `absSU`, `expSU`);
* a chart of Haar measure containing the radius `2ε₀`, and the logarithms at every radius `r ≤ ε₀`
  (`Chart`, 08:141-142);
* the second derivative `Φ'' ≥ ½Γ^{-1}` for `|A|, |B| ≤ 2ε₀` (`Hessian`, 08:140-141);
* the coercivity of `Φ` (08:147-149, "$\Phi(\exp(A),\exp(B))\ge\frac14\ip A{\Gamma^{-1}A}-C|B|\,\|A\|$ for
  $|A|,|B|\le2\eps_0$"), with `Γ^{-1} ≥ c₁` on the fields which vanish on `𝒯` (08:79-80, Schur's test,
  independent of the torus): there is `c₁ > 0` before the torus, and on every torus (fine side `b L_c`) a
  constant `C`, such that `Φ(exp A, exp B) ≥ c₁‖A‖² - C|B|‖A‖` for fine fields `A` which vanish on `𝒯` and
  coarse fields `B` with `|A|, |B| ≤ 2ε₀` (`|·|` the largest norm of a component, 08:81; `‖·‖` the `ℓ²` norm;
  `torusPhi`).
Differences: the coercivity is stated with `c₁ ≤ ¼ inf Γ^{-1}`; (e.gaussbound) (08:150-152) follows from it on
each torus and is left to x.laplaceasymp and l.laplace (ii). The bound `ε₀ ≤ δ₀/4` is the paper's (08:145;
as stated there); the existential `ε₀` may be taken smaller (`8ε₀ ≤ δ₀` keeps the plaquettes of
`exp A`, `|A| ≤ 2ε₀`, where part (iii) of Axiom a.average applies, as the `C²` clause of `Hessian` needs). -/
def Stmt (N : ℕ) (ε : ℝ) (K : Construction N ε) : Prop :=
  ∀ (c : ℝ) (Cj : ℕ → ℝ) (C₂ : ℝ), ∃ ε₀ : ℝ, 0 < ε₀ ∧ ε₀ ≤ K.δ₀ / 4 ∧
    (∀ V : SU N, absSU V ≤ ε₀ → ∃! X : Lie N, ‖X‖ ≤ 2 * ε₀ ∧ expSU X = V) ∧
    Chart N ε₀ ∧ Hessian K c Cj C₂ ε₀ ∧
    ∃ c₁ : ℝ, 0 < c₁ ∧ ∀ W0 : LocalAction N c Cj, SecondDerivBounds W0.toLocalTerms C₂ →
      ∀ Lc : ℕ+, ∃ C : ℝ, ∀ (A : Field (Torus (K.fineSide Lc)) (Lie N)) (B : Field (Torus Lc) (Lie N)),
        (∀ e, inTreeT K.b e → A e = 0) → (∀ e, ‖A e‖ ≤ 2 * ε₀) → (∀ f, ‖B f‖ ≤ 2 * ε₀) →
        c₁ * ∑ e, ‖A e‖ ^ 2 - C * (⨆ f, ‖B f‖) * Real.sqrt (∑ e, ‖A e‖ ^ 2) ≤
          torusPhi K W0 (expField A) (expField B)

end LaplaceRadius

namespace LaplaceAsymp

/-- The asymptotic expansion of l.laplace (i) (08:126-129) at the radius `ε₀`: for local actions with the
bounds `c`, `C_j` and `C₂` (03:58, 08:60), every chart `H`, torus (coarse side `L_c`, fine side `b L_c`),
radius `0 < ε₁ ≤ ε₀`, order `n ≥ 1` and bound `r₀`, there are `C` and `β₀ > 0` (they may depend on all of
these, 08:125) such that for `β ≥ β₀` and coarse fields with `|B| ≤ r₀` the integrals `I_{ε₁}` (S8
`Ieps`) at `exp(β^{-1/2}B)` and at `1` are positive and
`|-log(I(exp(β^{-1/2}B))/I(1)) - ½⟨B,K'B⟩ - Σ_{j=1}^n β^{-j/2} P_j(B)| ≤ C β^{-(n+1)/2}`, with `½⟨B,K'B⟩`
and `P_j` the polynomials (e.cumulants) on the torus (`torusPj`, `j = 0` the quadratic term).
The domain of the cumulants (`Formal`, module doc): for every chart and
torus, the covariance `Γ^Λ` is positive semidefinite (`CovPSDT`, 08:77, l.fluctuation (vi); so M1
`gaussExpT` is the Gaussian expectation and not Mathlib's Dirac fallback), and for every order `n` and coarse
field `B` the products `Π_i Y_{j_i}(J^ΛB + Z, B)`, `Σ_i j_i ≤ n`, which the joint cumulants of
(e.cumulants) read (08:97-102, polynomials in `Z`, 08:95), are integrable (`FormalIntegrable` with `f = 1`;
`J^Λ` is M1 `jmapT`, the map of `torusJB`). -/
def Body (K : Construction N ε) (c : ℝ) (Cj : ℕ → ℝ) (C₂ ε₀ : ℝ) : Prop :=
  ∀ (q : ℕ) (W : Fin (q + 1) → LocalAction N c Cj), SecondDerivBounds (W 0).toLocalTerms C₂ →
    ∀ (H : HaarChart N) (Lc : ℕ+),
    CovPSDT N (torusGamma K (W 0) Lc (K.fineSide Lc)) ∧
    (∀ (n : ℕ) (B : Field (Torus Lc) (Lie N)),
      FormalIntegrable (torusGamma K (W 0) Lc (K.fineSide Lc))
        (jmapT K.params Lc (K.fineSide Lc) (W 0).kernel) (fun j => torusYj K W H j) (fun _ _ => 1) n B) ∧
    ∀ (ε₁ : ℝ), 0 < ε₁ → ε₁ ≤ ε₀ → ∀ n : ℕ, 1 ≤ n → ∀ r₀ : ℝ,
      ∃ C β₀ : ℝ, 0 < β₀ ∧ ∀ β : ℝ, β₀ ≤ β → ∀ B : Field (Torus Lc) (Lie N), (∀ f, ‖B f‖ ≤ r₀) →
        0 < Ieps K W β ε₁ (expField (β ^ (-(1 : ℝ) / 2) • B)) ∧
        0 < Ieps K W β ε₁ (1 : Field (Torus Lc) (SU N)) ∧
        |-Real.log (Ieps K W β ε₁ (expField (β ^ (-(1 : ℝ) / 2) • B)) /
              Ieps K W β ε₁ (1 : Field (Torus Lc) (SU N))) -
            (torusPj K W H (K.fineSide Lc) 0 B +
              ∑ j ∈ Finset.Icc 1 n, β ^ (-(j : ℝ) / 2) * torusPj K W H (K.fineSide Lc) j B)| ≤
          C * β ^ (-((n : ℝ) + 1) / 2)

/-- **x.laplaceasymp** (Step 2 of the proof of l.laplace, 08:154-162; shape NεK): for the bounds `c`, `C_j`,
`C₂` there is `0 < ε₀ ≤ δ₀/4` (independent of the torus) with the chart and the logarithms of
x.laplaceradius (`LaplaceRadius.Chart`) at which the expansion `Body` holds. The Laplace
method on a fixed torus with the bound (e.gaussbound) of x.laplaceradius, after the expansion of the
exponential (expand first, then extend the region of each Gaussian integral). -/
def Stmt (N : ℕ) (ε : ℝ) (K : Construction N ε) : Prop :=
  ∀ (c : ℝ) (Cj : ℕ → ℝ) (C₂ : ℝ), ∃ ε₀ : ℝ, 0 < ε₀ ∧ ε₀ ≤ K.δ₀ / 4 ∧ LaplaceRadius.Chart N ε₀ ∧
    Body K c Cj C₂ ε₀

end LaplaceAsymp

namespace Laplace

/-- Part (ii) of l.laplace (08:131-133) at the radius `ε₀`: for every torus, radius `0 < ε₁ ≤ ε₀`, bound `r₀`
and inner radius `ε' > 0` there are `c' > 0`, `C`, `β₀`, which do not depend on the set (08:125, and l.output
08:274, "its constants do not depend on the set"), such that for every measurable set `𝒱` with
`𝒱_{ε'} ⊂ 𝒱 ⊂ 𝒱_{ε₁}`, invariant under the gauge transformations which are one on the coarse torus
(`IsLaplaceRegion`), `β ≥ β₀` and `|B| ≤ r₀`, the integral over `𝒱` (`laplaceOn`) is
`I_{ε₁}(exp(β^{-1/2}B))(1 + O(e^{-c'β}))`, with `I_{ε₁} > 0`; `β₀ > 0` ("as $\beta\to\infty$",
the claims are for positive `β`, as in `LaplaceAsymp.Body`). -/
def RegionBody (K : Construction N ε) (c : ℝ) (Cj : ℕ → ℝ) (C₂ ε₀ : ℝ) : Prop :=
  ∀ (q : ℕ) (W : Fin (q + 1) → LocalAction N c Cj), SecondDerivBounds (W 0).toLocalTerms C₂ →
    ∀ (Lc : ℕ+) (ε₁ : ℝ), 0 < ε₁ → ε₁ ≤ ε₀ → ∀ (r₀ ε' : ℝ), 0 < ε' →
      ∃ c' C β₀ : ℝ, 0 < c' ∧ 0 < β₀ ∧ ∀ 𝒱 : Set (Field (Torus (K.fineSide Lc)) (SU N)),
        IsLaplaceRegion K ε₁ ε' 𝒱 → ∀ β : ℝ, β₀ ≤ β → ∀ B : Field (Torus Lc) (Lie N),
          (∀ f, ‖B f‖ ≤ r₀) →
          0 < Ieps K W β ε₁ (expField (β ^ (-(1 : ℝ) / 2) • B)) ∧
          |laplaceOn K W β 𝒱 (expField (β ^ (-(1 : ℝ) / 2) • B)) -
              Ieps K W β ε₁ (expField (β ^ (-(1 : ℝ) / 2) • B))| ≤
            C * Real.exp (-(c' * β)) * Ieps K W β ε₁ (expField (β ^ (-(1 : ℝ) / 2) • B))

/-- **Lemma l.laplace** (08:123-135; shape NεK). Clause map:
* "There is $\eps_0>0$, which does not depend on $\Lambda$" → `∃ ε₀` after the bounds `c`, `C_j` of the
  actions and `C₂` of `K = D²W_0(1)` (08:58-60, "local actions such that $K=D^2W_0(1)$ satisfies the bounds
  in part~(ii)"; depending only on `N` and these bounds), before the actions and the
  torus; `ε₀ ≤ δ₀/4` (08:145); the chart and the logarithms at `ε₀` (`LaplaceRadius.Chart`, 08:141-142,
  the chart of radius `ε₀`), which the region `𝒱_ε` in the coordinates `A` needs (08:142);
* "for $0<\eps\le\eps_0$, $n\ge1$ and $r_0<\infty$ … constants may depend on $\Lambda$, the actions, $n$,
  $r_0$, $\eps$ and $\eps'$" → the quantifiers of `LaplaceAsymp.Body` and `RegionBody`;
* (i) → `LaplaceAsymp.Body` (with the positivity of the integrals, so that the logarithm is the paper's, and
  the domain of the cumulants `P_j`);
* (ii) → `RegionBody` (with `β₀ > 0`).
The torus is the coarse torus of side `L_c` with the fine torus of side `b L_c` (08:62). Radii (M2-LATE 2,
a strengthening): both parts hold at every radius `0 < ε₁ ≤ ε₀`, so the Laplace comparison of l.fixedfield
(11:260-269) and the region of l.criticalfield (11:202-206, every `0 < r ≤ c₀`) use one radius
`r = ε₁ ≤ min(ε₀, c₀)`, the region `regionV`/`InLaplaceRegion` of radius `r`. -/
def Stmt (N : ℕ) (ε : ℝ) (K : Construction N ε) : Prop :=
  ∀ (c : ℝ) (Cj : ℕ → ℝ) (C₂ : ℝ), ∃ ε₀ : ℝ, 0 < ε₀ ∧ ε₀ ≤ K.δ₀ / 4 ∧ LaplaceRadius.Chart N ε₀ ∧
    LaplaceAsymp.Body K c Cj C₂ ε₀ ∧ RegionBody K c Cj C₂ ε₀

end Laplace

/-! ## l.output -/

namespace Output

/-- **The series on `ℤ⁴` is the block average** (08:202-203, after l.graphs: "By~(iv), and for the
quadratic form~$K'$ by Lemma~\ref{l.fluctuation}(vi), the coefficients of~\eqref{e.series} on tori converge
as the side tends to infinity. This was claimed in Section~\ref{s.perturbative}. The limits are $K'$ and the
coefficients of the polynomials $P_j$ on~$\Z^4$"; 03:66-72). For local actions `W_0, …, W_q` (any bounds)
such that `K = D²W_0(1)` (Core `LocalTerms.kernel`) satisfies part (ii) of d.admissible, and every chart:
the coefficient forms `seriesForms` (with `G_{h,l} = D^lW_h(1)`, S9 `actionForms`) are a block average
(`IsBlockAverage`), and every block average has these coefficients ("asymptotic expansions are unique",
08:280). The sums which define the forms `G'_{h,l}` converge absolutely at every weight (`HeatConvZ`;
l.graphs (i), 08:178-183, applies to `K = D²W_0(1)` and the forms `D^lW_h(1)`, whose norms are finite by
(e.derivnorm)), so the forms of `seriesForms` are the paper's. -/
def PartSeries (N : ℕ) (ε : ℝ) (K : Construction N ε) : Prop :=
  ∀ (q : ℕ) (c : ℝ) (Cj : ℕ → ℝ) (W : Fin (q + 1) → LocalAction N c Cj),
    (∃ C : ℝ, SecondDerivBounds (W 0).toLocalTerms C) → ∀ H : HaarChart N,
      (∀ n : ℕ, HeatConvZ K H q (W 0).kernel (actionForms W) n) ∧
      IsBlockAverage K W (seriesForms K H q (W 0).kernel (actionForms W)) ∧
      ∀ P : ℕ → (l : ℕ) → Form N l, IsBlockAverage K W P →
        P = seriesForms K H q (W 0).kernel (actionForms W)

/-- **l.output (i)** (08:242-243): the forms `G'_{h,l}` (`GprimeZ` with `K = D²W_0(1)` and
`G_{h,l} = D^lW_h(1)`) are invariant under translations (M1 `Form.TransInv`), the symmetries of `ℤ⁴`
(M1 `Form.SymInv`) and conjugation by constants (`Form.ConjInv`), and `G'_{h,1} = 0`. The clause "do
not depend on the choice of the tree" is not stated: the tree is M1's fixed within-cell tree (module doc). -/
def PartI (N : ℕ) (ε : ℝ) (K : Construction N ε) : Prop :=
  ∀ (q : ℕ) (c : ℝ) (Cj : ℕ → ℝ) (W : Fin (q + 1) → LocalAction N c Cj),
    (∃ C : ℝ, SecondDerivBounds (W 0).toLocalTerms C) → ∀ H : HaarChart N,
      (∀ h l : ℕ, (GprimeZ K H q (W 0).kernel (actionForms W) h l).TransInv ∧
        (GprimeZ K H q (W 0).kernel (actionForms W) h l).SymInv ∧
        (GprimeZ K H q (W 0).kernel (actionForms W) h l).ConjInv) ∧
      ∀ h : ℕ, GprimeZ K H q (W 0).kernel (actionForms W) h 1 = 0

/-- **l.output (ii)** (08:244-245): for all `h ≥ 0` and `n ≥ 1` the forms `G'_{h,1}, …, G'_{h,n}` are gauge
invariant up to order `n` (`GaugeInvUpTo`), and `G'_{h,2}` vanishes on gradients. -/
def PartII (N : ℕ) (ε : ℝ) (K : Construction N ε) : Prop :=
  ∀ (q : ℕ) (c : ℝ) (Cj : ℕ → ℝ) (W : Fin (q + 1) → LocalAction N c Cj),
    (∃ C : ℝ, SecondDerivBounds (W 0).toLocalTerms C) → ∀ (H : HaarChart N) (h n : ℕ), 1 ≤ n →
      GaugeInvUpTo n (fun l => GprimeZ K H q (W 0).kernel (actionForms W) h l) ∧
        (GprimeZ K H q (W 0).kernel (actionForms W) h 2).VanishesOnGrad

/-- **Lemma l.output** (08:240-247; shape NεK). Clause map: hypothesis "local actions as in
Subsection~\ref{s.torus}" (08:60, `K = D²W_0(1)` with part (ii) of d.admissible) → `∃ C,
SecondDerivBounds`; "$G'_{h,l}$ the forms on $\Z^4$ defined by $K=D^2W_0(1)$ and $G_{h,l}=D^lW_h(1)$" →
`GprimeZ K H q (W 0).kernel (actionForms W)`; (i) → `PartI`; (ii) → `PartII`. Added: `PartSeries`, the
absolute convergence of the sums (`HeatConvZ`) and the
identification of the series with the block average (08:202), which l.output's proof establishes on tori
and passes to `ℤ⁴` (08:273-297, Steps 2 and 4) and which x.pertstep (Step 1 of p.perturbative) and
l.flowseries (iv) read; its inputs are those of l.output (l.laplace, l.graphs.iv, x.heatgauss, M1
Fluctuation (vi)). -/
def Stmt (N : ℕ) (ε : ℝ) (K : Construction N ε) : Prop :=
  PartSeries N ε K ∧ PartI N ε K ∧ PartII N ε K

end Output

/-! ## x.pertstep, x.pertconv, x.pertlimits -/

namespace PertStep

/-- **The initial level** (08:323-324, "For $m=0$ they are given by~(i), and (ii) holds since
$K_0=\curl^*\curl$"; 03:12, "Two local actions with the same derivatives are identified"): for every `q`
there are local actions with (i) (Wilson's action, 03:13, and zero) and (ii) at the level `0`
(`PertLevel`); and local actions with the same differences `W(V) - W(U)` at finitely different fields have
the same derivatives at the flat field (the base of the induction in Step 3, 08:338). -/
def PartInit (N : ℕ) (ε : ℝ) (K : Construction N ε) : Prop :=
  (∀ q : ℕ, ∃ (c : ℝ) (Cj : ℕ → ℝ) (W : Fin (q + 1) → LocalAction N c Cj),
    (∀ U V : Field ℤ (SU N), FinDiff U V → (W 0).diff U V = wilsonDiff U V) ∧
    (∀ h : Fin (q + 1), (h : ℕ) ≠ 0 → ∀ U V : Field ℤ (SU N), FinDiff U V → (W h).diff U V = 0) ∧
    PertLevel K q 0 W) ∧
  ∀ (c c' : ℝ) (Cj Cj' : ℕ → ℝ) (W : LocalAction N c Cj) (W' : LocalAction N c' Cj'),
    (∀ U V : Field ℤ (SU N), FinDiff U V → W.diff U V = W'.diff U V) →
      ∀ (l : ℕ) (hl : 1 ≤ l), coverForm W.a l hl = coverForm W'.a l hl

/-- **Step 1** (08:307-321, "So part~(iii) holds if and only if (e.change)"): for local actions `W` whose
second derivative at the flat field is `Kq` on each component and satisfies part (ii) of d.admissible, any
forms `G` which agree with `D^lW_h(1)` in the weights `≤ 2q+1` (`l ≥ 2`), numbers `a` and local actions `W'`
(any bounds), and every chart `H`: part (iii) for `(W, a, W')` (`Reproduces`) holds if and only if
(e.change) holds for `(G, a, D^lW'_h(1))` with this chart (`IsJetChange`; so one chart suffices). The forms `G` make explicit that only these weights enter (l.graphs
(i)); `Kq` is `K_m` at the level `m` and `K_∞` for the limit actions (l.flowseries (iv), 08:424). -/
def PartChange (N : ℕ) (ε : ℝ) (K : Construction N ε) : Prop :=
  ∀ (q : ℕ) (c : ℝ) (Cj : ℕ → ℝ) (W : Fin (q + 1) → LocalAction N c Cj) (Kq : Kern),
    (∀ e e' X Y, (W 0).hessian e e' X Y = Kq e e' * inner ℝ X Y) →
    (∃ C : ℝ, SecondDerivBounds (W 0).toLocalTerms C) →
    ∀ G : ℕ → (l : ℕ) → Form N l, (∀ h l, 2 ≤ l → l + 2 * h ≤ 2 * q + 3 → G h l = actionForms W h l) →
      ∀ (a : ℕ → ℝ) (c' : ℝ) (Cj' : ℕ → ℝ) (W' : Fin (q + 1) → LocalAction N c' Cj') (H : HaarChart N),
        Reproduces K q W a W' ↔ IsJetChange K H q Kq G a (actionForms W')

/-- **Step 2** (08:323-336): given local actions with (ii) at the level `m`, there are numbers `a_{m,h}` and
local actions `W_{m+1,h}` (with their own bounds) with (ii) at the level `m+1` and (iii) at the level `m`. -/
def PartStep (N : ℕ) (ε : ℝ) (K : Construction N ε) : Prop :=
  ∀ (q m : ℕ), 1 ≤ q → ∀ (c : ℝ) (Cj : ℕ → ℝ) (W : Fin (q + 1) → LocalAction N c Cj),
    PertLevel K q m W →
    ∃ (a : ℕ → ℝ) (c' : ℝ) (Cj' : ℕ → ℝ) (W' : Fin (q + 1) → LocalAction N c' Cj'),
      PertLevel K q (m + 1) W' ∧ Reproduces K q W a W'

/-- **Step 3** (08:338, "the forms $G_{m,h,l}$ of weight at most $2q+1$ determine the numbers~$a_{m,h}$ and
then the forms $G_{m+1,h,l}$ of these weights … the equations~(e.change) for these weights are the same for
$q$ and for $q+1$. So $a_{m,h}$ does not depend on~$q$"; 03:87): for orders `q, q' ≥ 1`, local actions at the
level `m` with (ii) whose derivatives agree in the weights `≤ 2 min(q,q') + 1` (`l ≥ 1`, `h ≤ min(q,q')`: the
actions of both orders), and successors with (ii) at the level `m+1` and (iii) with numbers `a`, `a'`: the
numbers agree for `1 ≤ h ≤ min(q,q')` and the successors' derivatives agree in these weights. All bounds
arbitrary. The pair `(min(q,q')+1, 1)` is left out on both sides (it is `D¹ = 0`, M1 DerivNorm, and
`FlowUnique` does not read it), so that the base of the induction is `PartInit` alone. -/
def PartUnique (N : ℕ) (ε : ℝ) (K : Construction N ε) : Prop :=
  ∀ (q q' m : ℕ), 1 ≤ q → 1 ≤ q' →
    ∀ (c₁ c₂ c₃ c₄ : ℝ) (C₁ C₂ C₃ C₄ : ℕ → ℝ) (W : Fin (q + 1) → LocalAction N c₁ C₁)
      (V : Fin (q' + 1) → LocalAction N c₂ C₂) (W' : Fin (q + 1) → LocalAction N c₃ C₃)
      (V' : Fin (q' + 1) → LocalAction N c₄ C₄) (a a' : ℕ → ℝ),
      PertLevel K q m W → PertLevel K q' m V →
      (∀ h l, 1 ≤ l → h ≤ min q q' → l + 2 * h ≤ 2 * min q q' + 3 →
        actionForms W h l = actionForms V h l) →
      PertLevel K q (m + 1) W' → PertLevel K q' (m + 1) V' →
      Reproduces K q W a W' → Reproduces K q' V a' V' →
      (∀ h, 1 ≤ h → h ≤ min q q' → a h = a' h) ∧
        ∀ h l, 1 ≤ l → h ≤ min q q' → l + 2 * h ≤ 2 * min q q' + 3 →
          actionForms W' h l = actionForms V' h l

/-- **The equation (e.amh)** (08:324-328, "For $1\le h\le q$ we define $a_{m,h}\coloneqq\pi\big(G'_{m,h,2}\big)$,
the Maxwell coefficient of the quadratic form~$G'_{m,h,2}$"; 08:332-334; 08:338, "the computation at the end
of Step~2 shows that (ii) and~\eqref{e.change} imply~\eqref{e.amh}"): for
local actions `W` with (ii) at the level `m`, successors `W'` with (ii) at the level `m+1` (any bounds) and
numbers `a` with (iii) (`Reproduces`), and every chart, `a_h` is the Maxwell coefficient (M1
`Kern.HasMaxwell`) of `G'_{m,h,2}` for `1 ≤ h ≤ q`: of the scalar kernel (Core `scalarPart`, the real
coefficient of the form, which is P1's `QuadForm.formKern`) of `GprimeZ` with `K_m` and the forms
`D^lW_h(1)`. The recursion of Step 5 (08:362) reads it. -/
def PartAmh (N : ℕ) (ε : ℝ) (K : Construction N ε) : Prop :=
  ∀ (q m : ℕ), 1 ≤ q → ∀ (c : ℝ) (Cj : ℕ → ℝ) (W : Fin (q + 1) → LocalAction N c Cj) (a : ℕ → ℝ)
    (c' : ℝ) (Cj' : ℕ → ℝ) (W' : Fin (q + 1) → LocalAction N c' Cj'),
    PertLevel K q m W → PertLevel K q (m + 1) W' → Reproduces K q W a W' →
    ∀ (H : HaarChart N) (h : ℕ), 1 ≤ h → h ≤ q →
      (scalarPart fun e e' X Y =>
        GprimeZ K H q (Kseq K.params m) (actionForms W) h 2 ![e, e'] ![X, Y]).HasMaxwell (a h)

/-- **x.pertstep** (08:302-339, Steps 1-3 of the proof of p.perturbative; shape NεK). Clause map: the
initial level of Step 2 and the base of Step 3 → `PartInit`; Step 1 → `PartChange`; Step 2 → `PartStep`;
Step 3 (uniqueness, independence of `q`) → `PartUnique`; (e.amh), the definition of `a_{m,h}` in Step 2
and its consequence in Step 3 → `PartAmh`. -/
def Stmt (N : ℕ) (ε : ℝ) (K : Construction N ε) : Prop :=
  PartInit N ε K ∧ PartChange N ε K ∧ PartStep N ε K ∧ PartUnique N ε K ∧ PartAmh N ε K

end PertStep

namespace PertConv

/-- **x.pertconv** (08:340-389, Steps 4-6 of the proof of p.perturbative; shape NεK). For `q ≥ 1` and a
sequence of local actions `W_m` (with bounds `c_m`, `C_{m,j}` which may depend on `m`) and numbers `a_m`
with (ii) at every level (`PertLevel`) and (iii) at every level (`Reproduces`), the claim of Step 4
(08:344-347): every sequence `(D^lW_{m,h}(1))_m` of weight `l - 2 + 2h ≤ 2q+1` (`l ≥ 1`) is convergent — a
rate `ν > 0`, a bound `‖G_{m,h,l}‖_ν ≤ C` and a limit form with `‖G_{m,h,l} - G_{∞,h,l}‖_ν ≤ C e^{-c'm}` — and
so is `(a_{m,h})_m`, `1 ≤ h ≤ q`. The constants `c', ν, C` are chosen after the sequence ("the constants and
rates depend on $N$ and~$q$", 08:340; here also on the initial actions, which (i) fixes in the flow) and
are common to the finitely many pairs. -/
def Stmt (N : ℕ) (ε : ℝ) (K : Construction N ε) : Prop :=
  ∀ q : ℕ, 1 ≤ q → ∀ (c : ℕ → ℝ) (Cj : ℕ → ℕ → ℝ) (W : (m : ℕ) → Fin (q + 1) → LocalAction N (c m) (Cj m))
    (a : ℕ → ℕ → ℝ),
    (∀ m, PertLevel K q m (W m)) → (∀ m, Reproduces K q (W m) (a m) (W (m + 1))) →
    ∃ c' ν C : ℝ, 0 < c' ∧ 0 < ν ∧
      (∀ h l : ℕ, 1 ≤ l → l + 2 * h ≤ 2 * q + 3 → ∃ Ginf : Form N l, ∀ m : ℕ,
        Form.wnorm ν (actionForms (W m) h l) ≤ ENNReal.ofReal C ∧
          Form.wnorm ν (actionForms (W m) h l - Ginf) ≤ ENNReal.ofReal (C * Real.exp (-(c' * m)))) ∧
      ∀ h : ℕ, 1 ≤ h → h ≤ q → ∃ ainf : ℝ, ∀ m : ℕ, |a m h - ainf| ≤ C * Real.exp (-(c' * m))

end PertConv

namespace PertLimits

/-- **x.pertlimits** (08:390-398, Step 7 of the proof of p.perturbative; shape NεK). For a sequence as in
x.pertconv there are common bounds `c'`, `C'_j` and local actions `W'_m` with these bounds (08:390-391: "For
$m\ge1$ the action~$W_{m,h}$ is the one which Lemma~\ref{l.actions} assigns to the forms $G_{m,h,l}$ …
the bounds in part~(i) … hold with constants which do not depend on~$m$. For $m=0$ they hold for Wilson's
action") with:
* at `m = 0` the same differences on finitely different fields as `W_0` (the same action);
* the same derivatives `D^lW_{m,h}(1)` in the weights `≤ 2q+1` (`l ≥ 1`), for every `m`;
* (ii) at every level (`PertLevel`) and the bounds of part (ii) for `K_m` with one constant (08:392);
* limit actions `W_{∞,h}` (the actions assigned to the limits, 08:392-393) and numbers `a_{∞,h}` with
  (e.alllimits) and `|a_{m,h} - a_{∞,h}| ≤ Ce^{-cm}` (`IsLimitActions`, 08:394-397). -/
def Stmt (N : ℕ) (ε : ℝ) (K : Construction N ε) : Prop :=
  ∀ q : ℕ, 1 ≤ q → ∀ (c : ℕ → ℝ) (Cj : ℕ → ℕ → ℝ) (W : (m : ℕ) → Fin (q + 1) → LocalAction N (c m) (Cj m))
    (a : ℕ → ℕ → ℝ),
    (∀ m, PertLevel K q m (W m)) → (∀ m, Reproduces K q (W m) (a m) (W (m + 1))) →
    ∃ (c' : ℝ) (Cj' : ℕ → ℝ) (W' : ℕ → Fin (q + 1) → LocalAction N c' Cj')
      (Winf : Fin (q + 1) → LocalAction N c' Cj') (ainf : ℕ → ℝ),
      (∀ (h : Fin (q + 1)) (U V : Field ℤ (SU N)), FinDiff U V → (W' 0 h).diff U V = (W 0 h).diff U V) ∧
      (∀ m h l, 1 ≤ l → l + 2 * h ≤ 2 * q + 3 → actionForms (W' m) h l = actionForms (W m) h l) ∧
      (∀ m, PertLevel K q m (W' m)) ∧
      (∃ C : ℝ, ∀ m, SecondDerivBounds (W' m 0).toLocalTerms C) ∧
      IsLimitActions a W' Winf ainf

end PertLimits

/-! ## p.perturbative, p.coefficients -/

namespace Perturbative

/-- **Proposition p.perturbative** (03:74-88; shape NεK): `M2.PerturbativeForm K` of `YMFlow.M2.Target`
Clause map: "Let $q\ge1$. There are numbers … and local actions … with (i)-(iv)" →
`∀ q ≥ 1, Nonempty (PertFlow K q)` (`IsPerturbativeFlow`, the bounds `c`, `C_j` of the witness, the
limits `W_{∞,h}`, `a_{∞,h}` named, `IsLimitActions`); "The numbers $a_{m,h}$ are determined by these
properties and do not depend on~$q$. Of the actions $W_{m,h}$, only the derivatives at the flat field which
enter in~(iii) are determined" → `FlowUnique K` (any two flows, any orders and bounds: the numbers
`a_{m,h}`, `1 ≤ h ≤ min(q,q')`, and the derivatives of weight `≤ 2 min(q,q') + 1`). The proof composes
x.pertstep, x.pertconv and x.pertlimits. -/
def Stmt (N : ℕ) (ε : ℝ) (K : Construction N ε) : Prop := PerturbativeForm K

end Perturbative

namespace Coefficients1

/-- **Proposition p.coefficients, first half** (03:98-101, with 03:103-107; shape NεK). Clause map: "As
$m\to\infty$, $a_{m,1}\to-\kappa\log b$" → for every flow of every order `q ≥ 1` (the numbers do not depend
on the flow, `FlowUnique`): its limit `a_{∞,1}` (the field `ainf` of `PertFlow`) is `-κ log b` (Core
`kappa`), and `a_{m,1} → -κ log b`; "By part~(iv) of Proposition~\ref{p.perturbative} the convergence is
exponentially fast. So the sequences $s_m$ … converge" (03:103-105) → the bound `|a_{m,1} + κ log b| ≤
C e^{-rm}` and the convergence of `s_m` (`sSeq`). The second half (`a_{m,2} → -(51/121)κ² log b`) is
milestone M3 (p.twoloop); M2 reads it as the number θ (`M2.twoLoop_of_perturbative`). -/
def Stmt (N : ℕ) (ε : ℝ) (K : Construction N ε) : Prop :=
  ∀ q : ℕ, 1 ≤ q → ∀ Fd : PertFlow K q,
    Fd.ainf 1 = -(kappa N * Real.log K.b) ∧
    (∃ r C : ℝ, 0 < r ∧ ∀ m : ℕ, |Fd.a m 1 + kappa N * Real.log K.b| ≤ C * Real.exp (-(r * m))) ∧
    Tendsto (fun m => Fd.a m 1) atTop (𝓝 (-(kappa N * Real.log K.b))) ∧
    ∃ s : ℝ, Tendsto (sSeq N K.b Fd.a) atTop (𝓝 s)

end Coefficients1

/-! ## l.flowseries -/

namespace FlowSeries

/-- **l.flowseries (ii)** (08:408-409): for every weight `j ≥ 1` there are `ν' > 0` and `C`, the same for every
chart (the paper has one Haar density, and x.formalz reads the
bound with its constants before the chart; after the flow: they may depend on its bounds and rates,
§4.1) such that for every chart `H` and every level `m` the
homogeneous parts of `Y_j` (the seeds `seedZ` with the forms `D^lW_{m,h}(1)`, in the norm with one
slot fixed `kernANorm (posZ K.b)`, positions `b y` for coarse links, 08:170-172) and of `P_j` (the forms `G'_{h,l}`,
`l + 2h - 2 = j`, `GprimeZ` with `K_m`, `Form.wnorm`) are at most `C`, and the sums which define them
converge absolutely up to the weight `j` (`HeatConvZ`, l.graphs (i)); and the same at `m = ∞` for every
pair of limits `W_{∞,h}`, `a_{∞,h}` of the flow (`IsLimitActions`) and every `K_∞` (S6 `IsKinf`). -/
def PartII {q : ℕ} (K : Construction N ε) (Fd : PertFlow K q) : Prop :=
  ∀ j : ℕ, 1 ≤ j → ∃ ν' C : ℝ, 0 < ν' ∧ ∀ H : HaarChart N,
    (∀ m : ℕ, HeatConvZ K H q (Kseq K.params m) (actionForms (Fd.W m)) j ∧
      (∀ d : ℕ, kernANorm (posZ K.b) ν' (seedZ K H q (actionForms (Fd.W m)) j d) ≤ ENNReal.ofReal C) ∧
      ∀ h l : ℕ, 1 ≤ l → l + 2 * h = j + 2 →
        Form.wnorm ν' (GprimeZ K H q (Kseq K.params m) (actionForms (Fd.W m)) h l) ≤ ENNReal.ofReal C) ∧
    ∀ (Winf : Fin (q + 1) → LocalAction N Fd.c Fd.Cj) (ainf : ℕ → ℝ), IsLimitActions Fd.a Fd.W Winf ainf →
      ∀ Kinf : Kern, IsKinf K.params Kinf →
        HeatConvZ K H q Kinf (actionForms Winf) j ∧
        (∀ d : ℕ, kernANorm (posZ K.b) ν' (seedZ K H q (actionForms Winf) j d) ≤ ENNReal.ofReal C) ∧
        ∀ h l : ℕ, 1 ≤ l → l + 2 * h = j + 2 →
          Form.wnorm ν' (GprimeZ K H q Kinf (actionForms Winf) h l) ≤ ENNReal.ofReal C

/-- **l.flowseries (iii)** (08:410-411): for every chart `H` and level `m`, (e.change) with `K_m`, the forms
`D^lW_{m,h}(1)`, the numbers `a_{m,·}` and the forms `D^lW_{m+1,h}(1)` (`IsJetChange`, the weights
`≤ 2q+1`), and the parts of degree `1` of `P_j`, `1 ≤ j ≤ 2q+1`, vanish (`G'_{h,1} = 0`); at `m = ∞` the same
with `K_∞`, the limit actions on both sides and the numbers `a_{∞,·}` ("for $m=\infty$ the index $m+1$ is
replaced by~$\infty$"). The parts of degree `0`, above `j + 2` or of the other parity vanish by the
definition of `P_j` (`heatP`). Difference: `IsJetChange` includes the weight `0`, the pair `(0,2)`,
where it is `K_{m+1} = (K_m)'` with (ii) (and `K_∞ = (K_∞)'` with (iv)). -/
def PartIII {q : ℕ} (K : Construction N ε) (Fd : PertFlow K q) : Prop :=
  ∀ H : HaarChart N,
    (∀ m : ℕ,
      IsJetChange K H q (Kseq K.params m) (actionForms (Fd.W m)) (Fd.a m) (actionForms (Fd.W (m + 1))) ∧
      ∀ h : ℕ, 1 ≤ h → 2 * h ≤ 2 * q + 2 → GprimeZ K H q (Kseq K.params m) (actionForms (Fd.W m)) h 1 = 0) ∧
    ∀ (Winf : Fin (q + 1) → LocalAction N Fd.c Fd.Cj) (ainf : ℕ → ℝ), IsLimitActions Fd.a Fd.W Winf ainf →
      ∀ Kinf : Kern, IsKinf K.params Kinf →
        IsJetChange K H q Kinf (actionForms Winf) ainf (actionForms Winf) ∧
        ∀ h : ℕ, 1 ≤ h → 2 * h ≤ 2 * q + 2 → GprimeZ K H q Kinf (actionForms Winf) h 1 = 0

/-- **l.flowseries (iv)** (08:412-417): for every pair of limits `W_{∞,h}`, `a_{∞,h}` of the flow
(`IsLimitActions`; the given limits, never `∃`): the forms `K_m` converge (to the kernel
of `D²W_{∞,0}(1)`) and the second derivative of `W_{∞,0}` at the flat field is `K_∞` on each component for
every limit `K_∞` of the `K_m` (S6 `IsKinf`); the Maxwell coefficient of `W_{∞,0}` is one and those of
`W_{∞,h}`, `h ≥ 1`, vanish; and up to the order `β^{-q-1/2}` the block average of `Σ_h β^{1-h}W_{∞,h}` has the
coefficients of the expansion of `Σ_h (β + Σ_i a_{∞,i}β^{1-i})^{1-h} W_{∞,h}(exp(β^{-1/2}B))` (`Reproduces`
with `W = W' = W_∞`, `a = a_∞`). -/
def PartIV {q : ℕ} (K : Construction N ε) (Fd : PertFlow K q) : Prop :=
  ∀ (Winf : Fin (q + 1) → LocalAction N Fd.c Fd.Cj) (ainf : ℕ → ℝ), IsLimitActions Fd.a Fd.W Winf ainf →
    IsKinf K.params (Winf 0).kernel ∧
    (∀ Kinf : Kern, IsKinf K.params Kinf →
      ∀ e e' X Y, (Winf 0).hessian e e' X Y = Kinf e e' * inner ℝ X Y) ∧
    (Winf 0).HasMaxwell 1 ∧ (∀ h : Fin (q + 1), (h : ℕ) ≠ 0 → (Winf h).HasMaxwell 0) ∧
    Reproduces K q Winf ainf Winf

/-- **Lemma l.flowseries** (08:402-418; shape NεK). Clause map: "Let $q\ge1$" and "stated for the actions
$W_{m,h}$ and $W_{\infty,h}$ constructed in this proof" (08:400) → for every `q ≥ 1` and every flow
`Fd : PertFlow K q` (one flow type for all users; `FlowUnique` makes the numbers and the
determined jets independent of the choice); "There are $c,\nu>0$, depending only on $N$ and~$q$" → the
constants are chosen after `Fd` (M2DA F1); (ii) → `PartII`; (iii) → `PartIII`; (iv) → `PartIV`.
Difference: (i) is not restated: the bounds of part (i) for `W_{m,h}` and `W_{∞,h}` are the type of `PertFlow`
(common constants `Fd.c`, `Fd.Cj`), and (e.alllimits) with the bound for `a_{m,h}` is `Fd.isLimit`
(M2DA F1: with constants depending only on `N` and `q` it is false for an arbitrary flow). -/
def Stmt (N : ℕ) (ε : ℝ) (K : Construction N ε) : Prop :=
  ∀ q : ℕ, 1 ≤ q → ∀ Fd : PertFlow K q, PartII K Fd ∧ PartIII K Fd ∧ PartIV K Fd

end FlowSeries

/-! ## l.betaexp, l.localcoeff -/

namespace BetaExp

/-- **Lemma l.betaexp** (12:230-237, with (e.zflow) 12:223-228; shape NεK). Setting: the numbers `a_{m,h}`,
`1 ≤ h ≤ n`, of p.perturbative with `n` in place of `q` (12:111, 12:226; in Section 12 `n = 2q+3`, here
every `n ≥ 1`), from any flow `Fd : PertFlow K n`; the constants after `Fd` (12:5: they depend on `N`, `q`,
not on `m`, the torus or `β`). Clause map:
* (i) "For $|z|\le c/(1+i)$ the function~$z_i$ is defined and analytic, and $|z_i(z)-z|\le|z|/4$" → for all
  `m`, `i`: the denominators of the recursion (e.zflow) do not vanish at the steps `i' < i` (`zflowC`),
  `z_i` is analytic on the closed disc, and the bound;
* (ii) "If $\beta_m\ge C$, $i\le\beta_m^{1/2}$ and $U_{m+i}$ is defined, then $|\beta_{m+i}^{-1}-
  z_i(\beta_m^{-1})|\le C(1+i)\beta_m^{-n-2}$" → for every flow `F` of the construction (M1 `Flow`, `β_m` its
  `βs m`, `F.Def`) and the real recursion `zflow` (the restriction of `zflowC` to real `z`). -/
def Stmt (N : ℕ) (ε : ℝ) (K : Construction N ε) : Prop :=
  ∀ n : ℕ, 1 ≤ n → ∀ Fd : PertFlow K n, ∃ c C : ℝ, 0 < c ∧
    (∀ m i : ℕ,
      (∀ z : ℂ, ‖z‖ ≤ c / (1 + (i : ℝ)) → ∀ i' < i,
        1 + ∑ h ∈ Finset.Icc 1 n, (Fd.a (m + i') h : ℂ) * zflowC Fd.a m n i' z ^ h ≠ 0) ∧
      AnalyticOnNhd ℂ (zflowC Fd.a m n i) (Metric.closedBall 0 (c / (1 + (i : ℝ)))) ∧
      ∀ z : ℂ, ‖z‖ ≤ c / (1 + (i : ℝ)) → ‖zflowC Fd.a m n i z - z‖ ≤ ‖z‖ / 4) ∧
    ∀ (F : Flow K) (m i : ℕ), C ≤ F.βs m → (i : ℝ) ≤ Real.sqrt (F.βs m) → F.Def (m + i) →
      |(F.βs (m + i))⁻¹ - zflow Fd.a m n i (F.βs m)⁻¹| ≤
        C * (1 + (i : ℝ)) * F.βs m ^ (-((n : ℝ) + 2))

end BetaExp

namespace LocalCoeff

/-! ### The convergence of the sums which define `P_{i,j}`

`Ploc` is formed with `tsum`s, interval integrals and Taylor coefficients (S12, S12Poly), which are the
paper's objects only where the sums converge absolutely (12:15, 12:23; 12:119-121, "By the remarks before
Lemma~\ref{l.polynomials}"; S12Poly, module doc: "that the sums then converge is a statement"). The
predicates below name this convergence for the formal averages of (e.formalrec) (each operation of
`formalAvgZ`, in every degree, the degree `0` included) and for the compositions `(P∘𝒲)_k`. -/

section Sums

variable {Fi Co : Type} [DecidableEq Fi] [DecidableEq Co]

/-- The sums of the heat semigroup `MFam.heat Γ t P` (S12Poly) converge: `P` has finite degree (so the sum
over the powers `k` of `𝓛` has finitely many nonzero terms in each degree), and every contraction `tr_Γ`
which enters (that of the symmetrised kernel of degree `d + 2` of `𝓛^k P`) converges absolutely at every
output slot (S8Heat `MKern.TraceSummable`). Relation: this is Heat's `M2.HeatSumm Γ P` together
with `∃ D, P.DegLE D` (`Iff.rfl`); without the degree the two differ (a family nonzero in every degree). -/
def HeatSumm (Γ : Fi → Fi → ℝ) (P : MFam Fi Co N) : Prop :=
  (∃ D : ℕ, P.DegLE D) ∧
    ∀ (k d : ℕ) (s : Fin d → MSlot Fi Co N),
      MKern.TraceSummable Γ ((((MFam.lapF Γ)^[k] P.symF) (d + 2)).sym) s

/-- The sum of the substitution `MKern.substSlots σ F` (S12Poly) converges absolutely at the output slots. -/
def SlotsSumm (σ : Fi ⊕ Co → Fi ⊕ Co → ℝ) {d : ℕ} (F : MKern Fi Co N d) (s : Fin d → MSlot Fi Co N) :
    Prop :=
  Summable fun e : Fin d → Fi ⊕ Co => |(∏ i, σ (e i) (s i).1) * F (fun i => (e i, (s i).2))|

/-- `f_{[x]}` (`MFam.bracket`, 09:115-117) is the paper's: for every fine slot `x` and index `α` the heat
sums of `∂_{(x,α)} f` converge, and in every degree and at every output slot the integrand in `ϑ` is an
absolutely convergent sum for `0 ≤ ϑ ≤ 1` and is integrable on `[0, 1]`. -/
def BracketSumm (Γ : Fi → Fi → ℝ) (J : Fi → Co → ℝ) (f : MFam Fi Co N) : Prop :=
  ∀ (x : Fi) (α : LieIdx N), HeatSumm Γ (MFam.dfine f x α) ∧
    ∀ (d : ℕ) (s : Fin d → MSlot Fi Co N),
      (∀ ϑ ∈ Set.Icc (0 : ℝ) 1,
        SlotsSumm (slotTheta J ϑ) (MFam.heat Γ (1 - ϑ ^ 2) (MFam.dfine f x α) d) s) ∧
      IntervalIntegrable (fun ϑ : ℝ =>
        MKern.substSlots (slotTheta J ϑ) (MFam.heat Γ (1 - ϑ ^ 2) (MFam.dfine f x α) d) s) volume 0 1

/-- The sums of `𝓜_G f` (`MFam.MG`, 09:135) converge: those of `f_{[x]}`, and in every degree, at every
splitting `d = a + (d - a)` and output slot, the sum over the pairs of fine slots and the index. -/
def MGSumm (Γ : Fi → Fi → ℝ) (J : Fi → Co → ℝ) (G f : MFam Fi Co N) : Prop :=
  BracketSumm Γ J f ∧
    ∀ (d : ℕ) (a : Fin (d + 1)) (s : Fin d → MSlot Fi Co N),
      Summable fun t : Fi × Fi × LieIdx N =>
        |Γ t.1 t.2.1 * MFam.bracket Γ J f t.1 t.2.2 a (splitL (p := a) (p' := d - a) (by omega) s) *
          MFam.dfine G t.2.1 t.2.2 (d - a) (splitR (p := a) (p' := d - a) (by omega) s)|

/-- The sums of `E[f(JB+Z,B)] = S_J T_1 f` (`MFam.gaussAvg`) converge: the heat sums of `f` and, in every
degree and at every output slot, the substitution `S_J` (S8Heat `MKern.SubstSummable`). -/
def GaussSumm (Γ : Fi → Fi → ℝ) (J : Fi → Co → ℝ) (f : MFam Fi Co N) : Prop :=
  HeatSumm Γ f ∧ ∀ (d : ℕ) (s : Fin d → Co × LieIdx N), MKern.SubstSummable J (MFam.heat Γ 1 f d) s

/-- **The sums of the formal average `⟨f⟩_j` converge** (12:118-121; (e.formalrec) 09:238-241): the
recursion of S12Poly `formalAvgZ`, operation by operation — at the order `0` those of `E[f(JB+Z,B)]`, at the
order `j + 1`, for every `0 ≤ i ≤ j`, those of `𝓜_{Y_{i+1}} f` and those of `⟨𝓜_{Y_{i+1}} f⟩_{j-i}`. Under
it `formalAvgZ Γ J Y j f` uses no `tsum` default and no integral of a non-integrable function.
Relation: `FormalSumm Γ J Y j f` implies Heat's `FormalConv Γ Γ J Y j f`
(one covariance, `mgPer Γ Γ = MFam.MG`), and conversely when `f` and the `Y_i` have finite degree; so the
l.localcoeff obtains `StepConv` from x.formalz `PartConv` and the degrees of l.treepoly (i). Both are
kept: Heat's has two covariances (x.formaltorus `PartExact`), and here the finite degree is a conclusion. -/
def FormalSumm (Γ : Fi → Fi → ℝ) (J : Fi → Co → ℝ) (Y : ℕ → MFam Fi Co N) : ℕ → MFam Fi Co N → Prop
  | 0, f => GaussSumm Γ J f
  | j + 1, f => ∀ i : Fin (j + 1),
      MGSumm Γ J (Y (i + 1)) f ∧ FormalSumm Γ J Y (j - i) (MFam.MG Γ J (Y (i + 1)) f)
termination_by j _ => j

end Sums

/-- **The domain of the compositions `(P∘𝒲)_k`** (12:47-57; 12:15, "the sum $P(A)$ converges absolutely"):
S12 `compWPoly P k` is the Taylor kernel at `0` of `A ↦ (P∘𝒲)_k(A)`, itself the Taylor coefficient at
`s = 0` of `s ↦ P(𝒲^s(A))` (`compW`, `Wfill`, `ZPoly.eval`). For every finite family of directions
`δ_{e_i}u_{α_i}`, near `(t, s) = 0` the sums of `P(𝒲^s(Σ_i t_iδ_{e_i}u_{α_i}))` converge absolutely in every
degree, and the function of `(t, s)` is `C^∞` at `0`; so the Taylor coefficients of `compW` and
`compWPoly` are those of the paper's analytic function. -/
def CompWDomain (P : ZPoly N) : Prop :=
  ∀ (d : ℕ) (s : Fin d → Link ℤ × LieIdx N),
    (∀ᶠ p in 𝓝 (0 : (Fin d → ℝ) × ℝ), ∀ d' : ℕ, Summable fun x : Fin d' → Link ℤ × LieIdx N =>
      |P d' x * ∏ i, inner ℝ (lieBasis N (x i).2)
        (Wfill p.2 (∑ i', p.1 i' • Pi.single (s i').1 (lieBasis N (s i').2)) (x i).1)|) ∧
    ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
      (fun p : (Fin d → ℝ) × ℝ =>
        P.eval (Wfill p.2 (∑ i, p.1 i • Pi.single (s i).1 (lieBasis N (s i).2)))) 0

/-- **The sums of one step of (e.localrec) converge** (12:257-262, 12:129-133): for a polynomial `P` (in the
application `P = P_{i,j}`) and the level `m'` (`= m + i`), the compositions `(P∘𝒲)_k` are the paper's
(`CompWDomain`), and the sums of the formal averages `⟨(P∘𝒲)_k⟩^{(m')}_{j'}`, `k + j' ≤ n`, which
`𝒮_{m'}[s,ϱ]P` (S12 `stepMap`) and hence `𝒮_{i,j}P` (`stepCoeff`) read, converge (`FormalSumm` with the objects
of S12 `avgLevel`). The Taylor coefficients in `s` of `stepCoeff` need no condition: `stepMap` is a
polynomial in `(s, ϱ)` and `s̃_i`, `ϱ̃_i` (S12 `sTilde`, `rhoTilde`) are smooth near `s = 0` for all numbers
`a`. -/
def StepConv (K : Construction N ε) (H : HaarChart N) (n : ℕ) {c : ℝ} {Cj : ℕ → ℝ}
    (W : ℕ → Fin (n + 1) → LocalAction N c Cj) (m' : ℕ) (P : ZPoly N) : Prop :=
  CompWDomain P ∧ ∀ k j : ℕ, k + j ≤ n →
    FormalSumm (gammaZ K (Kseq K.params m')) (jZ K (Kseq K.params m'))
      (fun i => seedZ K H n (actionForms (W m')) i) j ((compWPoly P k).toFine K.b)

/-- **Lemma l.localcoeff** (12:279-289, with (e.localrec) 12:257-262; shape NεK). Setting: a smooth gauge
invariant function `F` of the links of a finite set `X` (12:5, p.local 04:333; Core `DependsOn`, `IsCk`,
`GaugeInv`), the actions and numbers of a flow `Fd : PertFlow K n` with `n` in place of `q` (12:111; in
Section 12 `n = 2q+3`, here every `n ≥ 1`), a chart `H`, and the polynomials `P_{i,j}` of (e.localrec)
(`Ploc`, which depends on the level `m`). The constants `c, ν > 0`, `C` are chosen after these (12:5).
Clause map, for all `m, i ≥ 0` and `0 ≤ j ≤ n`:
* (i) degree at most `j` (`ZPoly.DegLE`), the parity of `j` (`ZPolyParity`, 12:13, 12:15),
  `‖P_{i,j}‖°_ν ≤ C` (`ZPoly.wnorm`); the kernels are symmetric (`ZPoly.IsSymm`;
  finding 2 and M2A3B F2: the paper's homogeneous polynomials are symmetric forms, 12:11-17, and p.local
  applies l.backstep, which requires `P.IsSymm`, to `P_{i,j}/C`, 12:327-356);
* (ii) `‖P_{i,j} - P_{i,j}(0)‖°_ν ≤ C(1+i)^{2j} e^{-ci}` (`nonConst`) and
  `|P_{i+1,j}(0) - P_{i,j}(0)| ≤ C(1+i)^{2j} e^{-ci}` (`constTerm`);
* (iii) for fixed `i`, `j` the number `P_{i,j}(0)` converges as `m → ∞`;
* the domain (12:11-17, 12:118-127): for all `m, i ≥ 0` and `0 ≤ j ≤ n`
  the sums of the step from `P_{i,j}` to `P_{i+1,·}` at the level `m + i` converge (`StepConv`), so that
  every `P_{i,j}` is the paper's polynomial (`P_{0,j}` is, by the hypotheses on `F`). -/
def Stmt (N : ℕ) (ε : ℝ) (K : Construction N ε) : Prop :=
  ∀ n : ℕ, 1 ≤ n → ∀ Fd : PertFlow K n, ∀ (F : Field ℤ (SU N) → ℝ) (X : Finset (Link ℤ)),
    DependsOn F (X : Set (Link ℤ)) → IsCk ((⊤ : ℕ∞) : WithTop ℕ∞) F X → GaugeInv F →
    ∀ H : HaarChart N, ∃ c ν C : ℝ, 0 < c ∧ 0 < ν ∧
      (∀ m i j : ℕ, j ≤ n →
        (Ploc K H n Fd.W Fd.a m F i j).IsSymm ∧
        (Ploc K H n Fd.W Fd.a m F i j).DegLE j ∧
        ZPolyParity (Ploc K H n Fd.W Fd.a m F i j) j ∧
        ZPoly.wnorm ν (Ploc K H n Fd.W Fd.a m F i j) ≤ ENNReal.ofReal C ∧
        ZPoly.wnorm ν (nonConst (Ploc K H n Fd.W Fd.a m F i j)) ≤
          ENNReal.ofReal (C * (1 + (i : ℝ)) ^ (2 * j) * Real.exp (-(c * i))) ∧
        |constTerm (Ploc K H n Fd.W Fd.a m F (i + 1) j) - constTerm (Ploc K H n Fd.W Fd.a m F i j)| ≤
          C * (1 + (i : ℝ)) ^ (2 * j) * Real.exp (-(c * i))) ∧
      (∀ i j : ℕ, j ≤ n → ∃ L : ℝ,
        Tendsto (fun m => constTerm (Ploc K H n Fd.W Fd.a m F i j)) atTop (𝓝 L)) ∧
      ∀ m i j : ℕ, j ≤ n → StepConv K H n Fd.W (m + i) (Ploc K H n Fd.W Fd.a m F i j)

end LocalCoeff

end M2

end YMFlow
