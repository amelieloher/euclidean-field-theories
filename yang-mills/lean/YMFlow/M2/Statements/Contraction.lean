module

public import YMFlow.M2.Statements.Flow
public import YMFlow.Paper.Defs.S10

/-!
# Packet P5: the remainder and the contraction (04-energy.tex:9-54, 213-216; 10-contraction.tex)

Statements of the nodes x.omission, x.remainder, p.contraction, t.contraction, l.localisation,
l.smoothing, l.thirdstep, l.gauge, l.thirdorder, x.pullback, x.orbit, x.thirdgauge, x.halving. One
namespace `YMFlow.M2.<Name>` per node with `def Stmt : Prop`; parts with their own constants are named
and `Stmt` is their conjunction. Nothing is proved.

Conventions. Fields are Lie algebra valued fields on `ℤ⁴` (or on a torus for x.omission); derivatives at
links are M1 `dirDeriv` (coordinates `A`) or Core `derivX` (group chart, x.omission). The size of a
coefficient of a derivative in the row norm (e.rownorm) and in (e.norm) is its largest coefficient in the
orthonormal basis (`coordDerivMax`, 04:61), so that `‖𝓡‖_D` (`WeaklyLocal.normD`) is the
supremum of the row norms `wlRowNorm` (10:74) by definition. "Of order `w`" (10:63) is written out: for
every `ε₁ > 0` a constant `C`, chosen before the data, with the bound `C β_m^{-w+ε₁}`; "of every order":
for every `w ≥ 0` a constant `C` with `C β_m^{-w}` (equivalent). As in the paper (10:61), the constants of
the lemmas of Section 10 depend on `N`, the construction, `u`, the constants in the hypotheses of
t.contraction (`cdec`, `Cdec`, `C2`, `C3`) and the exponents `D` of the statement; they are chosen after
these and before the data (`ContractionData`).

The function (e.onestep) of the flow, which p.onestep (file OneStep) concludes and p.contraction
assumes, is `OnestepOfOrder` of `Common` (
its realisation of `Z_m` comes from M1 Covariance, an edge of p.contraction).
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology

namespace YMFlow

namespace M2

variable {N : ℕ} {ε : ℝ}

/-! ## Row norms, pullbacks and the parts of a weakly local action -/

/-- **The row norm (e.rownorm)** (10:69-73) of a form of degree `l = l' + 1` given by its coefficients
`d(e_1, …, e_l)(X_1, …, X_l)`: `‖F‖_{e,D} = Σ_{e_2,…,e_l} (1 + diam{e,e_2,…,e_l})^D |F(e,e_2,…,e_l)|`, the
size `|·|` being the largest coefficient in the orthonormal basis (`coordDerivMax`, 04:61). For a
bundled form it is `Form.rowNorm`; the coefficient functions here need not be multilinear. In
`[0, ∞]`. The paper's domain is `l ≤ 3`, `D ≥ 0`, which the statements assert. -/
def coefRowNorm {l' : ℕ} (d : (Fin (l' + 1) → Link ℤ) → (Fin (l' + 1) → Lie N) → ℝ) (e : Link ℤ)
    (D : ℝ) : ℝ≥0∞ :=
  ∑' es : Fin l' → Link ℤ,
    ENNReal.ofReal ((1 + (tupleDiam (Fin.cons e es : Fin (l' + 1) → Link ℤ) : ℝ)) ^ D) *
      coordDerivMax fun Xs => d (Fin.cons e es) Xs

/-- `‖D^l𝓡(A)‖_{e,D}` (10:69-74) for a weakly local action, `l = l' + 1`: the row norm of the
derivatives `WeaklyLocal.deriv`. `R.normD D` is the supremum of these over `l' < 3`, the links and the
fields with `|A| ≤ (log β)^D` (by definition, 10:74). -/
def wlRowNorm {β : ℝ} (R : WeaklyLocal N β) (l' : ℕ) (A : Field ℤ (Lie N)) (e : Link ℤ) (D : ℝ) :
    ℝ≥0∞ :=
  coefRowNorm (l' := l') (fun es Xs => R.deriv A es Xs) e D

/-- The row sum of (e.rownorm) taken term by term, for the terms `t ∈ S` of a weakly local action:
`Σ_{e_2,…,e_l} (1 + diam)^D Σ_{t ∈ S} |∂^l 𝔯_t/∂A_e ∂A_{e_2}⋯(A)|`, the size of a derivative of a term
being its sup over unit directions (M1 `dirDerivSup`, as in (e.decay)). It bounds the row norm of the
part of `D^l𝓡(A)` which comes from the terms in `S` (10:85, "The part of this sum which comes from the
terms of~$\mathcal R_m$ whose support is not contained in~$Y_m(e)$"). -/
def termRowSum {β : ℝ} (R : WeaklyLocal N β) (S : Set (Pt ℤ × Finset (Link ℤ))) (l' : ℕ)
    (A : Field ℤ (Lie N)) (e : Link ℤ) (D : ℝ) : ℝ≥0∞ :=
  ∑' es : Fin l' → Link ℤ,
    ENNReal.ofReal ((1 + (tupleDiam (Fin.cons e es : Fin (l' + 1) → Link ℤ) : ℝ)) ^ D) *
      ∑' t : S, dirDerivSup (R.term t) A (Fin.cons e es : Fin (l' + 1) → Link ℤ)

/-- The terms `t = (x, X)` whose support, the translate `X + x` (M1 `shiftLinks`), is not contained in
`Y_m(e)` (10:78, 10:85; `nearLinks`), for the parameter `β = β_m`. -/
def farTerms (β : ℝ) (e : Link ℤ) : Set (Pt ℤ × Finset (Link ℤ)) :=
  {t | ¬ ((shiftLinks t.1 t.2 : Set (Link ℤ)) ⊆ nearLinks β e)}

/-- `max_{f ∈ S} |A_f|` (10:107, `max_{f∈Y_m(e)}|A_f - A'_f|`; 10:147, `|B - B'|` for `S` all links), in
`[0, ∞]`. -/
def fieldSup (A : Field ℤ (Lie N)) (S : Set (Link ℤ)) : ℝ≥0∞ :=
  ⨆ f ∈ S, (‖A f‖₊ : ℝ≥0∞)

/-- `‖D³𝓡_m‖_*` (10:254): the supremum of `‖D³𝓡(A)‖_{e,0}` over the links `e` and the fields with
`|A| ≤ (log β)^D`, `β` the parameter of `𝓡`. In `[0, ∞]`. -/
def starNorm {β : ℝ} (R : WeaklyLocal N β) (D : ℝ) : ℝ≥0∞ :=
  ⨆ (e : Link ℤ) (A : Field ℤ (Lie N)) (_ : ∀ f, ‖A f‖ ≤ Real.log β ^ D), wlRowNorm R 2 A e 0

/-- `D³𝓡(A)[A_1, A_2, A_3] = Σ_{f_1,f_2,f_3} D³𝓡(A)(f_1,f_2,f_3)[(A_1)_{f_1}, (A_2)_{f_2}, (A_3)_{f_3}]`
(10:283, 10:296), a real `tsum` over the triples of links (the paper's where it converges absolutely,
which the statements reading it assert). -/
def pairing3 {β : ℝ} (R : WeaklyLocal N β) (A : Field ℤ (Lie N)) (As : Fin 3 → Field ℤ (Lie N)) : ℝ :=
  ∑' fs : Fin 3 → Link ℤ, R.deriv A fs fun s => As s (fs s)

/-! ## The bound (e.everyfield) for a family of terms -/

/-- The function `f` of the fields depends on the link `e`: it takes different values at two fields
which agree off `e` (04:39, "the terms of~$\mathcal R_m$ which depend on~$e$"). -/
def DependsOnLink (f : Field ℤ (Lie N) → ℝ) (e : Link ℤ) : Prop :=
  ∃ A A' : Field ℤ (Lie N), (∀ e', e' ≠ e → A e' = A' e') ∧ f A ≠ f A'

/-- The left side of (e.everyfield) (04:39-42) for a family of terms `r i` and `j = j' + 1`: the sum over
the terms which depend on `e` and on a link at distance at least `R` from `e`, and over `e_2, …, e_j`, of
the sizes (sup over unit directions, M1 `dirDerivSup`) of the derivatives at `A`. -/
def everyFieldSumFam {ι : Type} (r : ι → Field ℤ (Lie N) → ℝ) (A : Field ℤ (Lie N)) (e : Link ℤ)
    (R : ℝ) (j' : ℕ) : ℝ≥0∞ :=
  ∑' i : {i : ι // DependsOnLink (r i) e ∧ ∃ f, DependsOnLink (r i) f ∧ R ≤ (ldist e f : ℝ)},
    ∑' es : Fin j' → Link ℤ, dirDerivSup (r i.1) A (Fin.cons e es : Fin (j' + 1) → Link ℤ)

/-- **(e.everyfield)** (04:39-42) for the family of terms `r` with the constants `c`, `C` and the
coefficient `β`: every term has six continuous derivatives along the finite-coordinate slices (M1
`SmoothSlices`, so that no derivative is Mathlib's default), and for every field `A`, link `e`, `R ≥ 0`
and `1 ≤ j ≤ 6` the sum `everyFieldSumFam` is at most `C β^C exp(-cR/(1 + (log β)²))`. The same bound as
M1 `EveryFieldAt`, with the dependence of a term on a link read from the term itself (04:39) instead of a
declared support. -/
def EveryFieldFam {ι : Type} (c C β : ℝ) (r : ι → Field ℤ (Lie N) → ℝ) : Prop :=
  (∀ i, SmoothSlices 6 (r i)) ∧
    ∀ (A : Field ℤ (Lie N)) (e : Link ℤ) (R : ℝ), 0 ≤ R → ∀ j' : ℕ, j' < 6 →
      everyFieldSumFam r A e R j' ≤
        ENNReal.ofReal (C * β ^ C * Real.exp (-(c * R) / (1 + Real.log β ^ 2)))

/-! ## Derivatives on the torus in the group chart (x.omission) -/

/-- The size of the derivative of order `j` of `f` at the torus field `U` at the links `e_1, …, e_j` of
the finite set `X`, in the group chart of Core `derivX` (`a ↦ f(exp(a)U)`, the derivatives of part (iii)
of d.admissible): the sup of `|D^jf(U)[Y_1 at e_1, …, Y_j at e_j]|` over `|Y_i| ≤ 1`; for `j = 2` the
operator norm of the block of the Hessian at `(e_1, e_2)` (04:20). Zero if a link is not in `X`. -/
def grpCoef {L : ℕ+} (f : Field (Torus L) (SU N) → ℝ) (X : Finset (Link (Torus L)))
    (U : Field (Torus L) (SU N)) {j : ℕ} (es : Fin j → Link (Torus L)) : ℝ≥0∞ :=
  ⨆ (h : ∀ i, es i ∈ X) (Ys : Fin j → Lie N) (_ : ∀ i, ‖Ys i‖ ≤ 1),
    (‖derivX f X U j (fun i => Pi.single (⟨es i, h i⟩ : X) (Ys i))‖₊ : ℝ≥0∞)

/-- The weighted sums of the derivatives of order `j = j' + 1` of the terms `E_X` (part (iii) of
d.admissible for `H_m`) with `X ∋ e` and `S X` (04:20-30):
`Σ_{X ∋ e, S X} Σ_{e_2,…,e_j} (1 + diam{e,e_2,…,e_j})^D |D^jE_X(U)(e,e_2,…,e_j)|`, on the torus of `U_m`. -/
def eTermSum {K : Construction N ε} (F : Flow K) (m : ℕ) (hm : F.Def m)
    (S : Finset (Link (Torus (F.side m))) → Prop) [DecidablePred S] (U : Field (Torus (F.side m)) (SU N))
    (e : Link (Torus (F.side m))) (D : ℝ) (j' : ℕ) : ℝ≥0∞ :=
  ∑ X ∈ Finset.univ.filter (fun X => e ∈ X ∧ S X),
    ∑' es : Fin j' → Link (Torus (F.side m)),
      ENNReal.ofReal ((1 + (tupleDiam (Fin.cons e es : Fin (j' + 1) → Link (Torus (F.side m))) : ℝ)) ^ D) *
        grpCoef ((F.adm m hm).E X) X U (Fin.cons e es : Fin (j' + 1) → Link (Torus (F.side m)))

/-! ## The domain of the Gaussian expectations -/

/-- **The expectations `E[D^l𝓡(JB+Z)]` of `WeaklyLocal.gaussDeriv` are the paper's at `(B, e, X)`**
(04:185, "the expectation is taken of these derivatives"; 10:33, 10:107-110,
10:134-139; the conditions of the S10 module doc): the covariance matrices of `Γ` on the finite sets of links
are positive semidefinite (so that S10 `gaussExpOn` is the expectation over the Gaussian field with the
covariance `Γ` on each component, not Mathlib's Dirac fallback); the rows of `J` are absolutely summable
against `B` (so that `J B`, M1 `Kern.act`, is not a `tsum` default); the derivatives of every term at
`JB + Z` are integrable for the Gaussian vector of the coordinates on its support; and the double sum of
`gaussDeriv` converges absolutely (S10 `GaussDerivSummable`). -/
def GaussDerivDomain {β : ℝ} (R : WeaklyLocal N β) (Γ J : Kern) {l : ℕ} (B : Field ℤ (Lie N))
    (es : Fin l → Link ℤ) (Xs : Fin l → Lie N) : Prop :=
  (∀ S : Finset (Link ℤ), (covMatOn (N := N) Γ S).PosSemidef) ∧
  (∀ f, Summable fun g => ‖J f g • B g‖) ∧
  (∀ (t : Pt ℤ × Finset (Link ℤ)) (fs : Fin l → Link ℤ),
    Integrable (fun x => dirDeriv (R.term t) (J.act B + fieldOnCoord (shiftLinks t.1 t.2) x) fs Xs)
      (multivariateGaussian 0 (covMatOn (N := N) Γ (shiftLinks t.1 t.2)))) ∧
  GaussDerivSummable R Γ J B es Xs

/-! ## The hypotheses of Theorem t.contraction -/

/-- **The hypotheses of Theorem t.contraction** (10:25-36) for `u`, the constants `cdec`, `Cdec` of
(e.decay) and the constant functions `C2 D ε`, `C3 D ε` of (ii) and (iii), the number `M`, the parameters
`β_0, …, β_M`, the weakly local actions `𝓡_m` with parameter `β_m` and the numbers `λ_0, …, λ_{M-1}`.
Values with `m > M` (and `λ_m`, `m ≥ M`) are not read. "`𝓡_0 = 0`" is read through the derivatives of
orders one to three, the only ones used (10:23). (e.rough) is the paper's (02:94, with `1/4`); the Core's
flows satisfy it with `ε ≤ 1/4` (`Construction.ε_le`). Hypothesis (iii) has two fields: `onestep_dom`, the
domain of the function (e.onestep) at the fields of its norm, and `onestep`, the bound. -/
structure ContractionHyp (K : Construction N ε) (u cdec Cdec : ℝ) (C2 C3 : ℝ → ℝ → ℝ) (M : ℕ)
    (βs : ℕ → ℝ) (R : (m : ℕ) → WeaklyLocal N (βs m)) (lam : ℕ → ℝ) : Prop where
  /-- "Let `u ≥ 0` and `M ≥ 1`". -/
  u_nonneg : 0 ≤ u
  one_le_M : 1 ≤ M
  /-- "let `β_0, …, β_M ≥ 3` satisfy (e.rough) for `0 ≤ m < M`". -/
  three_le : ∀ m ≤ M, 3 ≤ βs m
  rough : ∀ m < M, |βs (m + 1) - βs m + kappa N * Real.log K.b| ≤ 1 / 4 * (kappa N * Real.log K.b)
  /-- "with constants in (e.decay) which do not depend on `m`". -/
  cdec_pos : 0 < cdec
  Cdec_pos : 0 < Cdec
  decay : ∀ m ≤ M, (R m).HasDecay cdec Cdec
  /-- (i) "`𝓡_0 = 0`". -/
  zero : ∀ (j : ℕ) (A : Field ℤ (Lie N)) (es : Fin (j + 1) → Link ℤ) (Xs : Fin (j + 1) → Lie N),
    j < 3 → (R 0).deriv A es Xs = 0
  /-- (i) "the first derivative of `𝓡_m` at `A = 0` … vanish[es]". -/
  first : ∀ m ≤ M, ∀ (e : Link ℤ) (X : Lie N), (R m).deriv 0 ![e] ![X] = 0
  /-- (i) "the Maxwell coefficient of its second derivative at `A = 0` vanish[es]". -/
  maxwell : ∀ m ≤ M, (R m).HasMaxwell 0
  /-- (ii) `‖𝓡_m‖_D ≤ C(D,ε) β_m^{-u+ε}`, `0 ≤ m ≤ M`. -/
  norm : ∀ D : ℝ, 1 ≤ D → ∀ ε₁ : ℝ, 0 < ε₁ → ∀ m ≤ M,
    (R m).normD D ≤ ENNReal.ofReal (C2 D ε₁ * βs m ^ (-u + ε₁))
  /-- (iii), the domain of the function (e.onestep) (04:180-185, 10:33): at
  the fields of the norm, `|B| ≤ (log β_m)^D`, the expectations in its derivatives of orders one to three are
  the paper's (`GaussDerivDomain` with `Γ_m`, `J_m`; the Gaussian field `Z_m`), and the rows of `K_{m+1}`
  converge absolutely against `B` (`quadDeriv`). The derivatives of `𝓡_{m+1}` are the paper's by
  (e.decay) (10:23). -/
  onestep_dom : ∀ D : ℝ, 1 ≤ D → ∀ m < M, ∀ B : Field ℤ (Lie N), (∀ f, ‖B f‖ ≤ Real.log (βs m) ^ D) →
    (∀ j' : ℕ, j' < 3 → ∀ (es : Fin (j' + 1) → Link ℤ) (Xs : Fin (j' + 1) → Lie N),
      GaussDerivDomain (R m) (Gseq K.params m) (Jseq K.params m) B es Xs) ∧
    ∀ e, Summable fun f => (|Kseq K.params (m + 1) e f| + |Kseq K.params (m + 1) f e|) * ‖B f‖
  /-- (iii) the norm `‖·‖_D` of (e.onestep), taken with `β_m`, is at most `C(D,ε) β_m^{-u-1/2+ε}`. -/
  onestep : ∀ D : ℝ, 1 ≤ D → ∀ ε₁ : ℝ, 0 < ε₁ → ∀ m < M,
    onestepNorm K.params m (lam m) (R m) (R (m + 1)) D ≤
      ENNReal.ofReal (C3 D ε₁ * βs m ^ (-(u + 1 / 2) + ε₁))

/-- Data satisfying the hypotheses of t.contraction with the given constants: "In the rest of this
section we assume the hypotheses of Theorem t.contraction" (10:61). The lemmas of Section 10 quantify
over these data after their constants. -/
structure ContractionData (K : Construction N ε) (u cdec Cdec : ℝ) (C2 C3 : ℝ → ℝ → ℝ) where
  /-- The number `M`. -/
  M : ℕ
  /-- The parameters `β_m`. -/
  βs : ℕ → ℝ
  /-- The weakly local actions `𝓡_m`. -/
  R : (m : ℕ) → WeaklyLocal N (βs m)
  /-- The numbers `λ_m`. -/
  lam : ℕ → ℝ
  /-- The hypotheses (10:25-36). -/
  hyp : ContractionHyp K u cdec Cdec C2 C3 M βs R lam

/-! ## The fields of the telescoping (proof of l.thirdorder) -/

/-- `j` is the least integer with `ℓ_j = b^j ≥ (log β_m)^100` (10:254). A predicate, not a choice. -/
def IsHalvingDepth (b : ℕ) (β : ℝ) (j : ℕ) : Prop :=
  Real.log β ^ 100 ≤ (b : ℝ) ^ j ∧ ∀ i < j, (b : ℝ) ^ i < Real.log β ^ 100

/-- `(P, Z)` realises independent `Z_{m'}, …, Z_{m'+n-1}` (10:269, "Let $Z_{m'},\ldots,Z_{m-1}$ be
independent"; `Z i` stands for `Z_{m'+i}`, `i < n`): a probability measure and an independent family of
centred Gaussian fields with the covariances `Γ_{m'+i}` on each component (M1 `IsIndepGaussianFamily`,
as M1 Covariance's `Realization`). -/
def IsLevelFamily (p : BlockParams) (m' n : ℕ) {Ω₀ : Type} [MeasurableSpace Ω₀] (P : Measure Ω₀)
    (Z : ℕ → Ω₀ → Field ℤ (Lie N)) : Prop :=
  IsProbabilityMeasure P ∧ IsIndepGaussianFamily P (fun i : Fin n => Z i) (fun i : Fin n => Gseq p (m' + i))

/-- `X_{m'+k} = J_{m'+k,n-k}B + Z_{m'+k,n-k}` (10:270-272, with `m = m' + n`), where
`Z_{m'+k,n-k} = Σ_{i < n-k} J_{m'+k,i} Z_{m'+k+i}` (l.covariance; M1 `Jmulti`, `Kern.act`). For `k = n` it
is `B`, for `k = 0` the field `X_{m'}`. -/
def telescopeField (p : BlockParams) (m' n : ℕ) (B : Field ℤ (Lie N)) {Ω₀ : Type}
    (Z : ℕ → Ω₀ → Field ℤ (Lie N)) (k : ℕ) (ω : Ω₀) : Field ℤ (Lie N) :=
  (Jmulti p (m' + k) (n - k)).act B +
    fun e => ∑ i ∈ Finset.range (n - k), (Jmulti p (m' + k) i).act (Z (k + i) ω) e

/-- The arguments `A_s = J_{m',n}B_s` (10:283) of the unit fields `B_s` with the value `X_s` at `e_s`. -/
def slotFields (p : BlockParams) (m' n : ℕ) (es : Fin 3 → Link ℤ) (Xs : Fin 3 → Lie N) :
    Fin 3 → Field ℤ (Lie N) :=
  fun s => (Jmulti p m' n).act (atLink (es s) (Xs s))

/-! ## x.omission -/

namespace Omission

/-- Part of x.omission: **(e.omission) and its version for the derivatives of order `j ≤ 6`**
(04:20-28). For every `D ≥ 1` there is `C` such that for every flow, level `m` with `U_m` defined, torus
field `U`, link `e`, `r ≥ 0` and `1 ≤ j = j' + 1 ≤ 6`:
`Σ_{X ∋ e, diam X ≥ r} Σ_{e_2,…,e_j} (1 + diam{e,…,e_j})^D |D^jE_X(U)(e,…,e_j)|
  ≤ C β_m^{j/2-1-c} (log β_m)^{2D+8(j-1)} exp(-(c/2) r/(log β_m)²)`.
For `j = 2` this is (e.omission) (04:20-22): the block norm `|Hess E_X(U)(e,f)|` is `grpCoef` at
`![e, f]`, and the weight is `(1 + |e - f|)^D`. -/
def Orders (N : ℕ) (ε : ℝ) (K : Construction N ε) : Prop :=
  ∀ D : ℝ, 1 ≤ D → ∃ C : ℝ, ∀ (F : Flow K) (m : ℕ) (hm : F.Def m)
    (U : Field (Torus (F.side m)) (SU N)) (e : Link (Torus (F.side m))) (r : ℝ), 0 ≤ r →
    ∀ j' : ℕ, j' < 6 →
      eTermSum F m hm (fun X => r ≤ (sdiam X : ℝ)) U e D j' ≤
        ENNReal.ofReal (C * F.βs m ^ (((j' : ℝ) + 1) / 2 - 1 - K.c) *
          Real.log (F.βs m) ^ (2 * D + 8 * (j' : ℝ)) *
            Real.exp (-(K.c / 2 * r / Real.log (F.βs m) ^ 2)))

/-- Part of x.omission: **the omitted terms** (04:28-30): for every `D ≥ 1` and `u ≥ 0` there is `C`
such that the weighted sums of the derivatives of order `j ≤ 6` of the terms `E_X`, `X ∋ e`, which are
not retained in `S̄_m` (M1 `Flow.Retained`) are at most `C β_m^{-u}`, uniformly in the field. -/
def Omitted (N : ℕ) (ε : ℝ) (K : Construction N ε) : Prop :=
  ∀ D : ℝ, 1 ≤ D → ∀ u : ℝ, 0 ≤ u → ∃ C : ℝ, ∀ (F : Flow K) (m : ℕ) (hm : F.Def m)
    (U : Field (Torus (F.side m)) (SU N)) (e : Link (Torus (F.side m))), ∀ j' : ℕ, j' < 6 →
      eTermSum F m hm (fun X => ¬ F.Retained m X) U e D j' ≤ ENNReal.ofReal (C * F.βs m ^ (-u))

/-- Part of x.omission: **the derivatives of `S_m - S̄_m`** (04:30, "So the derivatives of the omitted
terms are smaller than every power of~$\beta_m^{-1}$, uniformly in the field"; used by l.byparts): for
every `D ≥ 1` and `u ≥ 0` there is `C` such that the weighted row sums of the derivatives of order
`j ≤ 6` of `S_m - S̄_m` (M1 `Flow.S`, `Flow.Sbar`) at every torus field are at most `C β_m^{-u}`. -/
def Difference (N : ℕ) (ε : ℝ) (K : Construction N ε) : Prop :=
  ∀ D : ℝ, 1 ≤ D → ∀ u : ℝ, 0 ≤ u → ∃ C : ℝ, ∀ (F : Flow K) (m : ℕ) (hm : F.Def m)
    (U : Field (Torus (F.side m)) (SU N)) (e : Link (Torus (F.side m))), ∀ j' : ℕ, j' < 6 →
      ∑' es : Fin j' → Link (Torus (F.side m)),
        ENNReal.ofReal ((1 + (tupleDiam (Fin.cons e es : Fin (j' + 1) → Link (Torus (F.side m))) : ℝ)) ^ D) *
          grpCoef (fun V => F.S m hm V - F.Sbar m hm V) Finset.univ U
            (Fin.cons e es : Fin (j' + 1) → Link (Torus (F.side m))) ≤
        ENNReal.ofReal (C * F.βs m ^ (-u))

/-- **x.omission** (04:18-30). Clause map:
* 04:20-22 (e.omission), "Let $r\ge0$ and $D\ge1$. Then for every field~$U$ and every link~$e$ …
  $\le C(N,D)\beta_m^{-c}(\log\beta_m)^{2D+8}\exp(-cr/(\log\beta_m)^2)$", "with half the constant~$c$ of
  part~(iii) in the exponential" → `Orders` at `j' = 1`, with `β_m^{-K.c}` and the rate `K.c/2`
  (`K.c` is the `c` of part (iii) of the admissible data); the block norm and the torus distance are
  `grpCoef` and the Core's torus `ldist` (in `tupleDiam`).
* 04:26-28, "The same calculation applies to the derivatives of order $j\le6$ … at most
  $C(N,D)\beta_m^{j/2-1-c}(\log\beta_m)^{2D+8(j-1)}\exp(-cr/(\log\beta_m)^2)$" → `Orders`.
* 04:28-30, "For the terms omitted in~$\bar S_m$ … at most $C(N,D,u)\beta_m^{-u}$ for every $u\ge0$ and
  every $j\le6$" → `Omitted`.
* 04:30, "So the derivatives of the omitted terms are smaller than every power …, uniformly in the
  field" → `Omitted` and, for the function `S_m - S̄_m` read by l.byparts, `Difference` (by the
  invariance of `E`, `E - Ē` is the average over the symmetries of the omitted terms).
* 04:9-16 (`β_m ≤ 2h_m + 2κ log b`, (e.side), `S̄_m` as a formal sum) are M1 Side and
  `Flow.Sbar`, `Flow.sbarTerm`; not restated.
Differences: the constants may depend on the construction (`c`, `C`, `C_j`, `b`), as everywhere. -/
def Stmt (N : ℕ) (ε : ℝ) (K : Construction N ε) : Prop :=
  Orders N ε K ∧ Omitted N ε K ∧ Difference N ε K

end Omission

/-! ## x.remainder -/

namespace Remainder

/-- Part of x.remainder: **the terms** (04:37; 10:48, "All of them are gauge invariant functions of
finitely many links of~$U$ with six continuous derivatives, and $\mathcal R_m$ is invariant under the
symmetries of~$\Z^4$"), for every `q ≥ 0` and all actions `W_0, …, W_q` (the remainder of the data
(e.data), 09:13-16, which contains the remainder of order `q` of the flow): every term `𝓡_i(A)` is
`g_i(exp(β_m^{-1/2}A))` with `g_i` gauge invariant, a function of the links of a finite set with six
continuous derivatives there (Core `IsCk`); at fields which differ at finitely many links the differences
`g_i(V) - g_i(U)` are summable, and their sum is invariant under the symmetries of `ℤ⁴` (as
`WeaklyLocal.symm`). -/
def Terms (N : ℕ) (ε : ℝ) (K : Construction N ε) : Prop :=
  ∀ (q : ℕ) (c' : ℝ) (Cj' : ℕ → ℝ) (F : Flow K) (m : ℕ) (hm : F.Def m)
    (W : Fin (q + 1) → LocalAction N c' Cj'),
    ∃ g : F.RemIdx m q → Field ℤ (SU N) → ℝ,
      (∀ i A, F.remTerm m hm q W i A = g i (expField (F.βs m ^ (-(1 : ℝ) / 2) • A))) ∧
      (∀ i, GaugeInv (g i)) ∧
      (∀ i, ∃ X : Finset (Link ℤ), DependsOn (g i) (X : Set (Link ℤ)) ∧ IsCk 6 (g i) X) ∧
      (∀ U V : Field ℤ (SU N), FinDiff U V → Summable fun i => g i V - g i U) ∧
      ∀ (Θ : Sym ℤ) (U V : Field ℤ (SU N)), FinDiff U V →
        ∑' i, (g i (Θ.pull V) - g i (Θ.pull U)) = ∑' i, (g i V - g i U)

/-- Part of x.remainder: **the first derivative at `A = 0` vanishes** (04:37, "Its first derivative at
$A=0$ vanishes, since no nonzero element of the Lie algebra is invariant under conjugation"), term by
term, for every `q ≥ 0` and all actions. -/
def FirstDeriv (N : ℕ) (ε : ℝ) (K : Construction N ε) : Prop :=
  ∀ (q : ℕ) (c' : ℝ) (Cj' : ℕ → ℝ) (F : Flow K) (m : ℕ) (hm : F.Def m)
    (W : Fin (q + 1) → LocalAction N c' Cj') (i : F.RemIdx m q) (e : Link ℤ) (X : Lie N),
    dirDeriv (F.remTerm m hm q W i) 0 ![e] ![X] = 0

/-- Part of x.remainder: **`𝓡_0 = 0`** (04:36) for the remainder of order `q` of a perturbative flow:
the sums of the termwise derivatives of every order `j ≥ 1` at every field vanish at the level `0`, and
they converge absolutely, so that the vanishing `tsum` is a genuine sum and not
Lean's default for a divergent one (at the level `0` the terms are those of `S_0 - βW_{0,0}`, `S_0` Wilson's
energy and `W_{0,h} = 0` for `h ≥ 1`, 10:53, with the bounds of every order of the local terms). -/
def Zero (N : ℕ) (ε : ℝ) (K : Construction N ε) : Prop :=
  ∀ (q : ℕ) (Fd : PertFlow K q) (F : Flow K) (h0 : F.Def 0) (j : ℕ) (A : Field ℤ (Lie N))
    (es : Fin (j + 1) → Link ℤ) (Xs : Fin (j + 1) → Lie N),
    (Summable fun i => |dirDeriv (F.remTerm 0 h0 q (Fd.W 0) i) A es Xs|) ∧
      ∑' i, dirDeriv (F.remTerm 0 h0 q (Fd.W 0) i) A es Xs = 0

/-- Part of x.remainder: **the Maxwell coefficient of `D²𝓡_m(0)` is zero** (04:37-38) for the remainder
of order `q` of a perturbative flow: the scalar kernel (Core `scalarPart`) of the sums of the termwise
second derivatives at `A = 0` has the Maxwell coefficient `0` (M1 `Kern.HasMaxwell`, as
`WeaklyLocal.HasMaxwell`). -/
def Maxwell (N : ℕ) (ε : ℝ) (K : Construction N ε) : Prop :=
  ∀ (q : ℕ) (Fd : PertFlow K q) (F : Flow K) (m : ℕ) (hm : F.Def m),
    (scalarPart fun e e' X Y => ∑' i, dirDeriv (F.remTerm m hm q (Fd.W m) i) 0 ![e, e'] ![X, Y]).HasMaxwell 0

/-- Part of x.remainder: **(e.everyfield) for the terms of `S̄_m`** (04:44): there are `c, C > 0` such that
for every flow, level and scale `0 ≤ s ≤ 2β_m^{-1/2}` the terms of `S̄_m(exp(sA))` (`Flow.sbarTerm`;
the paper's case is `s = β_m^{-1/2}`, the others are the rescaled fields of (e.comparison) and
(e.onestep), `β_{m+1} ≤ β_m`) satisfy (e.everyfield) with the coefficient `β_m`. -/
def EveryFieldSbar (N : ℕ) (ε : ℝ) (K : Construction N ε) : Prop :=
  ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ (F : Flow K) (m : ℕ) (hm : F.Def m) (s : ℝ), 0 ≤ s →
    s ≤ 2 * F.βs m ^ (-(1 : ℝ) / 2) → EveryFieldFam c C (F.βs m) (F.sbarTerm m hm s)

/-- Part of x.remainder: **(e.everyfield) for local actions** (04:44): for all `q`, `c'`, `C_j'` there are
`c, C > 0` such that for every `β ≥ 3`, `0 ≤ h ≤ q` and local action `W` with the bounds `c'`, `C_j'` of
part (i) of d.admissible, the terms `β^{1-h} a_X(θ_x exp(β^{-1/2}A))` satisfy (e.everyfield) with `β`. -/
def EveryFieldLocal (N : ℕ) (ε : ℝ) (_K : Construction N ε) : Prop :=
  ∀ (q : ℕ) (c' : ℝ) (Cj' : ℕ → ℝ), ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ β : ℝ, 3 ≤ β → ∀ h : ℕ, h ≤ q →
    ∀ W : LocalAction N c' Cj', EveryFieldFam c C β
      (fun (t : Pt ℤ × Finset (Link ℤ)) (A : Field ℤ (Lie N)) =>
        β ^ ((1 : ℝ) - h) * W.a t.2 (translate t.1 (expField (β ^ (-(1 : ℝ) / 2) • A))))

/-- Part of x.remainder: **(e.everyfield) for `𝓡_m`** (04:39-44, "Hence it holds for a sum or difference
of at most $q+2$ such functions, in particular for~$\mathcal R_m$"): for all `q ≥ 0`, `c'`, `C_j'` there
are `c, C > 0` such that for every flow, level and actions `W_0, …, W_q` with the bounds `c'`, `C_j'`,
the terms of `S̄_m - Σ_h β_m^{1-h}W_h` (`Flow.remTerm`) satisfy (e.everyfield) with `β_m`. -/
def EveryFieldRem (N : ℕ) (ε : ℝ) (K : Construction N ε) : Prop :=
  ∀ (q : ℕ) (c' : ℝ) (Cj' : ℕ → ℝ), ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ (F : Flow K) (m : ℕ) (hm : F.Def m)
    (W : Fin (q + 1) → LocalAction N c' Cj'), EveryFieldFam c C (F.βs m) (F.remTerm m hm q W)

/-- Part of x.remainder: **the remainder on a torus** (09:23-25, "A field on the
torus is regarded as a periodic field on~$\Z^4$, and a derivative of~$\mathcal R$ with respect to given links of
the torus is the sum of the derivatives with respect to the links of~$\Z^4$ above them, the link above the first
one being fixed. So the sums in~(e.norm) on the torus are at most those on~$\Z^4$"): for every order `q ≥ 0`,
all actions and every level, the function `𝓡` of the torus (S9 `remainderR`) has six continuous derivatives
along the slices, and its derivative of order `j' + 1 ≤ 6` at given links of the torus is the sum, over the
links of `ℤ⁴` above the links `2, …, j'+1`, of the derivatives of the terms of `𝓡` on `ℤ⁴` (`Flow.remTerm`) at
the periodic field, the lift `e` of the first link being fixed; both sums converge absolutely. Read by
l.gaussaverage (torus part), l.byparts, l.polynomials and l.onevent, which bound the torus derivatives through
the bounds on `ℤ⁴` (`OneStepDataWith`, `EveryFieldRem`). -/
def Periodisation (N : ℕ) (ε : ℝ) (K : Construction N ε) : Prop :=
  ∀ (q : ℕ) (c : ℝ) (Cj : ℕ → ℝ) (F : Flow K) (m : ℕ) (hm : F.Def m)
    (W : Fin (q + 1) → LocalAction N c Cj) (A : Field (Torus (F.side m)) (Lie N)),
    SmoothSlices 6 (remainderR F m hm W) ∧
    ∀ j' : ℕ, j' < 6 → ∀ (e : Link ℤ) (es : Fin j' → Link (Torus (F.side m)))
      (Xs : Fin (j' + 1) → Lie N),
      let d := fun fs : (i : Fin j') → {f : Link ℤ // projLink (F.side m) f = es i} =>
        ∑' t, dirDeriv (F.remTerm m hm q W t) (periodic (F.side m) A)
          (Fin.cons e (fun i => (fs i).1)) Xs
      (∀ fs : (i : Fin j') → {f : Link ℤ // projLink (F.side m) f = es i},
        Summable fun t => |dirDeriv (F.remTerm m hm q W t) (periodic (F.side m) A)
          (Fin.cons e (fun i => (fs i).1)) Xs|) ∧
      (Summable fun fs => |d fs|) ∧
      dirDeriv (remainderR F m hm W) A (Fin.cons (projLink (F.side m) e) es) Xs = ∑' fs, d fs

/-- **x.remainder** (04:32-54). Clause map:
* 04:32-35 (e.remainder), the remainder of order `q` → `Flow.remTerm` (with any actions, the
  remainder of (e.data), 09:13-16).
* 04:36, "It is invariant under gauge transformations of~$U$ and under the symmetries of~$\Z^4$" (and
  10:48, "gauge invariant functions of finitely many links of~$U$ with six continuous derivatives") →
  `Terms`.
* 04:36, "and $\mathcal R_0=0$" → `Zero` (orders `≥ 1`, the derivatives being all that is used, 03:12; with
  the absolute convergence of the sums).
* 04:37, "Its first derivative at $A=0$ vanishes" → `FirstDeriv` (term by term, which is the proof).
* 04:37-38, "The Maxwell coefficient of its second derivative at $A=0$ is zero" → `Maxwell`.
* 04:39-42 (e.everyfield), "with constants which depend only on $N$ and~$q$" → `EveryFieldRem`; 04:44,
  "The bound holds for the terms of $\bar S_m(\exp(\beta_m^{-1/2}A))$, and for those of
  $\beta_m^{1-h}W(\exp(\beta_m^{-1/2}A))$ whenever $0\le h\le q$ and $W$ is a local action with the bounds
  of part~(i)" → `EveryFieldSbar`, `EveryFieldLocal`.
Differences, with reasons: the perturbative flow enters `Zero` and `Maxwell` as any `Fd : PertFlow K q`,
whose actions have the bounds `Fd.c`, `Fd.Cj`; for (e.everyfield) the actions are arbitrary,
so the constants depend on their bounds `c'`, `C_j'` and on `q` (and on the construction).
`EveryFieldSbar` allows the scales `s ≤ 2β_m^{-1/2}` for the users at scale `ℓ_{m+1}` (same proof).
"Depend on a link" is read from the term (`DependsOnLink`). The torus versions of these bounds (Section 9)
follow from them by `Periodisation` (09:23-25), the running-text claim of Section 9 that its four users read
in this form. -/
def Stmt (N : ℕ) (ε : ℝ) (K : Construction N ε) : Prop :=
  Terms N ε K ∧ FirstDeriv N ε K ∧ Zero N ε K ∧ Maxwell N ε K ∧ EveryFieldSbar N ε K ∧
    EveryFieldLocal N ε K ∧ EveryFieldRem N ε K ∧ Periodisation N ε K

end Remainder

/-! ## p.contraction -/

namespace ContractionStep

/-- **p.contraction** (Proposition Contraction, 04:213-216; proof 10:46-56). Clause map:
* "Suppose that the remainders are of order $u$ for some $\nf12\le u\le q+\nf12$" → `1/2 ≤ u ≤ q + 1/2`
  and `RemaindersOfOrder K q Fd.W u` (Definition d.order) for a perturbative flow
  `Fd : PertFlow K q` (its actions `Fd.W`, numbers `Fd.a`);
* "and that the functions (e.onestep) are of order $u+\nf12$" → `OnestepOfOrder K q Fd.a Fd.W (u + 1/2)`
  (`Common`, the conclusion of p.onestep);
* "Then the remainders are of order $u+\nf12$" → `RemaindersOfOrder K q Fd.W (u + 1/2)`;
* "and for every $\eps>0$ one has $|\lambda_m|\le C(N,q,\eps)\beta_m^{-u-\nf12+\eps}$ whenever
  $U_{m+1}$ is defined" → the second conjunct, `λ_m` being `Flow.lambdaSeq q Fd.a m`.
Differences: the constants may depend on the flow `Fd` (its bounds and rates) and on the construction, as
for every user of p.perturbative. -/
def Stmt (N : ℕ) (ε : ℝ) (K : Construction N ε) : Prop :=
  ∀ (q : ℕ) (Fd : PertFlow K q) (u : ℝ), 1 / 2 ≤ u → u ≤ q + 1 / 2 →
    RemaindersOfOrder K q Fd.W u → OnestepOfOrder K q Fd.a Fd.W (u + 1 / 2) →
      RemaindersOfOrder K q Fd.W (u + 1 / 2) ∧
        ∀ ε₁ : ℝ, 0 < ε₁ → ∃ C : ℝ, ∀ (F : Flow K) (m : ℕ), F.Def (m + 1) →
          |F.lambdaSeq q Fd.a m| ≤ C * F.βs m ^ (-(u + 1 / 2) + ε₁)

end ContractionStep

/-! ## t.contraction -/

namespace Contraction

/-- **t.contraction** (Theorem Contraction, 10:25-40). Clause map:
* "Let $u\ge0$ and $M\ge1$, and let $\beta_0,\ldots,\beta_M\ge3$ satisfy (e.rough) for $0\le m<M$. For
  $0\le m\le M$ let $\mathcal R_m$ be a weakly local action with parameter~$\beta_m$, with constants in
  (e.decay) which do not depend on~$m$, and let $\lambda_0,\ldots,\lambda_{M-1}$ be real numbers" and
  (i)-(iii) → `ContractionHyp K u cdec Cdec C2 C3 M βs R lam` (`WeaklyLocal`, `HasDecay`,
  `HasMaxwell`, `normD`, `onestepNorm`); in (iii) "the norm of the function (e.onestep)" reads the
  expectations `E[D^l𝓡_m(J_mB+Z_m)]` and the rows of `K_{m+1}`, whose domain at the fields of the norm is
  the field `onestep_dom` (04:185);
* "Then for all $D\ge1$ and $\eps>0$ there is a constant~$C'$ such that
  $\|\mathcal R_m\|_D\le C'\beta_m^{-u-\nf12+\eps}$ ($0\le m\le M$), $|\lambda_m|\le C'\beta_m^{-u-\nf12+\eps}$
  ($0\le m<M$)" → the conclusion;
* "The constant~$C'$ depends only on $N$, $u$, $D$, $\eps$ and the constants in the hypotheses. In
  particular it does not depend on $M$, on~$m$ and on the numbers~$\beta_m$" → `∃ C'` after `u`, `cdec`,
  `Cdec`, the functions `C2`, `C3`, `D`, `ε₁` and before `M`, `βs`, `R`, `lam`.
Differences: `C'` may also depend on the construction (`b`, the kernels `K_m`, `J_m`, `Γ_m` of M1). The
domain field `onestep_dom` follows from (e.decay) and M1 Uniform, KmStrip and Covariance (for the
flow's remainders p.contraction has it from `OnestepSummable` in `OnestepOfOrder` and M1 Covariance).
Notes for the proof: the Gaussian field `Z_m` of Step 1 (10:362-366) is realised by M1 Covariance (with
`j = 1`), its variances bounded by M1 Uniform (edges of the node table). In Step 2 (10:375) "By
Lemma l.scaling(ii) the form `J_m^*F_m` satisfies the assumptions as well": l.scaling (ii) under `‖F‖_(4)`
(`ScalingAll.PartII4`, 06:461) gives the symbol bound, the Maxwell claim and the inherited
properties (symmetry, invariances, vanishing on gradients, `‖J^*F‖_(4) < ∞`); these also come from
`ScalingAll.PartII` with the rate `ν = c(log β_m)^{-2}` of 10:352, which depends on `m` and is harmless
there. -/
def Stmt (N : ℕ) (ε : ℝ) (K : Construction N ε) : Prop :=
  ∀ (u cdec Cdec : ℝ) (C2 C3 : ℝ → ℝ → ℝ) (D : ℝ), 1 ≤ D → ∀ ε₁ : ℝ, 0 < ε₁ → ∃ C' : ℝ,
    ∀ (M : ℕ) (βs : ℕ → ℝ) (R : (m : ℕ) → WeaklyLocal N (βs m)) (lam : ℕ → ℝ),
      ContractionHyp K u cdec Cdec C2 C3 M βs R lam →
        (∀ m ≤ M, (R m).normD D ≤ ENNReal.ofReal (C' * βs m ^ (-(u + 1 / 2) + ε₁))) ∧
          ∀ m < M, |lam m| ≤ C' * βs m ^ (-(u + 1 / 2) + ε₁)

end Contraction

/-! ## l.localisation -/

namespace Localisation

/-- Part (i), first claim: `‖D^l𝓡_m(A)‖_{e,D} ≤ Cβ_m^C` for every field (10:85), together with the same
bound for the termwise row sum (the proof, 10:94-97). -/
def Bound (N : ℕ) (ε : ℝ) (K : Construction N ε) : Prop :=
  ∀ (u cdec Cdec : ℝ) (C2 C3 : ℝ → ℝ → ℝ) (D : ℝ), 1 ≤ D → ∃ C : ℝ,
    ∀ (Dt : ContractionData K u cdec Cdec C2 C3), ∀ m ≤ Dt.M, ∀ l' : ℕ, l' < 3 →
      ∀ (A : Field ℤ (Lie N)) (e : Link ℤ),
        wlRowNorm (Dt.R m) l' A e D ≤ ENNReal.ofReal (C * Dt.βs m ^ C) ∧
          termRowSum (Dt.R m) Set.univ l' A e D ≤ ENNReal.ofReal (C * Dt.βs m ^ C)

/-- Part (i), second claim: the part of the sum from the terms whose support is not contained in
`Y_m(e)` is of every order (10:85), taken term by term. -/
def Far (N : ℕ) (ε : ℝ) (K : Construction N ε) : Prop :=
  ∀ (u cdec Cdec : ℝ) (C2 C3 : ℝ → ℝ → ℝ) (D : ℝ), 1 ≤ D → ∀ w : ℝ, 0 ≤ w → ∃ C : ℝ,
    ∀ (Dt : ContractionData K u cdec Cdec C2 C3), ∀ m ≤ Dt.M, ∀ l' : ℕ, l' < 3 →
      ∀ (A : Field ℤ (Lie N)) (e : Link ℤ),
        termRowSum (Dt.R m) (farTerms (Dt.βs m) e) l' A e D ≤ ENNReal.ofReal (C * Dt.βs m ^ (-w))

/-- Part (i), third claim: `‖D^l𝓡_m(A) - D^l𝓡_m(A')‖_{e,D}` is of every order if `A = A'` on `Y_m(e)`
(10:85). -/
def Local (N : ℕ) (ε : ℝ) (K : Construction N ε) : Prop :=
  ∀ (u cdec Cdec : ℝ) (C2 C3 : ℝ → ℝ → ℝ) (D : ℝ), 1 ≤ D → ∀ w : ℝ, 0 ≤ w → ∃ C : ℝ,
    ∀ (Dt : ContractionData K u cdec Cdec C2 C3), ∀ m ≤ Dt.M, ∀ l' : ℕ, l' < 3 →
      ∀ (A A' : Field ℤ (Lie N)) (e : Link ℤ), (∀ f ∈ nearLinks (Dt.βs m) e, A f = A' f) →
        coefRowNorm (l' := l') (fun es Xs => (Dt.R m).deriv A es Xs - (Dt.R m).deriv A' es Xs) e D ≤
          ENNReal.ofReal (C * Dt.βs m ^ (-w))

/-- Part (ii) (10:87): if for every `D' ≥ 1` the supremum of `‖D^l𝓡_m(A)‖_{e,D'}` over `e` and
`|A| ≤ (log β_m)^{D'}` is of order `w` — with the constants `Cw D' ε'` — then for every `D ≥ 1` the
supremum over `e` and `|A|_{e,D} ≤ (log β_m)^D` is of order `w`, the constant depending on `Cw`. The
hypothesis is taken at the level `m` alone (the proof is level by level), and `w` is any real (the
paper's `w ≥ 0` is not used by the proof); both make the part stronger. -/
def Weighted (N : ℕ) (ε : ℝ) (K : Construction N ε) : Prop :=
  ∀ (u cdec Cdec : ℝ) (C2 C3 : ℝ → ℝ → ℝ) (l' : ℕ), l' < 3 → ∀ w : ℝ,
    ∀ (Cw : ℝ → ℝ → ℝ) (D : ℝ), 1 ≤ D → ∀ ε₁ : ℝ, 0 < ε₁ → ∃ C : ℝ,
      ∀ (Dt : ContractionData K u cdec Cdec C2 C3), ∀ m ≤ Dt.M,
        (∀ D' : ℝ, 1 ≤ D' → ∀ ε' : ℝ, 0 < ε' → ∀ (e : Link ℤ) (A : Field ℤ (Lie N)),
          (∀ f, ‖A f‖ ≤ Real.log (Dt.βs m) ^ D') →
            wlRowNorm (Dt.R m) l' A e D' ≤ ENNReal.ofReal (Cw D' ε' * Dt.βs m ^ (-w + ε'))) →
        ∀ (e : Link ℤ) (A : Field ℤ (Lie N)),
          weightedSup A e D ≤ ENNReal.ofReal (Real.log (Dt.βs m) ^ D) →
            wlRowNorm (Dt.R m) l' A e D ≤ ENNReal.ofReal (C * Dt.βs m ^ (-w + ε₁))

/-- Part (ii), last sentence (10:87, "By hypothesis this holds with $w=u$"): at the fields with
`|A|_{e,D} ≤ (log β_m)^D` the row norms of the derivatives of orders `1, 2, 3` are of order `u`. -/
def WeightedU (N : ℕ) (ε : ℝ) (K : Construction N ε) : Prop :=
  ∀ (u cdec Cdec : ℝ) (C2 C3 : ℝ → ℝ → ℝ) (D : ℝ), 1 ≤ D → ∀ ε₁ : ℝ, 0 < ε₁ → ∃ C : ℝ,
    ∀ (Dt : ContractionData K u cdec Cdec C2 C3), ∀ m ≤ Dt.M, ∀ l' : ℕ, l' < 3 →
      ∀ (e : Link ℤ) (A : Field ℤ (Lie N)),
        weightedSup A e D ≤ ENNReal.ofReal (Real.log (Dt.βs m) ^ D) →
          wlRowNorm (Dt.R m) l' A e D ≤ ENNReal.ofReal (C * Dt.βs m ^ (-u + ε₁))

/-- Part (iii), first claim (10:89-90): for `|A|_{e,D} ≤ (log β_m)^D` and a centred Gaussian field `Z`
whose components have variance at most `(log β_m)^{2D}` (M1 `IsCentredGaussianField` with the covariance
`Γ` of the components `(f, a)`), the probability that `|A + Z|_{e,D+2} > (log β_m)^{D+2}` is of every
order. -/
def Tail (N : ℕ) (ε : ℝ) (K : Construction N ε) : Prop :=
  ∀ (u cdec Cdec : ℝ) (C2 C3 : ℝ → ℝ → ℝ) (D : ℝ), 1 ≤ D → ∀ w : ℝ, 0 ≤ w → ∃ C : ℝ,
    ∀ (Dt : ContractionData K u cdec Cdec C2 C3), ∀ m ≤ Dt.M, ∀ (e : Link ℤ) (A : Field ℤ (Lie N)),
      weightedSup A e D ≤ ENNReal.ofReal (Real.log (Dt.βs m) ^ D) →
      ∀ (Ω₀ : Type) [MeasurableSpace Ω₀] (P : Measure Ω₀) (Z : Ω₀ → Field ℤ (Lie N))
        (Γ : Link ℤ × LieIdx N → Link ℤ × LieIdx N → ℝ), IsProbabilityMeasure P →
        IsCentredGaussianField P Z Γ → (∀ f a, Γ (f, a) (f, a) ≤ Real.log (Dt.βs m) ^ (2 * D)) →
          P {ω | ENNReal.ofReal (Real.log (Dt.βs m) ^ (D + 2)) < weightedSup (A + Z ω) e (D + 2)} ≤
            ENNReal.ofReal (C * Dt.βs m ^ (-w))

/-- Part (iii), second claim (10:90): under the same conditions `E[‖D^l𝓡_m(A+Z)‖²_{e,D}]` is of order
`2u`; the integrand is a.e. measurable, so that the lower integral is the expectation. -/
def Moment (N : ℕ) (ε : ℝ) (K : Construction N ε) : Prop :=
  ∀ (u cdec Cdec : ℝ) (C2 C3 : ℝ → ℝ → ℝ) (D : ℝ), 1 ≤ D → ∀ ε₁ : ℝ, 0 < ε₁ → ∃ C : ℝ,
    ∀ (Dt : ContractionData K u cdec Cdec C2 C3), ∀ m ≤ Dt.M, ∀ l' : ℕ, l' < 3 →
      ∀ (e : Link ℤ) (A : Field ℤ (Lie N)),
      weightedSup A e D ≤ ENNReal.ofReal (Real.log (Dt.βs m) ^ D) →
      ∀ (Ω₀ : Type) [MeasurableSpace Ω₀] (P : Measure Ω₀) (Z : Ω₀ → Field ℤ (Lie N))
        (Γ : Link ℤ × LieIdx N → Link ℤ × LieIdx N → ℝ), IsProbabilityMeasure P →
        IsCentredGaussianField P Z Γ → (∀ f a, Γ (f, a) (f, a) ≤ Real.log (Dt.βs m) ^ (2 * D)) →
          AEMeasurable (fun ω => wlRowNorm (Dt.R m) l' (A + Z ω) e D) P ∧
            ∫⁻ ω, wlRowNorm (Dt.R m) l' (A + Z ω) e D ^ 2 ∂P ≤
              ENNReal.ofReal (C * Dt.βs m ^ (-(2 * u) + ε₁))

/-- **l.localisation** (10:81-91), under the hypotheses of t.contraction (10:61; `ContractionData`).
Clause map: "Let $0\le m\le M$, $1\le l\le3$ and $D\ge1$, and let $e$ be a link" → `m ≤ Dt.M`,
`l = l' + 1`, `l' < 3`, `1 ≤ D`;
(i) "$\|D^l\mathcal R_m(A)\|_{e,D}\le C\beta_m^C$" → `Bound`; "The part of this sum which comes from the
terms … whose support is not contained in~$Y_m(e)$ is of every order" → `Far` (termwise sizes, a bound
for the part); "In particular … of every order if $A=A'$ on~$Y_m(e)$" → `Local`;
(ii) → `Weighted` (with the hypothesis' constants `Cw` as data) and `WeightedU`;
(iii) → `Tail`, `Moment`.
Constants: after `u`, the hypothesis constants and the exponents (`D`, `w`, `ε₁`), before the data (10:61). -/
def Stmt (N : ℕ) (ε : ℝ) (K : Construction N ε) : Prop :=
  Bound N ε K ∧ Far N ε K ∧ Local N ε K ∧ Weighted N ε K ∧ WeightedU N ε K ∧ Tail N ε K ∧
    Moment N ε K

end Localisation

/-! ## l.smoothing -/

namespace Smoothing

/-- The expectations `E[D³𝓡_m(A + Z_m)]` exist at every field and are the paper's: `GaussDerivDomain`
with `Γ_m` and the identity link (`Γ_m` positive semidefinite on the finite
sets of links, the derivatives of the terms integrable, the double sum of `WeaklyLocal.gaussDeriv`
absolutely convergent). With the identity link (M1 `Kern.idK`) `gaussDeriv` is `Σ_t E[D³𝔯_t(A + Z_m)]`
(04:185). -/
def Defined (N : ℕ) (ε : ℝ) (K : Construction N ε) : Prop :=
  ∀ (u cdec Cdec : ℝ) (C2 C3 : ℝ → ℝ → ℝ) (Dt : ContractionData K u cdec Cdec C2 C3), ∀ m < Dt.M,
    ∀ (A : Field ℤ (Lie N)) (es : Fin 3 → Link ℤ) (Xs : Fin 3 → Lie N),
      GaussDerivDomain (Dt.R m) (Gseq K.params m) Kern.idK A es Xs

/-- (e.smoothing) (10:107-109): for fields with `A = A'` on the tree `𝒯` (M1 `inTree`),
`‖E[D³𝓡_m(A+Z_m)] - E[D³𝓡_m(A'+Z_m)]‖_{e,D} ≤ Cβ_m^C max_{f∈Y_m(e)}|A_f - A'_f| + C(w)β_m^{-w}`. -/
def Lipschitz (N : ℕ) (ε : ℝ) (K : Construction N ε) : Prop :=
  ∀ (u cdec Cdec : ℝ) (C2 C3 : ℝ → ℝ → ℝ) (D : ℝ), 1 ≤ D → ∃ C : ℝ, ∀ w : ℝ, 0 ≤ w → ∃ Cw : ℝ,
    ∀ (Dt : ContractionData K u cdec Cdec C2 C3), ∀ m < Dt.M, ∀ (e : Link ℤ) (A A' : Field ℤ (Lie N)),
      (∀ f, inTree K.b f → A f = A' f) →
        coefRowNorm (l' := 2) (fun es Xs =>
            (Dt.R m).gaussDeriv (Gseq K.params m) Kern.idK A es Xs -
              (Dt.R m).gaussDeriv (Gseq K.params m) Kern.idK A' es Xs) e D ≤
          ENNReal.ofReal (C * Dt.βs m ^ C) * fieldSup (A - A') (nearLinks (Dt.βs m) e) +
            ENNReal.ofReal (Cw * Dt.βs m ^ (-w))

/-- (e.smoothing) with the factor `C(ε)β_m^{-u+ε}` if `|A|_{e,D}, |A'|_{e,D} ≤ (log β_m)^D` (10:110). -/
def LipschitzU (N : ℕ) (ε : ℝ) (K : Construction N ε) : Prop :=
  ∀ (u cdec Cdec : ℝ) (C2 C3 : ℝ → ℝ → ℝ) (D : ℝ), 1 ≤ D → ∀ ε₁ : ℝ, 0 < ε₁ → ∃ C : ℝ,
    ∀ w : ℝ, 0 ≤ w → ∃ Cw : ℝ,
    ∀ (Dt : ContractionData K u cdec Cdec C2 C3), ∀ m < Dt.M, ∀ (e : Link ℤ) (A A' : Field ℤ (Lie N)),
      (∀ f, inTree K.b f → A f = A' f) →
      weightedSup A e D ≤ ENNReal.ofReal (Real.log (Dt.βs m) ^ D) →
      weightedSup A' e D ≤ ENNReal.ofReal (Real.log (Dt.βs m) ^ D) →
        coefRowNorm (l' := 2) (fun es Xs =>
            (Dt.R m).gaussDeriv (Gseq K.params m) Kern.idK A es Xs -
              (Dt.R m).gaussDeriv (Gseq K.params m) Kern.idK A' es Xs) e D ≤
          ENNReal.ofReal (C * Dt.βs m ^ (-u + ε₁)) * fieldSup (A - A') (nearLinks (Dt.βs m) e) +
            ENNReal.ofReal (Cw * Dt.βs m ^ (-w))

/-- **l.smoothing** (10:105-113), under the hypotheses of t.contraction. Clause map: "Let $0\le m<M$
and $D\ge1$, let $e$ be a link, and let $A$ and~$A'$ be fields with $A=A'$ on~$\mathcal T$" → `m < Dt.M`,
`1 ≤ D`, `∀ f, inTree K.b f → A f = A' f`; `E[D³𝓡_m(A+Z_m)]` → `gaussDeriv` with `Γ_m`
(`Gseq`) and `Kern.idK` (`Defined` asserts its domain, `GaussDerivDomain`); (e.smoothing) "For every $w\ge0$" →
`Lipschitz` (`∃ C`, then `∀ w ∃ C(w)`); "If $|A|_{e,D}$ and~$|A'|_{e,D}$ are at most $(\log\beta_m)^D$,
then the factor $C\beta_m^C$ can be replaced by $C(\eps)\beta_m^{-u+\eps}$, for every $\eps>0$" →
`LipschitzU`; "The constants do not depend on $e$, $A$ and~$A'$" → constants before `Dt`, `e`, `A`, `A'`. -/
def Stmt (N : ℕ) (ε : ℝ) (K : Construction N ε) : Prop :=
  Defined N ε K ∧ Lipschitz N ε K ∧ LipschitzU N ε K

end Smoothing

/-! ## l.thirdstep -/

namespace ThirdStep

/-- Part (i), first claim (10:143): for `B` of at most polynomial growth (`HasPolyGrowth`) the
expectations in `Ξ_{m+1}(B)` are the paper's (`GaussDerivDomain` with `Γ_m`, `J_m`: `Γ_m` positive
semidefinite on the finite sets of links, the rows of `J_m` against `B`, the integrability of the
derivatives of the terms at `J_mB + Z`, the double sum of `gaussDeriv`) and
`‖Ξ_{m+1}(B)‖_{e,D} ≤ Cβ_m^C` (`XiDeriv`, (e.third)). -/
def Bound (N : ℕ) (ε : ℝ) (K : Construction N ε) : Prop :=
  ∀ (u cdec Cdec : ℝ) (C2 C3 : ℝ → ℝ → ℝ) (D : ℝ), 1 ≤ D → ∃ C : ℝ,
    ∀ (Dt : ContractionData K u cdec Cdec C2 C3), ∀ m < Dt.M, ∀ (e : Link ℤ) (B : Field ℤ (Lie N)),
      HasPolyGrowth B →
        (∀ (es : Fin 3 → Link ℤ) (Xs : Fin 3 → Lie N),
          GaussDerivDomain (Dt.R m) (Gseq K.params m) (Jseq K.params m) B es Xs) ∧
        coefRowNorm (l' := 2) (XiDeriv K.params m (Dt.R m) (Dt.R (m + 1)) B) e D ≤
          ENNReal.ofReal (C * Dt.βs m ^ C)

/-- Part (i), second claim (10:143): if `|B|_{e,D} ≤ (log β_m)^D` then `‖Ξ_{m+1}(B)‖_{e,D}` is of order
`u + 1/2`. -/
def Order (N : ℕ) (ε : ℝ) (K : Construction N ε) : Prop :=
  ∀ (u cdec Cdec : ℝ) (C2 C3 : ℝ → ℝ → ℝ) (D : ℝ), 1 ≤ D → ∀ ε₁ : ℝ, 0 < ε₁ → ∃ C : ℝ,
    ∀ (Dt : ContractionData K u cdec Cdec C2 C3), ∀ m < Dt.M, ∀ (e : Link ℤ) (B : Field ℤ (Lie N)),
      weightedSup B e D ≤ ENNReal.ofReal (Real.log (Dt.βs m) ^ D) →
        coefRowNorm (l' := 2) (XiDeriv K.params m (Dt.R m) (Dt.R (m + 1)) B) e D ≤
          ENNReal.ofReal (C * Dt.βs m ^ (-(u + 1 / 2) + ε₁))

/-- Part (ii) (10:145-149): for `0 ≤ m ≤ M` and `|B|, |B'| ≤ (log β_m)^D`,
`‖D³𝓡_m(B) - D³𝓡_m(B')‖_{e,D} ≤ C(ε)β_m^{-u+ε}|B - B'| + C(ε)β_m^{-u-1/2+ε}`. -/
def Lipschitz (N : ℕ) (ε : ℝ) (K : Construction N ε) : Prop :=
  ∀ (u cdec Cdec : ℝ) (C2 C3 : ℝ → ℝ → ℝ) (D : ℝ), 1 ≤ D → ∀ ε₁ : ℝ, 0 < ε₁ → ∃ C : ℝ,
    ∀ (Dt : ContractionData K u cdec Cdec C2 C3), ∀ m ≤ Dt.M,
      ∀ (e : Link ℤ) (B B' : Field ℤ (Lie N)), (∀ f, ‖B f‖ ≤ Real.log (Dt.βs m) ^ D) →
        (∀ f, ‖B' f‖ ≤ Real.log (Dt.βs m) ^ D) →
          coefRowNorm (l' := 2) (fun es Xs => (Dt.R m).deriv B es Xs - (Dt.R m).deriv B' es Xs) e D ≤
            ENNReal.ofReal (C * Dt.βs m ^ (-u + ε₁)) * fieldSup (B - B') Set.univ +
              ENNReal.ofReal (C * Dt.βs m ^ (-(u + 1 / 2) + ε₁))

/-- **l.thirdstep** (10:141-152), under the hypotheses of t.contraction. Clause map: "Let $D\ge1$ and let
$e$ be a link"; (i) "Let $0\le m<M$. If $B$ has at most polynomial growth, then
$\|\Xi_{m+1}(B)\|_{e,D}\le C\beta_m^C$" → `Bound` (with the domain of the sums and expectations in
(e.third), `GaussDerivDomain`, the paper's definition "For such fields"); "If
$|B|_{e,D}\le(\log\beta_m)^D$, then $\|\Xi_{m+1}(B)\|_{e,D}$ is of order $u+\nf12$" → `Order`; (ii) →
`Lipschitz` (`|B - B'|` is `fieldSup (B - B') univ`). `Ξ_{m+1}` is `XiDeriv` with M1 `Jseq`, `Gseq`;
the norm is taken with `β_m` (10:143). -/
def Stmt (N : ℕ) (ε : ℝ) (K : Construction N ε) : Prop :=
  Bound N ε K ∧ Order N ε K ∧ Lipschitz N ε K

end ThirdStep

/-! ## l.gauge -/

namespace GaugeStep

/-- **l.gauge** (10:191-198), under the hypotheses of t.contraction. Clause map:
* "Let $0\le m\le M$ and $D\ge1$, and let $e$ be a link with initial point~$x$" → `m ≤ Dt.M`, `e.1`;
* "$\phi$ … with values in the Lie algebra and $|\phi(y)|\le(\log\beta_m)^D(1+|x-y|)^D$" → `φ`;
* "$A$ and~$A_2$ … with $|A|_{e,D},|A_2|_{e,D}\le(\log\beta_m)^D$" → `weightedSup`;
* "$A_1$ a field with $|A_1|\le1$ which vanishes outside~$e$" → its value `X₁` at `e`, `‖X₁‖ ≤ 1`;
* "$|D^3\mathcal R_m(A)[A_1,A_2,\nabla\phi]|$ … of order $u+\nf12$" → the first conjunct: the series
  `Σ_{e_2,e_3} D³𝓡_m(A)(e,e_2,e_3)[X₁, (A_2)_{e_2}, (∇φ)_{e_3}]` converges and its value is bounded
  (Core `grad`);
* "$\|D^3\mathcal R_m(A+\nabla\phi)-D^3\mathcal R_m(A)\|_{e,D}$ … of order $u+\nf12$" → the second.
Constants: after `D`, `ε₁` and the hypothesis constants.
Note for the proofs: the unit argument `X₁` is in the first slot. x.halving (Steps 3-4,
10:316-328) and t.contraction (Step 1) apply the lemma with permuted arguments; they need the symmetry
`R.deriv A (es ∘ σ) (Xs ∘ σ) = R.deriv A es Xs` for permutations `σ` of the three slots, which holds
term by term because the terms are `C³` (Core `IsCk 3`, Schwarz) and `WeaklyLocal.deriv` is the termwise
`tsum` of M1 `dirDeriv`. It is a lemma of the proofs, not a clause of a statement. -/
def Stmt (N : ℕ) (ε : ℝ) (K : Construction N ε) : Prop :=
  ∀ (u cdec Cdec : ℝ) (C2 C3 : ℝ → ℝ → ℝ) (D : ℝ), 1 ≤ D → ∀ ε₁ : ℝ, 0 < ε₁ → ∃ C : ℝ,
    ∀ (Dt : ContractionData K u cdec Cdec C2 C3), ∀ m ≤ Dt.M, ∀ (e : Link ℤ) (φ : Pt ℤ → Lie N),
      (∀ y, ‖φ y‖ ≤ Real.log (Dt.βs m) ^ D * (1 + (pdist e.1 y : ℝ)) ^ D) →
      ∀ A A₂ : Field ℤ (Lie N), weightedSup A e D ≤ ENNReal.ofReal (Real.log (Dt.βs m) ^ D) →
        weightedSup A₂ e D ≤ ENNReal.ofReal (Real.log (Dt.βs m) ^ D) → ∀ X₁ : Lie N, ‖X₁‖ ≤ 1 →
          (Summable (fun p : Link ℤ × Link ℤ =>
              (Dt.R m).deriv A ![e, p.1, p.2] ![X₁, A₂ p.1, grad φ p.2]) ∧
            |∑' p : Link ℤ × Link ℤ, (Dt.R m).deriv A ![e, p.1, p.2] ![X₁, A₂ p.1, grad φ p.2]| ≤
              C * Dt.βs m ^ (-(u + 1 / 2) + ε₁)) ∧
          coefRowNorm (l' := 2)
              (fun es Xs => (Dt.R m).deriv (A + grad φ) es Xs - (Dt.R m).deriv A es Xs) e D ≤
            ENNReal.ofReal (C * Dt.βs m ^ (-(u + 1 / 2) + ε₁))

end GaugeStep

/-! ## l.thirdorder -/

namespace ThirdOrder

/-- **l.thirdorder** (10:246-249), under the hypotheses of t.contraction. Clause map: "For every
$D\ge1$ the supremum of $\|D^3\mathcal R_m(A)\|_{e,D}$ over~$e$ and $|A|\le(\log\beta_m)^D$ is of order
$u+\nf12$" → for all `D ≥ 1`, `ε₁ > 0` a constant `C` with `‖D³𝓡_m(A)‖_{e,D} ≤ Cβ_m^{-u-1/2+ε₁}` for all
`m ≤ M`, links `e` and fields `|A| ≤ (log β_m)^D`. -/
def Stmt (N : ℕ) (ε : ℝ) (K : Construction N ε) : Prop :=
  ∀ (u cdec Cdec : ℝ) (C2 C3 : ℝ → ℝ → ℝ) (D : ℝ), 1 ≤ D → ∀ ε₁ : ℝ, 0 < ε₁ → ∃ C : ℝ,
    ∀ (Dt : ContractionData K u cdec Cdec C2 C3), ∀ m ≤ Dt.M, ∀ (e : Link ℤ) (A : Field ℤ (Lie N)),
      (∀ f, ‖A f‖ ≤ Real.log (Dt.βs m) ^ D) →
        wlRowNorm (Dt.R m) 2 A e D ≤ ENNReal.ofReal (C * Dt.βs m ^ (-(u + 1 / 2) + ε₁))

end ThirdOrder

/-! ## x.pullback -/

namespace Pullback

/-- **x.pullback** ((e.pullback) and the next sentence, 10:157-162). Clause map: "Let $F$ be a form of
degree $l\le3$ at scale~$\ell_m$ and let $e$ be a link at scale~$\ell_{m+1}$. Then
$\|J_m^*F\|_{e,D}\le C\sum_f|J_m(f,e)|(1+|f-be|)^D\|F\|_{f,D}$" → the first conjunct: `F` a form of degree
`l = l' + 1` (M1 `Form`, multilinear in the directions), `J_m^*F` = `formPullK (Jseq K.params m) F` of
`Common` (as l.scaling), the row norm `Form.rowNorm` (the size `coordDerivMax`, 04:61),
`|f - be|` = `pdist f.1 (b·e.1)` (Core `coarseZ`), `D ≥ 0` (the domain of (e.rownorm));
"By (e.uniform) the right side is at most $C\sup_f\|F\|_{f,D}$" → the second; the series of the
coefficients of `J_m^*F` (10:159, "the coefficients of $J_m^*F$ are sums of
$F(f_1,\ldots,f_l)\prod_sJ_m(f_s,e_s)$") converge absolutely in the norm of multilinear maps when the right
side is finite → the third, so that `formPullK` is the paper's pullback in every direction there.
The coefficients are a bundled form, not an arbitrary function of the
directions, whose basis values would not control the other directions (A's probe `offBasis`).
Differences: the bound does not involve `𝓡_m`, so the node needs only M1 Uniform; `C > 0` (harmless). The
users bundle `E[D^l𝓡_m(…)]` and `D²𝓡_m(0)` as forms (multilinear by the `C³` terms) before applying it. -/
def Stmt (N : ℕ) (ε : ℝ) (K : Construction N ε) : Prop :=
  ∀ D : ℝ, 0 ≤ D → ∀ l' : ℕ, l' < 3 → ∃ C : ℝ, 0 < C ∧
    ∀ (m : ℕ) (F : Form N (l' + 1)) (e : Link ℤ),
    ((formPullK (Jseq K.params m) F).rowNorm e D ≤
      ENNReal.ofReal C * ∑' f : Link ℤ,
        ENNReal.ofReal (|Jseq K.params m f e| * (1 + (pdist f.1 (coarseZ K.b e.1) : ℝ)) ^ D) *
          F.rowNorm f D) ∧
    ((formPullK (Jseq K.params m) F).rowNorm e D ≤
      ENNReal.ofReal C * ⨆ f : Link ℤ, F.rowNorm f D) ∧
    ((∑' f : Link ℤ,
        ENNReal.ofReal (|Jseq K.params m f e| * (1 + (pdist f.1 (coarseZ K.b e.1) : ℝ)) ^ D) *
          F.rowNorm f D) ≠ ⊤ →
      ∀ es : Fin l' → Link ℤ, Summable fun fs : Fin (l' + 1) → Link ℤ =>
        ‖(∏ s, Jseq K.params m (fs s) ((Fin.cons e es : Fin (l' + 1) → Link ℤ) s)) • F fs‖)

end Pullback

/-! ## x.orbit -/

namespace Orbit

/-- The identity (e.orbit) for every term (10:222-224): if a family of fields `Ã(s)`, `Ã(0) = A`, has
the exponentials `exp(tÃ(s))`, `t = β^{-1/2}`, equal to the images of `exp(tA)` under the gauge
transformations `y ↦ exp(-stφ(y))` for `s` near `0` (the field `Ψ_s(A)` of 10:206), and is
differentiable at `0` link by link with derivative `V` (`V(A)`, 10:209), then every term satisfies
`D𝔯(A)[V] = 0`: the derivative of `τ ↦ 𝔯(A + τV)` at `0` exists and is `0`. For `β ≥ 3`, the paper's
domain of weakly local actions (10:11). -/
def Identity (N : ℕ) : Prop :=
  ∀ (β : ℝ), 3 ≤ β → ∀ (R : WeaklyLocal N β) (t : Pt ℤ × Finset (Link ℤ)) (φ : Pt ℤ → Lie N)
    (A V : Field ℤ (Lie N)) (Ã : ℝ → Field ℤ (Lie N)), Ã 0 = A →
    (∀ᶠ s in 𝓝 (0 : ℝ), expField (β ^ (-(1 : ℝ) / 2) • Ã s) =
      gaugeAct (fun y => expSU ((-(s * β ^ (-(1 : ℝ) / 2))) • φ y)) (expField (β ^ (-(1 : ℝ) / 2) • A))) →
    (∀ e, HasDerivAt (fun s => Ã s e) (V e) 0) →
      HasDerivAt (fun τ : ℝ => R.term t (A + τ • V)) 0 0

/-- The consequence at `A = 0` (10:226, 10:373): if the first derivative of `𝓡` at
`0` vanishes, then `D²𝓡(0)[A_1, ∇φ] = 0` for every link `e`, direction `X` and finitely supported `φ`
(M1 `gradFin`), and the scalar kernel of `D²𝓡(0)` (`kernel0`) vanishes on gradients (M1
`Kern.VanishesOnGrad`, the assumption of l.quadratic). For `β ≥ 3` (10:11). -/
def AtZero (N : ℕ) : Prop :=
  ∀ (β : ℝ), 3 ≤ β → ∀ (R : WeaklyLocal N β), (∀ (e : Link ℤ) (X : Lie N), R.deriv 0 ![e] ![X] = 0) →
    (∀ (e : Link ℤ) (X : Lie N) (φ : Pt ℤ →₀ Lie N),
      ∑' e' : Link ℤ, R.deriv 0 ![e, e'] ![X, gradFin φ e'] = 0) ∧
    R.kernel0.VanishesOnGrad

/-- **x.orbit** ((e.orbit), 10:222-226, in the proof of l.gauge; used at `A = 0` in t.contraction,
10:373). Clause map: "The field $\exp(t\Psi_s(A))$ is the image of $\exp(tA)$ under the gauge
transformation $y\mapsto\exp(-st\phi(y))$. So every term~$\mathfrak r$ … satisfies
$\mathfrak r(\Psi_s(A))=\mathfrak r(A)$. The derivative in~$s$ at $s=0$ gives $D\mathfrak r(A)[V(A)]=0$" →
`Identity` (`Ψ_s(A)` characterised by its exponential, Core `gaugeAct`, `expSU`; no logarithm is chosen);
"For $A=0$ we have $V(0)=\nabla\phi$ … Since the first derivative of~$\mathcal R_m$ vanishes at $A=0$, this
gives $F_m(A_1,\nabla\phi)=0$" (10:373) → `AtZero`.
Domain: the parameter `β ≥ 3` of a weakly local action (10:11; for
`β = 0` the chart `exp(β^{-1/2}A)` is constant by Mathlib's `0^{-1/2} = 0`, and every derivative is a
default value) and the standing `N ≥ 2` (`AtZero` reads `scalarPart`, a division by the dimension of the
Lie algebra); the users have both (`Construction.two_le_N`, `ContractionHyp.three_le`).
Differences: stated for every weakly local action (the identity uses only gauge invariance and smoothness
of the terms). -/
def Stmt (N : ℕ) : Prop := 2 ≤ N → Identity N ∧ AtZero N

end Orbit

/-! ## x.thirdgauge -/

namespace ThirdGauge

/-- (e.growth) (10:272-276): there is `D₀` depending on `D` such that for every `D' ≥ D₀` the probability
that `|X_k|_{f,D'} > (log β_k)^{D'}` is of every order, for all `m' ≤ k ≤ m` and links `f`; here
`|B| ≤ (log β_m)^D`, `j` is the least integer with `ℓ_j ≥ (log β_m)^100`, `m' = max(m - j, 0)`, and
`(P, Z)` realises independent `Z_{m'}, …, Z_{m-1}` (`IsLevelFamily`, `telescopeField`). -/
def Growth (N : ℕ) (ε : ℝ) (K : Construction N ε) : Prop :=
  ∀ (u cdec Cdec : ℝ) (C2 C3 : ℝ → ℝ → ℝ) (D : ℝ), 1 ≤ D → ∃ D₀ : ℝ, ∀ D' : ℝ, D₀ ≤ D' →
    ∀ w : ℝ, 0 ≤ w → ∃ C : ℝ,
    ∀ (Dt : ContractionData K u cdec Cdec C2 C3), ∀ m ≤ Dt.M, ∀ j : ℕ, IsHalvingDepth K.b (Dt.βs m) j →
      ∀ m' : ℕ, m' = m - j → ∀ B : Field ℤ (Lie N), (∀ f, ‖B f‖ ≤ Real.log (Dt.βs m) ^ D) →
      ∀ (Ω₀ : Type) [MeasurableSpace Ω₀] (P : Measure Ω₀) (Z : ℕ → Ω₀ → Field ℤ (Lie N)),
        IsLevelFamily K.params m' (m - m') P Z → ∀ k ≤ m - m', ∀ f : Link ℤ,
          P {ω | ENNReal.ofReal (Real.log (Dt.βs (m' + k)) ^ D') <
              weightedSup (telescopeField K.params m' (m - m') B Z k ω) f D'} ≤
            ENNReal.ofReal (C * Dt.βs m ^ (-w))

/-- The fields `X_k` are the paper's and have at most polynomial growth almost surely (10:269-278,
"$X_k\coloneqq J_{k,m-k}B+Z_{k,m-k}$ … By the Borel--Cantelli lemma $X_k$ has at most polynomial growth
almost surely"): for the data of `Growth`, the rows of `J_{m'+k,n-k}` are
absolutely summable against `B` (`n = m - m'`), almost surely the rows of `J_{m'+k,i}` are absolutely
summable against `Z_{m'+k+i}` for `i < n - k` (so that the sums in `telescopeField` are not `tsum`
defaults), and almost surely every `X_{m'+k}`, `k ≤ n`, has at most polynomial growth (
`HasPolyGrowth`, the domain of l.thirdstep (i), which Step 1 applies to `Ξ_k(X_k)`). -/
def Domain (N : ℕ) (ε : ℝ) (K : Construction N ε) : Prop :=
  ∀ (u cdec Cdec : ℝ) (C2 C3 : ℝ → ℝ → ℝ) (D : ℝ), 1 ≤ D →
    ∀ (Dt : ContractionData K u cdec Cdec C2 C3), ∀ m ≤ Dt.M, ∀ j : ℕ, IsHalvingDepth K.b (Dt.βs m) j →
      ∀ m' : ℕ, m' = m - j → ∀ B : Field ℤ (Lie N), (∀ f, ‖B f‖ ≤ Real.log (Dt.βs m) ^ D) →
      ∀ (Ω₀ : Type) [MeasurableSpace Ω₀] (P : Measure Ω₀) (Z : ℕ → Ω₀ → Field ℤ (Lie N)),
        IsLevelFamily K.params m' (m - m') P Z →
          (∀ k ≤ m - m', ∀ f : Link ℤ,
            Summable fun g => ‖Jmulti K.params (m' + k) (m - m' - k) f g • B g‖) ∧
          (∀ᵐ ω ∂P, ∀ k ≤ m - m', ∀ i < m - m' - k, ∀ f : Link ℤ,
            Summable fun g => |Jmulti K.params (m' + k) i f g| * ‖Z (k + i) ω g‖) ∧
          ∀ᵐ ω ∂P, ∀ k ≤ m - m', HasPolyGrowth (telescopeField K.params m' (m - m') B Z k ω)

/-- (e.telescope) (10:278-287): with unit fields `B_s` (value `X_s`, `|X_s| ≤ 1`, at `e_s`) and
`A_s = J_{m',m-m'}B_s`, the series `D³𝓡_{m'}(X_{m'})[A_1,A_2,A_3]` converges almost surely, is
integrable, and `|D³𝓡_m(B)[B_1,B_2,B_3] - E[D³𝓡_{m'}(X_{m'})[A_1,A_2,A_3]]|` is of order `u + 1/2`. -/
def Telescope (N : ℕ) (ε : ℝ) (K : Construction N ε) : Prop :=
  ∀ (u cdec Cdec : ℝ) (C2 C3 : ℝ → ℝ → ℝ) (D : ℝ), 1 ≤ D → ∀ ε₁ : ℝ, 0 < ε₁ → ∃ C : ℝ,
    ∀ (Dt : ContractionData K u cdec Cdec C2 C3), ∀ m ≤ Dt.M, ∀ j : ℕ, IsHalvingDepth K.b (Dt.βs m) j →
      ∀ m' : ℕ, m' = m - j → ∀ B : Field ℤ (Lie N), (∀ f, ‖B f‖ ≤ Real.log (Dt.βs m) ^ D) →
      ∀ (es : Fin 3 → Link ℤ) (Xs : Fin 3 → Lie N), (∀ s, ‖Xs s‖ ≤ 1) →
      ∀ (Ω₀ : Type) [MeasurableSpace Ω₀] (P : Measure Ω₀) (Z : ℕ → Ω₀ → Field ℤ (Lie N)),
        IsLevelFamily K.params m' (m - m') P Z →
          (∀ᵐ ω ∂P, Summable fun fs : Fin 3 → Link ℤ =>
            (Dt.R m').deriv (telescopeField K.params m' (m - m') B Z 0 ω) fs
              fun s => slotFields K.params m' (m - m') es Xs s (fs s)) ∧
          Integrable (fun ω => pairing3 (Dt.R m') (telescopeField K.params m' (m - m') B Z 0 ω)
            (slotFields K.params m' (m - m') es Xs)) P ∧
          |(Dt.R m).deriv B es Xs -
              ∫ ω, pairing3 (Dt.R m') (telescopeField K.params m' (m - m') B Z 0 ω)
                (slotFields K.params m' (m - m') es Xs) ∂P| ≤
            C * Dt.βs m ^ (-(u + 1 / 2) + ε₁)

/-- (e.reset) (10:291-295, proof 10:296-306): if `j ≤ m`, `D ≥ 3` and `B` vanishes outside `Y_m(e_1)`, then
for every link `f`, `E[‖D³𝓡_{m-j}(X_{m-j})‖_{f,0}] ≤ ‖D³𝓡_{m-j}‖_* + (a quantity of order u + 1/2)`; the
integrand is a.e. measurable. -/
def Reset (N : ℕ) (ε : ℝ) (K : Construction N ε) : Prop :=
  ∀ (u cdec Cdec : ℝ) (C2 C3 : ℝ → ℝ → ℝ) (D : ℝ), 3 ≤ D → ∀ ε₁ : ℝ, 0 < ε₁ → ∃ C : ℝ,
    ∀ (Dt : ContractionData K u cdec Cdec C2 C3), ∀ m ≤ Dt.M, ∀ j : ℕ, IsHalvingDepth K.b (Dt.βs m) j →
      j ≤ m → ∀ (e₁ : Link ℤ) (B : Field ℤ (Lie N)), (∀ f, ‖B f‖ ≤ Real.log (Dt.βs m) ^ D) →
      (∀ f, f ∉ nearLinks (Dt.βs m) e₁ → B f = 0) →
      ∀ (Ω₀ : Type) [MeasurableSpace Ω₀] (P : Measure Ω₀) (Z : ℕ → Ω₀ → Field ℤ (Lie N)),
        IsLevelFamily K.params (m - j) j P Z → ∀ f : Link ℤ,
          AEMeasurable (fun ω => wlRowNorm (Dt.R (m - j)) 2 (telescopeField K.params (m - j) j B Z 0 ω) f 0)
              P ∧
            ∫⁻ ω, wlRowNorm (Dt.R (m - j)) 2 (telescopeField K.params (m - j) j B Z 0 ω) f 0 ∂P ≤
              starNorm (Dt.R (m - j)) D + ENNReal.ofReal (C * Dt.βs m ^ (-(u + 1 / 2) + ε₁))

/-- **x.thirdgauge** (Steps 1-2 of the proof of l.thirdorder, 10:265-307), under the hypotheses of
t.contraction. Clause map: "Let $Z_{m'},\ldots,Z_{m-1}$ be independent … $X_k\coloneqq J_{k,m-k}B+Z_{k,m-k}$"
→ `IsLevelFamily`, `telescopeField` (`X_{m'+k}` is `telescopeField … k`); "there is~$D'$, depending only
on~$D$, such that for all~$k$ and all links~$f$ at scale~$\ell_k$ (e.growth)" → `Growth` (every `D' ≥ D₀`, as
Step 1 chooses `D'` large); "By the Borel--Cantelli lemma $X_k$ has at most polynomial growth almost surely"
(10:278), with the convergence of the sums defining `X_k` → `Domain`; (e.telescope) (10:278-287) → `Telescope`
(`D³𝓡_m(B)[B_1,B_2,B_3]` is `deriv B es Xs` for unit fields at `e_s`); (e.reset) (10:291-295, proved at
10:296-306), "for every link~$f$" → `Reset` (Step 2 is for `j ≤ m`; "we may assume that $B$ vanishes
outside~$Y_m(e_1)$" is its hypothesis). `j` is the least integer with `ℓ_j ≥ (log β_m)^100`
(`IsHalvingDepth`), `m' = max(m-j, 0)` (`m - j` in `ℕ`). Orders at the level `m` (10:265, `β_m ≤ β_k ≤ 2β_m`).
Differences: `Growth`, `Domain` and `Telescope` are stated for `D ≥ 1` (the proof does not use `D ≥ 3`). -/
def Stmt (N : ℕ) (ε : ℝ) (K : Construction N ε) : Prop :=
  Growth N ε K ∧ Domain N ε K ∧ Telescope N ε K ∧ Reset N ε K

end ThirdGauge

/-! ## x.halving -/

namespace Halving

/-- **x.halving** ((e.halving), 10:254-259; the case `j > m` is proved in Step 1, 10:289, the case `j ≤ m`
in Steps 2-5, 10:291-341), under the hypotheses of t.contraction. Clause map: "Let $D\ge3$, let
$\|D^3\mathcal R_m\|_*$ be the supremum of $\|D^3\mathcal R_m(A)\|_{e,0}$ over~$e$ and
$|A|\le(\log\beta_m)^D$" → `starNorm (Dt.R m) D`; "and let $j$ be the least integer with
$\ell_j\ge(\log\beta_m)^{100}$" → `IsHalvingDepth K.b (Dt.βs m) j`; "We show that for every $\eps>0$"
(e.halving) → for all `ε₁ > 0` a constant `C`: `‖D³𝓡_m‖_* ≤ ½‖D³𝓡_{m-j}‖_* + Cβ_m^{-u-1/2+ε₁}` if `j ≤ m`,
and `‖D³𝓡_m‖_* ≤ Cβ_m^{-u-1/2+ε₁}` if `j > m`. -/
def Stmt (N : ℕ) (ε : ℝ) (K : Construction N ε) : Prop :=
  ∀ (u cdec Cdec : ℝ) (C2 C3 : ℝ → ℝ → ℝ) (D : ℝ), 3 ≤ D → ∀ ε₁ : ℝ, 0 < ε₁ → ∃ C : ℝ,
    ∀ (Dt : ContractionData K u cdec Cdec C2 C3), ∀ m ≤ Dt.M, ∀ j : ℕ, IsHalvingDepth K.b (Dt.βs m) j →
      (j ≤ m → starNorm (Dt.R m) D ≤
        1 / 2 * starNorm (Dt.R (m - j)) D + ENNReal.ofReal (C * Dt.βs m ^ (-(u + 1 / 2) + ε₁))) ∧
      (m < j → starNorm (Dt.R m) D ≤ ENNReal.ofReal (C * Dt.βs m ^ (-(u + 1 / 2) + ε₁)))

end Halving

end M2

end YMFlow
