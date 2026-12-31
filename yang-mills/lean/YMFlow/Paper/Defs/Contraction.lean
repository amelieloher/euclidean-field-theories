module

public import YMFlow.Paper.Defs.Perturbative

/-!
# Weakly local actions and the norms of Section 10

The paper, sections/10-contraction.tex:9-21 (Definition d.weaklylocal, (e.decay)), 23 (terms and
derivatives), 63-65 ("of order `w`"), 69-78 ((e.rownorm), `|A|_{e,D}`, `Y_m(e)`).

Fields `A` are Lie algebra valued fields on `ℤ⁴`; derivatives with respect to links are the coordinate
derivatives of M1 `dirDeriv` (`t ↦ F(A + Σ t_i (X_i at e_i))`). In the norm (e.norm) the size of a
derivative is its largest coefficient in the basis (`coordDerivMax`, 04:61), as for the remainder
(`Flow.remNormD`) and for the row norm (e.rownorm) (`Form.rowNorm`, so that 10:74 is an identity). In
(e.decay), a bound with free constants, the size is the sup over unit directions (M1 `dirDerivSup`); the
two sizes bound each other up to factors depending only on `N` and the degree (04:61), which the
constants `C β^C` of (e.decay) absorb, so `WeaklyLocal` is the same class with either size. Distances
of links are the Core's `ldist`, diameters M1 `tupleDiam`.
-/

@[expose] public section

noncomputable section

open scoped ENNReal

namespace YMFlow

variable {N : ℕ}

/-- The term `A ↦ a_X(θ_x U)`, `U = exp(β^{-1/2}A)`, of a formal sum, for `t = (x, X)` (10:12). Its
support is the translate `X + x` (M1 `shiftLinks`). -/
def wlTerm (a : Finset (Link ℤ) → Field ℤ (SU N) → ℝ) (β : ℝ) (t : Pt ℤ × Finset (Link ℤ))
    (A : Field ℤ (Lie N)) : ℝ :=
  a t.2 (translate t.1 (expField (β ^ (-(1 : ℝ) / 2) • A)))

/-- The bound (e.decay) (10:16-20) with the constants `c`, `C` for the functions `a_X` of a formal sum with
parameter `β`: for `1 ≤ j = j' + 1 ≤ 3`, every field `A`, every link `e` and every `R ≥ 0`, the sum over
the terms `𝔯` whose support contains `e` and a link at distance at least `R` from `e`, and over
`e_2, …, e_j`, of the sizes of the derivatives is at most `C β^C exp(-cR/(1 + (log β)²))`. Exposed so
that a family can have constants which do not depend on the level (t.contraction, 10:27). -/
def HasDecayOf (a : Finset (Link ℤ) → Field ℤ (SU N) → ℝ) (β c C : ℝ) : Prop :=
  ∀ j' : ℕ, j' < 3 → ∀ (A : Field ℤ (Lie N)) (e : Link ℤ) (R : ℝ), 0 ≤ R →
    ∑' t : {t : Pt ℤ × Finset (Link ℤ) //
        e ∈ shiftLinks t.1 t.2 ∧ ∃ f ∈ shiftLinks t.1 t.2, R ≤ (ldist e f : ℝ)},
      ∑' es : Fin j' → Link ℤ,
        dirDerivSup (wlTerm a β t.1) A (Fin.cons e es : Fin (j' + 1) → Link ℤ) ≤
      ENNReal.ofReal (C * β ^ C * Real.exp (-(c * R / (1 + Real.log β ^ 2))))

/-- **A weakly local action with parameter `β`** (Definition d.weaklylocal, 10:9-21, "A \emph{weakly
local action with parameter~$\beta$} is a formal sum $\mathcal R(A)=\sum_{x}\sum_Xa_X(\theta_xU)$,
$U=\exp(\beta^{-1/2}A)$ … $a_X$ is a gauge invariant function of the links in~$X$ with three continuous
derivatives, and $\mathcal R$ is invariant under the symmetries of~$\Z^4$. Moreover there are constants
$c,C>0$ such that for $1\le j\le3$, every field~$A$, every link~$e$ and every $R\ge0$ (e.decay)"). The
paper assumes `β ≥ 3` (10:11); the structure is total in `β`, and it is the paper's object for
`β ≥ 3`, which every statement reading it asserts. Invariance under the symmetries (Core `Sym ℤ`, which contains the translations) is stated for
the formal sum through its differences at finitely different fields, as for `LocalAction`. In
(e.decay) the derivative of order `j = j' + 1` of a term `𝔯` with respect to `e, e_2, …, e_j` is measured
by its sup over unit directions; `𝔯` runs over the terms whose support contains `e` and a link at
distance at least `R` from `e`. -/
structure WeaklyLocal (N : ℕ) (β : ℝ) where
  /-- The functions `a_X`, indexed by the finite sets `X` of links of `ℤ⁴`. -/
  a : Finset (Link ℤ) → Field ℤ (SU N) → ℝ
  /-- "`a_X` is a … function of the links in~`X`". -/
  dep : ∀ X, DependsOn (a X) (X : Set (Link ℤ))
  /-- "gauge invariant". -/
  gauge : ∀ X, GaugeInv (a X)
  /-- "with three continuous derivatives". -/
  smooth : ∀ X, IsCk 3 (a X) X
  /-- "`𝓡` is invariant under the symmetries of `ℤ⁴`": the differences of the formal sum. -/
  symm : ∀ (Θ : Sym ℤ) (U V : Field ℤ (SU N)), FinDiff U V →
    ∑' t : Pt ℤ × Finset (Link ℤ), (a t.2 (translate t.1 (Θ.pull V)) - a t.2 (translate t.1 (Θ.pull U))) =
      ∑' t : Pt ℤ × Finset (Link ℤ), (a t.2 (translate t.1 V) - a t.2 (translate t.1 U))
  /-- (e.decay) (10:16-20), "there are constants $c,C>0$". -/
  decay : ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ HasDecayOf a β c C

namespace WeaklyLocal

variable {β : ℝ} (R : WeaklyLocal N β)

/-- `𝓡` satisfies (e.decay) with the constants `c`, `C`. -/
def HasDecay (c C : ℝ) : Prop := HasDecayOf R.a β c C

/-- The terms `𝔯` of `𝓡` (10:23, "The functions~$\mathfrak r$ are called the \emph{terms}"). -/
def term (t : Pt ℤ × Finset (Link ℤ)) (A : Field ℤ (Lie N)) : ℝ := wlTerm R.a β t A

/-- The derivative of `𝓡` at `A` with respect to the links `e_1, …, e_j` in the directions
`X_1, …, X_j`: the sum of the derivatives of the terms (10:23, "They are the sums of the derivatives of
the terms, which converge absolutely by~\eqref{e.decay}"). A real `tsum`; the paper's derivative for the
orders `1 ≤ j ≤ 3`, where (e.decay) with `R = 0` gives absolute summability. -/
def deriv {j : ℕ} (A : Field ℤ (Lie N)) (es : Fin j → Link ℤ) (Xs : Fin j → Lie N) : ℝ :=
  ∑' t, dirDeriv (R.term t) A es Xs

/-- The norm `‖𝓡‖_D` of (e.norm) (04:56-61) with the parameter `β` in place of `β_m` (10:23, "The
norm~\eqref{e.norm} is defined for weakly local actions, with their parameter in place of~$\beta_m$";
10:74): the largest over `l = 1, 2, 3`, the links `e` and the fields with `|A| ≤ (log β)^D` of the
weighted sums of the sizes (`coordDerivMax`, 04:61) of the derivatives. -/
def normD (D : ℝ) : ℝ≥0∞ :=
  normDOf (fun _ A es => coordDerivMax fun Xs => R.deriv A es Xs) β D

/-- The scalar kernel of the second derivative of `𝓡` at `A = 0` (10:42-44: it acts in the same way on
each component; Core `scalarPart`). -/
def kernel0 : Kern := scalarPart fun e e' X Y => R.deriv 0 ![e, e'] ![X, Y]

/-- `π` is the Maxwell coefficient of the second derivative of `𝓡` at `A = 0` (Theorem t.contraction
(i), 10:28; "defined by Lemma~\ref{l.quadratic}", 10:42; M1 `Kern.HasMaxwell`). -/
def HasMaxwell (π : ℝ) : Prop := R.kernel0.HasMaxwell π

end WeaklyLocal

/-- `‖F‖_{e,D} = Σ_{e_2,…,e_l} (1 + diam{e, e_2, …, e_l})^D |F(e, e_2, …, e_l)|` ((e.rownorm) 10:69-73)
for a form of degree `l = l' + 1` and `D ≥ 0` (the paper's domain, `1 ≤ l ≤ 3`, which statements reading
it assert), `|·|` the size of the coefficient used in (e.norm): its largest coefficient in the
orthonormal basis of the Lie algebra (`coordDerivMax`, 04:61). With this size the identity of 10:74
("The norm $\|\mathcal R_m\|_D$ is the supremum of $\|D^l\mathcal R_m(A)\|_{e,D}$ over $1\le l\le3$")
holds exactly; the operator norm of the multilinear map (M1 `Form`, (e.formnorm)
06:14-17) bounds it and is bounded by it up to factors depending only on `N` and `l` (04:61). -/
def Form.rowNorm {l' : ℕ} (F : Form N (l' + 1)) (e : Link ℤ) (D : ℝ) : ℝ≥0∞ :=
  ∑' es : Fin l' → Link ℤ,
    ENNReal.ofReal ((1 + (tupleDiam (Fin.cons e es : Fin (l' + 1) → Link ℤ) : ℝ)) ^ D) *
      coordDerivMax fun Xs => F (Fin.cons e es) Xs

/-- `|A|_{e,D} = sup_f |A_f| / (1 + |e - f|)^D` (10:74-77), in `[0, ∞]`. -/
def weightedSup (A : Field ℤ (Lie N)) (e : Link ℤ) (D : ℝ) : ℝ≥0∞ :=
  ⨆ f : Link ℤ, ENNReal.ofReal (‖A f‖ / (1 + (ldist e f : ℝ)) ^ D)

/-- `Y_m(e)`, the links `f` with `|e - f| ≤ (log β_m)^4` (10:78), for the parameter `β = β_m`. -/
def nearLinks (β : ℝ) (e : Link ℤ) : Set (Link ℤ) := {f | (ldist e f : ℝ) ≤ Real.log β ^ 4}

/-- A nonnegative quantity `Q i` which belongs to a level with parameter `β i` is **of order `w`**
(10:63, "Let $w\ge0$. A nonnegative quantity which belongs to a level~$m$, and which may depend on links
and fields, is \emph{of order~$w$} if for every $\eps>0$ it is at most $C(\eps)\beta_m^{-w+\eps}$. Here
$C(\eps)$ depends on~$\eps$ and otherwise only on what $C$ depends on, so the bound is uniform in the
links and fields. … This agrees with Definition~\ref{d.order}"): `w ≥ 0`, and for every `ε > 0` one
constant `C(ε)` for all data `i`. The index type `ι` contains everything the constant must not depend
on: the sequence of parameters (or the flow), the level, the links and the fields (as d.order, 04:65,
"given for all $n$, $L$, $\beta$ and~$m$", and t.contraction, 10:39). The paper's notion for
parameters `β i ≥ 3` (10:27), which statements reading it assert. -/
def OfOrder {ι : Type} (β : ι → ℝ) (Q : ι → ℝ≥0∞) (w : ℝ) : Prop :=
  0 ≤ w ∧ ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ i : ι, Q i ≤ ENNReal.ofReal (C * β i ^ (-w + ε))

/-- **Of every order** (10:63): of order `w` for every `w ≥ 0`. -/
def OfEveryOrder {ι : Type} (β : ι → ℝ) (Q : ι → ℝ≥0∞) : Prop :=
  ∀ w : ℝ, 0 ≤ w → OfOrder β Q w

end YMFlow
