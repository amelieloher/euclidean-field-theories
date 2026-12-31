module

public import YMFlow.M1.Defs.Nodes
public import YMFlow.M1.Defs.Family
public import YMFlow.M1.Defs.Order
public import YMFlow.Paper.Defs.Exit

/-!
# Local actions, Maxwell coefficients, the perturbative flow and the remainder

The paper, sections/03-perturbative.tex:6-113 and 04-energy.tex:16-66, 170-176, 251-258.

* `LocalAction`: a local action (03:8-12), the Core's family `LocalTerms` (part (i) of d.admissible)
  whose functions vanish at the flat field, with the formal sum invariant under the symmetries of `ℤ⁴`.
  "For fields on~$\Z^4$ we only use the derivatives of $W$ with respect to given links ... Two local
  actions with the same derivatives are identified" (03:12): the formal sum is used through
  `LocalTerms.diff`, the difference `W(V) - W(U)` for fields which differ at finitely many links,
  which has the same derivatives (`LocalAction.Same` is the identification).
* The Maxwell coefficient `π(W)` (03:14-17) is the predicate `Kern.HasMaxwell` (M1) of the kernel.
* The block average with parameter `β` of a formal energy `Σ_h β^{1-h} W_h` (03:56-72): on a torus, the
  asymptotic expansion (e.series) of `-log` of the Laplace integral (e.laplace), characterised by its
  property (`IsTorusBlockAverage`; asymptotic expansions are unique); on `ℤ⁴`, the limits of its
  coefficients as the side tends to infinity (`IsBlockAverage`, 03:72, "As the side tends to infinity
  the coefficients converge"), as forms on `ℤ⁴` (M1 `Form`).
* `IsPerturbativeFlow`: the properties (i)-(iv) of Proposition p.perturbative (03:74-88) of numbers
  `a_{m,h}` and local actions `W_{m,h}`, with (iv) in the form described next;
  the limits `W_{∞,h}`, `a_{∞,h}` of (iv) are named by the predicate `IsLimitActions`.
  The numbers `a_{m,h}` are characterised by these properties (03:87, "The numbers $a_{m,h}$ are
  determined by these properties and do not depend on~$q$"); they are not defined by a choice. Every
  object below which depends on them takes them as arguments, and statements assert
  `IsPerturbativeFlow`.
* `s_m`, `s'_m` (03:103-107), `y_m` (e.ym, 04:253-258), `λ_m` (e.lambdam, 04:172-176), the remainder
  `𝓡_m` (e.remainder, 04:32-37) as a formal sum on `ℤ⁴` with its terms, its norm (e.norm) (04:56-61)
  and order `u` (d.order, 04:63-66).
-/

@[expose] public section

noncomputable section

open MeasureTheory
open scoped ENNReal

namespace YMFlow

variable {N : ℕ} {ε c : ℝ} {Cj : ℕ → ℝ}

/-! ## Local actions -/

/-- Two fields of `ℤ⁴` which differ at finitely many links. -/
def FinDiff (U V : Field ℤ (SU N)) : Prop := {e : Link ℤ | U e ≠ V e}.Finite

/-- `W(V) - W(U)` for the formal sum `W = Σ_x Σ_X a_X ∘ θ_x` (03:8-12), for fields which differ at
finitely many links: the sum of the differences of the terms. A real `tsum`; the terms are absolutely
summable for the functions of part (i) of d.admissible (the weights `exp(c d(X))`; 03:12, "These are
absolutely convergent sums"), so it is the paper's difference for a `LocalAction`. -/
def LocalTerms.diff (W : LocalTerms N c Cj) (U V : Field ℤ (SU N)) : ℝ :=
  ∑' t : Pt ℤ × Finset (Link ℤ), (W.a t.2 (translate t.1 V) - W.a t.2 (translate t.1 U))

/-- **A local action** (03:8-12, "A \emph{local action} is a formal sum $W(U)=\sum_{x\in\Z^4}\sum_X
a_X(\theta_xU)$, where the functions~$a_X$ are as in part~(i) of Definition~\ref{d.admissible} and
vanish at the flat field, and $W$ is invariant under the symmetries of~$\Z^4$"), with the constants
`c`, `C_j` of part (i). -/
structure LocalAction (N : ℕ) (c : ℝ) (Cj : ℕ → ℝ) extends LocalTerms N c Cj where
  /-- "and vanish at the flat field". -/
  flat : ∀ X, a X 1 = 0
  /-- "and $W$ is invariant under the symmetries of~$\Z^4$", for the formal sum. -/
  symm : ∀ (Θ : Sym ℤ) (U V : Field ℤ (SU N)), FinDiff U V →
    toLocalTerms.diff (Θ.pull U) (Θ.pull V) = toLocalTerms.diff U V

/-- Two local actions are identified if they have the same derivatives (03:12), equivalently the same
differences at finitely different fields. -/
def LocalAction.Same {c' : ℝ} {Cj' : ℕ → ℝ} (W : LocalAction N c Cj) (W' : LocalAction N c' Cj') :
    Prop :=
  ∀ U V : Field ℤ (SU N), FinDiff U V → W.diff U V = W'.diff U V

/-- The difference `Σ_p (ρ(V(p)) - ρ(U(p)))` of Wilson's action `Σ_p ρ(U(p))` on `ℤ⁴` (03:12, "An
example is Wilson's action"). -/
def wilsonDiff (U V : Field ℤ (SU N)) : ℝ := ∑' p : Plaq ℤ, (rho (hol V p) - rho (hol U p))

/-- `π(W) = π`: the Maxwell coefficient of the local action (03:14-17, "there is a unique number~$\pi(W)$
... with $|\hat K(k)-\pi(W)\,\hat K_0(k)|\le C|k|^3$"), for the kernel `K` of its second derivative at
the flat field (Core `LocalTerms.kernel`). -/
def LocalAction.HasMaxwell (W : LocalAction N c Cj) (π : ℝ) : Prop := W.kernel.HasMaxwell π

/-! ## The block average of a formal energy -/

/-- The fine side `b L_c` of a coarse torus of side `L_c`. -/
def Construction.fineSide (K : Construction N ε) (Lc : ℕ+) : ℕ+ :=
  ⟨K.b * Lc, Nat.mul_pos (by have := K.three_le_b; omega) Lc.pos⟩

/-- The field which is one on the tree `𝒯` (02, s.hs; M1 `inTreeT`) and equals `U` elsewhere. -/
def treeOne (b : ℕ) {L : ℕ+} (U : Field (Torus L) (SU N)) : Field (Torus L) (SU N) :=
  fun e => if inTreeT b e then 1 else U e

/-- `Q_e(U)` near the flat field: the translate by `b y` of the Core's local function `q i` at the
periodic extension of `U`, for the coarse link `e = (y, i)` (part (iii) of Axiom a.average; 03:63,
"$Q_e$ is the function in this part"). The fine side `L_f` is a parameter (so that the formula
applies on the tori `Λ_m`, `Λ_{m+1}` of a flow); the formula is the paper's `Q_e(U,ω)` when
`L_f = b L_c` (`K.fineSide Lc`, the only side at which it is used here) and part (iii) applies (the
plaquettes near `e` at most `δ₀`). -/
def Construction.qLocal (K : Construction N ε) {Lc Lf : ℕ+} (U : Field (Torus Lf) (SU N))
    (e : Link (Torus Lc)) : SU N :=
  K.q e.2 (translate (coarseZ K.b (liftPt e.1)) (periodic Lf U))

/-- **The domain of the Laplace integral** of (e.laplace) (03:58-65): `β > 0`
and a radius `0 < c' ≤ δ₀/4` of the region of integration (03:63, "where $c$ is so small that part~(iii) of
Axiom~\ref{a.average} applies": a link at most `c'` gives plaquettes at most `4c' ≤ δ₀`, so `Q_e` is the
function of part (iii)). `IsTorusBlockAverage` reads `laplaceInt` only there (`0 < c' ≤ c₀ ≤ δ₀/4`,
`β ≥ β₀ > 0`), and S11Crit's `laplaceIntV` has the same domain. -/
def LaplaceIntDomain (K : Construction N ε) (c' β : ℝ) : Prop :=
  0 < β ∧ 0 < c' ∧ c' ≤ K.δ₀ / 4

/-- The integral of (e.laplace) (03:58-65): over the fine fields which are one on the tree and have
`|U_e| ≤ c'` on the other links, of `exp(-Σ_h β^{1-h} W_h(U) - β Σ_e ρ(V_e Q_e(U)⁻¹))` at
`V = exp(β^{-1/2} B)`, with respect to the Haar measure of the links outside the tree. The paper's integral
in the domain `LaplaceIntDomain K c' β` (`β > 0`, `0 < c' ≤ δ₀/4`): there the integrand is
positive and bounded on a set of positive measure, so the integral is positive and finite and its logarithm
is the paper's. -/
def laplaceInt (K : Construction N ε) {q : ℕ} (W : Fin (q + 1) → LocalAction N c Cj) (Lc : ℕ+)
    (c' β : ℝ) (B : Field (Torus Lc) (Lie N)) : ℝ :=
  ∫ U, (if ∀ e, ¬ inTreeT K.b e → absSU (U e) ≤ c' then
      Real.exp (-(∑ h : Fin (q + 1), β ^ ((1 : ℝ) - h) * (W h).onTorus (treeOne K.b U)) -
        β * ∑ e, rho (expField (β ^ (-(1 : ℝ) / 2) • B) e * (K.qLocal (treeOne K.b U) e)⁻¹))
    else 0) ∂(haarField (K.fineSide Lc))

/-- **The block average on a torus** (03:58-70): `P_j`, `j ≥ 0`, are the coefficients of the asymptotic
expansion (e.series) in powers of `β^{-1/2}` of `-log` of the Laplace integral, up to a term which does
not depend on `B` (normalised by subtracting the value at `B = 0`, 08:102), for every radius `c'` of the
region of integration up to some `c₀ ≤ δ₀/4` (03:63, "where $c$ is so small that part~(iii) of
Axiom~\ref{a.average} applies": a link at most `c'` gives plaquettes at most `4c' ≤ δ₀`), and `β > 0`.
`P_0(B) = ½⟨B, K'B⟩` and the `P_j`, `j ≥ 1`, are the polynomials of (e.series); asymptotic expansions
are unique, so the `P_j` are characterised; that they are polynomials of degree at most `j + 2` with the
parity of `j` (03:70) is a statement of the paper, not part of the characterisation. The paper defines
the block average when the second derivative of `W_0` at the flat field satisfies the bounds of part
(ii) of d.admissible (03:58, "Let $W_0,\ldots,W_q$ be local actions such that the second derivative $K$
of $W_0$ at the flat field satisfies the bounds in part~(ii)"), which the property contains (with a
constant `C > 0`), and the logarithms are read where both Laplace integrals are
positive, which the property asserts at every `β` it uses (positivity entails integrability, since a
Bochner integral of a non-integrable function is `0`). -/
def IsTorusBlockAverage (K : Construction N ε) {q : ℕ} (W : Fin (q + 1) → LocalAction N c Cj)
    (Lc : ℕ+) (P : ℕ → Field (Torus Lc) (Lie N) → ℝ) : Prop :=
  (∃ C : ℝ, 0 < C ∧ SecondDerivBounds (W 0).toLocalTerms C) ∧
  ∃ c₀ : ℝ, 0 < c₀ ∧ c₀ ≤ K.δ₀ / 4 ∧ ∀ c' : ℝ, 0 < c' → c' ≤ c₀ →
    ∀ (B : Field (Torus Lc) (Lie N)) (J : ℕ), ∃ C β₀ : ℝ, 0 < β₀ ∧ ∀ β : ℝ, β₀ ≤ β →
      0 < laplaceInt K W Lc c' β B ∧ 0 < laplaceInt K W Lc c' β 0 ∧
      |(-Real.log (laplaceInt K W Lc c' β B) + Real.log (laplaceInt K W Lc c' β 0)) -
        ∑ j ∈ Finset.range (J + 1), β ^ (-(j : ℝ) / 2) * P j B| ≤ C * β ^ (-((J : ℝ) + 1) / 2)

/-- The coarse torus field of a finitely supported field on `ℤ⁴`: the sum over the periodic images. -/
def projFieldZ (Lc : ℕ+) (B : Link ℤ →₀ Lie N) : Field (Torus Lc) (Lie N) :=
  fun e' => ∑ e ∈ B.support.filter (fun e => projLink Lc e = e'), B e

/-- **The block average with parameter `β` on `ℤ⁴`** (03:72, "As the side tends to infinity the
coefficients converge, and we keep the notation~\eqref{e.series} for the limit, which is a formal series
in the fields on~$\Z^4$"): the formal series is given by its coefficients, the forms `P j l` on `ℤ⁴`
(M1 `Form`), `P_j(B) = Σ_l (1/l!) P_{j,l}(B, …, B)`; the coefficient of `P_{j,l}` at the links
`e_1, …, e_l` in the directions `X_1, …, X_l` is the limit, as the coarse side `L_c` tends to infinity,
of the mixed derivative at `B = 0` of the torus coefficient `P_j` at the projected links (M1
`dirDeriv`). The torus coefficients are smooth (they are polynomials, 03:70; asserted, so that `dirDeriv`
is not Mathlib's default `0` of a non-differentiable function), and the domain of the
block average (part (ii) of d.admissible for `W_0`) is carried by `IsTorusBlockAverage`. A formal series is
used only through these coefficients, as local actions are (03:12). -/
def IsBlockAverage (K : Construction N ε) {q : ℕ} (W : Fin (q + 1) → LocalAction N c Cj)
    (P : ℕ → (l : ℕ) → Form N l) : Prop :=
  ∃ Ptor : (Lc : ℕ+) → ℕ → Field (Torus Lc) (Lie N) → ℝ,
    (∀ Lc, IsTorusBlockAverage K W Lc (Ptor Lc)) ∧
    (∀ (Lc : ℕ+) (j : ℕ), ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (Ptor Lc j)) ∧
    ∀ (j l : ℕ) (es : Fin l → Link ℤ) (Xs : Fin l → Lie N),
      Filter.Tendsto (fun Lc : ℕ+ => dirDeriv (Ptor Lc j) 0 (fun i => projLink Lc (es i)) Xs)
        Filter.atTop (nhds (P j l es Xs))

/-- The `n`-th Taylor coefficient at `0` of a function of one real variable. -/
def taylorCoeff (n : ℕ) (f : ℝ → ℝ) : ℝ := iteratedDeriv n f 0 / n.factorial

/-- The coefficient of `β^{-j/2}` in the expansion of `Σ_{h ≤ q} (β')^{1-h} W'_h(exp(β^{-1/2}B))` with
`β' = β + Σ_{h=1}^q a_h β^{1-h}` (p.perturbative (iii), 03:81-84), for a finitely supported `B`: with
`s = β^{-1/2}`, the coefficient of `s^j` in `Σ_h s^{2h-2} (1 + Σ_{h'} a_{h'} s^{2h'})^{1-h} W'_h(e^{sB})`. -/
def reproducedCoeff {q : ℕ} (a : ℕ → ℝ) (W' : Fin (q + 1) → LocalAction N c Cj) (j : ℕ)
    (B : Link ℤ →₀ Lie N) : ℝ :=
  ∑ h : Fin (q + 1), if 2 * (h : ℕ) ≤ j + 2 then
    taylorCoeff (j + 2 - 2 * h) (fun s : ℝ =>
      (1 + ∑ h' ∈ Finset.Icc 1 q, a h' * s ^ (2 * h')) ^ ((1 : ℤ) - h) *
        (W' h).diff 1 (expField (s • (B : Link ℤ → Lie N))))
  else 0

/-- The coefficient form of degree `l` at `B = 0` of a function of the finitely supported fields on
`ℤ⁴`: the mixed derivative at `t = 0` of `t ↦ f(Σ_i t_i (X_i at e_i))` (the convention of
`IsBlockAverage`: `f(B) = Σ_l (1/l!) (finCoeff f l)(B, …, B)` for a polynomial `f`). -/
def finCoeff (f : (Link ℤ →₀ Lie N) → ℝ) (l : ℕ) (es : Fin l → Link ℤ) (Xs : Fin l → Lie N) : ℝ :=
  iteratedFDeriv ℝ l (fun t : Fin l → ℝ => f (∑ i, t i • Finsupp.single (es i) (Xs i))) 0
    fun i => Pi.single i 1

/-- **The limit actions of clause (iv) of p.perturbative** (03:84-85, "The numbers $a_{m,h}$, and the
derivatives of every order of $W_{m,h}$ at the flat field, converge exponentially fast as $m\to\infty$";
in the following precise form): the local actions `Winf h = W_{∞,h}` (`0 ≤ h ≤ q`,
with the constants `c`, `C_j` of part (i) of d.admissible, as the `W_{m,h}`) and the numbers
`ainf h = a_{∞,h}` are limits of the actions `W m h` and the numbers `a m h` at an exponential rate:
there are `c' > 0` and `ν > 0` with `|a_{m,h} - a_{∞,h}| ≤ C e^{-c'm}` for `1 ≤ h ≤ q` and
`‖D^l W_{m,h}(1) - D^l W_{∞,h}(1)‖_ν ≤ C(l) e^{-c'm}` for every `l ≥ 1` (`D^lW(1)` is M1 `coverForm`,
the norm M1 `Form.wnorm`). The `a_{∞,h}` are determined by the `a_{m,h}`; of the `W_{∞,h}` the predicate
determines only the derivatives at the flat field (03:85-87, "only the derivatives at the flat field which
enter in (iii) are determined"; 08:395), not their values at other fields.
Statements of Section 11 and Appendix B name `W_{∞,0}`, `W_{∞,1}`, `W_{∞,2}`, `a_{∞,1}`, `a_{∞,2}` through
this predicate; one which reads `W_{∞,h}` away from the flat field quantifies over all actions it allows. -/
def IsLimitActions {q : ℕ} (a : ℕ → ℕ → ℝ) (W : ℕ → Fin (q + 1) → LocalAction N c Cj)
    (Winf : Fin (q + 1) → LocalAction N c Cj) (ainf : ℕ → ℝ) : Prop :=
  ∃ c' ν : ℝ, 0 < c' ∧ 0 < ν ∧
    (∃ C : ℝ, ∀ m h, 1 ≤ h → h ≤ q → |a m h - ainf h| ≤ C * Real.exp (-(c' * m))) ∧
    ∀ (l : ℕ) (hl : 1 ≤ l), ∃ C : ℝ, ∀ m (h : Fin (q + 1)),
      Form.wnorm ν (coverForm (W m h).a l hl - coverForm (Winf h).a l hl) ≤
        ENNReal.ofReal (C * Real.exp (-(c' * m)))

/-- **Proposition p.perturbative, (i)-(iv)** (03:74-88), as a property of numbers `a m h`
(`1 ≤ h ≤ q`) and local actions `W m h` (`0 ≤ h ≤ q`) with common constants `c`, `C_j` of part (i) of
d.admissible, for `q ≥ 1` (03:76, "Let $q\ge1$"):
(i) `W_{0,0}` is Wilson's action and the other `W_{0,h}` vanish;
(ii) the second derivative of `W_{m,0}` at the flat field is `K_m` on each component (M1 `Kseq`), its
Maxwell coefficient is one, and that of `W_{m,h}`, `h ≥ 1`, is zero;
(iii) the coefficients of the block average with parameter `β` of `Σ_h β^{1-h}W_{m,h}` up to the order
`β^{-q-1/2}` (`j ≤ 2q+1`) are those of `Σ_h (β')^{1-h} W_{m+1,h}(exp(β^{-1/2}B))`: the coefficient forms
`P_{j,l}` of the block average are those of `reproducedCoeff` (`finCoeff`);
(iv) the bounds of part (ii) of d.admissible for `K_m` with a constant independent of `m` (those of
part (i) for the `W_{m,h}` are the common constants of the type), and local actions `W_{∞,h}` and
numbers `a_{∞,h}` which are their limits at an exponential rate (`IsLimitActions`).
That the `a_{m,h}` are unique and do not depend on `q` (03:87) is a statement of the paper, not part of
this property. -/
def IsPerturbativeFlow (K : Construction N ε) (q : ℕ) (a : ℕ → ℕ → ℝ)
    (W : ℕ → Fin (q + 1) → LocalAction N c Cj) : Prop :=
  1 ≤ q ∧
  -- (i)
  (∀ U V : Field ℤ (SU N), FinDiff U V → (W 0 0).diff U V = wilsonDiff U V) ∧
  (∀ h : Fin (q + 1), (h : ℕ) ≠ 0 → ∀ U V : Field ℤ (SU N), FinDiff U V → (W 0 h).diff U V = 0) ∧
  -- (ii)
  (∀ m, (∀ e e' X Y, (W m 0).hessian e e' X Y = Kseq K.params m e e' * inner ℝ X Y) ∧
    (W m 0).HasMaxwell 1 ∧ ∀ h : Fin (q + 1), (h : ℕ) ≠ 0 → (W m h).HasMaxwell 0) ∧
  -- (iii)
  (∀ m, ∃ P : ℕ → (l : ℕ) → Form N l, IsBlockAverage K (W m) P ∧
    ∀ j, j ≤ 2 * q + 1 → ∀ (l : ℕ) (es : Fin l → Link ℤ) (Xs : Fin l → Lie N),
      P j l es Xs = finCoeff (reproducedCoeff (a m) (W (m + 1)) j) l es Xs) ∧
  -- (iv)
  (∃ C : ℝ, ∀ m, SecondDerivBounds (W m 0).toLocalTerms C) ∧
  ∃ (Winf : Fin (q + 1) → LocalAction N c Cj) (ainf : ℕ → ℝ), IsLimitActions a W Winf ainf

/-! ## The size of a derivative in the norm (e.norm) -/

/-- The size of a derivative of order `j` at given links in the norm (e.norm): "The derivatives are with
respect to the coordinates of these components in an orthonormal basis of the Lie algebra" (04:61), and
the size of the multilinear form is its largest coefficient in this basis (04:61, "the largest
coefficient in this basis and the norm used in part~(iii) of Definition~\ref{d.admissible} bound each
other up to factors which depend only on~$N$ and the degree"): the largest `|d(u_{a_1}, …, u_{a_j})|`
over the elements `u_a` of `lieBasis`. In `ℝ≥0∞`. -/
def coordDerivMax {j : ℕ} (d : (Fin j → Lie N) → ℝ) : ℝ≥0∞ :=
  ⨆ as : Fin j → LieIdx N, (‖d fun i => lieBasis N (as i)‖₊ : ℝ≥0∞)

/-! ## The sequences `s_m`, `s'_m`, `y_m`, `λ_m` -/

/-- `s_m = -Σ_{i<m} (a_{i,1} + κ log b)` (03:103-107; 01:153, "Let $s_m$ and~$s'_m$ be minus the sums over
the steps before~$m$ of the differences of the first two coefficients of the flow from their limits"),
for the numbers `a_{m,h}` of p.perturbative with `q ≥ 2` (statements assert `IsPerturbativeFlow`). -/
def sSeq (N b : ℕ) (a : ℕ → ℕ → ℝ) (m : ℕ) : ℝ :=
  -∑ i ∈ Finset.range m, (a i 1 + kappa N * Real.log b)

/-- `s'_m = -Σ_{i<m} (a_{i,2} + (51/121) κ² log b)` (03:103-107), under the conditions of `sSeq`. -/
def sSeq' (N b : ℕ) (a : ℕ → ℕ → ℝ) (m : ℕ) : ℝ :=
  -∑ i ∈ Finset.range m, (a i 2 + 51 / 121 * kappa N ^ 2 * Real.log b)

namespace Flow

variable {K : Construction N ε} (F : Flow K)

/-- `y_m = β_m + s_m + s'_m/β_m` ((e.ym) 04:253-258), for the numbers `a_{m,h}` of p.perturbative. The
paper's number when `U_m` is defined (`F.Def m`, so that `β_m` is a number of the history, `β_m ≥ 3`). -/
def ySeq (a : ℕ → ℕ → ℝ) (m : ℕ) : ℝ :=
  F.βs m + sSeq N K.b a m + sSeq' N K.b a m / F.βs m

/-- `λ_m = β_m⁻¹ (β_{m+1} - β_m - Σ_{h=1}^q a_{m,h} β_m^{1-h})` ((e.lambdam) 04:172-176). The paper's
number when `U_{m+1}` is defined (`F.Def (m + 1)`). -/
def lambdaSeq (q : ℕ) (a : ℕ → ℕ → ℝ) (m : ℕ) : ℝ :=
  (F.βs (m + 1) - F.βs m - ∑ h ∈ Finset.Icc 1 q, a m h * F.βs m ^ ((1 : ℝ) - h)) / F.βs m

/-! ## The remainder -/

/-- The torus field read from a field of `ℤ⁴` through the lifts relative to the anchor `e₀`
(Core `liftNear`): `e ↦ V(lift of e)`. On a set of diameter at most a tenth of the side containing `e₀`
this identifies the torus links with links of `ℤ⁴`. -/
def pullTorus {L : ℕ+} (e₀ : Link (Torus L)) (V : Field ℤ (SU N)) : Field (Torus L) (SU N) :=
  fun e => V (liftNear e₀ e)

/-- The index set of the terms of `𝓡_m`: the terms `β_m a'_Y ∘ θ_x` of `β_m W̃` (M1 `Flow.Wterm`), the
terms of the retained `E_X` regarded on `ℤ⁴` (a point symmetry `σ`, a retained set `X`, an anchor
`e₀ ∈ X` and a translation `y ∈ ℤ⁴`), and the terms `-β_m^{1-h} a^{(h)}_Y ∘ θ_x` of the actions
`W_{m,h}`. -/
abbrev RemIdx (m : ℕ) (q : ℕ) : Type :=
  (Pt ℤ × Finset (Link ℤ)) ⊕
    ((PointSym × {X : Finset (Link (Torus (F.side m))) // F.Retained m X}) ×
      (Link (Torus (F.side m)) × Pt ℤ)) ⊕
    (Fin (q + 1) × (Pt ℤ × Finset (Link ℤ)))

/-- The terms of the remainder of order `q` (04:32, "Let $q\ge1$"; the paper's remainder of order `q` for
`q ≥ 1`, which statements reading it as such assert) `𝓡_m(A) = S̄_m(U) - Σ_{h ≤ q} β_m^{1-h} W_{m,h}(U)`,
`U = exp(β_m^{-1/2}A)` ((e.remainder) 04:32-37), as functions of the fields `A` of `ℤ⁴`: `S̄_m`
"regarded as a formal sum over the points of~$\Z^4$" (04:16) after the average over the translations
and the symmetries fixing the origin,
`(384 |Λ_m|)⁻¹ Σ_σ Σ_{X retained} |X|⁻¹ Σ_{e₀ ∈ X} Σ_{y ∈ ℤ⁴} E_X(θ_y U^σ read near e₀)`:
each retained `X` is averaged over its anchors, and the factor `|Λ_m|⁻¹ = (L/ℓ_m)⁻⁴` of the torus
average (M1 `Ebar`, `(384 L_m⁴)⁻¹`) is kept, since the sum over `y ∈ ℤ⁴` already contains every
translate (with `E_{{e}}(U) = φ(U_e)` for every link the derivative at a link is `φ'(U_f)`,
as on the torus). A term with an anchor outside `X` is zero. With the actions `W_0, …, W_q` of the data in
place of `W_{m,h}` the same terms are those of the function `𝓡` of (e.data) (09:13-16, "Let $q\ge0$"), for
every `q ≥ 0`, the case `q = 0` included (S10 `remGaussTerm`, `PsiDerivZ`). -/
def remTerm {c' : ℝ} {Cj' : ℕ → ℝ} (m : ℕ) (hm : F.Def m) (q : ℕ)
    (W : Fin (q + 1) → LocalAction N c' Cj') : F.RemIdx m q → Field ℤ (Lie N) → ℝ
  | Sum.inl t, A => F.βs m * F.Wterm m hm t.2 (translate t.1 (expField (F.βs m ^ (-(1 : ℝ) / 2) • A)))
  | Sum.inr (Sum.inl ⟨⟨σ, X⟩, e₀, y⟩), A =>
      if e₀ ∈ X.1 then
        ((Fintype.card PointSym : ℝ) * X.1.card * ((F.side m : ℕ) : ℝ) ^ 4)⁻¹ *
          (F.adm m hm).E X.1 (pullTorus e₀
            (translate y ((σ.toSym : Sym ℤ).pull (expField (F.βs m ^ (-(1 : ℝ) / 2) • A)))))
      else 0
  | Sum.inr (Sum.inr ⟨h, t⟩), A =>
      -(F.βs m ^ ((1 : ℝ) - h) * (W h).a t.2 (translate t.1 (expField (F.βs m ^ (-(1 : ℝ) / 2) • A))))

/-- The norm `‖𝓡‖_D` of (e.norm) (04:56-61) of the remainder, with the termwise derivatives (03:12, 10:23,
"As for local actions, we only use the derivatives"; M1 `normDOf`, `dirDeriv`): the largest over
`j = 1, 2, 3` of the sup over `|A| ≤ (log β_m)^D` and `e_1` of the weighted sums over `e_2, …, e_j`,
the size of a derivative being its largest coefficient in the basis (`coordDerivMax`, 04:61). The sums
of the termwise derivatives are `tsum`s, the paper's where they converge absolutely, which
`RemaindersOfOrder` asserts. -/
def remNormD {c' : ℝ} {Cj' : ℕ → ℝ} (m : ℕ) (hm : F.Def m) (q : ℕ)
    (W : Fin (q + 1) → LocalAction N c' Cj') (D : ℝ) : ℝ≥0∞ :=
  normDOf (fun _ A es => coordDerivMax fun Xs => ∑' i, dirDeriv (F.remTerm m hm q W i) A es Xs)
    (F.βs m) D

end Flow

/-- **The remainders are of order `u`** (Definition d.order, 04:63-66) for the actions `W_{m,h}` of
p.perturbative, `q ≥ 1` (the paper's remainder, 04:32, "Let $q\ge1$"; asserted here,
and contained in `IsPerturbativeFlow`): for all `D ≥ 1` and `ε₁ > 0` there is `C`, chosen before the flow,
such that
`‖𝓡_m‖_D ≤ C β_m^{-u+ε₁}` for every flow and every level where `U_m` is defined; at the fields of the
norm the termwise derivatives of orders `1, 2, 3` are absolutely summable and the terms have three
continuous derivatives along slices (M1 `SmoothSlicesAt`). -/
def RemaindersOfOrder (K : Construction N ε) {c' : ℝ} {Cj' : ℕ → ℝ} (q : ℕ)
    (W : ℕ → Fin (q + 1) → LocalAction N c' Cj') (u : ℝ) : Prop :=
  1 ≤ q ∧ 0 ≤ u ∧ ∀ D : ℝ, 1 ≤ D → ∀ ε₁ : ℝ, 0 < ε₁ → ∃ C : ℝ, ∀ (F : Flow K) (m : ℕ) (hm : F.Def m),
    (∀ A : Field ℤ (Lie N), (∀ e, ‖A e‖ ≤ Real.log (F.βs m) ^ D) →
      (∀ i, SmoothSlicesAt 3 (F.remTerm m hm q (W m) i) A) ∧
      ∀ j ∈ Finset.range 3, ∀ (es : Fin (j + 1) → Link ℤ) (Xs : Fin (j + 1) → Lie N),
        Summable fun i => |dirDeriv (F.remTerm m hm q (W m) i) A es Xs|) ∧
    F.remNormD m hm q (W m) D ≤ ENNReal.ofReal (C * F.βs m ^ (-u + ε₁))

end YMFlow
