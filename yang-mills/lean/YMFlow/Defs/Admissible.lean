module

public import YMFlow.Defs.LocalTerms
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Admissible energies (Definition d.admissible, sections/02-construction.tex:40-71)

sections/02-construction.tex:42: "Let $\Lambda$ be a four-dimensional discrete torus, let $\alpha\ge3$, and let
$H$ be a continuous function of the gauge field on~$\Lambda$. We say that $H$ is an *admissible energy
with coefficient~$\alpha$* if there are functions $W$ and~$E$ of the field, invariant under gauge
transformations and under the symmetries of the torus, and a number $\tau$ with ... such that the
function $S\coloneqq\alpha W+E$ and these objects have the following properties."
sections/02-construction.tex:70: "Here $c$, $C$ and $C_j$ are positive constants which depend only on~$N$."

The objects `τ`, `W` (through its functions `a_X`, a term of `LocalTerms N c Cj`, which contains the
conditions of part (i)) and `E` (through its functions `E_X`) are the fields of `AdmissibleData`;
admissibility is `Nonempty (AdmissibleData …)`. The constants are parameters. The rate `c` is
positive because `W` is a term of `LocalTerms N c Cj`; in `Construction` also `C` and every `C_j` are
positive. So `τ > 0` and every quantity below is a genuine value (`α ≥ 3` gives `log α > 0` and
`log log α` defined).
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal

namespace YMFlow

variable {N : ℕ}

/-- The bounds of part (ii) of Definition d.admissible for the kernel `K` of the family `W` (the scalar
part of its second derivative at the flat field) (sections/02-construction.tex:52): `c ‖curl A‖² ≤ ⟨A,KA⟩ ≤ C ‖curl A‖²` for
finitely supported real fields `A`, and `|K̂(k) - K̂₀(k)| ≤ C |k|³` with the largest entry of the
matrix (`mnorm`) and the largest coordinate of `k` (the norm of `Dir → ℝ`). -/
def SecondDerivBounds {c : ℝ} {Cj : ℕ → ℝ} (W : LocalTerms N c Cj) (C : ℝ) : Prop :=
  (∀ A : Link ℤ →₀ ℝ, c * curlSq A ≤ W.kernel.quad A ∧ W.kernel.quad A ≤ C * curlSq A) ∧
  ∀ k : Dir → ℝ, mnorm (W.symbol k - symbolK0 k) ≤ C * ‖k‖ ^ 3

/-- The field `A` on a set `X` of links of a torus is affine: its components are affine functions on
`X`, with `X` regarded as a set of links of `ℤ⁴` through the lifts relative to the anchor `e₀`
(sections/02-construction.tex:60), that is `A_(x,i) = v_i + ∑_k x_k w_{i,k}` at the lifted base
point `x`. -/
def IsAffineLift {L : ℕ+} {X : Finset (Link (Torus L))} (e₀ : Link (Torus L)) (A : X → Lie N) :
    Prop :=
  ∃ (v : Dir → Lie N) (w : Dir → Dir → Lie N),
    ∀ e : X, A e = v e.1.2 + ∑ k, ((liftNear e₀ e.1).1 k : ℝ) • w e.1.2 k

/-- The data of Definition d.admissible: the objects `τ`, `W`, `E` which show that `H` is an admissible
energy with coefficient `α` on the torus of side `L`, with the constants `c`, `C`, `C_j`
(sections/02-construction.tex:40-71). -/
structure AdmissibleData (N : ℕ) (c C : ℝ) (Cj : ℕ → ℝ) (L : ℕ+) (α : ℝ)
    (H : Field (Torus L) (SU N) → ℝ) where
  /-- "let $\alpha\ge3$" (sections/02-construction.tex:42). -/
  three_le : 3 ≤ α
  /-- "let $H$ be a continuous function of the gauge field" (sections/02-construction.tex:42). -/
  continuous : Continuous H
  /-- "a number $\tau$ with $c\le\tau\,\alpha^{1/2}\exp(-(\log\log\alpha)^2)\le C$"
  (sections/02-construction.tex:44). -/
  τ : ℝ
  tau_bounds : c ≤ τ * α ^ (1 / 2 : ℝ) * Real.exp (-(Real.log (Real.log α) ^ 2)) ∧
    τ * α ^ (1 / 2 : ℝ) * Real.exp (-(Real.log (Real.log α) ^ 2)) ≤ C
  /-- (i) "$W(U)=\sum_{x\in\Lambda}\sum_Xa_X(\theta_xU)$ ... $a_X$ is a smooth gauge invariant
  function of the links in~$X$ ... $\sum_X\exp(c\,d(X))\,\|a_X\|_{C^j}\le C_j$ for every~$j$"
  (sections/02-construction.tex:48); the conditions are part of the type `LocalTerms N c Cj`. -/
  W : LocalTerms N c Cj
  /-- "functions $W$ and $E$ of the field, invariant under gauge transformations and under the
  symmetries of the torus" (sections/02-construction.tex:42). -/
  W_inv : GaugeInv (W.onTorus (L := L)) ∧ SymInv (W.onTorus (L := L))
  /-- (ii) "The second derivative at the flat field of the function $W$ on fields on~$\Z^4$ is a
  quadratic form $\ip A{KA}$ with $c\,\|\curl A\|^2\le\ip A{KA}\le C\,\|\curl A\|^2$,
  $|\hat K(k)-\hat K_0(k)|\le C|k|^3$" (sections/02-construction.tex:50-54), for the scalar part `K` of the
  second derivative. -/
  W_second : SecondDerivBounds W C
  /-- (iii) "$E=\sum_XE_X$, where $X$ runs over the sets of links of~$\Lambda$"
  (sections/02-construction.tex:56). -/
  E : Finset (Link (Torus L)) → Field (Torus L) (SU N) → ℝ
  /-- `E` is invariant (sections/02-construction.tex:42). -/
  E_inv : GaugeInv (fun U => ∑ X, E X U) ∧ SymInv (fun U => ∑ X, E X U)
  /-- "The function $E_X$ is gauge invariant" (sections/02-construction.tex:56). -/
  E_gauge : ∀ X, GaugeInv (E X)
  /-- "it depends only on the links in~$X$" (sections/02-construction.tex:56). -/
  E_dep : ∀ X, DependsOn (E X) (X : Set (Link (Torus L)))
  /-- "it has six continuous derivatives" (sections/02-construction.tex:56). -/
  E_smooth : ∀ X, IsCk 6 (E X) X
  /-- "and it vanishes at the flat field" (sections/02-construction.tex:56). -/
  E_flat : ∀ X, E X 1 = 0
  /-- "For every link~$e$ and every $j\le6$, $\sum_{X\ni e}\exp\big(\frac{c\,\mathrm{diam}(X)}
  {(\log\alpha)^2}\big)\,\tau^j\,\|D^jE_X\|_\infty\le\alpha^{-1-c}$" (sections/02-construction.tex:56-58). -/
  E_bound : ∀ (e : Link (Torus L)) (j : ℕ), j ≤ 6 →
    (∑ X ∈ Finset.univ.filter (fun X : Finset (Link (Torus L)) => e ∈ X),
      ENNReal.ofReal (Real.exp (c * sdiam X / Real.log α ^ 2) * τ ^ j) * supDeriv (E X) X j)
      ≤ ENNReal.ofReal (α ^ (-1 - c))
  /-- "If the diameter of $X$ is at most one tenth of the side of~$\Lambda$, we may regard $X$ as a
  set of links of~$\Z^4$. In this case the second derivative of $E_X$ at the flat field vanishes on
  every pair of fields whose components are affine functions on~$X$" (sections/02-construction.tex:60). The
  lift is taken relative to any link `e₀` of `X`; the affine fields do not depend on that choice. -/
  E_affine : ∀ X : Finset (Link (Torus L)), 10 * sdiam X ≤ (L : ℕ) → ∀ e₀ ∈ X,
    ∀ A A' : X → Lie N, IsAffineLift e₀ A → IsAffineLift e₀ A' →
      derivX (E X) X 1 2 ![A, A'] = 0
  /-- (iv) "The function $H-S$ is constant on the set of fields with $|U(p)|\le\tau$ for all~$p$"
  (sections/02-construction.tex:62). -/
  HS_const : ∃ k : ℝ, ∀ U, (∀ p, absSU (hol U p) ≤ τ) →
    H U - (α * W.onTorus U + ∑ X, E X U) = k
  /-- (e.largeone) "$H(U)-H(1)\ge S(U)-S(1)-C\alpha^2\,\#\{p:|U(p)|>\tau\}$" (sections/02-construction.tex:65). -/
  large_one : ∀ U, H U - H 1 ≥ (α * W.onTorus U + ∑ X, E X U) -
      (α * W.onTorus (L := L) 1 + ∑ X, E X 1) -
      C * α ^ 2 * ((Finset.univ.filter fun p => τ < absSU (hol U p)).card : ℝ)
  /-- (e.largetwo) "$H(U)-H(1)\ge c\,\alpha\sum_p\min\{|U(p)|^2,\tau|U(p)|\}-\alpha^{-c}\,|\Lambda|$"
  (sections/02-construction.tex:67); `|Λ|` is the number of points of the torus. -/
  large_two : ∀ U, H U - H 1 ≥
    c * α * ∑ p, min (absSU (hol U p) ^ 2) (τ * absSU (hol U p)) -
      α ^ (-c) * (Fintype.card (Pt (Torus L)) : ℝ)

/-- `H` is an admissible energy with coefficient `α`, with the constants `c`, `C`, `C_j`
(sections/02-construction.tex:42). -/
def IsAdmissible (c C : ℝ) (Cj : ℕ → ℝ) {L : ℕ+} (α : ℝ) (H : Field (Torus L) (SU N) → ℝ) :
    Prop :=
  Nonempty (AdmissibleData N c C Cj L α H)

end YMFlow
