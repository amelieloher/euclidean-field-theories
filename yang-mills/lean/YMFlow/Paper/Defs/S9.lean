module

public import YMFlow.Paper.Defs.S8
public import YMFlow.M1.Defs.FlowData
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Further objects of Section 9

The paper, sections/09-onestep.tex. The Gaussian step on a fine torus of side `Lf` over a coarse torus
of side `Lc` is given by its covariance `Γ` and its map `J` (in the paper `Γ^Λ` and `J^Λ` for
`K = D²W_0(1)`, M1 `gammaT`, `jmapT`, 09:22); the expectation over `Z` is that of the Gaussian field with
covariance `Γ` on each component (M1 `gaussExpT`, and `gaussExpV` below for values in a vector space).

* `f^ϑ`, `(∂_e f)^ϑ`, `f_{[e]}` (09:110-117), `𝖷^f` (09:129), `φ_f` (09:131), `𝓜_G f` (09:135),
  `F_e` (09:204);
* the norm `‖·‖_{p,𝒰}` (09:106);
* the remainder `𝓡` of the data (e.data) (09:15);
* the formal average `⟨f⟩_j` (e.formalaverage) (09:233-236) on the torus: the coefficient of `s^j` of
  the quotient of two formal power series. The recursion (e.formalrec) (09:238-241) is derived in the
  paper and is a statement here. Its conditions are named: the covariance is positive
  semidefinite (`CovPSDT`) and the products are integrable (`FormalIntegrable`);
* `Ψ^Λ` (e.comparison) (09:303-309, 09:322) on the torus (`PsiT`), and the terms of `S̄_m` as a formal sum on
  `ℤ⁴` (`Flow.sbarTerm`); the derivatives of `Ψ` on `ℤ⁴` are in `S10` (`PsiDerivZ`).

Derivatives in the fine field are the gradients of M1 (`coordGrad`, for the inner product of the Lie
algebra).
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory

namespace YMFlow

variable {N : ℕ} {ε c : ℝ} {Cj : ℕ → ℝ} {Lc Lf : ℕ+}

/-- The expectation of a function with values in a normed space of the centred Gaussian field on a torus
with covariance `Γ` on each component (the vector version of M1 `gaussExpT`). A Bochner integral (`E` is a
real Banach space at every use: `ℝ`, `𝔰𝔲(N)`); it is the paper's expectation when `Γ` is positive
semidefinite (`CovPSDT`, so Mathlib's Gaussian is not its Dirac fallback) and `g` is measurable and
integrable, in particular for continuous `g` which grow at most polynomially (09:110), the case at every
use; statements assert these conditions. -/
def gaussExpV {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {L : ℕ+}
    (Γ : Link (Torus L) → Link (Torus L) → ℝ) (g : Field (Torus L) (Lie N) → E) : E :=
  ∫ x, g (fieldOfCoord x) ∂(multivariateGaussian 0 (covMatT (N := N) Γ))

/-- **The covariance `Γ` of a Gaussian step on a torus is positive semidefinite** on the coordinates (M1
`covMatT`): then M1 `gaussExpT` and `gaussExpV` are expectations of the
centred Gaussian field with covariance `Γ` on each component, not of Mathlib's Dirac fallback. For `Γ^Λ`
(M1 `gammaT`) it is l.fluctuation (vi) (08:77-79, a statement). -/
def CovPSDT (N : ℕ) {L : ℕ+} (Γ : Link (Torus L) → Link (Torus L) → ℝ) : Prop :=
  (covMatT (N := N) Γ).PosSemidef

/-- `JB`, `(JB)_e = Σ_f J(e,f) B_f` on a torus. -/
def applyJT (J : Link (Torus Lf) → Link (Torus Lc) → ℝ) (B : Field (Torus Lc) (Lie N)) :
    Field (Torus Lf) (Lie N) := fun e => ∑ f, J e f • B f

/-- The argument `ϑA + (1-ϑ)JB + (1-ϑ²)^{1/2} Z` of `f^ϑ` (09:112). -/
def thetaArg (J : Link (Torus Lf) → Link (Torus Lc) → ℝ) (ϑ : ℝ) (A : Field (Torus Lf) (Lie N))
    (B : Field (Torus Lc) (Lie N)) (Z : Field (Torus Lf) (Lie N)) : Field (Torus Lf) (Lie N) :=
  ϑ • A + (1 - ϑ) • applyJT J B + Real.sqrt (1 - ϑ ^ 2) • Z

/-- `f^ϑ(A,B) = E[f(ϑA + (1-ϑ)JB + (1-ϑ²)^{1/2}Z, B)]` (09:112), `0 ≤ ϑ ≤ 1`, for `f` measurable with
polynomial growth (09:110) and a fine field `A` which vanishes on `𝒯` (09:110, "a fine field which vanishes
on~$\mathcal T$"; `Γ^Λ` and `J^Λ` vanish on `𝒯`, so the argument does too). Statements assert these
conditions; `gradTheta`, `fBracket`, `XfField`, `phiF` and `MG` are read under the same ones, with the
gradients at links `e ∉ 𝒯`. -/
def fTheta (Γ : Link (Torus Lf) → Link (Torus Lf) → ℝ) (J : Link (Torus Lf) → Link (Torus Lc) → ℝ)
    (f : Field (Torus Lf) (Lie N) → Field (Torus Lc) (Lie N) → ℝ) (ϑ : ℝ) (A : Field (Torus Lf) (Lie N))
    (B : Field (Torus Lc) (Lie N)) : ℝ :=
  gaussExpT (N := N) Γ fun Z => f (thetaArg J ϑ A B Z) B

/-- `(∂_e f)^ϑ(A,B)` (09:114), with the gradient `∂_e f ∈ 𝔰𝔲(N)` in the fine field (M1 `coordGrad`). -/
def gradTheta (Γ : Link (Torus Lf) → Link (Torus Lf) → ℝ) (J : Link (Torus Lf) → Link (Torus Lc) → ℝ)
    (f : Field (Torus Lf) (Lie N) → Field (Torus Lc) (Lie N) → ℝ) (e : Link (Torus Lf)) (ϑ : ℝ)
    (A : Field (Torus Lf) (Lie N)) (B : Field (Torus Lc) (Lie N)) : Lie N :=
  gaussExpV Γ fun Z => coordGrad (fun A' => f A' B) (thetaArg J ϑ A B Z) e

/-- `f_{[e]} = ∫_0^1 (∂_e f)^ϑ dϑ` (09:115-117), for `e ∉ 𝒯` and `f` with two continuous derivatives in
the fine field which grow at most polynomially (09:110). -/
def fBracket (Γ : Link (Torus Lf) → Link (Torus Lf) → ℝ) (J : Link (Torus Lf) → Link (Torus Lc) → ℝ)
    (f : Field (Torus Lf) (Lie N) → Field (Torus Lc) (Lie N) → ℝ) (e : Link (Torus Lf))
    (A : Field (Torus Lf) (Lie N)) (B : Field (Torus Lc) (Lie N)) : Lie N :=
  ∫ ϑ in (0 : ℝ)..1, gradTheta Γ J f e ϑ A B

/-- `𝖷^f_e = Σ_{e'} Γ(e,e') f_{[e']}` (09:129). -/
def XfField (Γ : Link (Torus Lf) → Link (Torus Lf) → ℝ) (J : Link (Torus Lf) → Link (Torus Lc) → ℝ)
    (f : Field (Torus Lf) (Lie N) → Field (Torus Lc) (Lie N) → ℝ) (A : Field (Torus Lf) (Lie N))
    (B : Field (Torus Lc) (Lie N)) : Field (Torus Lf) (Lie N) := fun e =>
  ∑ e', Γ e e' • fBracket Γ J f e' A B

/-- `φ_f = ∫_0^1 (f^ϑ - f^0) dϑ/ϑ` (09:131); the integrand is `O(ϑ)` near `0` (09:133), so the integral is
a genuine one (the value of the integrand at the single point `ϑ = 0` does not matter). -/
def phiF (Γ : Link (Torus Lf) → Link (Torus Lf) → ℝ) (J : Link (Torus Lf) → Link (Torus Lc) → ℝ)
    (f : Field (Torus Lf) (Lie N) → Field (Torus Lc) (Lie N) → ℝ) (A : Field (Torus Lf) (Lie N))
    (B : Field (Torus Lc) (Lie N)) : ℝ :=
  ∫ ϑ in (0 : ℝ)..1, (fTheta Γ J f ϑ A B - fTheta Γ J f 0 A B) / ϑ

/-- `𝓜_G f = 𝖷^f · ∂G = Σ_{e,e'} Γ(e,e') f_{[e]} · ∂_{e'}G` (09:135), for a second function `G` of a
fine and a coarse field. -/
def MG (Γ : Link (Torus Lf) → Link (Torus Lf) → ℝ) (J : Link (Torus Lf) → Link (Torus Lc) → ℝ)
    (G f : Field (Torus Lf) (Lie N) → Field (Torus Lc) (Lie N) → ℝ) (A : Field (Torus Lf) (Lie N))
    (B : Field (Torus Lc) (Lie N)) : ℝ :=
  ∑ e, ∑ e', Γ e e' * inner ℝ (fBracket Γ J f e A B) (coordGrad (fun A' => G A' B) A e')

/-- `F_e` (09:204): the supremum of `|f_{[e]}|` and of `|∂_{e'} f_{[e]}|` (the norm of the derivative of
`f_{[e]}` with respect to `A_{e'}`, a linear map of the Lie algebra) over the free links `e' ∉ 𝒯` and the
fine fields `A` which vanish on `𝒯` (M1 `inTreeT`; 09:110, 09:204: `f` is a function of these fields, so
its values elsewhere must not enter) and the coarse fields `B`
with `|A|, |B| ≤ ρ`; the paper takes `ρ = 2(log β_m)^{2D+7}` and `e ∉ 𝒯`. In `[0, ∞]`. -/
def FeSup (b : ℕ) (Γ : Link (Torus Lf) → Link (Torus Lf) → ℝ) (J : Link (Torus Lf) → Link (Torus Lc) → ℝ)
    (f : Field (Torus Lf) (Lie N) → Field (Torus Lc) (Lie N) → ℝ) (ρ : ℝ) (e : Link (Torus Lf)) :
    ENNReal :=
  ⨆ (e' : Link (Torus Lf)) (_ : ¬ inTreeT b e') (A : Field (Torus Lf) (Lie N))
    (_ : ∀ e'', inTreeT b e'' → A e'' = 0) (B : Field (Torus Lc) (Lie N))
    (_ : ∀ e'', ‖A e''‖ ≤ ρ) (_ : ∀ f', ‖B f'‖ ≤ ρ),
    max (‖fBracket Γ J f e A B‖₊ : ENNReal)
      (‖fderiv ℝ (fun X : Lie N => fBracket Γ J f e (A + atLink e' X) B) 0‖₊ : ENNReal)

/-- `‖Z‖_{p,𝒰}`, the norm in `L^p(P[·|𝒰])` of a function of `U_{m+1}` (09:106):
`((∫_𝒰 |Z|^p dP) / P(𝒰))^{1/p}`, `p ≥ 1`, in `[0, ∞]`. The paper's norm for a measurable event `𝒰` with
`0 < P(𝒰) < ∞` and a measurable `Z` (09:106, 09:233-241: the events of (e.event) have positive probability);
at `P(𝒰) = 0` it is `0`. Statements assert these conditions. -/
def normPU {X : Type} [MeasurableSpace X] (P : Measure X) (𝒰 : Set X) (p : ℝ) (Z : X → ℝ) : ENNReal :=
  ((∫⁻ V in 𝒰, ‖Z V‖ₑ ^ p ∂P) / P 𝒰) ^ (1 / p)

/-- The remainder `𝓡(A) = S̄_m(U) - Σ_{h=0}^q β_m^{1-h} W_h(U)`, `U = exp(sA)`, `s = β_m^{-1/2}` (e.data)
(09:15), for the local actions `W_0, …, W_q` of the data (M1 `Flow.Sbar`, Core `LocalTerms.onTorus`). -/
def remainderR {K : Construction N ε} (F : Flow K) (m : ℕ) (hm : F.Def m) {q : ℕ}
    (W : Fin (q + 1) → LocalAction N c Cj) (A : Field (Torus (F.side m)) (Lie N)) : ℝ :=
  F.Sbar m hm (expField (F.βs m ^ (-(1 : ℝ) / 2) • A)) -
    ∑ h : Fin (q + 1), F.βs m ^ ((1 : ℝ) - h) * (W h).onTorus (expField (F.βs m ^ (-(1 : ℝ) / 2) • A))

/-! ## The formal average -/

/-- The coefficient of `s^k` of the formal series `E[f(JB+Z,B) exp(-Σ_{j≥1} s^j Y_j(JB+Z,B))]`:
`Σ_{v ≤ k} ((-1)^v/v!) Σ_{j_1+⋯+j_v = k, j_i ≥ 1} E[f Π_i Y_{j_i}]` (`sumCompositions`). -/
def formalNum (Γ : Link (Torus Lf) → Link (Torus Lf) → ℝ) (J : Link (Torus Lf) → Link (Torus Lc) → ℝ)
    (Y : ℕ → Field (Torus Lf) (Lie N) → Field (Torus Lc) (Lie N) → ℝ)
    (f : Field (Torus Lf) (Lie N) → Field (Torus Lc) (Lie N) → ℝ) (k : ℕ) (B : Field (Torus Lc) (Lie N)) :
    ℝ :=
  ∑ v ∈ Finset.range (k + 1), ((-1 : ℝ) ^ v / v.factorial) *
    sumCompositions v k fun js =>
      gaussExpT (N := N) Γ fun Z => f (applyJT J B + Z) B * ∏ i, Y (js i) (applyJT J B + Z) B

/-- **The products of `formalNum` are integrable** up to the order `n` at the coarse field `B` (09:233, "for
polynomials~$f$ all expectations are finite"): for every `v ≤ n` and every
choice of the indices `j_1, …, j_v` with `j_i ≥ 1` and `j_1 + … + j_v ≤ n` (the weights that the order `n`
reads), the functions `Z ↦ f(JB+Z,B) Π_i Y_{j_i}(JB+Z,B)` and
`Z ↦ Π_i Y_{j_i}(JB+Z,B)` (for the denominator, `f = 1`) are integrable for the Gaussian law of the
coordinates with covariance `Γ` on each component (the law of M1 `gaussExpT`). Under it and `CovPSDT N Γ`,
`formalNum` and `formalAvgT` up to the order `n` are the paper's. -/
def FormalIntegrable (Γ : Link (Torus Lf) → Link (Torus Lf) → ℝ) (J : Link (Torus Lf) → Link (Torus Lc) → ℝ)
    (Y : ℕ → Field (Torus Lf) (Lie N) → Field (Torus Lc) (Lie N) → ℝ)
    (f : Field (Torus Lf) (Lie N) → Field (Torus Lc) (Lie N) → ℝ) (n : ℕ) (B : Field (Torus Lc) (Lie N)) :
    Prop :=
  ∀ v ≤ n, ∀ js : Fin v → ℕ, (∀ i, 1 ≤ js i) → ∑ i, js i ≤ n →
    Integrable (fun x => f (applyJT J B + fieldOfCoord x) B * ∏ i, Y (js i) (applyJT J B + fieldOfCoord x) B)
      (multivariateGaussian 0 (covMatT (N := N) Γ)) ∧
    Integrable (fun x => ∏ i, Y (js i) (applyJT J B + fieldOfCoord x) B)
      (multivariateGaussian 0 (covMatT (N := N) Γ))

/-- **The formal average `⟨f⟩_j`** (e.formalaverage) (09:233-236): the coefficient of `s^j` in the quotient
`E[f e^{-Σ s^jY_j}] / E[e^{-Σ s^jY_j}]` of formal power series, by the division of series:
`⟨f⟩_j = num_j(f) - Σ_{i=1}^j num_i(1) ⟨f⟩_{j-i}` (the constant coefficient of the denominator is one).
For polynomials `f` (09:233) all expectations are finite; the paper's object for `j ≤ n` under
`CovPSDT N Γ` and `FormalIntegrable Γ J Y f n B`, which statements assert. -/
def formalAvgT (Γ : Link (Torus Lf) → Link (Torus Lf) → ℝ) (J : Link (Torus Lf) → Link (Torus Lc) → ℝ)
    (Y : ℕ → Field (Torus Lf) (Lie N) → Field (Torus Lc) (Lie N) → ℝ)
    (f : Field (Torus Lf) (Lie N) → Field (Torus Lc) (Lie N) → ℝ) : ℕ → Field (Torus Lc) (Lie N) → ℝ
  | j => fun B => formalNum Γ J Y f j B -
      ∑ i : Fin j, formalNum Γ J Y (fun _ _ => 1) (j - i) B * formalAvgT Γ J Y f i B
termination_by j => j

/-! ## The function `Ψ` -/

/-- The forms `G_{h,l} = D^lW_h(1)` of local actions `W_0, …, W_q` (M1 `coverForm`), zero for `l = 0`
and for `h > q`. -/
def actionForms {q : ℕ} (W : Fin (q + 1) → LocalAction N c Cj) (h l : ℕ) : Form N l :=
  if hl : 1 ≤ l then (if hh : h < q + 1 then coverForm (W ⟨h, hh⟩).a l hl else 0) else 0

/-- **`Ψ^Λ`**, the function (e.comparison) (09:303-309) on the coarse torus `Λ_{m+1}` with `K'`, `P_j`, `J` and `Z`
on the torus (Step 1 of the proof of l.onevent, 09:322):
`B ↦ S̄_{m+1}(exp(β_m^{-1/2}B)) - ½⟨B,K'B⟩ - Σ_{j=1}^n β_m^{-j/2} P_j(B) - E[𝓡(JB+Z)]`, with the data
`W_0, …, W_q`, `𝓡` (e.data), `K = D²W_0(1)` (Core `LocalTerms.kernel`) and the chart `H` of Haar measure:
`(K')^Λ` (M1 `primeT`), `P_j` the polynomials (e.cumulants) on the torus (`torusPj`, with the fine side
`F.side m`; the cumulant definition of 08:97, not the recursion `PT`), `J^Λ`, `Γ^Λ`.

It is the paper's `Ψ^Λ` when the fine side is `b` times the coarse side (M1 `Flow.side_succ`), `Γ^Λ` is
positive semidefinite (`CovPSDT`), `Z ↦ 𝓡(J^ΛB + Z)` is integrable for the Gaussian law, and `torusPj` is in
its domain (Formal, module doc); statements assert these conditions.

The paper's `Ψ` itself (09:297, "Here $K'$, $J$, $Z$ and the polynomials~$P_j$ are those on~$\Z^4$") is a
formal sum on the coarse lattice `ℤ⁴`, used through its derivatives of orders `1, 2, 3` at given links
(04:16, 04:185, d.order): `PsiDerivZ` of `S10`. Step 1 of the proof of l.onevent compares
the two (a statement). -/
def PsiT {K : Construction N ε} (F : Flow K) (m : ℕ) (hm1 : F.Def (m + 1)) {q : ℕ}
    (W : Fin (q + 1) → LocalAction N c Cj) (H : HaarChart N) (n : ℕ)
    (B : Field (Torus (F.side (m + 1))) (Lie N)) : ℝ :=
  F.Sbar (m + 1) hm1 (expField (F.βs m ^ (-(1 : ℝ) / 2) • B)) -
    (∑ f, ∑ f', primeT K.params (F.side (m + 1)) (F.side m) (W 0).kernel f f' * inner ℝ (B f) (B f')) / 2 -
    ∑ j ∈ Finset.Icc 1 n, F.βs m ^ (-(j : ℝ) / 2) * torusPj K W H (F.side m) j B -
    gaussExpT (N := N) (gammaT K.params (F.side (m + 1)) (F.side m) (W 0).kernel) fun Z =>
      remainderR F m hm1.prev W (applyJT (jmapT K.params (F.side (m + 1)) (F.side m) (W 0).kernel) B + Z)

/-! ## The cover terms of `S̄_m` -/

namespace Flow

variable {K : Construction N ε} (F : Flow K)

/-- The index set of the terms of `S̄_m` regarded as a formal sum on `ℤ⁴` (04:16): the terms `β_m a'_Y ∘ θ_x`
of `β_m W̃_m` and the retained `E_X` (as in `Flow.RemIdx`, without the actions `W_{m,h}`). -/
abbrev SbarIdx (m : ℕ) : Type :=
  (Pt ℤ × Finset (Link ℤ)) ⊕
    ((PointSym × {X : Finset (Link (Torus (F.side m))) // F.Retained m X}) × (Link (Torus (F.side m)) × Pt ℤ))

/-- The terms of `S̄_m(exp(sA))` as functions of the fields `A` of `ℤ⁴` (04:16, "we regard `S̄_m` as a formal
sum over the points of~$\Z^4$"), for a scale `s`: the first two kinds of terms of `Flow.remTerm`, which
is the case `s = β_m^{-1/2}`; (e.comparison) uses `S̄_{m+1}` with `s = β_m^{-1/2}`. -/
def sbarTerm (m : ℕ) (hm : F.Def m) (s : ℝ) : F.SbarIdx m → Field ℤ (Lie N) → ℝ
  | Sum.inl t, A => F.βs m * F.Wterm m hm t.2 (translate t.1 (expField (s • A)))
  | Sum.inr ⟨⟨σ, X⟩, e₀, y⟩, A =>
      if e₀ ∈ X.1 then
        ((Fintype.card PointSym : ℝ) * X.1.card * ((F.side m : ℕ) : ℝ) ^ 4)⁻¹ *
          (F.adm m hm).E X.1 (pullTorus e₀ (translate y ((σ.toSym : Sym ℤ).pull (expField (s • A)))))
      else 0

end Flow

end YMFlow
