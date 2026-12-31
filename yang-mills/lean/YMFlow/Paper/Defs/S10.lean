module

public import YMFlow.Paper.Defs.Contraction
public import YMFlow.Paper.Defs.S9
public import YMFlow.M1.Defs.Nodes

/-!
# Further objects of Section 10: the function (e.onestep) and `Ξ_{m+1}`

The paper, sections/10-contraction.tex and 04-energy.tex:177-185. For weakly local actions (
`WeaklyLocal`, Definition d.weaklylocal) on `ℤ⁴`, "only the derivatives of order at least one are used,
and the expectation is taken of these derivatives" (04:185). So the expectation `E[𝓡_m(J_mB + Z_m)]` enters
through the derivatives
`D^l_B E[𝓡_m(J_mB+Z_m)][δ_{e_1}X_1,…] = Σ_𝔯 Σ_{e'} Π_i J_m(e'_i, e_i) E[D^l𝔯(J_mB+Z_m)(e')[X]]`,
a sum over the terms `𝔯` of `𝓡_m`. Each term depends on the links of a finite set, so its expectation
is that of a finite-dimensional Gaussian vector (`gaussExpOn`).

* `onestepDeriv`: the derivatives of order `l ≥ 1` of the function (e.onestep) (04:180), and its norm
  `‖·‖_D` (10:33, "the norm~$\|\cdot\|_D$ of the function~\eqref{e.onestep} of~$B$, taken with~$\beta_m$",
  M1 `normDOf`);
* `XiDeriv`: `Ξ_{m+1}(B) = D³𝓡_{m+1}(B) - J_m^* E[D³𝓡_m(J_mB+Z_m)]` (e.third) (10:134-139) at the fields
  of polynomial growth.
The linear objects are M1 `Kseq`, `Jseq`, `Gseq` (`K_m`, `J_m`, `Γ_m`).

* `PsiDerivZ`: the derivatives of order `l ≥ 1` of the function `Ψ` of (e.comparison) on `ℤ⁴` (09:297-309;
  on `ℤ⁴`), at fields of `ℤ⁴`, by the same convention, and its norm `psiNormD`.

Conditions, asserted by the statements: the covariances are positive semidefinite (the
Gaussian law of `PsiDerivZ` is M1 `IsCentredGaussianField`, whose covariance matrices are), the local
derivatives are integrable, the rows of `J` and `K` are absolutely summable against the field (`Kern.act`,
`quadDeriv`), `β_m ≥ 3`, and the orders are `1 ≤ l ≤ 3`.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory

namespace YMFlow

variable {N : ℕ}

/-- The covariance matrix on the coordinates `(e, α)`, `e ∈ S`, of the field with covariance `Γ` on each
component (as M1 `covMatT`). -/
def covMatOn (Γ : Kern) (S : Finset (Link ℤ)) : Matrix (S × LieIdx N) (S × LieIdx N) ℝ :=
  fun p q => if p.2 = q.2 then Γ p.1.1 q.1.1 else 0

/-- The field of `ℤ⁴` with the coordinates `x` on the links of `S` and zero elsewhere. -/
def fieldOnCoord (S : Finset (Link ℤ)) (x : EuclideanSpace ℝ (S × LieIdx N)) : Field ℤ (Lie N) :=
  fun e => if h : e ∈ S then ∑ a, x (⟨e, h⟩, a) • lieBasis N a else 0

/-- The expectation `E[g(Z)]` of the centred Gaussian field `Z` on `ℤ⁴` with covariance `Γ` on each
component (M1 `IsCentredGaussianField`, `scalarCov`) for a function `g` of the links of the finite set
`S`: the integral over the Gaussian vector of the coordinates on `S`. It is the paper's expectation when
`Γ` is positive semidefinite on `S` (else Mathlib's Gaussian is a Dirac fallback), `g` depends only on
the links of `S` and is integrable. -/
def gaussExpOn (Γ : Kern) (S : Finset (Link ℤ)) (g : Field ℤ (Lie N) → ℝ) : ℝ :=
  ∫ x, g (fieldOnCoord S x) ∂(multivariateGaussian 0 (covMatOn (N := N) Γ S))

/-- The summand of the derivative of `B ↦ E[𝓡(JB+Z)]`: the term `t` of `𝓡`, the fine links `e'`. -/
def gaussDerivTerm {β : ℝ} (R : WeaklyLocal N β) (Γ J : Kern) {l : ℕ} (B : Field ℤ (Lie N))
    (es : Fin l → Link ℤ) (Xs : Fin l → Lie N) (t : Pt ℤ × Finset (Link ℤ)) (e' : Fin l → Link ℤ) : ℝ :=
  (∏ i, J (e' i) (es i)) *
    gaussExpOn Γ (shiftLinks t.1 t.2) fun Z => dirDeriv (R.term t) (J.act B + Z) e' Xs

/-- The derivative of order `l` of `B ↦ E[𝓡(JB+Z)]` at `B` in the directions `X_i` at the coarse links
`e_i`, the expectation taken of the derivatives (04:185): `Σ_t Σ_{e'} Π_i J(e'_i,e_i) E[D^l 𝔯_t(JB+Z)]`.
A `tsum`; the paper's object when the double sum converges absolutely (`GaussDerivSummable`), as it does
for weakly local actions and exponentially decaying `J`, `Γ` at fields of polynomial growth. -/
def WeaklyLocal.gaussDeriv {β : ℝ} (R : WeaklyLocal N β) (Γ J : Kern) {l : ℕ} (B : Field ℤ (Lie N))
    (es : Fin l → Link ℤ) (Xs : Fin l → Lie N) : ℝ :=
  ∑' p : (Pt ℤ × Finset (Link ℤ)) × (Fin l → Link ℤ), gaussDerivTerm R Γ J B es Xs p.1 p.2

/-- The double sum of `WeaklyLocal.gaussDeriv` converges absolutely. -/
def GaussDerivSummable {β : ℝ} (R : WeaklyLocal N β) (Γ J : Kern) {l : ℕ} (B : Field ℤ (Lie N))
    (es : Fin l → Link ℤ) (Xs : Fin l → Lie N) : Prop :=
  Summable fun p : (Pt ℤ × Finset (Link ℤ)) × (Fin l → Link ℤ) => |gaussDerivTerm R Γ J B es Xs p.1 p.2|

/-- The derivatives of order `l ≥ 1` of `B ↦ ⟨B, KB⟩` (only these are used, 04:185): for `l = 1`,
`Σ_f (K(e_1,f) + K(f,e_1)) ⟨X_1, B_f⟩` (a `tsum`, the paper's when the weighted row sums
`Σ_f (|K(e_1,f)| + |K(f,e_1)|) ‖B_f‖` converge: for bounded `B` the
plain row sums suffice, for `B` of polynomial growth the weight is needed); for `l = 2`,
`(K(e_1,e_2) + K(e_2,e_1)) ⟨X_1, X_2⟩`; zero for `l ≥ 3`. -/
def quadDeriv (K : Kern) (B : Field ℤ (Lie N)) : (l : ℕ) → (Fin l → Link ℤ) → (Fin l → Lie N) → ℝ
  | 1, es, Xs => ∑' f, (K (es 0) f + K f (es 0)) * inner ℝ (Xs 0) (B f)
  | 2, es, Xs => (K (es 0) (es 1) + K (es 1) (es 0)) * inner ℝ (Xs 0) (Xs 1)
  | _, _, _ => 0

/-- **The derivatives of the function (e.onestep)** (04:180) of order `l ≥ 1`:
`B ↦ 𝓡_{m+1}((β_{m+1}/β_m)^{1/2}B) - E[𝓡_m(J_mB+Z_m)] + (λ_m/2)⟨B,K_{m+1}B⟩`, for weakly local actions
`R0 = 𝓡_m` (parameter `β_m`) and `R1 = 𝓡_{m+1}` (parameter `β_{m+1}`), with `J_m`, `Γ_m`, `K_{m+1}` of M1.
The first term has the derivative `(β_{m+1}/β_m)^{l/2} D^l𝓡_{m+1}` at the rescaled field. -/
def onestepDeriv (p : BlockParams) (m : ℕ) {βm βm1 : ℝ} (lam : ℝ) (R0 : WeaklyLocal N βm)
    (R1 : WeaklyLocal N βm1) {l : ℕ} (B : Field ℤ (Lie N)) (es : Fin l → Link ℤ) (Xs : Fin l → Lie N) :
    ℝ :=
  (βm1 / βm) ^ ((l : ℝ) / 2) * R1.deriv ((βm1 / βm) ^ ((1 : ℝ) / 2) • B) es Xs -
    R0.gaussDeriv (Gseq p m) (Jseq p m) B es Xs + lam / 2 * quadDeriv (Kseq p (m + 1)) B l es Xs

/-- **The norm `‖·‖_D` of the function (e.onestep), taken with `β_m`** (t.contraction (iii), 10:33; (e.norm)
04:56-61 through M1 `normDOf`): the largest over the orders `1, 2, 3` of the weighted sums of the sizes of
the derivatives at the fields with `|B| ≤ (log β_m)^D`, the size of a derivative being its largest
coefficient in the orthonormal basis (`coordDerivMax`, 04:61, with the convention of
`WeaklyLocal.normD` and `Flow.remNormD`). -/
def onestepNorm (p : BlockParams) (m : ℕ) {βm βm1 : ℝ} (lam : ℝ) (R0 : WeaklyLocal N βm)
    (R1 : WeaklyLocal N βm1) (D : ℝ) : ENNReal :=
  normDOf (fun _ B es => coordDerivMax fun Xs => onestepDeriv p m lam R0 R1 B es Xs) βm D

/-- A field of `ℤ⁴` has at most polynomial growth (10:134): `|B|_{e,D} < ∞` for some `D` and `e` (
`weightedSup`). -/
def HasPolyGrowth (B : Field ℤ (Lie N)) : Prop := ∃ (D : ℝ) (e : Link ℤ), weightedSup B e D ≠ ⊤

/-- **`Ξ_{m+1}(B)`** (e.third) (10:134-139) at the links `e_1, e_2, e_3` and the directions `X_i`:
`D³𝓡_{m+1}(B) - J_m^* E[D³𝓡_m(J_mB+Z_m)]`, where `J_m^*F = F(J_m·, J_m·, J_m·)`; for `B` of polynomial
growth (`HasPolyGrowth`), and the sums converge absolutely there (`GaussDerivSummable`). -/
def XiDeriv (p : BlockParams) (m : ℕ) {βm βm1 : ℝ} (R0 : WeaklyLocal N βm) (R1 : WeaklyLocal N βm1)
    (B : Field ℤ (Lie N)) (es : Fin 3 → Link ℤ) (Xs : Fin 3 → Lie N) : ℝ :=
  R1.deriv B es Xs - R0.gaussDeriv (Gseq p m) (Jseq p m) B es Xs

/-! ## The function `Ψ` of (e.comparison) on `ℤ⁴` -/

section Psi

variable {ε c : ℝ} {Cj : ℕ → ℝ}

/-- The summand of the derivative of `B ↦ E[𝓡(JB+Z)]` for the remainder `𝓡` of the data (e.data) on `ℤ⁴`
(`Flow.remTerm`, 09:15, 04:16): the term `i` of `𝓡`, the fine links `e'`, the coarse links `e`, with
`Π_r J(e'_r, e_r)` and the expectation of the derivative of the term at `JB + Z` over the Gaussian field `Z`
on `ℤ⁴`, realised by `(P, Z)` (the expectation of a term depends only on the law of `Z` at its finitely
many links, so on no other property of `(P, Z)`). -/
def remGaussTerm {K : Construction N ε} (F : Flow K) (m : ℕ) (hm : F.Def m) {q : ℕ}
    (W : Fin (q + 1) → LocalAction N c Cj) {Ω₀ : Type} [MeasurableSpace Ω₀] (P : Measure Ω₀)
    (Z : Ω₀ → Field ℤ (Lie N)) (J : Kern) {l : ℕ} (B : Field ℤ (Lie N)) (es : Fin l → Link ℤ)
    (Xs : Fin l → Lie N) (i : F.RemIdx m q) (e' : Fin l → Link ℤ) : ℝ :=
  (∏ r, J (e' r) (es r)) * ∫ ω, dirDeriv (F.remTerm m hm q W i) (J.act B + Z ω) e' Xs ∂P

/-- **The derivatives of order `l ≥ 1` of `Ψ` on `ℤ⁴`** (e.comparison) (09:297-309, "Here $K'$, $J$, $Z$ and the
polynomials~$P_j$ are those on~$\Z^4$") at a coarse field `B` of `ℤ⁴`, in the
directions `X_r` at the coarse links `e_r`: `Ψ` is a formal sum on `ℤ⁴`, used through its derivatives at given
links (04:16, 04:185, d.order, p.comparison Step 1 at `B°` on `ℤ⁴`), and each of its four parts is
differentiated term by term:
* `S̄_{m+1}(exp(β_m^{-1/2}B))`: the termwise derivatives of the cover terms of `S̄_{m+1}` (`Flow.sbarTerm`);
* `-½⟨B,K'B⟩`: `-½ quadDeriv` with `K' = Kern.prime` of `K = D²W_0(1)`;
* `-Σ_{j=1}^n β_m^{-j/2}P_j(B)`: `PjDerivZ` of the heat recursion on `ℤ⁴` with `G_{h,l} = D^lW_h(1)`;
* `-E[𝓡(JB+Z)]`: `Σ_i Σ_{e'} Π_r J(e'_r,e_r) E[D^l𝔯_i(JB+Z)(e')[X]]` (`remGaussTerm`), with `J = Kern.jmap`,
  and `Z` realised by `(P, Z)`, a centred Gaussian field with covariance `Kern.gamma` on each component
  (M1 `IsCentredGaussianField P Z (scalarCov Γ)`, which statements assert).
These are the paper's derivatives under `PsiDerivSummable` (absolute convergence, with `HeatConvZ`) and
the conditions of the module doc. -/
def PsiDerivZ {K : Construction N ε} (F : Flow K) (m : ℕ) (hm1 : F.Def (m + 1)) {q : ℕ}
    (W : Fin (q + 1) → LocalAction N c Cj) (H : HaarChart N) (n : ℕ) {Ω₀ : Type} [MeasurableSpace Ω₀]
    (P : Measure Ω₀) (Z : Ω₀ → Field ℤ (Lie N)) {l : ℕ} (B : Field ℤ (Lie N)) (es : Fin l → Link ℤ)
    (Xs : Fin l → Lie N) : ℝ :=
  (∑' i, dirDeriv (F.sbarTerm (m + 1) hm1 (F.βs m ^ (-(1 : ℝ) / 2)) i) B es Xs) -
    (1 / 2) * quadDeriv ((W 0).kernel.prime K.params) B l es Xs -
    ∑ j ∈ Finset.Icc 1 n, F.βs m ^ (-(j : ℝ) / 2) *
      PjDerivZ K H q (W 0).kernel (actionForms W) j B es Xs -
    ∑' p : F.RemIdx m q × (Fin l → Link ℤ),
      remGaussTerm F m hm1.prev W P Z ((W 0).kernel.jmap K.params) B es Xs p.1 p.2

/-- The sums of `PsiDerivZ` converge absolutely at `(B, e, X)`: the termwise derivatives of `S̄_{m+1}`, the
row sums of `K'` and `J` against `B` (weighted by `‖B_f‖`, so that they converge for fields of polynomial
growth, 10:134), the heat recursion on `ℤ⁴` up to the weight `n` and the sums
in its seeds (`HeatConvZ`, so that no inner sum of `PjDerivZ` is a `tsum` default), the
sums of `PjDerivZ`, and the double sum of `remGaussTerm`, whose integrands are integrable. -/
def PsiDerivSummable {K : Construction N ε} (F : Flow K) (m : ℕ) (hm1 : F.Def (m + 1)) {q : ℕ}
    (W : Fin (q + 1) → LocalAction N c Cj) (H : HaarChart N) (n : ℕ) {Ω₀ : Type} [MeasurableSpace Ω₀]
    (P : Measure Ω₀) (Z : Ω₀ → Field ℤ (Lie N)) {l : ℕ} (B : Field ℤ (Lie N)) (es : Fin l → Link ℤ)
    (Xs : Fin l → Lie N) : Prop :=
  (Summable fun i => |dirDeriv (F.sbarTerm (m + 1) hm1 (F.βs m ^ (-(1 : ℝ) / 2)) i) B es Xs|) ∧
  (∀ e, Summable fun f =>
    (|(W 0).kernel.prime K.params e f| + |(W 0).kernel.prime K.params f e|) * ‖B f‖) ∧
  (∀ e, Summable fun f => ‖(W 0).kernel.jmap K.params e f • B f‖) ∧
  HeatConvZ K H q (W 0).kernel (actionForms W) n ∧
  (∀ j ∈ Finset.Icc 1 n, ∀ d, (heatOut (gammaZ K (W 0).kernel) (jZ K (W 0).kernel)
      (seedZ K H q (actionForms W)) j d).PolyDerivSummable B es Xs) ∧
  (∀ (i : F.RemIdx m q) (e' : Fin l → Link ℤ), Integrable (fun ω =>
      dirDeriv (F.remTerm m hm1.prev q W i) (((W 0).kernel.jmap K.params).act B + Z ω) e' Xs) P) ∧
  Summable fun p : F.RemIdx m q × (Fin l → Link ℤ) =>
    |remGaussTerm F m hm1.prev W P Z ((W 0).kernel.jmap K.params) B es Xs p.1 p.2|

/-- The norm `‖Ψ‖_D` (e.norm) of the function (e.comparison) on `ℤ⁴`, taken with `β_m` (04:63-66, "For functions
of the fields at scale~$\ell_{m+1}$ … the norm is still taken with~$\beta_m$"; M1 `normDOf`,
`coordDerivMax`), from the derivatives `PsiDerivZ`. -/
def psiNormD {K : Construction N ε} (F : Flow K) (m : ℕ) (hm1 : F.Def (m + 1)) {q : ℕ}
    (W : Fin (q + 1) → LocalAction N c Cj) (H : HaarChart N) (n : ℕ) {Ω₀ : Type} [MeasurableSpace Ω₀]
    (P : Measure Ω₀) (Z : Ω₀ → Field ℤ (Lie N)) (D : ℝ) : ENNReal :=
  normDOf (fun _ B es => coordDerivMax fun Xs => PsiDerivZ F m hm1 W H n P Z B es Xs) (F.βs m) D

end Psi

end YMFlow
