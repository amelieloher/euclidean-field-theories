module

public import YMFlow.Paper.Defs.S6
public import YMFlow.Paper.Defs.HS
public import Mathlib.RingTheory.Polynomial.Chebyshev

/-!
# The objects of Section 13

The paper, sections/13-cube.tex (Lemma 13.2, l.wholetorus, is left out).

* The exponents `θ_0 = 1/36` and `θ = θ_0/(2ς+24)` (13:154-160).
* The filters `χ_j`, `ψ_j` (e.filter) (13:162-176) as the polynomials of the paper, `λ_*` (13:162), their
  values at the operator `K_m` on fields and at `𝒦𝔮 = K_m𝔮 + 𝔮K_m` on matrices (13:178-180).
* The test fields `f_p = curl*1_p`, `f_{p,ξ} = f_p ξ` (13:150-152; M1 `curlTest`), the transverse inverse
  `C_m` of `K_m` (M1 `covKernel`, `Kern.transInv`).
* The tree gauge on a cube rooted at `z` and the variables `Z_e`, `Z_p` (e.rooted) (13:196-205),
  `F_{p,ξ}` (13:219); `pr` is M1 `skewPart` (06:383).
* Matrices indexed by pairs of links and basis elements (13:303-312): the centred quadratic function
  `𝔮°`, the flat Hessian `𝔣 = D²F(1)`, the Hilbert–Schmidt norm, commuting with constant conjugation,
  vanishing on gradients, `𝒲_0^* 𝔪 𝒲_0`.
The functions `Φ_R` (l.quadtransfer) and `F̃` (l.separatedtest) are characterised by their properties;
their existence is the content of those lemmas.
-/

@[expose] public section

noncomputable section

open Polynomial

namespace YMFlow

variable {N : ℕ}

/-! ## Exponents -/

/-- `θ_0 = 1/36` (13:154). -/
def theta0 : ℝ := 1 / 36

/-- `θ = θ_0/(2ς + 24)` (13:156-158), for the exponent `ς ≥ 1` of l.quadtransfer; it is the exponent of
Theorem t.cubeenergy. -/
def thetaOf (ς : ℝ) : ℝ := theta0 / (2 * ς + 24)

/-! ## Filters -/

/-- The polynomial `χ_j` of (e.filter) (13:164-170) in `λ`, for `λ_* > 0` and `j ≥ 2`: with
`λ = λ_* sin²(t/2)`, `cos t = 1 - 2λ/λ_*` and
`(sin(jt/2)/(j sin(t/2)))² = j^{-2} Σ_{|n|<j} (j - |n|) cos(nt)`, `cos(nt) = T_n(cos t)` (Chebyshev), so
`χ_j(λ) = (j^{-2} (j + 2 Σ_{n=1}^{j-1} (j-n) T_n(1 - 2λ/λ_*)))³`; `χ_j(0) = 1`. -/
def chiPoly (lamStar : ℝ) (j : ℕ) : ℝ[X] :=
  (C ((j : ℝ) ^ 2)⁻¹ * (C (j : ℝ) + ∑ n ∈ Finset.Icc 1 (j - 1),
    C (2 * ((j : ℝ) - n)) * (Chebyshev.T ℝ n).comp (1 - C (2 / lamStar) * X))) ^ 3

/-- The polynomial `ψ_j = (1 - χ_j)/λ` of (e.filter) (13:165): the exact quotient by `X` (Mathlib
`Polynomial.divX`), since `χ_j(0) = 1`. -/
def psiPoly (lamStar : ℝ) (j : ℕ) : ℝ[X] := (1 - chiPoly lamStar j).divX

/-- The value `p(T)x = Σ_i p_i T^i x` of a polynomial at a linear operator, on a vector `x`. -/
def polyApply {X : Type} [AddCommGroup X] [Module ℝ X] (p : ℝ[X]) (T : X → X) (x : X) : X :=
  ∑ i ∈ p.support, p.coeff i • T^[i] x

/-- The norm of a kernel as an operator on the square summable fields of `ℤ⁴` (M1 `Memℓ2`, `l2sq`), in
`[0, ∞]`: the supremum over the square summable `A` with `‖A‖ ≤ 1` of `‖KA‖`, where `‖KA‖ = ∞` unless the rows
of `K` are summable against `A` and `KA` is square summable (`l2sq` is `0` on fields
which are not square summable, so an unbounded kernel must not get a finite norm). -/
def Kern.opNormL2 (K : Kern) : ENNReal :=
  haveI := Classical.propDecidable
  ⨆ (A : Field ℤ ℝ) (_ : Memℓ2 A ∧ l2sq A ≤ 1),
    if (∀ e, Summable fun f => K e f * A f) ∧ Memℓ2 (K.act A) then
      ENNReal.ofReal (Real.sqrt (l2sq (K.act A)))
    else ⊤

/-- `λ_*`, twice the supremum over `m` of the operator norm of `K_m` on the square summable fields
(13:162); finite by l.km (ii) (a statement). In `[0, ∞]`; the filters use its real value, which is `0` at
`⊤`, so every statement which reads `λ_*` asserts `lamStarE p ≠ ⊤`. -/
def lamStarE (p : BlockParams) : ENNReal := 2 * ⨆ m, (Kseq p m).opNormL2

/-- Matrices indexed by pairs of links of `ℤ⁴` and elements of the basis of the Lie algebra (13:178). -/
abbrev LMat (N : ℕ) : Type := (Link ℤ × LieIdx N) → (Link ℤ × LieIdx N) → ℝ

/-- `𝒦𝔮 = K_m𝔮 + 𝔮K_m` (13:178), `K_m` acting on the link indices. `tsum`s; they converge absolutely for
square summable `𝔮` and the exponentially decaying `K_m`. -/
def calK (K : Kern) (q : LMat N) : LMat N := fun x y =>
  (∑' f, K x.1 f * q (f, x.2) y) + ∑' f, q x (f, y.2) * K f y.1

/-! ## Test fields and the linear model -/

/-- `f_{p,ξ} = f_p ξ`, `f_p = curl*1_p` (13:150-152; M1 `curlTest`). -/
def testField (p : Plaq ℤ) (ξ : Lie N) : Field ℤ (Lie N) := fun e => curlTest p e • ξ

/-- `C_m`, the transverse inverse of `K_m` on `ℤ⁴` (13:148; l.km (i); M1 `covKernel` of `Kern.transInv`). -/
def Cm (p : BlockParams) (m : ℕ) : Kern := covKernel fun k => (Kseq p m).transInv k

/-! ## The tree gauge on a cube and the rooted variables -/

/-- `U^♮ = g_U U` (13:189-191): the tree gauge of the cube `Y_r` rooted at `z`, `g_U(x) = U[z,x]` along the
ordered paths (M1 `torusTreeGauge`), on a torus of side larger than `4r`. -/
def rootedField {L : ℕ+} (z : Pt (Torus L)) (r : ℕ) (U : Field (Torus L) (SU N)) : Field (Torus L) (SU N) :=
  gaugeAct (torusTreeGauge z r U) U

/-- `Z_e = α^{1/2} pr(U^♮_e)` (e.rooted) (13:198-201) for an internal link `e` of `Y_r`, `α = β_m`. -/
def rootedLink {L : ℕ+} (α : ℝ) (z : Pt (Torus L)) (r : ℕ) (U : Field (Torus L) (SU N)) (e : Link (Torus L)) :
    Lie N :=
  Real.sqrt α • skewPart (rootedField z r U e : Matrix (Fin N) (Fin N) ℂ)

/-- `Z_p = α^{1/2} pr(U^♮(p))` (e.rooted) (13:198-201), `U^♮(p)` the holonomy around `p` from its lower
corner (Core `hol`). -/
def rootedPlaq {L : ℕ+} (α : ℝ) (z : Pt (Torus L)) (r : ℕ) (U : Field (Torus L) (SU N)) (p : Plaq (Torus L)) :
    Lie N :=
  Real.sqrt α • skewPart (hol (rootedField z r U) p : Matrix (Fin N) (Fin N) ℂ)

/-- `F_{p,ξ}(U) = pr(U^♮(p)) · ξ` (13:219). -/
def Fpxi {L : ℕ+} (z : Pt (Torus L)) (r : ℕ) (p : Plaq (Torus L)) (ξ : Lie N) (U : Field (Torus L) (SU N)) :
    ℝ :=
  inner ℝ (skewPart (hol (rootedField z r U) p : Matrix (Fin N) (Fin N) ℂ)) ξ

/-! ## Matrices and quadratic functions of the Gaussian field -/

/-- The coordinate `⟨u_α, A_e⟩` of a field. -/
def coordOf (A : Field ℤ (Lie N)) (x : Link ℤ × LieIdx N) : ℝ := inner ℝ (lieBasis N x.2) (A x.1)

/-- `𝔮°(A) = ½(⟨A, 𝔮A⟩ - tr(𝔮C_m))` (13:303-305), `C` on each component (M1 `scalarCov`). The series
converges in `L²` (13:305); this `tsum` is the paper's function for absolutely summable `𝔮`
(`LMat.AbsSummable`) and the fields `A` at which the double sum converges absolutely, which for the
Gaussian field is almost every `A` (a statement); statements assert these conditions. -/
def centredQuad (q : LMat N) (Cov : Kern) (A : Field ℤ (Lie N)) : ℝ :=
  ((∑' xy : (Link ℤ × LieIdx N) × (Link ℤ × LieIdx N), coordOf A xy.1 * q xy.1 xy.2 * coordOf A xy.2) -
    ∑' xy : (Link ℤ × LieIdx N) × (Link ℤ × LieIdx N), q xy.1 xy.2 * scalarCov Cov xy.2 xy.1) / 2

/-- `𝔣 = D²F(1) = Σ_ξ f_{p,ξ} ⊗ f_{p,ξ}` (13:305), `F(V) = ρ(V(p))`. -/
def flatHess (p : Plaq ℤ) : LMat N := fun x y => if x.2 = y.2 then curlTest p x.1 * curlTest p y.1 else 0

/-- The entries of `𝔮` are absolutely summable (the condition under which `centredQuad` is the paper's
function). -/
def LMat.AbsSummable (q : LMat N) : Prop :=
  Summable fun xy : (Link ℤ × LieIdx N) × (Link ℤ × LieIdx N) => |q xy.1 xy.2|

/-- The Hilbert–Schmidt norm `‖𝔮‖_HS = (Σ 𝔮(x,y)²)^{1/2}` (13:310), in `[0, ∞]`: it is `∞` for a matrix which
is not square summable (a real `tsum` would give `0`). -/
def LMat.hsNorm (q : LMat N) : ENNReal :=
  (∑' xy : (Link ℤ × LieIdx N) × (Link ℤ × LieIdx N), ‖q xy.1 xy.2‖ₑ ^ (2 : ℝ)) ^ (1 / 2 : ℝ)

/-- `𝔮` is symmetric. -/
def LMat.IsSymm (q : LMat N) : Prop := ∀ x y, q x y = q y x

/-- `𝔮` commutes with constant conjugation (13:316): `(Ad_V ⊗ Ad_V) 𝔮 = 𝔮` for every `V ∈ SU(N)` (M1
`adSU`), in the coordinates of the basis. -/
def LMat.ConjInv (q : LMat N) : Prop :=
  ∀ (V : SU N) (x y : Link ℤ × LieIdx N),
    ∑ β : LieIdx N, ∑ β' : LieIdx N, inner ℝ (lieBasis N x.2) (adSU V (lieBasis N β)) * q (x.1, β) (y.1, β') *
      inner ℝ (lieBasis N y.2) (adSU V (lieBasis N β')) = q x y

/-- `𝔮` vanishes on gradients (13:303): `Σ_{e'} 𝔮((e,α),(e',α')) (∇φ)_{e'} = 0` for every finitely supported
real `φ` (M1 `gradFin`) and all `e, α, α'`. -/
def LMat.VanishesOnGrad (q : LMat N) : Prop :=
  ∀ (φ : Pt ℤ →₀ ℝ) (x : Link ℤ × LieIdx N) (α' : LieIdx N), ∑' e', q x (e', α') * gradFin φ e' = 0

/-- `𝔮` is supported in the internal links of the cube `Y_R = [-R,R]^4` of `ℤ⁴` (13:314; M1 `InBox`). -/
def LMat.SupportedIn (R : ℕ) (q : LMat N) : Prop := ∀ x y, q x y ≠ 0 → InBox R x.1 ∧ InBox R y.1

/-- The real coefficient `w(e,e')` of `(𝒲_0A)_e = Σ_{e'} w(e,e') A_{e'}` (12:54; M1 `W0`, on real fields). -/
def W0Kern (e e' : Link ℤ) : ℝ :=
  Multiplicative.toAdd (loopHol (fun f => Multiplicative.ofAdd (unitField e' f)) 0 e.1 e.2)

/-- `𝒲_0^* 𝔪 𝒲_0` (13:316). -/
def W0conj (m : LMat N) : LMat N := fun x y =>
  ∑' ff : Link ℤ × Link ℤ, W0Kern ff.1 x.1 * m (ff.1, x.2) (ff.2, y.2) * W0Kern ff.2 y.1

/-- `p(𝒦)𝔮` for a polynomial `p` (13:178-180). -/
def polyCalK (K : Kern) (P : ℝ[X]) (q : LMat N) : LMat N := polyApply P (calK K) q

/-- `p(K)f` for a polynomial `p` and a field `f` (13:178), `K` acting on the link index (M1 `Kern.act`). -/
def polyKern (K : Kern) (P : ℝ[X]) (f : Field ℤ (Lie N)) : Field ℤ (Lie N) := polyApply P K.act f

end YMFlow
