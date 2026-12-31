module

public import YMFlow.M2.Statements.Flow
public import YMFlow.Paper.Defs.S11Op
public import YMFlow.Paper.Defs.S11Crit
public import YMFlow.Paper.Defs.AppB
public import YMFlow.M2.Statements.OneLoop.Dom

/-!
# Packet P6: the one-loop term (Section 11)

The statements of Section 11 of the paper, 11-coefficients.tex (cited `11:n`): l.fieldmaxwell, l.image,
l.covariant, l.criticalfield with its parts x.critfield, x.critcoeff, x.taylorrules, l.fixedfield,
p.oneloop, l.changevariables, l.determinant with its parts x.detinterp, x.blocksymbols, l.slope, and two
nodes for claims of the running text (x.covops, 11:171-173, 11:291-297; x.fielddensity, 11:56-58).


Conventions.
* `X` with `‖X‖ = 1` is quantified in every statement (11:13, "fixed in the rest of this section").
* The flow: every statement which reads `W_{∞,h}` or `a_{∞,1}` quantifies `∀ q ≥ 1, ∀ Fd : PertFlow K q`
  with `W_{∞,0} = Fd.Winf 0`. The paper takes `q = 2` (11:8); every proof works for `q ≥ 1`.
* `t`-kernels are those of `S11`, `S11Calc`, `S11Op`; `ad_X` on one cell is AppB's `adMat X`.
* `log 𝒞` is read as `-log(𝒞⁻¹)` (11:220-224, 11:248), so `[t²] Tr log 𝒞 = -(CinvOp K W0 X).trLog 2`.
* "Depending only on `N`" means on `N`, `ε`, `K` and the flow `Fd`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology
open scoped ComplexOrder

namespace YMFlow.M2

variable {N : ℕ} {ε : ℝ}

/-! ## New definitions

`IsCov`, `IsPosCov`, `cellZ` and `cellT` are in `OneLoopDom.lean` (which uses them
there). -/

/-- `ad_X` on a coordinate space of fields or functions on one cell (11:104, "finite dimensional real
inner product spaces on which `ad_X` acts by an antisymmetric map"): a coordinate is a position `rest`
and an index `lie` of the orthonormal basis `lieBasis` of the Lie algebra, and `ad_X` acts on the Lie
index at each position by AppB's `adMat X` (`⟨u_α, [X, u_β]⟩`). -/
def adIdx {ι κ : Type} [DecidableEq κ] (X : Lie N) (rest : ι → κ) (lie : ι → LieIdx N) :
    Matrix ι ι ℝ :=
  fun i j => if rest i = rest j then adMat X (lie i) (lie j) else 0

/-- `ad_X` on fine fields on one cell (`CellIdx b N`, 11:171). -/
def adCell (X : Lie N) (b : ℕ) : Matrix (CellIdx b N) (CellIdx b N) ℝ :=
  adIdx X (fun a : CellIdx b N => (a.1, a.2.1)) (fun a => a.2.2)

/-- `ad_X` on free fine fields on one cell (`FreeIdx b N`, 11:167). -/
def adFree (X : Lie N) (b : ℕ) : Matrix (FreeIdx b N) (FreeIdx b N) ℝ :=
  adIdx X (fun a : FreeIdx b N => (a.1.1, a.1.2.1)) (fun a => a.1.2.2)

/-- `ad_X` on fine functions on one cell (`FunIdx b N`, 11:171). -/
def adFun (X : Lie N) (b : ℕ) : Matrix (FunIdx b N) (FunIdx b N) ℝ :=
  adIdx X (fun a : FunIdx b N => a.1) (fun a => a.2)

/-- `ad_X` on internal functions on one cell (`IntIdx b N`, 11:308). -/
def adInt (X : Lie N) (b : ℕ) : Matrix (IntIdx b N) (IntIdx b N) ℝ :=
  adIdx X (fun a : IntIdx b N => a.1.1) (fun a => a.1.2)

/-- `ad_X` on an orthogonal sum `E ⊕ E'` (11:308-319: pairs and triples of fields and functions). -/
def adSum {ι κ : Type} (A : Matrix ι ι ℝ) (B : Matrix κ κ ℝ) : Matrix (ι ⊕ κ) (ι ⊕ κ) ℝ :=
  Matrix.fromBlocks A 0 0 B

/-- **`𝒜` has a covariant inverse** (11:133, 11:138, 11:316): a covariant `t`-kernel `ℬ` from `E` to `E'`
with `𝒜ℬ = 1` and `ℬ𝒜 = 1` (`TKernel.one`). -/
def HasCovInv {ι ι' : Type} [Fintype ι] [Fintype ι'] [DecidableEq ι] [DecidableEq ι']
    (adE : Matrix ι ι ℝ) (adE' : Matrix ι' ι' ℝ) (A : TKernel ι ι') : Prop :=
  ∃ B : TKernel ι' ι, IsCov adE' adE B ∧ A.mul B = TKernel.one ∧ B.mul A = TKernel.one

/-- The product modulo `t³` of complex `t`-kernels (11:106 with complex coefficients;
`TKernel.mul` for `KernelC.comp`), for the multiplicativity of `f ↦ f(𝒪)` (11:137). -/
def cmul {ι ι' ι'' : Type} [Fintype ι'] (O : TKernelC ι ι') (O' : TKernelC ι' ι'') : TKernelC ι ι'' :=
  fun n y y'' => ∑ a : Fin 3, ∑ b : Fin 3, if (a : ℕ) + b = n then (O a).comp (O' b) y y'' else 0

/-- The imaginary part of a complex `t`-kernel, entrywise. -/
def tkIm {ι ι' : Type} (O : TKernelC ι ι') : TKernel ι ι' :=
  fun n y y' => (O n y y').map Complex.im

/-- The orthogonal sum `𝒪 ⊕ 𝒪'` of `t`-kernels (11:319, 11:346-348: block-diagonal maps on pairs). -/
def tkSum {ι ι' κ κ' : Type} (O : TKernel ι ι') (O' : TKernel κ κ') : TKernel (ι ⊕ κ) (ι' ⊕ κ') :=
  fun n y y' => Matrix.fromBlocks (O n y y') 0 0 (O' n y y')

/-- The derivative `∂_ϑ 𝒪_ϑ` of a family of `t`-kernels, entry by entry (11:137, 11:356). -/
def tkDeriv {ι ι' : Type} (O : ℝ → TKernel ι ι') (θ : ℝ) : TKernel ι ι' :=
  fun n y y' i j => deriv (fun s => O s n y y' i j) θ

/-- **A differentiable family of covariant `t`-kernels** on a set `S` (11:137, 11:142; no definition in
the paper): `𝒪_ϑ`, `𝒪'_ϑ` are covariant with coefficients bounded by one `Ce^{-c|z|}` for `ϑ ∈ S`, and
every entry of `𝒪_ϑ` has the derivative within `S` given by the entry of `𝒪'_ϑ`. -/
def IsCovDiffFamily {ι ι' : Type} [Fintype ι] [Fintype ι'] (adE : Matrix ι ι ℝ) (adE' : Matrix ι' ι' ℝ)
    (O O' : ℝ → TKernel ι ι') (S : Set ℝ) : Prop :=
  ∃ (Oz Oz' : ℝ → Pt ℤ → Fin 3 → Matrix ι ι' ℝ) (c C : ℝ), 0 < c ∧
    (∀ θ ∈ S, (O θ).IsCovariantWith adE adE' (Oz θ) ∧ (O' θ).IsCovariantWith adE adE' (Oz' θ)) ∧
    (∀ θ ∈ S, ∀ z n i j, |Oz θ z n i j| ≤ C * Real.exp (-(c * pdist z 0)) ∧
      |Oz' θ z n i j| ≤ C * Real.exp (-(c * pdist z 0))) ∧
    ∀ θ ∈ S, ∀ n y y' i j, HasDerivWithinAt (fun s => O s n y y' i j) (O' θ n y y' i j) S θ

/-- **`𝒞⁻¹ = I*(𝒦̃ + Q'*Q')I`** (11:173, 11:248, 11:340), the `t`-kernel whose covariant inverse is the
`Cop` (`Cop K W0 X = TKernel.inv (CinvOp K W0 X)` by definition). -/
def CinvOp {c : ℝ} {Cj : ℕ → ℝ} (K : Construction N ε) (W0 : LocalAction N c Cj) (X : Lie N) :
    TKernel (FreeIdx K.b N) (FreeIdx K.b N) :=
  (injIstar K.b N).mul ((Ktilde K.b W0 X + (qPrime K X).adj.mul (qPrime K X)).mul (injI K.b N))

/-- `|h(k)|² = Σ_i |e^{ik_i} - 1|²`, `h` the symbol of `∇^{(t)}` (11:110, 11:297). -/
def hSq (k : Dir → ℝ) : ℝ := ∑ i, Complex.normSq (Complex.exp ((k i : ℂ) * Complex.I) - 1)

/-- The largest distance between points of a finite family (the diameter of (e.densitydecay), 11:48,
of the positions of the arguments of a multilinear map). -/
def ptDiam {R : Type} [CommRing R] [CoordAbs R] {m : ℕ} (xs : Fin m → Pt R) : ℕ :=
  Finset.univ.sup fun st : Fin m × Fin m => pdist (xs st.1) (xs st.2)

/-- **Exponentially decaying coefficients of order `n` at `B₀`** (11:184, 11:216): `G` is `C^n`
along the finite slices at `B₀` (M1 `SmoothSlicesAt`), and its derivative along `f_1,…,f_n` in the directions
`Y_i` (M1 `dirDeriv`) is at most `C exp(-c diam{x_1,…,x_m, f_1,…,f_n}) Π|Y_i|`, the `x_j` the positions of
the outputs (anchors), all positions in coarse units. -/
def CoeffBound {R : Type} [CommRing R] [DecidableEq R] [CoordAbs R] {m : ℕ}
    (G : Field R (Lie N) → ℝ) (B₀ : Field R (Lie N)) (xs : Fin m → Pt R) (n : ℕ) (c C : ℝ) : Prop :=
  SmoothSlicesAt n G B₀ ∧ ∀ (fs : Fin n → Link R) (Ys : Fin n → Lie N),
    |dirDeriv G B₀ fs Ys| ≤
      C * Real.exp (-(c * ptDiam (Fin.append xs fun i => (fs i).1))) * ∏ i, ‖Ys i‖

/-- `G` has exponentially decaying coefficients of every order at `B = 0` around `x` (11:184). -/
def HasDecayCoeffs (G : Field ℤ (Lie N) → ℝ) (x : Pt ℤ) : Prop :=
  ∀ n, ∃ c C : ℝ, 0 < c ∧ CoeffBound G 0 ![x] n c C

/-- A function of the coarse field in the coordinates `V = exp(B)V₀` (11:169, 11:192), as one of `B`. -/
def coarseChart {R : Type} [CommRing R] (F : Field R (SU N) → ℝ) (V₀ : Field R (SU N)) :
    Field R (Lie N) → ℝ :=
  fun B => F (expMul B V₀)

/-- **`[tⁿ]` of the insertion of `tA` for `B` in the Taylor series of `G` at `B = 0`** (11:184-186, 11:240):
`(n!)⁻¹ Σ_{f_1,…,f_n} D^nG(0)[(f_1, A_{f_1}),…]` (M1 `dirDeriv`), absolutely convergent for decaying
coefficients and `A` of polynomial growth (x.taylorrules (a)); for `n = 0` it is `G 0`. -/
def taylorInsert (G : Field ℤ (Lie N) → ℝ) (A : Field ℤ (Lie N)) (n : ℕ) : ℝ :=
  (n.factorial : ℝ)⁻¹ * ∑' fs : Fin n → Link ℤ, dirDeriv G 0 fs fun i => A (fs i)

/-- The quadratic form on the free coordinates of `ℤ⁴` is at least `c₀` (11:182; `IsPosHessZ` named). -/
def HessGe {b : ℕ} (H : FreeLinkZ b N → FreeLinkZ b N → ℝ) (c₀ : ℝ) : Prop :=
  ∀ a : FreeLinkZ b N →₀ ℝ,
    c₀ * a.sum (fun _ x => x ^ 2) ≤ a.sum fun p x => a.sum fun p' y => x * H p p' * y

/-- The quadratic form of a matrix on the free coordinates of a torus is at least `c₀` (11:182). -/
def HessGeT {b : ℕ} {L : ℕ+} (H : Matrix (FreeLinkT b L N) (FreeLinkT b L N) ℝ) (c₀ : ℝ) : Prop :=
  ∀ a : FreeLinkT b L N → ℝ, c₀ * ∑ p, a p ^ 2 ≤ ∑ p, ∑ p', a p * H p p' * a p'

/-- **The critical field, `𝒞(V)` and `log 𝒞(V)` on `ℤ⁴` as functions of the coarse field** (l.criticalfield
(i)-(ii), 11:180-184): for every coarse field `V` with `|V_e| ≤ r'`, `Ustar V = U_*(V)` is the critical point
in the region of radius `r`, `Cst V = 𝒞(V)` (`IsCfieldZ`) and `Lst V = log 𝒞(V)` (
`IsLogCfieldZ`). Predicates, never choices: the lemma makes the three functions unique there. -/
def IsCritFamZ {c : ℝ} {Cj : ℕ → ℝ} (K : Construction N ε) (W0 : LocalAction N c Cj) (r r' : ℝ)
    (Ustar : Field ℤ (SU N) → Field ℤ (SU N))
    (Cst Lst : Field ℤ (SU N) → FreeLinkZ K.b N → FreeLinkZ K.b N → ℝ) : Prop :=
  ∀ V : Field ℤ (SU N), (∀ f, absSU (V f) ≤ r') →
    IsCfieldZ K W0 r V (Ustar V) (Cst V) ∧ IsLogCfieldZ K W0 r V (Ustar V) (Lst V)

/-- **The critical field on a torus as a function of the coarse field** (11:180): `Ustar V = U_*(V)` for
`|V_e| ≤ r'` (`IsCriticalT`, which includes `L_f = bL_c`). -/
def IsCritFamT {c : ℝ} {Cj : ℕ → ℝ} (K : Construction N ε) (W0 : LocalAction N c Cj) (r r' : ℝ)
    {Lc Lf : ℕ+} (Ustar : Field (Torus Lc) (SU N) → Field (Torus Lf) (SU N)) : Prop :=
  ∀ V : Field (Torus Lc) (SU N), (∀ f, absSU (V f) ≤ r') → IsCriticalT K W0 r V (Ustar V)

/-- Decidable equality of the triples `(a, χ, B)` (11:308), named (not found through the subtype). -/
instance instDecEqTriple (b N : ℕ) : DecidableEq (FreeIdx b N ⊕ (IntIdx b N ⊕ CellIdx 1 N)) :=
  instDecidableEqSum

/-- `ad_X` on pairs of a fine and a coarse field (11:308). -/
def adPair (X : Lie N) (b : ℕ) : Matrix (CellIdx b N ⊕ CellIdx 1 N) (CellIdx b N ⊕ CellIdx 1 N) ℝ :=
  adSum (adCell X b) (adCell X 1)

/-- `ad_X` on triples of a free field, an internal function and a coarse field (11:308). -/
def adTriple (X : Lie N) (b : ℕ) :
    Matrix (FreeIdx b N ⊕ (IntIdx b N ⊕ CellIdx 1 N)) (FreeIdx b N ⊕ (IntIdx b N ⊕ CellIdx 1 N)) ℝ :=
  adSum (adFree X b) (adSum (adInt X b) (adCell X 1))

/-- `ad_X` on pairs of an internal and a coarse function (11:308). -/
def adFunPair (X : Lie N) (b : ℕ) : Matrix (IntIdx b N ⊕ FunIdx 1 N) (IntIdx b N ⊕ FunIdx 1 N) ℝ :=
  adSum (adInt X b) (adFun X 1)

/-- A covariant `t`-kernel with constant symbol (11:171): `𝒪_{z,n} = 0` unless `z = 0` and `n = 0`. -/
def ConstCov {ι ι' : Type} [Fintype ι] [Fintype ι'] (adE : Matrix ι ι ℝ) (adE' : Matrix ι' ι' ℝ)
    (O : TKernel ι ι') : Prop :=
  ∃ Oz, O.IsCovariantWith adE adE' Oz ∧ ∀ z n, (z ≠ 0 ∨ n ≠ 0) → Oz z n = 0

/-! ### The path of l.determinant (11:350-356) -/

section Path

variable {c : ℝ} {Cj : ℕ → ℝ}

/-- `𝒜𝒜*` (11:352), on pairs of a fine and a coarse field. -/
def AAstar (K : Construction N ε) (W0 : LocalAction N c Cj) (X : Lie N) :
    TKernel (CellIdx K.b N ⊕ CellIdx 1 N) (CellIdx K.b N ⊕ CellIdx 1 N) :=
  (changeA K W0 X).mul (changeA K W0 X).adj

/-- `ℬℬ*` (11:352), on fine functions. -/
def BBstar (b : ℕ) (X : Lie N) : TKernel (FunIdx b N) (FunIdx b N) :=
  (changeB b X).mul (changeB b X).adj

/-- **`𝒜_ϑ = ((1-ϑ) + ϑ(𝒜𝒜*)⁻¹)^{-1/2}`** (11:352), by the holomorphic calculus (`holoC`, real
part) with the principal power `λ^{-1/2}`. -/
def Atheta (K : Construction N ε) (W0 : LocalAction N c Cj) (X : Lie N) (θ : ℝ) :
    TKernel (CellIdx K.b N ⊕ CellIdx 1 N) (CellIdx K.b N ⊕ CellIdx 1 N) :=
  (TKernel.holoC (fun z => z ^ (-(1 / 2 : ℂ)))
    ((1 - θ) • TKernel.one + θ • TKernel.inv (AAstar K W0 X))).re

/-- **`ℬ_ϑ = ((1-ϑ) + ϑ(ℬℬ*)⁻¹)^{-1/2}`** (11:352). -/
def Btheta (b : ℕ) (X : Lie N) (θ : ℝ) : TKernel (FunIdx b N) (FunIdx b N) :=
  (TKernel.holoC (fun z => z ^ (-(1 / 2 : ℂ)))
    ((1 - θ) • TKernel.one + θ • TKernel.inv (BBstar b X))).re

/-- `𝒦_ϑ = 𝒜_ϑ*(𝒦̃ ⊕ 1)𝒜_ϑ` (11:354). -/
def Ktheta (K : Construction N ε) (W0 : LocalAction N c Cj) (X : Lie N) (θ : ℝ) :
    TKernel (CellIdx K.b N ⊕ CellIdx 1 N) (CellIdx K.b N ⊕ CellIdx 1 N) :=
  (Atheta K W0 X θ).adj.mul ((tkSum (Ktilde K.b W0 X) TKernel.one).mul (Atheta K W0 X θ))

/-- `∇_ϑ = 𝒜_ϑ⁻¹(∇̃ ⊕ 0)ℬ_ϑ` (11:354). -/
def Dtheta (K : Construction N ε) (W0 : LocalAction N c Cj) (X : Lie N) (θ : ℝ) :
    TKernel (CellIdx K.b N ⊕ CellIdx 1 N) (FunIdx K.b N) :=
  (TKernel.inv (Atheta K W0 X θ)).mul
    ((TKernel.fromRows (gradTilde K.b X) (0 : TKernel (CellIdx 1 N) (FunIdx K.b N))).mul
      (Btheta K.b X θ))

/-- The generator `𝒳 = 𝒜_ϑ⁻¹∂_ϑ𝒜_ϑ` (11:356). -/
def Xgen (K : Construction N ε) (W0 : LocalAction N c Cj) (X : Lie N) (θ : ℝ) :
    TKernel (CellIdx K.b N ⊕ CellIdx 1 N) (CellIdx K.b N ⊕ CellIdx 1 N) :=
  (TKernel.inv (Atheta K W0 X θ)).mul (tkDeriv (Atheta K W0 X) θ)

/-- The generator `𝒵 = ℬ_ϑ⁻¹∂_ϑℬ_ϑ` (11:356). -/
def Zgen (b : ℕ) (X : Lie N) (θ : ℝ) : TKernel (FunIdx b N) (FunIdx b N) :=
  (TKernel.inv (Btheta b X θ)).mul (tkDeriv (Btheta b X) θ)

/-- The resolvent `𝒪 = (□ + η²)⁻¹`, `□ = 𝒦_ϑ + ∇_ϑ∇_ϑ*` (11:356). -/
def Oresolv (K : Construction N ε) (W0 : LocalAction N c Cj) (X : Lie N) (θ η : ℝ) :
    TKernel (CellIdx K.b N ⊕ CellIdx 1 N) (CellIdx K.b N ⊕ CellIdx 1 N) :=
  TKernel.inv (Ktheta K W0 X θ + (Dtheta K W0 X θ).mul (Dtheta K W0 X θ).adj +
    (η ^ 2) • TKernel.one)

/-- The resolvent `𝒪' = (∇_ϑ*∇_ϑ + η²)⁻¹` (11:356). -/
def Oresolv' (K : Construction N ε) (W0 : LocalAction N c Cj) (X : Lie N) (θ η : ℝ) :
    TKernel (FunIdx K.b N) (FunIdx K.b N) :=
  TKernel.inv ((Dtheta K W0 X θ).adj.mul (Dtheta K W0 X θ) + (η ^ 2) • TKernel.one)

/-- `[t²]` of the integrand of (e.variation) without the factor `-η²` (11:366):
`[t²] Tr(𝒪𝒳 - 𝒪'𝒵)`. -/
def variationTerm (K : Construction N ε) (W0 : LocalAction N c Cj) (X : Lie N) (θ η : ℝ) : ℝ :=
  ((Oresolv K W0 X θ η).mul (Xgen K W0 X θ)).Tr 2 - ((Oresolv' K W0 X θ η).mul (Zgen K.b X θ)).Tr 2

/-- **The domain of the path** at the mass `η` (11:350-356, "defined by part (iii) of Lemma l.covariant"):
for `ϑ ∈ [0,1]` the arguments `(1-ϑ) + ϑ(𝒜𝒜*)⁻¹`, `(1-ϑ) + ϑ(ℬℬ*)⁻¹` of the calculus, `𝒜_ϑ`, `ℬ_ϑ` (whose
`TKernel.inv` is then a covariant inverse), `□ + η²`, `∇_ϑ*∇_ϑ + η²` are `IsPosCov`, and `ϑ ↦ 𝒜_ϑ`, `ℬ_ϑ`
are differentiable families on `[0,1]` with the derivative `tkDeriv` of `𝒳`, `𝒵` (`IsCovDiffFamily`), and
every entry of `𝒜_ϑ`, `ℬ_ϑ` is differentiable at every `ϑ ∈ [0,1]`, the ends
included, so that the total derivative `tkDeriv` is the derivative there (not `0` at a corner). -/
def PathDomain (K : Construction N ε) (W0 : LocalAction N c Cj) (X : Lie N) (η : ℝ) : Prop :=
  IsCovDiffFamily (adPair X K.b) (adPair X K.b) (Atheta K W0 X) (tkDeriv (Atheta K W0 X)) (Set.Icc 0 1) ∧
  IsCovDiffFamily (adFun X K.b) (adFun X K.b) (Btheta K.b X) (tkDeriv (Btheta K.b X)) (Set.Icc 0 1) ∧
  (∀ θ ∈ Set.Icc (0 : ℝ) 1, (∀ n y y' i j, DifferentiableAt ℝ (fun s => Atheta K W0 X s n y y' i j) θ) ∧
    ∀ n y y' i j, DifferentiableAt ℝ (fun s => Btheta K.b X s n y y' i j) θ) ∧
  ∀ θ ∈ Set.Icc (0 : ℝ) 1,
    IsPosCov (adPair X K.b) ((1 - θ) • TKernel.one + θ • TKernel.inv (AAstar K W0 X)) ∧
    IsPosCov (adFun X K.b) ((1 - θ) • TKernel.one + θ • TKernel.inv (BBstar K.b X)) ∧
    IsPosCov (adPair X K.b) (Atheta K W0 X θ) ∧ IsPosCov (adFun X K.b) (Btheta K.b X θ) ∧
    IsPosCov (adPair X K.b)
      (Ktheta K W0 X θ + (Dtheta K W0 X θ).mul (Dtheta K W0 X θ).adj + (η ^ 2) • TKernel.one) ∧
    IsPosCov (adFun X K.b) ((Dtheta K W0 X θ).adj.mul (Dtheta K W0 X θ) + (η ^ 2) • TKernel.one)

end Path

/-! ## l.fieldmaxwell (Lemma 11.1) -/

namespace FieldMaxwell

/-- **l.fieldmaxwell** (11:60-63). Clause map: "Let `𝔣` be a density" (11:45-49) — `IsDensity f`; "with
`𝔣_2(∇φ, A) = 0` for … finite support" — `(f 2).evalFin ![gradFin φ, A] = 0` (M1 `Form.evalFin`, `gradFin`);
"numbers `π` and `C'` with `|K̂_𝔣(k) - πK̂_0(k)| ≤ C'|k|³`" — `(densityForm f).HasMaxwellFull π` (all
colour components; its row summability holds for a density); "`2[t²]𝔣(U^{(t)}) = π`" — `2 * densityCoeff X
f 2 = π` (11:51-52); "If `𝔣_1 = 0`, then also `[t]𝔣(U^{(t)}) = 0`"; `|X| = 1` (11:13). No difference.
Shape `N`. Users: l.fixedfield (Steps 2-3, 11:279-281), M3 (B:79, B:614). -/
def Stmt (N : ℕ) : Prop :=
  ∀ X : Lie N, ‖X‖ = 1 → ∀ f : (l : ℕ) → Form N l, IsDensity f →
    (∀ (φ : Pt ℤ →₀ Lie N) (A : Link ℤ →₀ Lie N), (f 2).evalFin ![gradFin φ, A] = 0) →
    ∀ π : ℝ, (densityForm f).HasMaxwellFull π →
      2 * densityCoeff X f 2 = π ∧ (f 1 = 0 → densityCoeff X f 1 = 0)

end FieldMaxwell

/-! ## l.image (Lemma 11.2) -/

namespace Image

/-- **l.image** (11:76-83). Clause map: "There is `t_0 > 0`, depending only on `N`" — `∃ t₀ > 0` before `X`
(it may depend on `K`, whose `δ₀` enters the proof, 11:86); "for `|t| ≤ t_0`", every `X` with `‖X‖ = 1`;
(i) "`Q_e(U^{(t/b²)}) = U^{(t)}_e` for every link `e` of the coarse lattice" — `Q_{(y,i)}(U) = K.q i (θ_{by}
U)` (as `PhiDiffZ`); (ii) "`W(exp(εY1_e)U^{(t)})` is stationary at `ε = 0`" — for every
`LocalAction N c Cj`, `W.diff` has derivative `0` at `s = 0` (`HasDerivAt`). No difference. Users:
l.criticalfield (iii) (11:244), M3 (B:128). -/
def Stmt (N : ℕ) (ε : ℝ) (K : Construction N ε) : Prop :=
  ∃ t₀ : ℝ, 0 < t₀ ∧ ∀ X : Lie N, ‖X‖ = 1 → ∀ t : ℝ, |t| ≤ t₀ →
    (∀ (y : Pt ℤ) (i : Dir),
      K.q i (translate (coarseZ K.b y) (magField X (t / (K.b : ℝ) ^ 2))) = magField X t (y, i)) ∧
    ∀ (c : ℝ) (Cj : ℕ → ℝ) (W : LocalAction N c Cj) (e : Link ℤ) (Y : Lie N),
      HasDerivAt (fun s : ℝ => W.diff (magField X t) (expMul (s • atLink e Y) (magField X t))) 0 0

end Image

/-! ## x.fielddensity (PROPOSED node: the running text 11:56-58) -/

namespace FieldDensity

/-- 11:56: "The derivatives of `W°` at the flat field form a density, by the argument for
(e.derivnorm), and `K_{W°} = D²W(1)`" — `IsDensity (Wcirc.form W)` and `densityForm (Wcirc.form W)` is
M1 `coverForm W.a 2` (the second derivative of the local action at the flat field); with 11:58 applied
to the gauge-invariant `W°` (read at 11:281 and B:614 to apply l.fieldmaxwell to `W°`): `𝔣_1 = 0` (each
`a_X` is invariant under the constant gauge transformations, and the Lie algebra has no nonzero
invariant element, 11:277) and `𝔣_2(∇φ, A) = 0`. `Wcirc.form` is `D^lW°(1)` (M2A6A 6): `W° = Σ_X a_X`
converges, is smooth along finite slices, the form sums converge absolutely, `Wcirc.form l = D^l(W° ∘ exp)(0)`
for `l ≥ 1`; and `𝔣_2` is conjugation invariant (`IsConjInvDensity`: `densityKern` is `K_{W°}`, S11). -/
def PartW (N : ℕ) : Prop :=
  ∀ (c : ℝ) (Cj : ℕ → ℝ) (W : LocalAction N c Cj),
    IsDensity (Wcirc.form W.toLocalTerms) ∧
      densityForm (Wcirc.form W.toLocalTerms) = coverForm W.a 2 (by norm_num) ∧
      Wcirc.form W.toLocalTerms 1 = 0 ∧
      (∀ (φ : Pt ℤ →₀ Lie N) (A : Link ℤ →₀ Lie N),
        (Wcirc.form W.toLocalTerms 2).evalFin ![gradFin φ, A] = 0) ∧
      (∀ U, Summable fun S => W.a S U) ∧
      (∀ j : ℕ, SmoothSlicesAt j (fun A => Wcirc W.toLocalTerms (expField A)) 0) ∧
      (∀ (l : ℕ) (es : Fin l → Link ℤ), Summable fun S => ‖derivForm (W.a S) S l es‖) ∧
      (∀ l : ℕ, 1 ≤ l → ∀ (es : Fin l → Link ℤ) (Xs : Fin l → Lie N),
        Wcirc.form W.toLocalTerms l es Xs = dirDeriv (fun A => Wcirc W.toLocalTerms (expField A)) 0 es Xs) ∧
      IsConjInvDensity (Wcirc.form W.toLocalTerms)

/-- 11:58: "Let the forms `𝔣_l` be the derivatives at the flat field of a function `f` which is invariant
under the gauge transformations with finite support. If `𝔣_1 = 0`, then `𝔣_2(∇φ, A) = 0`." The forms are
the derivatives (M1 `dirDeriv`, `l ≥ 1`) of `A ↦ F(exp A)` at `0`, smooth along finite slices; the invariance is
asked only under `exp(sφ)` at `exp(s'A)`, `φ`, `A` finitely supported, `(s, s')` near `0` (for `𝔡` of
11:277 and `𝔢` of B:65, defined and invariant only near the flat field). -/
def PartG (N : ℕ) : Prop :=
  ∀ (F : Field ℤ (SU N) → ℝ) (f : (l : ℕ) → Form N l),
    (∀ j : ℕ, SmoothSlicesAt j (fun A => F (expField A)) 0) →
    (∀ l : ℕ, 1 ≤ l → ∀ (es : Fin l → Link ℤ) (Xs : Fin l → Lie N),
      f l es Xs = dirDeriv (fun A => F (expField A)) 0 es Xs) →
    (∀ (φ : Pt ℤ →₀ Lie N) (A : Link ℤ →₀ Lie N), ∀ᶠ p : ℝ × ℝ in 𝓝 0,
      F (gaugeAct (fun x => expSU (p.1 • φ x)) (expField (p.2 • ⇑A))) = F (expField (p.2 • ⇑A))) →
    f 1 = 0 → ∀ (φ : Pt ℤ →₀ Lie N) (A : Link ℤ →₀ Lie N), (f 2).evalFin ![gradFin φ, A] = 0

/-- **x.fielddensity** (PROPOSED; 11:56-58, running text read by l.fixedfield Steps 2-3 (11:277-281) and
M3 (B:79, B:614) to apply l.fieldmaxwell to `W°`, `𝔡`, `𝔢`). Shape `N`. -/
def Stmt (N : ℕ) : Prop := PartW N ∧ PartG N

end FieldDensity

/-! ## l.covariant (Lemma 11.3) -/

namespace Covariant

/-- The `t`-kernels form an associative algebra (11:106, "They form an associative algebra, by the
absolute convergence of the sums"), for `t`-kernels whose coefficients are kernels (
`KernelM.IsKernel`); a covariant `t`-kernel is one, and its symbols are "analytic in a strip around the real
torus" (11:110): each `𝒪̂_n` is the restriction to real `k` of a function holomorphic in a strip `|Im k_α| < s`
(M1 `stripS`, `realK`), and, in the form in which (e.moyal), l.slope and x.blocksymbols use it, `C^∞`. -/
def Part0 : Prop :=
  (∀ (ι ι' ι'' κ : Type) [Fintype ι'] [Fintype ι'']
    (O : TKernel ι ι') (O' : TKernel ι' ι'') (O'' : TKernel ι'' κ),
    (∀ n, (O n).IsKernel) → (∀ n, (O' n).IsKernel) → (∀ n, (O'' n).IsKernel) →
      (O.mul O').mul O'' = O.mul (O'.mul O'') ∧ ∀ n, ((O.mul O') n).IsKernel) ∧
  ∀ (ι ι' : Type) [Fintype ι] [Fintype ι'] (adE : Matrix ι ι ℝ) (adE' : Matrix ι' ι' ℝ)
    (O : TKernel ι ι') (Oz : Pt ℤ → Fin 3 → Matrix ι ι' ℝ), O.IsCovariantWith adE adE' Oz →
      (∀ n, (O n).IsKernel) ∧ ∀ n : Fin 3,
        (∀ (i : ι) (j : ι') (m : ℕ), ContDiff ℝ m fun k => tSymbol Oz n k i j) ∧
        ∃ (s : ℝ) (H : (Dir → ℂ) → Matrix ι ι' ℂ), 0 < s ∧
          (∀ i j, DifferentiableOn ℂ (fun k => H k i j) (stripS s)) ∧ ∀ k, H (realK k) = tSymbol Oz n k

/-- l.covariant (i) (11:118-127): products and adjoints of covariant `t`-kernels are covariant; the
symbol of `𝒪*` is the pointwise adjoint; the symbol of `𝒪𝒪'` is (e.moyal) modulo `t³`, coefficient by
coefficient (`moyal1`, `moyal2`). Stated for every family of coefficients of the product or
adjoint (they are unique). `ad_X` acts antisymmetrically (11:104). -/
def Part1 : Prop :=
  ∀ (ι ι' ι'' : Type) [Fintype ι] [Fintype ι'] [Fintype ι''] (adE : Matrix ι ι ℝ)
    (adE' : Matrix ι' ι' ℝ) (adE'' : Matrix ι'' ι'' ℝ),
    adE.transpose = -adE → adE'.transpose = -adE' → adE''.transpose = -adE'' →
    ∀ (O : TKernel ι ι') (O' : TKernel ι' ι'') (Oz : Pt ℤ → Fin 3 → Matrix ι ι' ℝ)
      (Oz' : Pt ℤ → Fin 3 → Matrix ι' ι'' ℝ),
      O.IsCovariantWith adE adE' Oz → O'.IsCovariantWith adE' adE'' Oz' →
      IsCov adE adE'' (O.mul O') ∧ IsCov adE' adE O.adj ∧
      (∀ Pz, O.adj.IsCovariantWith adE' adE Pz → ∀ n k,
        tSymbol Pz n k = (tSymbol Oz n k).conjTranspose) ∧
      ∀ Pz, (O.mul O').IsCovariantWith adE adE'' Pz → ∀ k : Dir → ℝ,
        tSymbol Pz 0 k = tSymbol Oz 0 k * tSymbol Oz' 0 k ∧
        tSymbol Pz 1 k = tSymbol Oz 0 k * tSymbol Oz' 1 k + tSymbol Oz 1 k * tSymbol Oz' 0 k +
          moyal1 adE (tSymbol Oz 0) (tSymbol Oz' 0) k ∧
        tSymbol Pz 2 k = tSymbol Oz 0 k * tSymbol Oz' 2 k + tSymbol Oz 1 k * tSymbol Oz' 1 k +
          tSymbol Oz 2 k * tSymbol Oz' 0 k + moyal1 adE (tSymbol Oz 0) (tSymbol Oz' 1) k +
          moyal1 adE (tSymbol Oz 1) (tSymbol Oz' 0) k + moyal2 adE (tSymbol Oz 0) (tSymbol Oz' 0) k

/-- l.covariant (ii) (11:128-132): for `E' = E` the trace `tr 𝒪(y,y)` does not depend on `y` (
`TKernel.Tr` reads it at `y = 0`; it is real, the matrices being real), `Tr 𝒪 = ∫ tr 𝒪̂ dk/(2π)⁴`; for
`𝒪` from `E'` to `E` and `𝒪'` from `E` to `E'`, `Tr(𝒪𝒪') = ∫ tr(𝒪̂𝒪̂') dk/(2π)⁴ = Tr(𝒪'𝒪)`, coefficient by
coefficient in `t` (the product of symbols modulo `t³`), integrals over `[-π,π]⁴` (M1 `kbox`). -/
def Part2 : Prop :=
  (∀ (ι : Type) [Fintype ι] (adE : Matrix ι ι ℝ), adE.transpose = -adE →
    ∀ (O : TKernel ι ι) (Oz : Pt ℤ → Fin 3 → Matrix ι ι ℝ), O.IsCovariantWith adE adE Oz →
      ∀ n : Fin 3, (∀ y, (O n y y).trace = O.Tr n) ∧
        ((O.Tr n : ℝ) : ℂ) = ((((2 * Real.pi) ^ 4)⁻¹ : ℝ) : ℂ) * ∫ k in kbox, (tSymbol Oz n k).trace) ∧
  ∀ (ι ι' : Type) [Fintype ι] [Fintype ι'] (adE : Matrix ι ι ℝ) (adE' : Matrix ι' ι' ℝ),
    adE.transpose = -adE → adE'.transpose = -adE' →
    ∀ (O : TKernel ι ι') (O' : TKernel ι' ι) (Oz : Pt ℤ → Fin 3 → Matrix ι ι' ℝ)
      (Oz' : Pt ℤ → Fin 3 → Matrix ι' ι ℝ),
      O.IsCovariantWith adE adE' Oz → O'.IsCovariantWith adE' adE Oz' → ∀ n : Fin 3,
        (O.mul O').Tr n = (O'.mul O).Tr n ∧
        (((O.mul O').Tr n : ℝ) : ℂ) = ((((2 * Real.pi) ^ 4)⁻¹ : ℝ) : ℂ) *
          ∫ k in kbox, ∑ a : Fin 3, ∑ b : Fin 3,
            if (a : ℕ) + b = n then (tSymbol Oz a k * tSymbol Oz' b k).trace else 0

/-- The right half plane `{Re λ > 0}` (11:133). -/
def rhp : Set ℂ := {z | 0 < z.re}

/-- l.covariant (iii) (11:133-137):
* "If `𝒪̂_0(k)` is invertible for every `k`, then `𝒪` has a covariant inverse" — for any `E`, `E'`
  (`HasCovInv`), and for `E' = E` `TKernel.inv` (the Neumann series of the proof, 11:155) is
  that inverse;
* for `𝒪` self-adjoint with `𝒪̂_0(k)` positive definite for every `k` and `f` holomorphic in the right half
  plane, `f(𝒪)` (`TKernel.holoC`, a contour fixed by the bounds of the symbol) is covariant (real and
  imaginary parts), and real when `f(λ̄) = f(λ)‾` on the right half plane (11:155-157; the contour is a circle
  there, centred on `ℝ`: `log`, `λ^{-1/2}` qualify, M2A6B 2); `f ↦ f(𝒪)` is multiplicative (`cmul`, modulo
  `t³`), `1(𝒪) = 1` and `id(𝒪) = 𝒪` (the rules of the calculus, 11:155, "as for matrices");
* "for a differentiable family `𝒪_ϑ` of such `t`-kernels, `∂_ϑ Tr log 𝒪_ϑ = Tr(𝒪_ϑ⁻¹∂_ϑ𝒪_ϑ)`" — on a convex
  set `S` of parameters (`IsCovDiffFamily`, derivative within `S`), every coefficient in `t`. -/
def Part3 : Prop :=
  (∀ (ι ι' : Type) [Fintype ι] [Fintype ι'] [DecidableEq ι] [DecidableEq ι'] (adE : Matrix ι ι ℝ)
    (adE' : Matrix ι' ι' ℝ), adE.transpose = -adE → adE'.transpose = -adE' →
    ∀ (O : TKernel ι ι') (Oz : Pt ℤ → Fin 3 → Matrix ι ι' ℝ), O.IsCovariantWith adE adE' Oz →
      (∀ k, ∃ M : Matrix ι' ι ℂ, tSymbol Oz 0 k * M = 1 ∧ M * tSymbol Oz 0 k = 1) →
        HasCovInv adE adE' O) ∧
  (∀ (ι : Type) [Fintype ι] [DecidableEq ι] (adE : Matrix ι ι ℝ), adE.transpose = -adE →
    ∀ (O : TKernel ι ι) (Oz : Pt ℤ → Fin 3 → Matrix ι ι ℝ), O.IsCovariantWith adE adE Oz →
      (∀ k, IsUnit (tSymbol Oz 0 k)) →
        IsCov adE adE O.inv ∧ O.mul O.inv = TKernel.one ∧ O.inv.mul O = TKernel.one) ∧
  (∀ (ι : Type) [Fintype ι] [DecidableEq ι] (adE : Matrix ι ι ℝ), adE.transpose = -adE →
    ∀ (O : TKernel ι ι) (Oz : Pt ℤ → Fin 3 → Matrix ι ι ℝ), O.IsCovariantWith adE adE Oz →
      O.adj = O → (∀ k, (tSymbol Oz 0 k).PosDef) →
      (∀ f : ℂ → ℂ, DifferentiableOn ℂ f rhp →
        IsCov adE adE (O.holoC f).re ∧ IsCov adE adE (tkIm (O.holoC f)) ∧
        ((∀ z ∈ rhp, f (starRingEnd ℂ z) = starRingEnd ℂ (f z)) → tkIm (O.holoC f) = 0)) ∧
      (∀ f g : ℂ → ℂ, DifferentiableOn ℂ f rhp → DifferentiableOn ℂ g rhp →
        O.holoC (fun z => f z * g z) = cmul (O.holoC f) (O.holoC g)) ∧
      O.holoC (fun _ => 1) = TKernelC.one ∧ O.holoC id = O.toC) ∧
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (adE : Matrix ι ι ℝ), adE.transpose = -adE →
    ∀ (O O' : ℝ → TKernel ι ι) (S : Set ℝ), Convex ℝ S → IsCovDiffFamily adE adE O O' S →
      (∀ θ ∈ S, (O θ).adj = O θ ∧
        ∀ Oz, (O θ).IsCovariantWith adE adE Oz → ∀ k, (tSymbol Oz 0 k).PosDef) →
      ∀ θ ∈ S, ∀ n : Fin 3,
        HasDerivWithinAt (fun s => (O s).trLog n) (((O θ).inv.mul (O' θ)).Tr n) S θ

/-- l.covariant (iv) (11:138-142), for `𝒜` covariant from `E'` to `E` with a covariant inverse and
`𝔧(𝒜) = ½ Tr log(𝒜𝒜*)` (`jfrak`), every coefficient in `t`: `𝔧(𝒜𝒜') = 𝔧(𝒜) + 𝔧(𝒜')`;
`∂_ϑ 𝔧(𝒜_ϑ) = Tr(𝒜_ϑ⁻¹∂_ϑ𝒜_ϑ)` for a differentiable family (`IsCovDiffFamily`, the inverses covariant);
`𝔧(1 + 𝔫) = 0` for `𝔫` from `E_1` to `E_2` vanishing on `E_2` (`E_2` spanned by the coordinates with `p`: the
entries of `𝔫` vanish unless the row has `p` and the column not; `1 - 𝔫` is the inverse, none is assumed);
`𝒜_{z,n} = 0` unless `(z,n) = (0,0)` gives `[t]𝔧(𝒜) = [t²]𝔧(𝒜) = 0`. -/
def Part4 : Prop :=
  (∀ (ι ι' ι'' : Type) [Fintype ι] [Fintype ι'] [Fintype ι''] [DecidableEq ι] [DecidableEq ι']
    [DecidableEq ι''] (adE : Matrix ι ι ℝ) (adE' : Matrix ι' ι' ℝ) (adE'' : Matrix ι'' ι'' ℝ),
    adE.transpose = -adE → adE'.transpose = -adE' → adE''.transpose = -adE'' →
    ∀ (A : TKernel ι ι') (A' : TKernel ι' ι''), IsCov adE adE' A → HasCovInv adE adE' A →
      IsCov adE' adE'' A' → HasCovInv adE' adE'' A' →
        ∀ n, jfrak (A.mul A') n = jfrak A n + jfrak A' n) ∧
  (∀ (ι ι' : Type) [Fintype ι] [Fintype ι'] [DecidableEq ι] [DecidableEq ι'] (adE : Matrix ι ι ℝ)
    (adE' : Matrix ι' ι' ℝ), adE.transpose = -adE → adE'.transpose = -adE' →
    ∀ (A A' : ℝ → TKernel ι ι') (Ainv : ℝ → TKernel ι' ι) (S : Set ℝ), Convex ℝ S →
      IsCovDiffFamily adE adE' A A' S →
      (∀ θ ∈ S, IsCov adE' adE (Ainv θ) ∧ (A θ).mul (Ainv θ) = TKernel.one ∧
        (Ainv θ).mul (A θ) = TKernel.one) →
      ∀ θ ∈ S, ∀ n : Fin 3,
        HasDerivWithinAt (fun s => jfrak (A s) n) (((Ainv θ).mul (A' θ)).Tr n) S θ) ∧
  (∀ (ι : Type) [Fintype ι] [DecidableEq ι] (adE : Matrix ι ι ℝ), adE.transpose = -adE →
    ∀ (p : ι → Prop) (nf : TKernel ι ι), IsCov adE adE nf →
      (∀ n y y' i j, nf n y y' i j ≠ 0 → p i ∧ ¬ p j) → ∀ n, jfrak (TKernel.one + nf) n = 0) ∧
  ∀ (ι ι' : Type) [Fintype ι] [Fintype ι'] [DecidableEq ι] [DecidableEq ι'] (adE : Matrix ι ι ℝ)
    (adE' : Matrix ι' ι' ℝ), adE.transpose = -adE → adE'.transpose = -adE' →
    ∀ (A : TKernel ι ι') (Az : Pt ℤ → Fin 3 → Matrix ι ι' ℝ), A.IsCovariantWith adE adE' Az →
      HasCovInv adE adE' A → (∀ z n, (z ≠ 0 ∨ n ≠ 0) → Az z n = 0) → jfrak A 1 = 0 ∧ jfrak A 2 = 0

/-- l.covariant (iii), the rules of the calculus "as for matrices" (11:155) which 11:346-354 read, for
self-adjoint covariant `𝒪`, `𝒪'` with positive definite symbols at `t = 0`, every coefficient in `t`:
`Tr log(𝒪 ⊕ 𝒪') = Tr log 𝒪 + Tr log 𝒪'`; `Tr log(a𝒪) = Tr log 𝒪 + (dim E) log a` (at `t⁰` only), `a > 0`;
`Tr log(𝒰*𝒪𝒰) = Tr log 𝒪` for a covariant unitary `𝒰` from `E'` to `E` (each with its own contour). -/
def Part5 : Prop :=
  ∀ (ι κ : Type) [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] (adE : Matrix ι ι ℝ)
    (adF : Matrix κ κ ℝ), adE.transpose = -adE → adF.transpose = -adF →
    ∀ (O : TKernel ι ι) (O' : TKernel κ κ), IsPosCov adE O → IsPosCov adF O' → ∀ n : Fin 3,
      (tkSum O O').trLog n = O.trLog n + O'.trLog n ∧
      (∀ a : ℝ, 0 < a → (a • O).trLog n = O.trLog n + if n = 0 then Fintype.card ι * Real.log a else 0) ∧
      ∀ U : TKernel ι κ, IsCov adE adF U → U.mul U.adj = TKernel.one → U.adj.mul U = TKernel.one →
        (U.adj.mul (O.mul U)).trLog n = O.trLog n

/-- **l.covariant** (11:114-144) with the algebra of 11:106 (`Part0`). Shape none (the spaces `E` are
coordinate spaces `ι → ℝ`, `ad_X` an antisymmetric matrix; `S11` conventions). Differences:
"a differentiable family" defined by `IsCovDiffFamily`; `f(𝒪)` is complex (`cmul` for multiplicativity);
the rules of 11:155 read by l.determinant are `Part5`; the domains of the sums, integrals and contours
(11:104-111, 11:128-137, 11:155-157) and the trace derivatives for families with locally uniform decay are
`PartDom` (`OneLoopDom.lean`). Users: x.critfield, x.critcoeff, x.taylorrules,
l.fixedfield, l.changevariables, x.detinterp, x.blocksymbols, l.slope, p.oneloop (requested edge). -/
def Stmt : Prop := Part0 ∧ Part1 ∧ Part2 ∧ Part3 ∧ Part4 ∧ Part5 ∧ PartDom

end Covariant

/-! ## x.taylorrules (11:240-249, Step 2 of the proof of l.criticalfield) -/

namespace TaylorRules

/-- (a) "At fields of polynomial growth both sides converge absolutely" (11:240): the inserted series
of every order converges absolutely for coefficients which decay exponentially (M1 `GrowsPoly`). -/
def PartA (N : ℕ) : Prop :=
  ∀ (G : Field ℤ (Lie N) → ℝ) (x : Pt ℤ), HasDecayCoeffs G x → ∀ A : Field ℤ (Lie N), GrowsPoly A →
    ∀ n, Summable fun fs : Fin n → Link ℤ => |dirDeriv G 0 fs fun i => A (fs i)|

/-- (b) The chain rule and products (11:240; 11:184, "commutes with derivatives, products"): for
finitely many functions with decaying coefficients and a smooth `Ψ`, the insertion into `Ψ(F_1,…,F_m)` is
`Ψ` applied to the inserted series, as formal power series in `t`. -/
def PartB (N : ℕ) : Prop :=
  ∀ (m : ℕ) (F : Fin m → Field ℤ (Lie N) → ℝ) (xs : Fin m → Pt ℤ),
    (∀ i, HasDecayCoeffs (F i) (xs i)) →
    ∀ Ψ : (Fin m → ℝ) → ℝ, (∀ j : ℕ, ContDiffAt ℝ j Ψ fun i => F i 0) →
    ∀ A : Field ℤ (Lie N), GrowsPoly A → ∀ n : ℕ,
      Summable (fun fs : Fin n → Link ℤ =>
        |dirDeriv (fun B => Ψ fun i => F i B) 0 fs fun i => A (fs i)|) ∧
      taylorInsert (fun B => Ψ fun i => F i B) A n =
        taylorCoeff n fun t => Ψ fun i => ∑ k ∈ Finset.range (n + 1), t ^ k * taylorInsert (F i) A k

/-- (c) Products of kernels (11:240, "the rules for inverses"; 11:184, "commutes with … products and
inverses"): for families `F_j`, `G_j` with at most `M` indices at each position (the paper sums over links or
link coordinates; unboundedly many can diverge, M2A6A/M2A6B 1), with coefficients decaying from the anchors
`(x₀, pos j)`, `(pos j, x₁)` uniformly in `j` and near `B = 0`: `Σ_j F_jG_j` converges absolutely near `0`, has
coefficients decaying from `(x₀, x₁)`, and its insertion is the Cauchy product of the insertions, absolutely
convergent ("both sides converge absolutely", 11:240). Inverses are the case `Σ_j F_jG_j = δ`. -/
def PartC (N : ℕ) : Prop :=
  ∀ (κ : Type) [Countable κ] (pos : κ → Pt ℤ),
    (∃ M : ℕ, ∀ x, {j | pos j = x}.Finite ∧ {j | pos j = x}.ncard ≤ M) →
    ∀ (F G : κ → Field ℤ (Lie N) → ℝ) (x₀ x₁ : Pt ℤ),
      (∀ n, ∃ c C δ : ℝ, 0 < c ∧ 0 < δ ∧ ∀ B₀ : Field ℤ (Lie N), (∀ e, ‖B₀ e‖ ≤ δ) →
        ∀ j, CoeffBound (F j) B₀ ![x₀, pos j] n c C ∧ CoeffBound (G j) B₀ ![pos j, x₁] n c C) →
      (∃ δ : ℝ, 0 < δ ∧ ∀ B : Field ℤ (Lie N), (∀ e, ‖B e‖ ≤ δ) → Summable fun j => |F j B * G j B|) ∧
      (∀ n, ∃ c C : ℝ, 0 < c ∧ CoeffBound (fun B => ∑' j, F j B * G j B) 0 ![x₀, x₁] n c C) ∧
      ∀ A : Field ℤ (Lie N), GrowsPoly A → ∀ n : ℕ,
        Summable (fun j =>
          ∑ k ∈ Finset.range (n + 1), |taylorInsert (F j) A k * taylorInsert (G j) A (n - k)|) ∧
        taylorInsert (fun B => ∑' j, F j B * G j B) A n =
          ∑' j, ∑ k ∈ Finset.range (n + 1), taylorInsert (F j) A k * taylorInsert (G j) A (n - k)

/-- (d) The functional calculus (11:240, "the rules … for the functional calculus hold for the Taylor
coefficients"; the contour integrals of 11:232): for a family `g_θ`, `θ ∈ [a,b]` (a parametrised contour,
real and imaginary parts separately), smooth jointly in `θ` and along the finite slices, with coefficients
at `B = 0` decaying uniformly in `θ`, the insertion commutes with `∫_a^b dθ`. -/
def PartD (N : ℕ) : Prop :=
  ∀ (g : ℝ → Field ℤ (Lie N) → ℝ) (x : Pt ℤ) (a b : ℝ), a ≤ b →
    (∀ (k : ℕ) (fs : Fin k → Link ℤ) (Ys : Fin k → Lie N) (j : ℕ), ∀ θ ∈ Set.Icc a b,
      ContDiffAt ℝ j (fun p : ℝ × (Fin k → ℝ) => g p.1 (∑ i, p.2 i • atLink (fs i) (Ys i))) (θ, 0)) →
    (∀ n, ∃ c C : ℝ, 0 < c ∧ ∀ θ ∈ Set.Icc a b, CoeffBound (g θ) 0 ![x] n c C) →
    ∀ A : Field ℤ (Lie N), GrowsPoly A → ∀ n : ℕ,
      taylorInsert (fun B => ∫ θ in a..b, g θ B) A n = ∫ θ in a..b, taylorInsert (g θ) A n

/-- (e) Derivatives (11:184, "commutes with derivatives"; B:81): the derivative `B ↦ D^mG(B)[(e_i,Y_i)]`
has decaying coefficients again, and inserting `A` into it gives `(n!)⁻¹ Σ_f D^{m+n}G(0)[(e,Y),(f,A_f)]`,
absolutely convergent. -/
def PartE (N : ℕ) : Prop :=
  ∀ (G : Field ℤ (Lie N) → ℝ) (x : Pt ℤ), HasDecayCoeffs G x →
    ∀ (m : ℕ) (es : Fin m → Link ℤ) (Ys : Fin m → Lie N), HasDecayCoeffs (fun B => dirDeriv G B es Ys) x ∧
      ∀ A : Field ℤ (Lie N), GrowsPoly A → ∀ n : ℕ,
        Summable (fun fs : Fin n → Link ℤ =>
          |dirDeriv G 0 (Fin.append es fs) (Fin.append Ys fun i => A (fs i))|) ∧
        taylorInsert (fun B => dirDeriv G B es Ys) A n = (n.factorial : ℝ)⁻¹ *
          ∑' fs : Fin n → Link ℤ, dirDeriv G 0 (Fin.append es fs) (Fin.append Ys fun i => A (fs i))

/-- **x.taylorrules** (11:240-249; the last claim of l.criticalfield (ii), 11:184, "Fields of polynomial
growth can be inserted in the Taylor series at `V = 1`, order by order, and this commutes with
derivatives, products and inverses"), for functions of coarse fields `B` on `ℤ⁴` (`V = exp(B)`). Shape `N`.
Difference: the rules are informal in the paper (11:240); here (a) convergence, (b) finite compositions,
(c) kernel products and inverses, (d) contour integrals, (e) derivatives. The proof of l.criticalfield (iii)
(11:242-249, with l.image) is the residual of l.criticalfield. -/
def Stmt (N : ℕ) : Prop := PartA N ∧ PartB N ∧ PartC N ∧ PartD N ∧ PartE N

end TaylorRules

/-! ## x.covops (PROPOSED node: the running text 11:171-173, (e.threeids) 11:291-295, 11:297) -/

namespace CovOps

/-- **x.covops** (claims of the running text, read by l.fixedfield, l.changevariables, x.detinterp,
x.blocksymbols, l.slope and p.oneloop). Clause map:
* 11:171 "these operators are covariant `t`-kernels" — `IsCov` for `𝒦̃`, `𝒦`, `Q'`, `∇̃`, `∇^{(t)}` (`Ktilde`,
  `Kcoarse`, `qPrime`, `gradTilde`, `gradCoarse`), and for `𝒞⁻¹`, `𝒦 + ∇^{(t)}∇^{(t)*}`, `∇^{(t)*}∇^{(t)}`;
* "So are `I`, `I*`, the extension … and the restriction …; their symbols are constant" — `ConstCov`, also
  for `injInt`, `chiMap` (11:329); `𝒦̃`, `𝒦` and `𝒞⁻¹` are self-adjoint (11:228);
* 11:173 "its symbol at `t = 0` is at least `c`" — `𝒞̂⁻¹_0(k) - c ≥ 0`; then `Cop = TKernel.inv (CinvOp …)` is
  the covariant inverse by l.covariant (iii); (e.threeids) `Q'∇̃ψ = ∇^{(t)}(ψ(b·))`, `𝒦̃∇̃ = 0`, `𝒦∇^{(t)} = 0`;
* 11:297 "the symbol of `𝒦 + ∇^{(t)}∇^{(t)*}` at `t = 0` is … `≥ c|h|²` …, and that of `∇^{(t)*}∇^{(t)}` is
  `|h|²`" (`hSq`; `0` at `t`, `t²`, 11:423); 11:110 "`∇^{(t)}` is covariant with coefficients which do not
  depend on `t`. Its symbol is the column `h(k)` with the entries `e^{ik_i} - 1`";
* 11:173 at `t = 0`, every `K_∞` (S6 `IsKinf`): `𝒦̃`, `𝒦` are `K_∞` on each component (l.flowseries (iv)),
  `𝒞` is `Γ_∞` on the free links (`Gammainf`) and `𝒥` is `J = ΓT̄*` (`Jinf`).
One `c₀`, before `X` (11:8; at `t = 0` the symbols do not depend on `X`). Shape `NEK`, the flow quantified. -/
def Stmt (N : ℕ) (ε : ℝ) (K : Construction N ε) : Prop :=
  ∀ q : ℕ, 1 ≤ q → ∀ Fd : PertFlow K q, ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ X : Lie N, ‖X‖ = 1 →
    (IsCov (adCell X K.b) (adCell X K.b) (Ktilde K.b (Fd.Winf 0) X) ∧
      IsCov (adCell X 1) (adCell X 1) (Kcoarse (Fd.Winf 0) X) ∧
      IsCov (adCell X 1) (adCell X K.b) (qPrime K X) ∧
      IsCov (adCell X K.b) (adFun X K.b) (gradTilde K.b X) ∧
      IsCov (adCell X 1) (adFun X 1) (gradCoarse X) ∧
      IsCov (adFree X K.b) (adFree X K.b) (CinvOp K (Fd.Winf 0) X) ∧
      IsCov (adCell X 1) (adCell X 1) (Kcoarse (Fd.Winf 0) X + (gradCoarse X).mul (gradCoarse X).adj) ∧
      IsCov (adFun X 1) (adFun X 1) ((gradCoarse X).adj.mul (gradCoarse X))) ∧
    (ConstCov (adCell X K.b) (adFree X K.b) (injI K.b N) ∧
      ConstCov (adFree X K.b) (adCell X K.b) (injIstar K.b N) ∧
      ConstCov (adFun X K.b) (adInt X K.b) (injInt K.b N) ∧
      ConstCov (adFun X K.b) (adFun X 1) (barExt K.b N) ∧
      ConstCov (adFun X 1) (adFun X K.b) (restrB K.b N) ∧
      ConstCov (adInt X K.b) (adCell X 1) (chiMap K.b N)) ∧
    ((Ktilde K.b (Fd.Winf 0) X).adj = Ktilde K.b (Fd.Winf 0) X ∧
      (Kcoarse (Fd.Winf 0) X).adj = Kcoarse (Fd.Winf 0) X ∧
      (CinvOp K (Fd.Winf 0) X).adj = CinvOp K (Fd.Winf 0) X) ∧
    (∀ Pz, (CinvOp K (Fd.Winf 0) X).IsCovariantWith (adFree X K.b) (adFree X K.b) Pz →
      ∀ k, (tSymbol Pz 0 k - (c₀ : ℂ) • (1 : Matrix (FreeIdx K.b N) (FreeIdx K.b N) ℂ)).PosSemidef) ∧
    ((qPrime K X).mul (gradTilde K.b X) = (gradCoarse X).mul (restrB K.b N) ∧
      (Ktilde K.b (Fd.Winf 0) X).mul (gradTilde K.b X) = 0 ∧
      (Kcoarse (Fd.Winf 0) X).mul (gradCoarse X) = 0) ∧
    (∀ Pz, (Kcoarse (Fd.Winf 0) X + (gradCoarse X).mul (gradCoarse X).adj).IsCovariantWith
        (adCell X 1) (adCell X 1) Pz →
      ∀ k, (tSymbol Pz 0 k - ((c₀ * hSq k : ℝ) : ℂ) • (1 : Matrix (CellIdx 1 N) (CellIdx 1 N) ℂ)).PosSemidef) ∧
    (∀ Pz, ((gradCoarse X).adj.mul (gradCoarse X)).IsCovariantWith (adFun X 1) (adFun X 1) Pz →
      ∀ k, tSymbol Pz 0 k = ((hSq k : ℝ) : ℂ) • (1 : Matrix (FunIdx 1 N) (FunIdx 1 N) ℂ) ∧
        tSymbol Pz 1 k = 0 ∧ tSymbol Pz 2 k = 0) ∧
    (∀ Pz, (gradCoarse X).IsCovariantWith (adCell X 1) (adFun X 1) Pz → ∀ k,
      tSymbol Pz 0 k = Matrix.of (fun (a : CellIdx 1 N) (a' : FunIdx 1 N) =>
        if a.2.2 = a'.2 then Complex.exp ((k a.2.1 : ℂ) * Complex.I) - 1 else 0) ∧
      tSymbol Pz 1 k = 0 ∧ tSymbol Pz 2 k = 0) ∧
    ∀ Kinf : Kern, IsKinf K.params Kinf → ∀ y y' : Pt ℤ,
      (∀ a a' : CellIdx K.b N, Ktilde K.b (Fd.Winf 0) X 0 y y' a a' =
        if a.2.2 = a'.2.2 then Kinf (a.link y) (a'.link y') else 0) ∧
      (∀ a a' : CellIdx 1 N, Kcoarse (Fd.Winf 0) X 0 y y' a a' =
        if a.2.2 = a'.2.2 then Kinf (a.link y) (a'.link y') else 0) ∧
      (∀ a a' : FreeIdx K.b N, Cop K (Fd.Winf 0) X 0 y y' a a' =
        if a.1.2.2 = a'.1.2.2 then Gammainf K.params Kinf (a.1.link y) (a'.1.link y') else 0) ∧
      ∀ (a : CellIdx K.b N) (a' : CellIdx 1 N), Jop K (Fd.Winf 0) X 0 y y' a a' =
        if a.2.2 = a'.2.2 then Jinf K.params Kinf (a.link y) (a'.link y') else 0

end CovOps

/-! ## x.critfield (11:192-215, Step 1 of the proof of l.criticalfield, first half) -/

namespace CritField

variable {c : ℝ} {Cj : ℕ → ℝ}

/-- l.criticalfield (i) (11:180-182) for `W0 = W_{∞,0}`, the region radius `r` (the paper's `c` of 11:177) and
`|V_e| ≤ r'` (the paper's `c'`), on `ℤ⁴` and on every torus of side `L_f = bL_c`, with one Hessian constant
`cH` (the paper's second `c'`, 11:182):
* exactly one critical point in the region (`∃!`, `IsCriticalZ`, `IsCriticalT`), and it has
  `|U_e| ≤ r/2` (11:206, "a contraction of the ball `{|a| ≤ c/2}`": in the interior of the region);
* it depends smoothly on `V` (in the coordinates `V = exp(B)V₀`, `|V₀_e| < r'`, every component of
  `log U_*(V)`, along finite slices on `ℤ⁴`, as a function of all links on a torus);
* the second derivative in the free links in the coordinates `exp(Ia)U` (`critHessZ`,
  `critHessT`) at every `U` of the region, and in the coordinates `exp(Ia)` (`hessExpZ`, `hessExpT`) at every
  `a` with `|a_e| ≤ 2r` (the ball containing the region, 11:202), is at least `cH`;
* at `U = U_*(V)` it has an inverse `𝒞(V)` with an exponentially decaying kernel (`IsCfieldZ`; on a
  torus the matrix inverse `CfieldT`, whose decay uniform in the torus is x.critcoeff);
* on `ℤ⁴`, `log U_*`, the second derivative at `U_*` and `𝒞` are `C^∞` on a ball of
  bounded coarse fields (`SmoothZ`), and one bound `Ce^{-c d}` holds for every `𝒞(V)` on `ℤ⁴` and on every
  torus (`InvDecay`; both in `OneLoopDom.lean`). -/
def Body (K : Construction N ε) (W0 : LocalAction N c Cj) (r r' : ℝ) : Prop :=
  ∃ cH : ℝ, 0 < cH ∧
    (∀ V : Field ℤ (SU N), (∀ f, absSU (V f) ≤ r') →
      (∃! U, IsCriticalZ K W0 r V U) ∧ (∀ U, IsCriticalZ K W0 r V U → ∀ e, absSU (U e) ≤ r / 2) ∧
      (∀ U, InLaplaceRegionZ K r U → HessGe (critHessZ K W0 V U) cH) ∧
      (∀ A₀ : Field ℤ (Lie N), (∀ e, inTree K.b e → A₀ e = 0) → (∀ e, ‖A₀ e‖ ≤ 2 * r) →
        HessGe (hessExpZ K W0 V A₀) cH) ∧
      ∀ U, IsCriticalZ K W0 r V U → ∃ C, IsCfieldZ K W0 r V U C) ∧
    (∀ Ustar : Field ℤ (SU N) → Field ℤ (SU N),
      (∀ V, (∀ f, absSU (V f) ≤ r') → IsCriticalZ K W0 r V (Ustar V)) →
      ∀ V₀ : Field ℤ (SU N), (∀ f, absSU (V₀ f) < r') → ∀ (e : Link ℤ) (α : LieIdx N) (j : ℕ),
        SmoothSlicesAt j (coarseChart (fun V => inner ℝ (lieBasis N α) (logSU (Ustar V e))) V₀) 0) ∧
    (∀ Lc Lf : ℕ+, (Lf : ℕ) = K.b * Lc →
      (∀ V : Field (Torus Lc) (SU N), (∀ f, absSU (V f) ≤ r') →
        (∃! U : Field (Torus Lf) (SU N), IsCriticalT K W0 r V U) ∧
        (∀ U : Field (Torus Lf) (SU N), IsCriticalT K W0 r V U → ∀ e, absSU (U e) ≤ r / 2) ∧
        (∀ U : Field (Torus Lf) (SU N), InLaplaceRegionT K r U → HessGeT (critHessT K W0 V U) cH) ∧
        ∀ A₀ : Field (Torus Lf) (Lie N), (∀ e, inTreeT K.b e → A₀ e = 0) → (∀ e, ‖A₀ e‖ ≤ 2 * r) →
          HessGeT (hessExpT K W0 V A₀) cH) ∧
      ∀ Ustar : Field (Torus Lc) (SU N) → Field (Torus Lf) (SU N), IsCritFamT K W0 r r' Ustar →
        ∀ V₀ : Field (Torus Lc) (SU N), (∀ f, absSU (V₀ f) < r') →
          ∀ (e : Link (Torus Lf)) (α : LieIdx N) (j : ℕ),
            SmoothSlicesAt j (coarseChart (fun V => inner ℝ (lieBasis N α) (logSU (Ustar V e))) V₀) 0) ∧
    SmoothZ K W0 r r' ∧ InvDecay K W0 r r'

/-- **x.critfield** (11:192-215): l.criticalfield (i) with the following radii — `∃ c₀ > 0` (from the
bounds of `Fd`; `c₀ ≤ δ₀/16`, 11:196, 11:202: `c ≤ ε/2`, `4ε < δ₀`), for every region radius `0 < r ≤ c₀`,
`∃ s > 0` such that every coarse radius `0 < r' ≤ s` works (11:202, "and then `0 < c' ≤ ε/2` small enough";
M2A6A 2: the split statements then meet at every small `r'`). Shape `NEK`, the flow quantified
as in the conventions. User: l.criticalfield (verbatim conjunct). -/
def Stmt (N : ℕ) (ε : ℝ) (K : Construction N ε) : Prop :=
  ∀ q : ℕ, 1 ≤ q → ∀ Fd : PertFlow K q, ∃ c₀ : ℝ, 0 < c₀ ∧ c₀ ≤ K.δ₀ / 16 ∧
    ∀ r : ℝ, 0 < r → r ≤ c₀ → ∃ s : ℝ, 0 < s ∧ ∀ r' : ℝ, 0 < r' → r' ≤ s → Body K (Fd.Winf 0) r r'

end CritField

/-! ## x.critcoeff (11:215-239, Step 1 of the proof of l.criticalfield, second half) -/

namespace CritCoeff

variable {c : ℝ} {Cj : ℕ → ℝ}

/-- The derivatives of order `n` at every `V₀` with `|V₀_e| < r'` (coordinates `exp(B)V₀`, `coarseChart`)
of `log U_*`, `𝒞⁻¹` (the second derivative at `U_*`), `𝒞` and `log 𝒞` on `ℤ⁴` have coefficients bounded by
`C₁ exp(-c₁ diam)` (`CoeffBound`, anchored at the coarse cells of the output links). -/
def BoundZ (K : Construction N ε) (W0 : LocalAction N c Cj) (r r' : ℝ) (n : ℕ) (c₁ C₁ : ℝ) : Prop :=
  ∀ Ustar Cst Lst, IsCritFamZ K W0 r r' Ustar Cst Lst →
    ∀ V₀ : Field ℤ (SU N), (∀ f, absSU (V₀ f) < r') →
      (∀ (e : Link ℤ) (α : LieIdx N),
        CoeffBound (coarseChart (fun V => inner ℝ (lieBasis N α) (logSU (Ustar V e))) V₀) 0
          ![cellZ K.b e.1] n c₁ C₁) ∧
      ∀ p p' : FreeLinkZ K.b N,
        CoeffBound (coarseChart (fun V => critHessZ K W0 V (Ustar V) p p') V₀) 0
          ![cellZ K.b p.1.1.1, cellZ K.b p'.1.1.1] n c₁ C₁ ∧
        CoeffBound (coarseChart (fun V => Cst V p p') V₀) 0
          ![cellZ K.b p.1.1.1, cellZ K.b p'.1.1.1] n c₁ C₁ ∧
        CoeffBound (coarseChart (fun V => Lst V p p') V₀) 0
          ![cellZ K.b p.1.1.1, cellZ K.b p'.1.1.1] n c₁ C₁

/-- The same on the torus of side `L_f = bL_c` (`critHessT`, `CfieldT`, `logCfieldT`). -/
def BoundT (K : Construction N ε) (W0 : LocalAction N c Cj) (r r' : ℝ) (n : ℕ) (c₁ C₁ : ℝ)
    (Lc Lf : ℕ+) : Prop :=
  ∀ Ustar : Field (Torus Lc) (SU N) → Field (Torus Lf) (SU N), IsCritFamT K W0 r r' Ustar →
    ∀ V₀ : Field (Torus Lc) (SU N), (∀ f, absSU (V₀ f) < r') →
      (∀ (e : Link (Torus Lf)) (α : LieIdx N),
        CoeffBound (coarseChart (fun V => inner ℝ (lieBasis N α) (logSU (Ustar V e))) V₀) 0
          ![cellT K.b Lc e.1] n c₁ C₁) ∧
      ∀ p p' : FreeLinkT K.b Lf N,
        CoeffBound (coarseChart (fun V => critHessT K W0 V (Ustar V) p p') V₀) 0
          ![cellT K.b Lc p.1.1.1, cellT K.b Lc p'.1.1.1] n c₁ C₁ ∧
        CoeffBound (coarseChart (fun V => CfieldT K W0 V (Ustar V) p p') V₀) 0
          ![cellT K.b Lc p.1.1.1, cellT K.b Lc p'.1.1.1] n c₁ C₁ ∧
        CoeffBound (coarseChart (fun V => logCfieldT K W0 V (Ustar V) p p') V₀) 0
          ![cellT K.b Lc p.1.1.1, cellT K.b Lc p'.1.1.1] n c₁ C₁

/-- The coefficients at `V = 1` on the torus and on `ℤ⁴` at links in a cube of side at most `L/(2b)` (in
coarse units: diameter at most `L_c/2`; the torus links are the projections, `projLink`) differ by at
most `C₂e^{-L_c/C₂}`, for directions `|Y_i| ≤ 1`. -/
def Compare (K : Construction N ε) (W0 : LocalAction N c Cj) (r r' : ℝ) (n : ℕ) (C₂ : ℝ) : Prop :=
  ∀ Ustar Cst Lst, IsCritFamZ K W0 r r' Ustar Cst Lst → ∀ Lc Lf : ℕ+, (Lf : ℕ) = K.b * Lc →
    ∀ UstarT : Field (Torus Lc) (SU N) → Field (Torus Lf) (SU N), IsCritFamT K W0 r r' UstarT →
    ∀ (fs : Fin n → Link ℤ) (Ys : Fin n → Lie N), (∀ i, ‖Ys i‖ ≤ 1) →
      (∀ (e : Link ℤ) (α : LieIdx N),
        (ptDiam (Fin.append ![cellZ K.b e.1] fun i => (fs i).1) : ℝ) ≤ (Lc : ℝ) / 2 →
        |dirDeriv (coarseChart (fun V => inner ℝ (lieBasis N α) (logSU (Ustar V e))) 1) 0 fs Ys -
          dirDeriv (coarseChart (fun V => inner ℝ (lieBasis N α) (logSU (UstarT V (projLink Lf e)))) 1)
            0 (fun i => projLink Lc (fs i)) Ys| ≤ C₂ * Real.exp (-((Lc : ℝ) / C₂))) ∧
      ∀ (p p' : FreeLinkZ K.b N) (s s' : FreeLinkT K.b Lf N),
        s.1 = (projLink Lf p.1.1, p.1.2) → s'.1 = (projLink Lf p'.1.1, p'.1.2) →
        (ptDiam (Fin.append ![cellZ K.b p.1.1.1, cellZ K.b p'.1.1.1] fun i => (fs i).1) : ℝ) ≤
          (Lc : ℝ) / 2 →
        |dirDeriv (coarseChart (fun V => critHessZ K W0 V (Ustar V) p p') 1) 0 fs Ys -
          dirDeriv (coarseChart (fun V => critHessT K W0 V (UstarT V) s s') 1) 0
            (fun i => projLink Lc (fs i)) Ys| ≤ C₂ * Real.exp (-((Lc : ℝ) / C₂)) ∧
        |dirDeriv (coarseChart (fun V => Cst V p p') 1) 0 fs Ys -
          dirDeriv (coarseChart (fun V => CfieldT K W0 V (UstarT V) s s') 1) 0
            (fun i => projLink Lc (fs i)) Ys| ≤ C₂ * Real.exp (-((Lc : ℝ) / C₂)) ∧
        |dirDeriv (coarseChart (fun V => Lst V p p') 1) 0 fs Ys -
          dirDeriv (coarseChart (fun V => logCfieldT K W0 V (UstarT V) s s') 1) 0
            (fun i => projLink Lc (fs i)) Ys| ≤ C₂ * Real.exp (-((Lc : ℝ) / C₂))

/-- l.criticalfield (ii) and clause (iv) (11:184) for `W0`, `r`, `r'`:
* `log 𝒞(V)` exists on `ℤ⁴` for `|V_e| ≤ r'` (`IsLogCfieldZ`, the calculus of 11:220-228);
* "the derivatives … of `log U_*(V)`, `𝒞(V)^{-1}`, `𝒞(V)` and `log 𝒞(V)` are multilinear maps with
  exponentially decaying coefficients, uniformly in `Λ`", at `V = 1` (11:184) and at every `V` with
  `|V_e| < r'`, uniformly in `V` (B:69) — one `c₁`, `C₁` for each order `n` (`BoundZ`, `BoundT`);
* "The coefficients on `Λ` and on `ℤ⁴`, at links in a cube of side at most `L/(2b)`, differ by at most
  `Ce^{-L/C}`, with `C` depending only on `N` and the order" (`Compare`);
* (11:180, 11:234) `log 𝒞` is `C^∞` on a ball of bounded coarse fields on `ℤ⁴`
  (`SmoothLogZ`, `OneLoopDom.lean`). -/
def Body (K : Construction N ε) (W0 : LocalAction N c Cj) (r r' : ℝ) : Prop :=
  (∀ V : Field ℤ (SU N), (∀ f, absSU (V f) ≤ r') → ∀ U, IsCriticalZ K W0 r V U →
    ∃ L, IsLogCfieldZ K W0 r V U L) ∧
  (∀ n : ℕ, ∃ c₁ C₁ : ℝ, 0 < c₁ ∧ BoundZ K W0 r r' n c₁ C₁ ∧
    ∀ Lc Lf : ℕ+, (Lf : ℕ) = K.b * Lc → BoundT K W0 r r' n c₁ C₁ Lc Lf) ∧
  (∀ n : ℕ, ∃ C₂ : ℝ, 0 < C₂ ∧ Compare K W0 r r' n C₂) ∧ SmoothLogZ K W0 r r'

/-- **x.critcoeff** (11:215-239): l.criticalfield (ii) without its last claim, and clause (iv), with the
radii of x.critfield (`∀ r' ≤ s`: a family on a smaller ball has the bounds at every interior point, so a
user with `|V₀_e| ≤ r' < s` takes the family on the `s`-ball). Shape `NEK`, the flow quantified. Users:
l.criticalfield (verbatim conjunct), M3 (through l.criticalfield). -/
def Stmt (N : ℕ) (ε : ℝ) (K : Construction N ε) : Prop :=
  ∀ q : ℕ, 1 ≤ q → ∀ Fd : PertFlow K q, ∃ c₀ : ℝ, 0 < c₀ ∧ c₀ ≤ K.δ₀ / 16 ∧
    ∀ r : ℝ, 0 < r → r ≤ c₀ → ∃ s : ℝ, 0 < s ∧ ∀ r' : ℝ, 0 < r' → r' ≤ s → Body K (Fd.Winf 0) r r'

end CritCoeff

/-! ## l.criticalfield (Lemma 11.4) -/

namespace CriticalField

variable {c : ℝ} {Cj : ℕ → ℝ}

/-- l.criticalfield (iii) (11:186) for `W0`, `r`, `r'`, with the reading of 11:244 and B:81:
* "For `|t| ≤ t₀` the field `Ũ^{(t)}` is a critical point of `Φ(·,U^{(t)})`" — `IsStationaryZ`;
* "If `tA^{(1)}` is inserted for `B` in the Taylor series at `B = 0` of `log U_*(exp(B))`, … the result is
  `tÃ^{(1)}`" — `taylorInsert` of every component, every order `n`;
* "… of `𝒞(exp(B))⁻¹` and of `log 𝒞(exp(B))` … `𝒞⁻¹` and `log 𝒞`, … modulo `t³`" — at the free links
  `(by + r, i)`, `α`, the entries of `CinvOp` and `-(CinvOp).logT` (`log 𝒞 = -log 𝒞⁻¹`), `n ≤ 2`;
* "it replaces `U_*(V)` by `Ũ^{(t)}`" (B:81; 11:244): for a smooth `G(U, V)` of finitely many fine and
  coarse links, inserting into `G(U_*(exp B), exp B)` gives the Taylor coefficients of `G(Ũ^{(t)}, U^{(t)})`.
The functions `U_*`, `𝒞`, `log 𝒞` are any with `IsCritFamZ` (unique by (i)). -/
def PartIII (K : Construction N ε) (W0 : LocalAction N c Cj) (r r' : ℝ) : Prop :=
  ∃ t₀ : ℝ, 0 < t₀ ∧ ∀ X : Lie N, ‖X‖ = 1 →
    (∀ t : ℝ, |t| ≤ t₀ → IsStationaryZ K W0 (magField X t) (magTilde K.b X t)) ∧
    ∀ Ustar Cst Lst, IsCritFamZ K W0 r r' Ustar Cst Lst →
      (∀ (e : Link ℤ) (α : LieIdx N) (n : ℕ),
        taylorInsert (coarseChart (fun V => inner ℝ (lieBasis N α) (logSU (Ustar V e))) 1)
            (magA1 X) n =
          if n = 1 then inner ℝ (lieBasis N α) (magTildeA1 K.b X e) else 0) ∧
      (∀ (p p' : FreeLinkZ K.b N) (y y' : Pt ℤ) (a a' : FreeIdx K.b N),
        p.1 = (a.1.link y, a.1.2.2) → p'.1 = (a'.1.link y', a'.1.2.2) → ∀ n : Fin 3,
          taylorInsert (coarseChart (fun V => critHessZ K W0 V (Ustar V) p p') 1) (magA1 X) n =
            CinvOp K W0 X n y y' a a' ∧
          taylorInsert (coarseChart (fun V => Lst V p p') 1) (magA1 X) n =
            -((CinvOp K W0 X).logT n y y' a a')) ∧
      ∀ (S S' : Finset (Link ℤ)) (G : Field ℤ (SU N) → Field ℤ (SU N) → ℝ),
        (∀ U U' V V', (∀ e ∈ S, U e = U' e) → (∀ f ∈ S', V f = V' f) → G U V = G U' V') →
        (∀ (U V : Field ℤ (SU N)) (j : ℕ), ContDiffAt ℝ j
          (fun ab : (S → Lie N) × (S' → Lie N) =>
            G (expMul (extendZero S ab.1) U) (expMul (extendZero S' ab.2) V)) 0) →
        ∀ n : ℕ, taylorInsert (coarseChart (fun V => G (Ustar V) V) 1) (magA1 X) n =
          taylorCoeff n fun t => G (magTilde K.b X t) (magField X t)

/-- **l.criticalfield** (11:175-189). Clause map:
* "Let the number `c` in the region of integration … be small … There is `c' > 0`" — `∃ c₀ > 0` with
  `c₀ ≤ δ₀/16`, `∀ r ∈ (0, c₀], ∃ s > 0, ∀ r' ∈ (0, s]` (`r`, `r'` are the paper's `c`, `c'`;
  11:202, M2R6), for every flow `Fd` (`W_{∞,0}`); the region radius `r` is also the Laplace radius of
  l.fixedfield (11:260-269: `r ≤ min(c₀, ε₀)`, M2-LATE 2); smooth dependence of (i) at every `|V₀_e| < r'`
  (`SmoothSlicesAt j` for every `j`, 11:180, 11:188) is in `CritField.Body`;
* (i) — `CritField.Body` (x.critfield); (ii) and (iv) — `CritCoeff.Body` (x.critcoeff); the last claim of
  (ii) — `TaylorRules.Stmt N` (x.taylorrules); (iii) — `PartIII`, on `ℤ⁴`, with its own `t₀`;
* "We do not claim that these series converge" — the Taylor series are read coefficient by coefficient
  (`dirDeriv`, `taylorInsert`). Shape `NEK`. Users: l.fixedfield, l.changevariables (11:333-335), M3
  (l.fieldenergy, x.reproduction: B:19, B:31, B:55, B:67-69, B:81). -/
def Stmt (N : ℕ) (ε : ℝ) (K : Construction N ε) : Prop :=
  TaylorRules.Stmt N ∧
  ∀ q : ℕ, 1 ≤ q → ∀ Fd : PertFlow K q, ∃ c₀ : ℝ, 0 < c₀ ∧ c₀ ≤ K.δ₀ / 16 ∧
    ∀ r : ℝ, 0 < r → r ≤ c₀ → ∃ s : ℝ, 0 < s ∧ ∀ r' : ℝ, 0 < r' → r' ≤ s →
      CritField.Body K (Fd.Winf 0) r r' ∧ CritCoeff.Body K (Fd.Winf 0) r r' ∧
        PartIII K (Fd.Winf 0) r r'

end CriticalField

/-! ## l.fixedfield (Lemma 11.5) -/

namespace FixedField

/-- l.fixedfield (i) (11:255): "`a_{∞,1} = -[t²] Tr log 𝒞`" — with `log 𝒞 = -log 𝒞⁻¹` (module doc),
`Fd.ainf 1 = (CinvOp K (Fd.Winf 0) X).trLog 2`. -/
def PartI (N : ℕ) (ε : ℝ) (K : Construction N ε) : Prop :=
  ∀ q : ℕ, 1 ≤ q → ∀ Fd : PertFlow K q, ∀ X : Lie N, ‖X‖ = 1 →
    Fd.ainf 1 = (CinvOp K (Fd.Winf 0) X).trLog 2

/-- l.fixedfield (ii) (11:256): "`1 - Q'𝒥 = 𝒦`, as covariant `t`-kernels on the coarse lattice" — equality
of the `t`-kernels `TKernel.one - qPrime * Jop` and `Kcoarse` (`W_{∞,0} = Fd.Winf 0`). -/
def PartII (N : ℕ) (ε : ℝ) (K : Construction N ε) : Prop :=
  ∀ q : ℕ, 1 ≤ q → ∀ Fd : PertFlow K q, ∀ X : Lie N, ‖X‖ = 1 →
    TKernel.one - (qPrime K X).mul (Jop K (Fd.Winf 0) X) = Kcoarse (Fd.Winf 0) X

/-- **l.fixedfield** (11:251-258). Clause map: (i) `PartI`, (ii) `PartII`; `a_{∞,1}` and `W_{∞,0}` of the
flow `Fd` (any order `q ≥ 1`; the paper's `q = 2`, 11:8). Difference: `log 𝒞` read as `-log 𝒞⁻¹`
(11:220-224, 11:248). Shape `NEK`. Users: p.oneloop (PartI), l.changevariables (PartII, 11:333), M3
(PartII, B:449). -/
def Stmt (N : ℕ) (ε : ℝ) (K : Construction N ε) : Prop := PartI N ε K ∧ PartII N ε K

end FixedField

/-! ## l.changevariables (Lemma 11.7) -/

namespace ChangeVariables

/-- **l.changevariables** (11:314-321), at `W_{∞,0} = Fd.Winf 0`. Clause map:
* "`𝒜` and `ℬ` are covariant `t`-kernels with covariant inverses" — `IsCov` and `HasCovInv` for the
  `changeA` (triples `(a,χ,B)` to pairs) and `changeB` (pairs `(χ,φ)` to fine functions), with
  `ad_X` on the sums (`adPair`, `adTriple`, `adFunPair`, `adFun`);
* "`[t²]𝔧(𝒜) = [t²]𝔧(ℬ) = 0`" — `jfrak … 2`;
* (e.blockform) "`𝒜*(𝒦̃ ⊕ 1)𝒜 = 𝒞⁻¹ ⊕ 0 ⊕ b⁻²𝒦`" — `tkSum`, `CinvOp`;
* "`𝒜⁻¹(∇̃ ⊕ 0)ℬ(χ,φ) = (0, χ, b⁻¹∇^{(t)}φ)`" — for every covariant two-sided inverse of `𝒜` (it is unique),
  the right side the `t`-kernel `(χ,φ) ↦ (0, χ, b⁻¹∇^{(t)}φ)` (`fromRows`, `fromCols`). No difference.
Shape `NEK`, the flow quantified. Users: x.detinterp, x.blocksymbols. -/
def Stmt (N : ℕ) (ε : ℝ) (K : Construction N ε) : Prop :=
  ∀ q : ℕ, 1 ≤ q → ∀ Fd : PertFlow K q, ∀ X : Lie N, ‖X‖ = 1 →
    IsCov (adPair X K.b) (adTriple X K.b) (changeA K (Fd.Winf 0) X) ∧
    HasCovInv (adPair X K.b) (adTriple X K.b) (changeA K (Fd.Winf 0) X) ∧
    IsCov (adFun X K.b) (adFunPair X K.b) (changeB K.b X) ∧
    HasCovInv (adFun X K.b) (adFunPair X K.b) (changeB K.b X) ∧
    jfrak (changeA K (Fd.Winf 0) X) 2 = 0 ∧ jfrak (changeB K.b X) 2 = 0 ∧
    (changeA K (Fd.Winf 0) X).adj.mul
        ((tkSum (Ktilde K.b (Fd.Winf 0) X) TKernel.one).mul (changeA K (Fd.Winf 0) X)) =
      tkSum (CinvOp K (Fd.Winf 0) X)
        (tkSum (0 : TKernel (IntIdx K.b N) (IntIdx K.b N)) (((K.b : ℝ) ^ 2)⁻¹ • Kcoarse (Fd.Winf 0) X)) ∧
    ∀ Ainv : TKernel (FreeIdx K.b N ⊕ (IntIdx K.b N ⊕ CellIdx 1 N)) (CellIdx K.b N ⊕ CellIdx 1 N),
      IsCov (adTriple X K.b) (adPair X K.b) Ainv →
      (changeA K (Fd.Winf 0) X).mul Ainv = TKernel.one → Ainv.mul (changeA K (Fd.Winf 0) X) = TKernel.one →
      Ainv.mul ((TKernel.fromRows (gradTilde K.b X) (0 : TKernel (CellIdx 1 N) (FunIdx K.b N))).mul
          (changeB K.b X)) =
        TKernel.fromRows (0 : TKernel (FreeIdx K.b N) (IntIdx K.b N ⊕ FunIdx 1 N))
          (TKernel.fromRows (TKernel.fromCols TKernel.one (0 : TKernel (IntIdx K.b N) (FunIdx 1 N)))
            (TKernel.fromCols (0 : TKernel (CellIdx 1 N) (IntIdx K.b N)) ((K.b : ℝ)⁻¹ • gradCoarse X)))

end ChangeVariables

/-! ## x.detinterp (11:346-369, Steps 1-2 of the proof of l.determinant) -/

namespace DetInterp

/-- **x.detinterp** (11:346-369). The path `𝒜_ϑ`, `ℬ_ϑ`, `𝒦_ϑ`, `∇_ϑ` and `𝒪`, `𝒪'`, `𝒳`, `𝒵` of 11:350-356 are
the definitions `Atheta` … `Zgen`. Clause map: Step 1 gives `2[t²]𝔈_f(η) = 𝔈₂(η)` and
`2[t²]𝔈_n(η) = [t²]Tr log(𝒞⁻¹ + η²) + 𝔈₂(bη)`; Step 2 gives `𝔈_1 = 𝔈_n`, `𝔈_0 = 𝔈_f`, (e.variation), and
that `Tr(𝒳 - 𝒵)` integrates to zero at the order `t²`. Stated as their consequence, the identity
`[t²]Tr log(𝒞⁻¹ + η²) - 𝔈₂(η) + 𝔈₂(bη) = -2η² ∫_0^1 [t²]Tr(𝒪𝒳 - 𝒪'𝒵) dϑ` with the integrand integrable,
for every `η > 0` (`regEnergy2`; `𝒞⁻¹ = CinvOp`), with the domain of the path (`PathDomain`, so that
the total `deriv`, `inv` and `holoC` there are the paper's; M2A6A 5). Shape `NEK`, the flow quantified.
Users: l.determinant, x.blocksymbols (`PathDomain`, 11:370-407). -/
def Stmt (N : ℕ) (ε : ℝ) (K : Construction N ε) : Prop :=
  ∀ q : ℕ, 1 ≤ q → ∀ Fd : PertFlow K q, ∀ X : Lie N, ‖X‖ = 1 → ∀ η : ℝ, 0 < η →
    PathDomain K (Fd.Winf 0) X η ∧
    IntervalIntegrable (fun θ => variationTerm K (Fd.Winf 0) X θ η) volume 0 1 ∧
    (CinvOp K (Fd.Winf 0) X + (η ^ 2) • TKernel.one).trLog 2 - regEnergy2 (Fd.Winf 0) X η +
        regEnergy2 (Fd.Winf 0) X (K.b * η) =
      -(2 * η ^ 2) * ∫ θ in (0 : ℝ)..1, variationTerm K (Fd.Winf 0) X θ η

end DetInterp

/-! ## x.blocksymbols (11:370-408, Steps 3-4 of the proof of l.determinant) -/

namespace BlockSymbols

/-- **x.blocksymbols** (11:370-408): "`|[t²]Tr(𝒪𝒳)| ≤ Cη⁻¹`, and the same for `𝒪'𝒵`, uniformly in `ϑ`" (11:368),
for `0 < η ≤ 1` (11:383, "uniformly in `ϑ` and in `η ≤ 1`") and `ϑ ∈ [0,1]`; `C` depends on `N` and the
flow (chosen after `Fd`, before `X`, as 11:8). Shape `NEK`. User: l.determinant. -/
def Stmt (N : ℕ) (ε : ℝ) (K : Construction N ε) : Prop :=
  ∀ q : ℕ, 1 ≤ q → ∀ Fd : PertFlow K q, ∃ C : ℝ, ∀ X : Lie N, ‖X‖ = 1 → ∀ η : ℝ, 0 < η → η ≤ 1 →
    ∀ θ ∈ Set.Icc (0 : ℝ) 1,
      |((Oresolv K (Fd.Winf 0) X θ η).mul (Xgen K (Fd.Winf 0) X θ)).Tr 2| ≤ C / η ∧
      |((Oresolv' K (Fd.Winf 0) X θ η).mul (Zgen K.b X θ)).Tr 2| ≤ C / η

end BlockSymbols

/-! ## l.determinant (Lemma 11.8) -/

namespace Determinant

/-- **l.determinant** (11:338-341): "As `η → 0`, `[t²] Tr log(𝒞⁻¹ + η²) = 𝔈₂(η) - 𝔈₂(bη) + o(1)`" — the
difference tends to `0` as `η → 0⁺` (`𝓝[>] 0`; `𝔈₂` needs `η > 0`), with `𝒞⁻¹ = CinvOp`, `𝔈₂ = regEnergy2`
at `W_{∞,0} = Fd.Winf 0`. No difference. Shape `NEK`. User: p.oneloop. -/
def Stmt (N : ℕ) (ε : ℝ) (K : Construction N ε) : Prop :=
  ∀ q : ℕ, 1 ≤ q → ∀ Fd : PertFlow K q, ∀ X : Lie N, ‖X‖ = 1 →
    Tendsto (fun η : ℝ => (CinvOp K (Fd.Winf 0) X + (η ^ 2) • TKernel.one).trLog 2 -
        (regEnergy2 (Fd.Winf 0) X η - regEnergy2 (Fd.Winf 0) X (K.b * η))) (𝓝[>] 0) (𝓝 0)

end Determinant

/-! ## l.slope (Lemma 11.9) -/

namespace Slope

/-- **l.slope** (11:410-413): "`η∂_η𝔈₂(η) = κ + O(η)` for `0 < η ≤ 1`" — `𝔈₂` (`regEnergy2` at
`W_{∞,0} = Fd.Winf 0`) is differentiable at every `η ∈ (0,1]` and `|η𝔈₂'(η) - κ| ≤ Cη` (Core `kappa`), with
`C` chosen after `Fd` and before `X` (11:8). Shape `NEK`. User: p.oneloop. -/
def Stmt (N : ℕ) (ε : ℝ) (K : Construction N ε) : Prop :=
  ∀ q : ℕ, 1 ≤ q → ∀ Fd : PertFlow K q, ∃ C : ℝ, ∀ X : Lie N, ‖X‖ = 1 → ∀ η : ℝ, 0 < η → η ≤ 1 →
    DifferentiableAt ℝ (regEnergy2 (Fd.Winf 0) X) η ∧
      |η * deriv (regEnergy2 (Fd.Winf 0) X) η - kappa N| ≤ C * η

end Slope

/-! ## p.oneloop (Proposition 11.6) -/

namespace OneLoop

/-- **p.oneloop** (11:303-306): "`a_{∞,1} = -κ log b`" — for every perturbative flow of every order
`q ≥ 1` (the paper's `q = 2`, 11:8), `Fd.ainf 1 = -(κ log b)`. Shape `NEK`. User:
p.coefficients (P3), in the form `∀ q ≥ 1, ∀ Fd : PertFlow K q, Fd.ainf 1 = -κ log b`. -/
def Stmt (N : ℕ) (ε : ℝ) (K : Construction N ε) : Prop :=
  ∀ q : ℕ, 1 ≤ q → ∀ Fd : PertFlow K q, Fd.ainf 1 = -(kappa N * Real.log K.b)

end OneLoop

end YMFlow.M2
