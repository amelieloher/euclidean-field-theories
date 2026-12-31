module

public import SigmaModel.Defs.Exp.Place
public import SigmaModel.Defs.Step.Formal

/-!
# e.step.terms, e.step.pair: the terms of the formal step (paper, L1899-L1934)

The log density of one regular step near alignment, without marks and masks, through order four in
`g`. The formulas are read in the formal algebra of `Defs/Step/Formal.lean`:
`V_Y = √(1-g²|v_Y|²) e + g v_Y` at a common pole `e`, `T_x = V_{[x]}`, and
`ξ_x = μ_x + g Π_{T_x} Z_x` with ambient noise `Z ~ N(0, C ⊗ I_n)`.

One formula serves the plane and every torus: `FormalInput X X'` has kernels `StepOps X X'`; on the
plane they are those of a regular step, on a torus their folds. The physical vector, the cross term
and the terms `Z_f, N_h` of (e.obs.energy) are written with `𝖤, 𝖤', 𝖬, 𝖭`, as in Section 5. So the
formula makes sense for truncated kernels, and there it is the Taylor series of the exponents of
Section 5 (`LowExpansion`). For exact kernels `𝓡 = (𝖣_i(q - PV), QPV - m̂)`,
`U_f = (𝖣_{i+1}V)_f · (𝖣_{i+1}(m - m̂))_f` and `Z_f = N_h = 0`: these are the formulas of the paper
(`FormalExact`).

**Conventions**, which the factors of Section 5 share:
* the graph chart `q_x = √(1-|ξ_x|²) T_x + ξ_x` instead of `Exp`, so `J(ξ)/J(0) = (1-|ξ|²)^{-1/2}`;
* the affine field `F^a = 𝓡(T, V)` is the physical vector at the parent spins, without the
  projections `Π_{T_h}` (`StepOn.affine`). p.obs.gaussian allows any offset, and `r^a` is still of
  second order;
* the origin of a term is the block of its first index: a fine site belongs to its block, a square
  indexed by a bond to the blocks of both ends with weight one half each. This respects the
  square symmetries without a choice.

`FormalInput.exponentAt Y` is `g²` times the sum of the terms `W_λ` with origin `Y`, a power series
in `g` without negative powers. Its coefficients from `g⁸` on have no meaning.
-/

@[expose] public section

open scoped Matrix

namespace SigmaModel

/-- The data of a formal step: number of components, grid, tori, kernels, constant `c₀`, square
symmetries, and the coefficients of the five polynomials. The terms use the kernels
`C, Q, 𝖤, 𝖤', 𝖬, 𝖭`. -/
structure FormalInput (X X' : Type) [AddCommGroup X] [AddCommGroup X'] where
  /-- the number of components -/
  n : ℕ
  /-- the grid -/
  grid : StepGrid
  /-- the periods of the fine sites -/
  fine : Periods X
  /-- the periods of the blocks -/
  coarse : Periods X'
  /-- the kernels -/
  ops : StepOps X X'
  /-- `c₀` -/
  c₀ : ℝ
  /-- the square symmetries -/
  sym : Finset (Bool × Bool × Bool)
  /-- the coefficients of the five polynomials -/
  poly : PolyCoef

/-- `V_Y = √(1 - g²|v_Y|²) e + g v_Y` (L1926). -/
noncomputable def outSpin {X X' : Type} (Y : X') : FormalVec X X' :=
  let t : Formal X X' := formalG ^ 2 * PowerSeries.C (letter (.out Y) (.out Y))
  formalSqrt t • legVec .pole + (formalG : Formal X X') • legVec (.out Y)

/-- The block-average rows have mass one, including on the plane (L1901–L1902). -/
def FormalInput.AvgOne {X X' : Type} [AddCommGroup X] [AddCommGroup X']
    (I : FormalInput X X') : Prop :=
  ∀ Y, HasSum (I.ops.avg Y) 1

namespace FormalInput

variable {X X' : Type} [AddCommGroup X] [AddCommGroup X'] (I : FormalInput X X')

/-! ### The spins -/

/-- The block `[x]`. -/
def parent (x : X) : X' := I.fine.blockOf I.grid I.coarse x

/-- `T_x = V_{[x]}` (L1313). -/
noncomputable def ref (x : X) : FormalVec X X' := outSpin (I.parent x)

/-- The rows of `𝖣_i`. -/
noncomputable def rows : RowOf X → X → ℝ := rowKer I.fine.step I.c₀ I.ops.root

/-- The rows of `𝖣_{i+1}`. -/
noncomputable def rows' : RowOf X' → X' → ℝ := rowKer I.coarse.step I.c₀ I.ops.root'

/-- `𝖣^∞ = (𝖣_i, -Q)` (L1906). -/
noncomputable def full (h : RowOf X ⊕ X') (x : X) : ℝ :=
  h.elim (fun r => I.rows r x) fun Y => -I.ops.avg Y x

/-- `𝖧 = 𝖣*𝖣 + Q*Q`. -/
noncomputable def prec : X → X → ℝ := I.ops.gram I.fine.step I.c₀

/-- `ζ = 𝖣_{i+1} V`. -/
noncomputable def dual : RowOf X' → FormalVec X X' := kerVec I.rows' outSpin

/-- `𝖬 ζ`. -/
noncomputable def carry : RowOf X ⊕ X' → FormalVec X X' := kerVec I.ops.isoM I.dual

/-- The physical vector `𝓡 = (𝖣_i q, V - m̂) - 𝖬 ζ` for input spins `q` with directions `m̂`
(L1323). -/
noncomputable def physicalAt (q : X → FormalVec X X') (d : X' → FormalVec X X')
    (h : RowOf X ⊕ X') : FormalVec X X' :=
  h.elim (kerVec I.rows q) (fun Y => outSpin Y - d Y) - I.carry h

/-- `F^a = 𝓡(T, V)`: the physical vector at the parent spins, whose means are the `V_Y`. -/
noncomputable def offset : RowOf X ⊕ X' → FormalVec X X' := I.physicalAt I.ref outSpin

/-- `μ = -Π C Π (𝖣^∞)* F^a` (L1328). -/
noncomputable def mean (x : X) : FormalVec X X' :=
  -formalTang (I.ref x) (kerVec I.ops.cov (fun y => formalTang (I.ref y)
    (kerVec (kerT I.full) I.offset y)) x)

/-- `r^a = 𝖣^∞ μ + F^a` (L1328). -/
noncomputable def residual (h : RowOf X ⊕ X') : FormalVec X X' :=
  kerVec I.full I.mean h + I.offset h

/-- `ξ = μ + g Π Z` (L1333). -/
noncomputable def chart (x : X) : FormalVec X X' :=
  I.mean x + (formalG : Formal X X') • formalTang (I.ref x) (legVec (.noise x))

/-- `q_x = √(1-|ξ_x|²) T_x + ξ_x`. -/
noncomputable def fineSpin (x : X) : FormalVec X X' :=
  formalSqrt (formalDot (I.chart x) (I.chart x)) • I.ref x + I.chart x

/-- `m_Y = (Q q)_Y`. -/
noncomputable def blockMean (Y : X') : FormalVec X X' := kerVec I.ops.avg I.fineSpin Y

/-- `m̂_Y = m_Y / |m_Y|`. -/
noncomputable def blockDir (Y : X') : FormalVec X X' :=
  formalInvSqrt (1 - formalDot (I.blockMean Y) (I.blockMean Y)) • I.blockMean Y

/-- `𝓡` at the sample (L1901). -/
noncomputable def physical : RowOf X ⊕ X' → FormalVec X X' := I.physicalAt I.fineSpin I.blockDir

/-- `U_f = ζ_f · (𝖬*(𝖣_i q, V - m̂) - ζ)_f` (L1219, L1902). -/
noncomputable def crossTerm (f : RowOf X') : Formal X X' :=
  formalDot (I.dual f) (kerVec (kerT I.ops.isoM)
    (Sum.elim (kerVec I.rows I.fineSpin) fun Y => outSpin Y - I.blockDir Y) f - I.dual f)

/-- `N_h = |𝖭 ζ|²_h / 2` (L1218). -/
noncomputable def normalTerm (h : RowOf X' ⊕ X') : Formal X X' :=
  (1 / 2 : ℝ) • formalDot (kerVec I.ops.isoN I.dual h) (kerVec I.ops.isoN I.dual h)

/-- `Z_f = ζ_f · (ζ - 𝖬*𝖬ζ - 𝖭*𝖭ζ)_f / 2` (L1220). -/
noncomputable def defectTerm (f : RowOf X') : Formal X X' :=
  (1 / 2 : ℝ) • formalDot (I.dual f) (I.dual f - kerVec (kerT I.ops.isoM) I.carry f -
    kerVec (kerT I.ops.isoN) (kerVec I.ops.isoN I.dual) f)

/-! ### The old polynomials -/

/-- `y_o(o + r) = Π_{q_o} q_{o+r}` for a displacement `r` of the plane. -/
noncomputable def relative (o : X) (r : Site 0 0) : FormalVec X X' :=
  formalTang (I.fineSpin o) (I.fineSpin (o + I.fine.proj (toLattice r)))

/-- The compensating square `S_o` (L1070). -/
noncomputable def square (o : X) : Formal X X' :=
  (1 / 4 : ℝ) • ∑ i : Fin 2, (formalDot (I.relative o (step 0 0 i)) (I.relative o (step 0 0 i)) +
    formalDot (I.relative o (-step 0 0 i)) (I.relative o (-step 0 0 i)))

/-- The term of the polynomials at the anchor `o` with displacements `r`: `polyTermOn`. -/
noncomputable def polyAt (o : X) {h : ℕ} (r : Fin h → Site 0 0 × Site 0 0) : Formal X X' :=
  ((I.sym.card : ℝ)⁻¹) • (∑ γ ∈ I.sym, ∏ i,
      formalDot (I.relative o (sqMap γ (r i).1)) (I.relative o (sqMap γ (r i).2))) -
    if h = 1 then (∑ i, dispInner (r i).1 (r i).2) • I.square o else 0

/-! ### The determinant and the precision -/

/-- `(E_N)_{xy} = -𝖧_{xy} |T_x - T_y|²/2` (L1134). -/
noncomputable def radial (x y : X) : Formal X X' :=
  (-(I.prec x y) / 2) • formalDot (I.ref x - I.ref y) (I.ref x - I.ref y)

/-- `(C E_N)_{xy}`. -/
noncomputable def covRadial (x y : X) : Formal X X' :=
  formalSum fun z => I.ops.cov x z • I.radial z y

/-- `(R_N* U)_w = ∑_x 𝖧_{xw} T_w · U_x` for tangent `U_x` (L1134). -/
noncomputable def mixed (U : X → FormalVec X X') (w : X) : Formal X X' :=
  formalSum fun x => I.prec x w • formalDot (I.ref w) (U x)

/-- The part with first argument `U_x` of `⟨U, D_N U⟩`, `D_N = R_N (C - C E_N C) R_N*` (L1911). -/
noncomputable def tangentForm (U : X → FormalVec X X') (x : X) : Formal X X' :=
  formalSum fun w => (I.prec x w • formalDot (I.ref w) (U x)) *
    formalSum fun z => (I.ops.cov w z • I.mixed U z -
      formalSum fun w' => I.covRadial w w' * (I.ops.cov w' z • I.mixed U z))

/-! ### The terms and their origins -/

open Classical in
/-- The weight of a fine site at the origin `Y`. -/
noncomputable def siteWeight (Y : X') (x : X) : ℝ := if I.parent x = Y then 1 else 0

open Classical in
/-- The weight at the origin `Y` of a row: one half for each end of a fine bond, one for a block. -/
noncomputable def rowWeight (Y : X') (h : RowOf X ⊕ X') : ℝ :=
  h.elim (fun r => endWeight I.grid I.fine I.coarse r.2 Y) fun Z => if Z = Y then 1 else 0

/-- The weight at the origin `Y` of a bond of blocks: one half for each end. -/
noncomputable def bondWeight (Y : X') (f : RowOf X') : ℝ := coarseEndWeight I.coarse f.2 Y

/-- The weight at the origin `Y` of an output of `𝖭`: a bond, or a plaquette with its corners. -/
noncomputable def normalWeight (Y : X') (h : RowOf X' ⊕ X') : ℝ :=
  h.elim (I.bondWeight Y) fun Z => cornerWeight I.coarse Z Y

/-- **e.step.terms**: `g²` times the sum of the terms `W_λ` of (L1914-L1922) with origin `Y`. -/
noncomputable def exponentAt (Y : X') : Formal X X' :=
  -- the area `log (J(ξ_x)/J(0))`
  formalG ^ 2 * formalSum (fun x => I.siteWeight Y x •
      formalHalfLog (formalDot (I.chart x) (I.chart x))) -
    -- the cross terms
    formalSum (fun f => I.bondWeight Y f • (I.crossTerm f + I.defectTerm f)) -
    formalSum (fun h => I.normalWeight Y h • I.normalTerm h) -
    -- the old polynomials, `g² b^{h-j} = g^{2+2j-2h}`
    (∑ p ∈ polyOrders, formalG ^ (2 + 2 * p.1 - 2 * p.2) * formalSum (fun o => I.siteWeight Y o •
      formalSum fun r : Fin p.2 → Site 0 0 × Site 0 0 => I.poly p.1 p.2 r • I.polyAt o r)) -
    -- the squares
    (1 / 2 : ℝ) • formalSum (fun h => I.rowWeight Y h • (formalDot (I.physical h) (I.physical h) -
      formalDot (kerVec I.full I.chart h + I.offset h) (kerVec I.full I.chart h + I.offset h) +
      formalDot (I.residual h) (I.residual h))) +
    -- the determinant
    (1 / 2 : ℝ) • (formalG ^ 2 * formalSum (fun x => I.siteWeight Y x • (I.covRadial x x -
      (1 / 2 : ℝ) • formalSum fun z => I.covRadial x z * I.covRadial z x))) -
    -- the precision: E_T = -D_N at exact precision (L1123, L1911, L1920)
    (1 / 2 : ℝ) • formalSum (fun y => I.siteWeight Y y • (I.tangentForm I.chart y -
      I.tangentForm I.mean y))

/-- `∑_λ W_{λ,j}` at the origin `Y` (L1926). -/
noncomputable def term (j : ℕ) (Y : X') : Gram X X' := PowerSeries.coeff (j + 2) (I.exponentAt Y)

/-- The expectation over the noise. -/
noncomputable def avgNoise (F : Gram X X') : Gram X X' := gramMean I.n I.ops.cov F

/-- **e.step.pair**: `𝒟_2` at the origin `Y` (L1930). -/
noncomputable def second (Y : X') : Gram X X' := -I.avgNoise (I.term 2 Y)

/-- **e.step.pair**: `𝒟_4` at the origin `Y`, where a pair has the origin of its first factor
(L1931-L1932). -/
noncomputable def fourth (Y : X') : Gram X X' :=
  -I.avgNoise (I.term 4 Y) -
    (1 / 2 : ℝ) • gramSum fun Z => gramCov I.n I.ops.cov (I.term 2 Y) (I.term 2 Z)

/-- The coefficient of `g^m` in the negative logarithm: minus the mean of the terms of order `m` and
minus half the covariances of total order `m`, where a pair has the origin of its first factor. For
exact kernels it is `𝒟_2, 𝒟_4` for `m = 2, 4`, and zero for `m = 0, 1, 3, 5` (`FormalOrders`); for
truncated kernels it is what remains after all cutoffs are removed (`LowMoments`). -/
noncomputable def lowCoef (m : ℕ) (Y : X') : Gram X X' :=
  -I.avgNoise (I.term m Y) - (1 / 2 : ℝ) • gramSum fun Z =>
    ∑ p ∈ Finset.antidiagonal m, gramCov I.n I.ops.cov (I.term p.1 Y) (I.term p.2 Z)

/-- The Wick sums and the outer sum over second origins at the retained orders (L1943, L2050). -/
def HasPairSums : Prop :=
  ∀ Y, (∀ i ≤ 5, (I.term i Y).HasMean I.n I.ops.cov) ∧
    ∀ i ≤ 5, ∀ j ≤ 5,
      (∀ Z, (I.term i Y).HasCov I.n I.ops.cov (I.term j Z)) ∧
      Gram.SummableFamily (fun Z => gramCov I.n I.ops.cov (I.term i Y) (I.term j Z))

/-- The output energy `E' = ‖𝖣_{i+1} V‖²/2` at the origin `Y`, each square divided equally among the
ends of its bond (L1934). -/
noncomputable def energyAt (Y : X') : Formal X X' :=
  (1 / 2 : ℝ) • formalSum fun f => I.bondWeight Y f •
    formalDot (kerVec I.rows' outSpin f) (kerVec I.rows' outSpin f)

end FormalInput

end SigmaModel

