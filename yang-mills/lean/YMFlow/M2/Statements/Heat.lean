module

public import YMFlow.M2.Statements.Common
public import YMFlow.Paper.Defs.S12

/-!
# M2 (`Statements/Heat.lean`): the heat recursion and the Gaussian part of Section 8

The statements of the eleven nodes of
this part: x.vertices,
x.heatops, x.heatrec, x.heatgauss, x.normequiv, x.polybridge, x.formalz, x.formaltorus, l.graphs.i, l.graphs.iii,
l.graphs.iv. Paper lines are lines of the paper's sections (`08:178` = 08-formal.tex line 178).

**Objects.** The recursion, its outputs and their domains are the ones in the definition modules (`Paper/Defs/S8Heat`, `S8`, `Formal`,
`S9`, `S12Poly`, `S12`); so are the finite-summability predicates.

**New definitions**, one geometry for the heat, flow, one-step and main statements: the positions of mixed slots (`posZ`,
`posT`, `posAllT`), the norm with one slot fixed `kernANorm`, the locality norm `polyLocNorm`, the line norm `lineNorm`,
the finite evaluations `kernEvalT`, `polyEvalT`, the inputs `GraphsInput`; the laws `CoordAbsLaws` (instances
for `ℤ` and the tori), the periodisation `perMK`, `perCK` (`liftsT`, `PerInv`, `perErr`, `PerData`)
and the domain `FormalConv`; for x.formaltorus `perGammaZ`, `formalAvgZPer`. `formPullK`, `ZPolyParity`: `Common`.
**Shapes.** `N ε K` for Vertices, HeatGauss, FormalZ, FormalTorus, GraphsBound, GraphsChange, GraphsTorus; `N` for
HeatOps, HeatRec, NormEquiv, PolyBridge. No definition of a later file is needed. -/

@[expose] public section

noncomputable section

open MeasureTheory
open scoped ENNReal NNReal

namespace YMFlow
namespace M2
variable {N : ℕ} {ε : ℝ}

/-! ## The mixed-slot geometry and the norms -/

/-- The diameter `max_{i,i'} |pos e_i - pos e_{i'}|` of a tuple of slots for a position map ("the distance
is the maximum norm of the position difference … on a torus use the quotient distance"; 08:172, "A link $(y,i)$ of the
coarse lattice has the position $by$"); `0` for the empty tuple. -/
def posDiam {X R : Type} [CommRing R] [CoordAbs R] (pos : X → Pt R) {d : ℕ} (es : Fin d → X) : ℕ :=
  Finset.univ.sup fun st : Fin d × Fin d => pdist (pos (es st.1)) (pos (es st.2))

/-- The distance of a point from a finite set of points (`0` for the empty set). -/
def posDistTo {R : Type} [CommRing R] [CoordAbs R] (Ys : Finset (Pt R)) (x : Pt R) : ℕ :=
  if h : Ys.Nonempty then Ys.inf' h (fun y => pdist x y) else 0

/-- `r` of 09:244: the largest distance of a slot of the tuple from the anchor set (`0` for the empty tuple: "weight one
for constants"). -/
def posRadius {X R : Type} [CommRing R] [CoordAbs R] (pos : X → Pt R) (Ys : Finset (Pt R)) {d : ℕ}
    (es : Fin d → X) : ℕ :=
  Finset.univ.sup fun i => posDistTo Ys (pos (es i))

/-- **The norm with one slot fixed** of a kernel of degree `d` (`‖F‖_r = sup_e max_i Σ_{e : e_i = e} e^{r
diam e} |F(e)|`; (e.formnorm) with the positions of 08:172), with the coefficient size `Σ_α |F(e,α)|` in the basis
`lieBasis` (x.normequiv compares it with the operator norm). For a kernel on fine slots only it is the M1 `Form.wnorm`
up to these factors; for coarse slots with the positions `b y` it is the intrinsic norm at the rate `b r` (06:15). In
`[0, ∞]`; `0` in degree `0`. -/
def kernANorm {X R : Type} [CommRing R] [CoordAbs R] (pos : X → Pt R) (r : ℝ) {d : ℕ}
    (F : (Fin d → X × LieIdx N) → ℝ) : ℝ≥0∞ :=
  ⨆ (x : X) (i : Fin d), ∑' es : {es : Fin d → X // es i = x},
    ENNReal.ofReal (Real.exp (r * posDiam pos es.1)) *
      ∑ α : Fin d → LieIdx N, (‖F (fun k => (es.1 k, α k))‖₊ : ℝ≥0∞)

/-- **The locality norm at a finite set** (09:243-245, "local at~$\mathcal Y$ with rate~$\nu$ if the sum over its
monomials of $e^{\nu r}$ times the absolute value of the coefficient is at most one. Here $r$ is the largest distance of
a link of the monomial from~$b\mathcal Y$"; 12:18-20 at the origin): the sum over the degrees and the slot tuples of
`e^{r ρ} |P_d(s)|`, `ρ` the largest distance of a slot from the anchors. For symmetric kernels the sum over tuples is
the sum over monomials. In `[0, ∞]`. -/
def polyLocNorm {X R : Type} [CommRing R] [CoordAbs R] (pos : X → Pt R) (Ys : Finset (Pt R)) (r : ℝ)
    (P : (d : ℕ) → (Fin d → X × LieIdx N) → ℝ) : ℝ≥0∞ :=
  ∑' d : ℕ, ∑' s : Fin d → X × LieIdx N,
    ENNReal.ofReal (Real.exp (r * posRadius pos Ys (fun i => (s i).1))) * (‖P d s‖₊ : ℝ≥0∞)

/-- `m_r(M)`: the larger of the suprema of the row and column sums of `|M|` weighted by `e^{r dist}`. In
`[0, ∞]`. -/
def lineNorm {X Y R : Type} [CommRing R] [CoordAbs R] (posX : X → Pt R) (posY : Y → Pt R) (r : ℝ)
    (M : X → Y → ℝ) : ℝ≥0∞ :=
  max (⨆ x, ∑' y, ENNReal.ofReal (Real.exp (r * pdist (posX x) (posY y))) * (‖M x y‖₊ : ℝ≥0∞))
    (⨆ y, ∑' x, ENNReal.ofReal (Real.exp (r * pdist (posX x) (posY y))) * (‖M x y‖₊ : ℝ≥0∞))

/-- Positions of the mixed slots on `ℤ⁴` (08:172): a fine free link at its base point, a coarse link
`(y,i)` at `b y`. -/
def posZ (b : ℕ) : FineZ b ⊕ Link ℤ → Pt ℤ
  | Sum.inl x => x.1.1
  | Sum.inr c => coarseZ b c.1

/-- The position `b y` of a coarse point `y` of the torus of side `L_c` in the fine torus of side `L_f` (Core `coarsePt`
when `L_f = b L_c`). -/
def coarsePosT (b : ℕ) {Lc : ℕ+} (Lf : ℕ+) (y : Pt (Torus Lc)) : Pt (Torus Lf) :=
  fun k => ((b * (y k).val : ℕ) : Torus Lf)

/-- Positions of the mixed slots on a torus with the free fine links (`S8` torus instance). -/
def posT (b : ℕ) (Lc Lf : ℕ+) : FreeT b Lf ⊕ Link (Torus Lc) → Pt (Torus Lf)
  | Sum.inl x => x.1.1
  | Sum.inr c => coarsePosT b Lf c.1

/-- Positions of the mixed slots on a torus with all fine links (the slots of the functions of `S9`). -/
def posAllT (b : ℕ) (Lc Lf : ℕ+) : Link (Torus Lf) ⊕ Link (Torus Lc) → Pt (Torus Lf)
  | Sum.inl e => e.1
  | Sum.inr c => coarsePosT b Lf c.1

/-- The value `Σ_s F(s) Π_i ⟨u_{α_i}, V_{e_i}⟩` of a kernel on finitely many slots (no factorial); for
mixed slots `V = (A, B)`. -/
def kernEvalT {X : Type} [Fintype X] {d : ℕ} (F : (Fin d → X × LieIdx N) → ℝ) (V : X → Lie N) : ℝ :=
  ∑ s : Fin d → X × LieIdx N, F s * ∏ i, inner ℝ (lieBasis N (s i).2) (V (s i).1)

/-- The value of a polynomial of degree at most `D`, given by its kernels, on finitely many slots. -/
def polyEvalT {X : Type} [Fintype X] (P : (d : ℕ) → (Fin d → X × LieIdx N) → ℝ) (D : ℕ)
    (V : X → Lie N) : ℝ :=
  ∑ d ∈ Finset.range (D + 1), kernEvalT (P d) V

/-- **The hypotheses of l.graphs on the input forms** (08:170, "symmetric translation invariant form of degree~$l$ with
$\|G_{h,l}\|_\nu<\infty$"; 08:180, "$\|G_{h,l}\|_\nu\le\eta^{-1}$ for all forms of weight at most~$n$"), for the pairs
`0 ≤ h ≤ q`, `l ≥ 2` of weight `1 ≤ l - 2 + 2h ≤ n`, the only ones that enter the outputs of weight at most `n`
(`GraphsBound.PartDep`). -/
def GraphsInput (q n : ℕ) (η ν : ℝ) (G : ℕ → (l : ℕ) → Form N l) : Prop :=
  ∀ h ≤ q, ∀ l, 2 ≤ l → 1 ≤ l + 2 * h - 2 → l + 2 * h - 2 ≤ n →
    (G h l).IsSymm ∧ (G h l).TransInv ∧ (G h l).wnorm ν ≤ ENNReal.ofReal η⁻¹

/-- **The laws of the coordinate absolute value** (Core `CoordAbs` has none, and
without them the join estimate is false): `|0| = 0`, `|-a| = |a|`, `|a + b| ≤ |a| + |b|`, so `pdist`
is a pseudometric (02:8, "Distances are taken in the maximum norm"; the quotient distance on tori).
Instances below for `ℤ⁴` and the tori, the only coordinate rings of the paper, so the estimates of x.heatops apply there
without a hypothesis. -/
class CoordAbsLaws (R : Type) [CommRing R] [CoordAbs R] : Prop where
  zero : CoordAbs.cabs (0 : R) = 0
  neg : ∀ a : R, CoordAbs.cabs (-a) = CoordAbs.cabs a
  add_le : ∀ a b : R, CoordAbs.cabs (a + b) ≤ CoordAbs.cabs a + CoordAbs.cabs b

instance : CoordAbsLaws ℤ := ⟨rfl, fun a => Int.natAbs_neg a, fun a b => Int.natAbs_add_le a b⟩

instance (L : ℕ+) : CoordAbsLaws (Torus L) :=
  ⟨by show (ZMod.valMinAbs (0 : ZMod (L : ℕ))).natAbs = 0; rw [ZMod.valMinAbs_zero]; rfl,
    fun a => ZMod.natAbs_valMinAbs_neg a,
    fun a b => (ZMod.natAbs_valMinAbs_add_le a b).trans (Int.natAbs_add_le _ _)⟩

/-! ### The periodisation of kernels (08:69-75) -/

/-- The tuples of mixed slots of `ℤ⁴` above a tuple of slots of the torus (free fine links of side `L_f`, coarse links
of side `L_c`), the first one at its standard lift (`liftLink`): 08:71-73, "$e_1'$ is a fixed link of~$\Z^4$
above~$e_1$, and the sum is over all links of~$\Z^4$ above $e_2,\ldots,e_l$". -/
def liftsT (b : ℕ) (Lc Lf : ℕ+) {d : ℕ} (s : Fin d → MSlot (FreeT b Lf) (Link (Torus Lc)) N) : Type :=
  {s' : Fin d → MSlot (FineZ b) (Link ℤ) N //
    (∀ k, (Sum.map (fun x : FineZ b => projLink Lf x.1) (projLink Lc) (s' k).1, (s' k).2) =
      (Sum.map Subtype.val id (s k).1, (s k).2)) ∧
    ∀ k : Fin d, (k : ℕ) = 0 →
      Sum.map Subtype.val id (s' k).1 = Sum.map (fun x : FreeT b Lf => liftLink x.1) liftLink (s k).1}

/-- **The periodic kernel** `P_L F = F^Λ` of a kernel on the mixed slots of `ℤ⁴` (08:69-73 "For kernels of operators we
use the same notation"; "fix a lift of one link and sum the other lifts independently"). A `tsum`;
the paper's for kernels invariant under the periods (`PerInv`) whose lift sums converge absolutely (`HeatOps.PerNorm`).
-/
def perMK (b : ℕ) (Lc Lf : ℕ+) {d : ℕ} (F : MKern (FineZ b) (Link ℤ) N d) : MKern (FreeT b Lf) (Link (Torus Lc)) N d :=
  fun s => ∑' s' : liftsT b Lc Lf s, F s'.1

/-- The periodic kernel of a kernel on the coarse links of `ℤ⁴` (the outputs `S_J F`), the first link at its standard
lift. -/
def perCK (Lc : ℕ+) {d : ℕ} (F : CKern (Link ℤ) N d) : CKern (Link (Torus Lc)) N d := fun s =>
  ∑' s' : {s' : Fin d → Link ℤ × LieIdx N // (∀ k, (projLink Lc (s' k).1, (s' k).2) = s k) ∧
    ∀ k : Fin d, (k : ℕ) = 0 → (s' k).1 = liftLink (s k).1}, F s'.1

/-- The kernel is invariant under the periods (08:69, "invariant under the translations by~$b\Z^4$"; the periods `L_f ℤ⁴
= b L_c ℤ⁴` are such translations): fine links shifted by `L_f v`, coarse links by `L_c v`, colours kept. -/
def PerInv (b : ℕ) (Lc Lf : ℕ+) {d : ℕ} (F : MKern (FineZ b) (Link ℤ) N d) : Prop :=
  ∀ (v : Pt ℤ) (s s' : Fin d → MSlot (FineZ b) (Link ℤ) N), (∀ k, (s' k).2 = (s k).2 ∧
    Sum.map Subtype.val id (s' k).1 = Sum.map (fun x : FineZ b => (x.1.1 + (Lf : ℤ) • v, x.1.2))
      (fun c : Link ℤ => (c.1 + (Lc : ℤ) • v, c.2)) (s k).1) → F s' = F s

/-- The covariance with the nonzero periods, `Σ_{v ≠ 0} Γ(x, y + L_f v)` on the fine slots of `ℤ⁴`: the trace with it is
the trace error `E_L` ("the other terms give \(P_L E_LF\), where \(E_L\) is the trace with the
nonzero-period covariance"). -/
def perErr (b : ℕ) (Lf : ℕ+) (Γ : Link ℤ → Link ℤ → ℝ) (x y : FineZ b) : ℝ :=
  ∑' v : {v : Pt ℤ // v ≠ 0}, Γ x.1 (y.1.1 + (Lf : ℤ) • v.1, y.1.2)

/-- The data of the periodisation identities ("uniform exponential pointwise bounds … and their exact
periodization"): `Γ`, `J` on the links of `ℤ⁴` (as M1 `Kern.gamma`, `Kern.jmap`; on the fine slots `x.1`) decay
exponentially (l.fluctuation (i)), are invariant under the periods, and the torus kernels `ΓT`, `JT` (as M1 `gammaT`,
`jmapT`) are their sums over the period translates at any lifts (l.fluctuation (vi); the clauses of M1
`Fluctuation.PartVI`), for `L_f = b L_c`. -/
def PerData (b : ℕ) (Lc Lf : ℕ+) (c₀ C₀ : ℝ) (Γ J : Link ℤ → Link ℤ → ℝ)
    (ΓT : Link (Torus Lf) → Link (Torus Lf) → ℝ) (JT : Link (Torus Lf) → Link (Torus Lc) → ℝ) : Prop :=
  (Lf : ℕ) = b * Lc ∧ 0 < c₀ ∧ (∀ e e', |Γ e e'| ≤ C₀ * Real.exp (-(c₀ * ldist e e'))) ∧
    (∀ e f, |J e f| ≤ C₀ * Real.exp (-(c₀ * pdist e.1 (coarseZ b f.1)))) ∧
    (∀ (v : Pt ℤ) (e e' : Link ℤ), Γ (e.1 + (Lf : ℤ) • v, e.2) (e'.1 + (Lf : ℤ) • v, e'.2) = Γ e e' ∧
      J (e.1 + (Lf : ℤ) • v, e.2) (e'.1 + (Lc : ℤ) • v, e'.2) = J e e') ∧
    (∀ e e', ΓT (projLink Lf e) (projLink Lf e') = ∑' v : Pt ℤ, Γ e (e'.1 + (Lf : ℤ) • v, e'.2)) ∧
    ∀ e f, JT (projLink Lf e) (projLink Lc f) = ∑' v : Pt ℤ, J e (f.1 + (Lc : ℤ) • v, f.2)

/-! ## x.normequiv -/

namespace NormEquiv
/-- 04:61, "For a multilinear form at given links, the largest coefficient in this basis and the norm used in part~(iii)
of Definition~\ref{d.admissible} bound each other up to factors which depend only on~$N$ and the degree": `coordDerivMax
M ≤ ‖M‖ ≤ D^l coordDerivMax M`, `D = dim 𝔰𝔲(N)` (the factor is explicit). -/
def PartCoord (N : ℕ) : Prop :=
  ∀ (l : ℕ) (M : ContinuousMultilinearMap ℝ (fun _ : Fin l => Lie N) ℝ),
    coordDerivMax (N := N) (fun X => M X) ≤ (‖M‖₊ : ℝ≥0∞) ∧
      (‖M‖₊ : ℝ≥0∞) ≤ (Fintype.card (LieIdx N) : ℝ≥0∞) ^ l * coordDerivMax (N := N) (fun X => M X)

/-- The same comparison for the coefficient size `Σ_α |M(u_α)|` of `kernANorm` and `polyLocNorm`: `‖M‖ ≤ Σ_α |M(u_α)| ≤
D^l ‖M‖`. -/
def PartSum (N : ℕ) : Prop :=
  ∀ (l : ℕ) (M : ContinuousMultilinearMap ℝ (fun _ : Fin l => Lie N) ℝ),
    (‖M‖₊ : ℝ≥0∞) ≤ ∑ α : Fin l → LieIdx N, (‖M (fun i => lieBasis N (α i))‖₊ : ℝ≥0∞) ∧
      ∑ α : Fin l → LieIdx N, (‖M (fun i => lieBasis N (α i))‖₊ : ℝ≥0∞) ≤
        (Fintype.card (LieIdx N) : ℝ≥0∞) ^ l * ‖M‖₊

/-- 12:18-20, "a polynomial with $\|P\|^\circ_\nu\le1$ and degree at most~$d$ is $(N^2-1)^d$ times a polynomial which is
local at the origin with rate~$\nu$. Conversely, a polynomial of degree at most~$d$ which is local at the origin with
rate~$\nu$ satisfies $\|P\|^\circ_\nu\le C(N,d)$": with `C(N,d) = 1`. `N ≥ 2` (02:3) makes `D ≥ 1`. Both inequalities
hold for every kernel; the tuple sum `polyLocNorm` is the sum over the monomials of the paper for symmetric kernels and
dominates it otherwise. -/
def PartPoly (N : ℕ) : Prop :=
  2 ≤ N → ∀ (ν : ℝ) (d : ℕ) (P : ZPoly N), P.DegLE d →
    ZPoly.wnorm ν P ≤ polyLocNorm (fun e : Link ℤ => e.1) {0} ν P ∧
      polyLocNorm (fun e : Link ℤ => e.1) {0} ν P ≤
        (Fintype.card (LieIdx N) : ℝ≥0∞) ^ d * ZPoly.wnorm ν P

/-- Local polynomials on a torus (09:243-245; conversions between
representations go through x.normequiv): a polynomial in the variables of M1 (`MvPolynomial (LocalVar b Lc Lf N)`, the
coordinates of the fine field outside `𝒯` and of the coarse field) of degree at most `d` which is local at `𝒴` with rate
`ν` (M1 `IsLocalAt`) is given by kernels on the mixed slots of the torus of degree at most `d` with locality norm at
most one at `b𝒴` (the norm of `PolyBridge.Loc`); conversely, kernels of degree at most `d` which vanish at the slots of
`𝒯`, with locality norm at most one, give such a polynomial. Used by l.polynomials and l.onevent with `PolyBridge.Loc`.
-/
def PartLocal (N : ℕ) : Prop :=
  ∀ (b : ℕ) (Lc Lf : ℕ+) (h : (Lf : ℕ) = b * Lc) (𝒴 : Finset (Pt (Torus Lc))) (ν : ℝ) (d : ℕ),
    (∀ f : MvPolynomial (LocalVar b Lc Lf N) ℝ, f.totalDegree ≤ d → IsLocalAt h f 𝒴 ν →
      ∃ P : MFam (Link (Torus Lf)) (Link (Torus Lc)) N, P.DegLE d ∧
        polyLocNorm (posAllT b Lc Lf) (𝒴.image (coarsePosT b Lf)) ν P ≤ 1 ∧
        ∀ (A : Field (Torus Lf) (Lie N)) (B : Field (Torus Lc) (Lie N)),
          polyEvalT P d (Sum.elim A B) = localEval f A B) ∧
    ∀ P : MFam (Link (Torus Lf)) (Link (Torus Lc)) N, P.DegLE d →
      (∀ (d' : ℕ) (s : Fin d' → (Link (Torus Lf) ⊕ Link (Torus Lc)) × LieIdx N),
        (∃ (k : Fin d') (e : Link (Torus Lf)), (s k).1 = Sum.inl e ∧ inTreeT b e) → P d' s = 0) →
      polyLocNorm (posAllT b Lc Lf) (𝒴.image (coarsePosT b Lf)) ν P ≤ 1 →
        ∃ f : MvPolynomial (LocalVar b Lc Lf N) ℝ, f.totalDegree ≤ d ∧ IsLocalAt h f 𝒴 ν ∧
          ∀ (A : Field (Torus Lf) (Lie N)) (B : Field (Torus Lc) (Lie N)),
            localEval f A B = polyEvalT P d (Sum.elim A B)

/-- **x.normequiv** (04:61; 12:18-21). Clause map: 04:61 → `PartCoord` (the coefficient
size `coordDerivMax` of `remNormD` against the operator norm of M1 forms); the coefficient sum used by the kernel norms
of this file → `PartSum`; 12:18-20 → `PartPoly` (`‖·‖°_ν` is `ZPoly.wnorm`, "local at the origin with rate ν" is
`polyLocNorm … {0} ν ≤ 1`). Differences: the factors are explicit (`D^l`, `D = Fintype.card (LieIdx N) = N² - 1`) and
`C(N,d) = 1`, which is stronger; the coarse version 12:21 is the same statement after the change of positions `y ↦ b y`.
09:243-245 on a torus → `PartLocal`. -/
def Stmt (N : ℕ) : Prop := PartCoord N ∧ PartSum N ∧ PartPoly N ∧ PartLocal N
end NormEquiv

/-! ## x.heatops -/

namespace HeatOps
/-- The trace (first primitive estimate): `‖tr_Γ F‖_r ≤ sup|Γ| ‖F‖_r` (with the coefficient sum the colour
factor `D²` of the design is `1`), and absolute convergence in positive output degree. -/
def Trace (N : ℕ) : Prop :=
  ∀ (Fi Co R : Type) [CommRing R] [CoordAbs R] (pos : Fi ⊕ Co → Pt R) (r g : ℝ) (Γ : Fi → Fi → ℝ)
    (d : ℕ) (F : MKern Fi Co N (d + 2)), 0 ≤ r → (∀ x y, |Γ x y| ≤ g) →
      kernANorm pos r (MKern.trace Γ F) ≤ ENNReal.ofReal g * kernANorm pos r F ∧
        (1 ≤ d → kernANorm pos r F ≠ ⊤ → ∀ s, MKern.TraceSummable Γ F s)

/-- The join: `‖join_Γ(F,G)‖_r ≤ m_r(Γ) ‖F‖_r ‖G‖_r`, and absolute convergence in positive output degree.
"The output diameter is bounded by the diameter of the `F` tuple plus `dist(x,y)` plus the diameter of the `G` tuple":
the triangle inequality, so for coordinate rings with `CoordAbsLaws`. -/
def Join (N : ℕ) : Prop :=
  ∀ (Fi Co R : Type) [CommRing R] [CoordAbs R] [CoordAbsLaws R] (pos : Fi ⊕ Co → Pt R) (r : ℝ) (Γ : Fi → Fi → ℝ)
    (p p' d : ℕ) (h : p + p' = d) (F : MKern Fi Co N (p + 1)) (G : MKern Fi Co N (p' + 1)), 0 ≤ r →
      kernANorm pos r (MKern.join Γ h F G) ≤
          lineNorm (pos ∘ Sum.inl) (pos ∘ Sum.inl) r Γ * kernANorm pos r F * kernANorm pos r G ∧
        (1 ≤ d → lineNorm (pos ∘ Sum.inl) (pos ∘ Sum.inl) r Γ ≠ ⊤ → kernANorm pos r F ≠ ⊤ →
          kernANorm pos r G ≠ ⊤ → ∀ s, MKern.JoinSummable Γ h F G s)

/-- The substitution: `‖S_J F‖_r ≤ m_r(S)^d ‖F‖_r`, `S` the slot kernel `slotS J`, and absolute
convergence ("the output diameter is bounded by the old diameter plus the length of the substitution line":
`CoordAbsLaws`, as `Join`). -/
def Subst (N : ℕ) : Prop :=
  ∀ (Fi Co R : Type) [DecidableEq Co] [CommRing R] [CoordAbs R] [CoordAbsLaws R] (pos : Fi ⊕ Co → Pt R) (r : ℝ)
    (J : Fi → Co → ℝ) (d : ℕ) (F : MKern Fi Co N d), 0 ≤ r →
      kernANorm (pos ∘ Sum.inr) r (MKern.substJ J F) ≤
          lineNorm pos (pos ∘ Sum.inr) r (slotS J) ^ d * kernANorm pos r F ∧
        (lineNorm pos (pos ∘ Sum.inr) r (slotS J) ≠ ⊤ → kernANorm pos r F ≠ ⊤ →
          ∀ s, MKern.SubstSummable J F s)

/-- "The permutation average does not increase the norm". -/
def SymBound (N : ℕ) : Prop :=
  ∀ (Fi Co R : Type) [CommRing R] [CoordAbs R] (pos : Fi ⊕ Co → Pt R) (r : ℝ) (d : ℕ)
    (F : MKern Fi Co N d), kernANorm pos r (MKern.sym F) ≤ kernANorm pos r F

/-- **The corrected degree invariant** (replacing `d ≤ j + 2 - 2k`): for seeds with the degree
and parity bound, a nonzero `U_{j,k,d}`, `j, d ≥ 1`, has `d ≤ j + 2`, `d + 2k ≤ 3j` and `d ≡ j mod 2`. -/
def Deg (N : ℕ) : Prop :=
  ∀ (Fi Co : Type) (Γ : Fi → Fi → ℝ) (Y : ℕ → (d : ℕ) → MKern Fi Co N d), HeatSeedDeg Y →
    ∀ j k d, 1 ≤ j → 1 ≤ d → heatU Γ Y j k d ≠ 0 →
      d ≤ j + 2 ∧ d + 2 * k ≤ 3 * j ∧ (j + 2 - d) % 2 = 0

/-- Periodisation: norm and absolute convergence ("absolute convergence follows from the anchored
norm. The quotient distance is no larger than the distance of any lifts … gives \(\|P_LF\|_{r,\Lambda}\le\|F\|_r\)"; job
M2R2). -/
def PerNorm (N : ℕ) : Prop :=
  ∀ (b : ℕ) (Lc Lf : ℕ+) (r : ℝ) (d : ℕ) (F : MKern (FineZ b) (Link ℤ) N d), (Lf : ℕ) = b * Lc → 0 ≤ r →
    PerInv b Lc Lf F → kernANorm (posT b Lc Lf) r (perMK b Lc Lf F) ≤ kernANorm (posZ b) r F ∧
      (kernANorm (posZ b) r F ≠ ⊤ → ∀ s, Summable fun s' : liftsT b Lc Lf s => |F s'.1|)

/-- Periodisation commutes with `Sym`, `S_J` and, in positive output degree, with `join` and `tr` up to the trace error
("Periodization commutes with symmetrization",
"\(\operatorname{join}_{P_L\Gamma}(P_LF,P_LG)=P_L\operatorname{join}_\Gamma(F,G)\)", "\(S_{P_LJ}P_LF=P_L S_JF\)", "The
term \(z=0\) gives \(P_L\operatorname{tr}_\Gamma F\) and the other terms give \(P_L E_LF\)"), for period-invariant
kernels of finite norm, with the torus kernels of `PerData`. -/
def PerOps (N : ℕ) : Prop :=
  ∀ (b : ℕ) (Lc Lf : ℕ+) (c₀ C₀ r : ℝ) (Γ J : Link ℤ → Link ℤ → ℝ) (ΓT : Link (Torus Lf) → Link (Torus Lf) → ℝ)
    (JT : Link (Torus Lf) → Link (Torus Lc) → ℝ), PerData b Lc Lf c₀ C₀ Γ J ΓT JT → 0 ≤ r →
    (∀ (d : ℕ) (F : MKern (FineZ b) (Link ℤ) N d), PerInv b Lc Lf F → kernANorm (posZ b) r F ≠ ⊤ →
      perMK b Lc Lf (MKern.sym F) = MKern.sym (perMK b Lc Lf F) ∧
        MKern.substJ (fun x c => JT x.1 c) (perMK b Lc Lf F) = perCK Lc (MKern.substJ (fun x c => J x.1 c) F)) ∧
    (∀ (p p' d : ℕ) (h : p + p' = d) (F : MKern (FineZ b) (Link ℤ) N (p + 1))
      (G : MKern (FineZ b) (Link ℤ) N (p' + 1)), 1 ≤ d → PerInv b Lc Lf F → PerInv b Lc Lf G →
      kernANorm (posZ b) r F ≠ ⊤ → kernANorm (posZ b) r G ≠ ⊤ →
        MKern.join (fun x y => ΓT x.1 y.1) h (perMK b Lc Lf F) (perMK b Lc Lf G) =
          perMK b Lc Lf (MKern.join (fun x y => Γ x.1 y.1) h F G)) ∧
    ∀ (d : ℕ) (F : MKern (FineZ b) (Link ℤ) N (d + 2)), 1 ≤ d → PerInv b Lc Lf F → kernANorm (posZ b) r F ≠ ⊤ →
      ∀ s, MKern.trace (fun x y => ΓT x.1 y.1) (perMK b Lc Lf F) s =
        perMK b Lc Lf (MKern.trace (fun x y => Γ x.1 y.1) F) s + perMK b Lc Lf (MKern.trace (perErr b Lf Γ) F) s

/-- The trace error ("\(\|E_LF\|_r\le C_r e^{-rL/2}\|F\|_{2r}\)"): for a covariance with exponential
decay at a rate `c₀ ≥ r > 0`, with `C` depending on `r, c₀, C₀` only. -/
def TraceErr (N : ℕ) : Prop :=
  ∀ (r c₀ C₀ : ℝ), 0 < r → r ≤ c₀ → ∃ C : ℝ, ∀ (b : ℕ) (Lf : ℕ+) (Γ : Link ℤ → Link ℤ → ℝ) (d : ℕ)
    (F : MKern (FineZ b) (Link ℤ) N (d + 2)), (∀ e e', |Γ e e'| ≤ C₀ * Real.exp (-(c₀ * ldist e e'))) →
      kernANorm (posZ b) r (MKern.trace (perErr b Lf Γ) F) ≤
        ENNReal.ofReal (C * Real.exp (-(r * (Lf : ℝ) / 2))) * kernANorm (posZ b) (2 * r) F

/-- **x.heatops** (in brief: "norm
inequalities of trace, join, substitution; periodization identities; trace error; corrected degree invariant"). Clause
map: trace, join, substitution estimates → `Trace`, `Join`, `Subst` (arbitrary index types, positions in `ℤ⁴` or a
torus; "these bounds hold for sums of absolute values" → the summability conjuncts); permutation average → `SymBound`;
invariants → `Deg` (DES8A F1); periodisation, `‖P_LF‖_{r,Λ} ≤ ‖F‖_r` → `PerNorm`; its commutation with `Sym`, join,
substitution and trace → `PerOps`; `‖E_LF‖_r ≤ C_r e^{-rL/2}‖F‖_{2r}` → `TraceErr` (the last three:
finding 1). Differences: the colour factor is `1` with the coefficient sum (stronger); the difference bounds follow by
multilinearity; in degree `0` the anchored norm is `0` (an empty supremum), so the estimates say nothing there and the
vacuum contractions are not read; `Join`, `Subst` need `CoordAbsLaws` (instances for `ℤ` and the
tori). -/
def Stmt (N : ℕ) : Prop :=
  Trace N ∧ Join N ∧ Subst N ∧ SymBound N ∧ Deg N ∧ PerNorm N ∧ PerOps N ∧ TraceErr N
end HeatOps

/-! ## x.heatrec -/

namespace HeatRec
/-- The recursion (1) for a family `V j k d` (degree `0` set to `0`, as `heatStep`): `V_{j,0,d} = Sym
Y_{j,d}`, `V_{j,k+1,d} = (k+1)⁻¹ (𝓛V_{j,k,d+2} - ½ Σ 𝓑(V,V))` for `d ≥ 1`. -/
def Solves {Fi Co : Type} (Γ : Fi → Fi → ℝ) (Y : ℕ → (d : ℕ) → MKern Fi Co N d)
    (V : ℕ → ℕ → (d : ℕ) → MKern Fi Co N d) : Prop :=
  (∀ j k, V j k 0 = 0) ∧ (∀ j d, 1 ≤ d → V j 0 d = MKern.sym (Y j d)) ∧
    ∀ j k d, 1 ≤ d → ∀ s, V j (k + 1) d s =
      ((k : ℝ) + 1)⁻¹ * (MKern.lap Γ (V j k (d + 2)) s - 2⁻¹ * heatQuad Γ j (fun i _ => V i) k d s)

/-- "The recursion has a unique solution": a family solves (1) iff it is `heatU`. `Solves` is the raw coefficient
identity, whose `tsum`s may take Lean's default `0`; it is the genuine recursion (1), with absolutely convergent sums,
for the weights `j ≤ n` under `HeatConv Γ J Y n` (on `ℤ⁴` concluded by l.graphs (i), `HeatConvZ`), and always on a
torus, where every sum is finite. `Time` and `Symm` are raw as well; the degree
induction reads them so. -/
def Uniq (N : ℕ) : Prop :=
  ∀ (Fi Co : Type) (Γ : Fi → Fi → ℝ) (Y : ℕ → (d : ℕ) → MKern Fi Co N d)
    (V : ℕ → ℕ → (d : ℕ) → MKern Fi Co N d), Solves Γ Y V ↔ V = heatU Γ Y

/-- The time sum is complete (DES8A F2): for seeds with the degree and parity bound, `U_{j,k,d} = 0` for `k > ⌊3j/2⌋`,
so `heatOut` is the whole sum `d! Σ_{k ≥ 0} S_J U_{j,k,d}` and `t ↦ Σ_k t^k U_{j,k,d}` is a polynomial. -/
def Time (N : ℕ) : Prop :=
  ∀ (Fi Co : Type) (Γ : Fi → Fi → ℝ) (Y : ℕ → (d : ℕ) → MKern Fi Co N d), HeatSeedDeg Y →
    ∀ j k d, 1 ≤ j → heatKmax j < k → heatU Γ Y j k d = 0

/-- The kernels of the recursion and the outputs are symmetric ("A symmetric degree $d$ kernel"; 08:104,
"We define symmetric forms $G'_{h,l}$"). -/
def Symm (N : ℕ) : Prop :=
  ∀ (Fi Co : Type) [DecidableEq Co] (Γ : Fi → Fi → ℝ) (J : Fi → Co → ℝ)
    (Y : ℕ → (d : ℕ) → MKern Fi Co N d),
    (∀ j k d (σ : Equiv.Perm (Fin d)) (s : Fin d → MSlot Fi Co N),
        heatU Γ Y j k d (s ∘ σ) = heatU Γ Y j k d s) ∧
      ∀ j d (σ : Equiv.Perm (Fin d)) (s : Fin d → Co × LieIdx N),
        heatOut Γ J Y j d (s ∘ σ) = heatOut Γ J Y j d s

/-- **x.heatrec** (in brief: "the recursion heatU has a unique solution, polynomial in t in each weight;
time sum to ⌊3j/2⌋ (F2)"). Clause map: unique solution of (1) → `Uniq`; time sum and polynomial in `t` → `Time`;
symmetry of the kernels → `Symm`. -/
def Stmt (N : ℕ) : Prop := Uniq N ∧ Time N ∧ Symm N
end HeatRec

/-! ## x.vertices -/

namespace Vertices
/-- "The degree of every term of~$Y_j$ is at most $j+2$ and has the parity of~$j$" (08:95). -/
def PartDeg (K : Construction N ε) : Prop :=
  ∀ (H : HaarChart N) (q : ℕ) (G : ℕ → (l : ℕ) → Form N l),
    HeatSeedDeg (seedZ K H q G) ∧ ∀ Lc Lf : ℕ+, HeatSeedDeg (seedT K H q G Lc Lf)

/-- `Y̊_j` "is the sum of the translates by~$b\Z^4$ of a polynomial in finitely many components" (08:95): the sums of
the seeds over the coarse and the fine links converge absolutely. -/
def PartConv (K : Construction N ε) : Prop :=
  ∀ (H : HaarChart N) (n : ℕ), HeatSeedConv (gZ K) (logUpsilonNeg H) n

/-- "By~\eqref{e.vertices} the homogeneous parts of $Y_j$ are forms with a finite norm" (08:172): the part `Y̊_j` is
bounded at every rate by a constant (it does not depend on the actions, 08:95), and the part of the input form adds at
most `D^d ‖G_{h,d}‖_r` (`h = (j+2-d)/2`; the term is absent unless `2 ≤ d ≤ j+2`, `d ≡ j`, `h ≤ q`). -/
def PartNorm (K : Construction N ε) : Prop :=
  ∀ (r : ℝ) (j d : ℕ), 1 ≤ j → ∃ C : ℝ, ∀ (H : HaarChart N) (q : ℕ) (G : ℕ → (l : ℕ) → Form N l),
    kernANorm (posZ K.b) r (seedZ K H q G j d) ≤
      ENNReal.ofReal C + (Fintype.card (LieIdx N) : ℝ≥0∞) ^ d * (G ((j + 2 - d) / 2) d).wnorm r

/-- (e.vertices) on a torus (08:83-95, 08:75): for fine fields `A` which vanish on `𝒯`, the coefficient `Y_j(A,B)` of
`s^j` of `Y^s(A,B)` is the polynomial with the seeds `Y_{j,d}`, `G_{h,l} = D^lW_h(1)` (`actionForms`), evaluated at `(A,
B)` (degrees `d ≤ j+2`). -/
def PartTorus (K : Construction N ε) : Prop :=
  ∀ (c : ℝ) (Cj : ℕ → ℝ) (q : ℕ) (W : Fin (q + 1) → LocalAction N c Cj) (H : HaarChart N)
    (Lc Lf : ℕ+), (Lf : ℕ) = K.b * Lc → ∀ j : ℕ, 1 ≤ j →
      ∀ (A : Field (Torus Lf) (Lie N)) (B : Field (Torus Lc) (Lie N)), (∀ e, inTreeT K.b e → A e = 0) →
        torusYj K W H j A B =
          polyEvalT (seedT K H q (actionForms W) Lc Lf j) (j + 2) (Sum.elim (fun x => A x.1) B)

/-- The norm of the torus seeds (08:69-75, "the bounds … hold on~$\Lambda$", and 08:172
on a torus; read by l.polynomials and l.onevent through `PolyBridge.Loc` for the vertices `Y_j` of the torus, 09:247):
for `r ≥ 0` the bound of `PartNorm` holds for `seedT` with the positions of the torus (`posT`, the quotient distance),
with a constant independent of the torus, the chart and the forms, for every torus in the domain of the periodisation
(`HeatTorusDomain`, `L_f = b L_c`). -/
def PartTorusNorm (K : Construction N ε) : Prop :=
  ∀ (r : ℝ) (j d : ℕ), 0 ≤ r → 1 ≤ j → ∃ C : ℝ,
    ∀ (H : HaarChart N) (q : ℕ) (G : ℕ → (l : ℕ) → Form N l) (Lc Lf : ℕ+), HeatTorusDomain K q j G Lc Lf →
      kernANorm (posT K.b Lc Lf) r (seedT K H q G Lc Lf j d) ≤
        ENNReal.ofReal C + (Fintype.card (LieIdx N) : ℝ≥0∞) ^ d * (G ((j + 2 - d) / 2) d).wnorm r

/-- The torus seeds are the periodic kernels of the seeds of `ℤ⁴` (08:69-75, 08:95;
"The torus initial kernels are exactly \(P_LY_{j,d}\)"): in the domain of the periodisation, for the
weights `1 ≤ j ≤ n` and the positive degrees, `Y_{j,d}` of `ℤ⁴` is invariant under the periods, its sums over the lifts
converge absolutely, and `seedT = P_L seedZ`. -/
def PartPer (K : Construction N ε) : Prop :=
  ∀ (H : HaarChart N) (q n : ℕ) (G : ℕ → (l : ℕ) → Form N l) (Lc Lf : ℕ+), HeatTorusDomain K q n G Lc Lf →
    ∀ j d, 1 ≤ j → j ≤ n → 1 ≤ d → PerInv K.b Lc Lf (seedZ K H q G j d) ∧
      (∀ s, Summable fun s' : liftsT K.b Lc Lf s => |seedZ K H q G j d s'.1|) ∧
      seedT K H q G Lc Lf j d = perMK K.b Lc Lf (seedZ K H q G j d)

/-- The torus vertices of actions are the paper's: the forms `D^lW_h(1)` are in the
domain of the periodisation for every order (08:69-75); for `A` vanishing on `𝒯` the three functions of `s` in (e.ys)
are smooth at `s = 0`, so `torusYj` is "the coefficient of~$s^j$ in the Taylor expansion at $s=0$" (08:88); and `Y_0` is
the energy of (e.linearstep) (08:90, "Therefore $Y_0(A,B)$ is the expression in braces in~\eqref{e.linearstep}"; M1
`stepEnergyT`), component by component in the basis `u_α`. -/
def PartTorus0 (K : Construction N ε) : Prop :=
  ∀ (c : ℝ) (Cj : ℕ → ℝ) (q : ℕ) (W : Fin (q + 1) → LocalAction N c Cj) (H : HaarChart N) (Lc Lf : ℕ+),
    (Lf : ℕ) = K.b * Lc → (∀ n, HeatTorusDomain K q n (actionForms W) Lc Lf) ∧
      ∀ (A : Field (Torus Lf) (Lie N)) (B : Field (Torus Lc) (Lie N)), (∀ e, inTreeT K.b e → A e = 0) →
        ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
            (fun s : ℝ => torusPhi K (W 0) (expField (s • A)) (expField (s • B))) 0 ∧
          (∀ h, ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun s : ℝ => (W h).onTorus (expField (s • A))) 0) ∧
          (∀ e, ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun s : ℝ => Real.log (H.J (s • A e) / H.J 0)) 0) ∧
          torusYj K W H 0 A B = ∑ α : LieIdx N, stepEnergyT K.params Lc Lf (W 0).kernel
            (fun f => inner ℝ (lieBasis N α) (B f)) (fun e => inner ℝ (lieBasis N α) (A e.1))

/-- **x.vertices** (08:67-95, 08:167-172). Clause map: (e.vertices) 08:91-93 with 08:75 ("the derivative of order~$l$ of
$W_h$ on~$\Lambda$ at the flat field is $(D^lW_h(1))^\Lambda$") → `PartTorus` (on `ℤ⁴` the seeds are defined by
(e.vertices), `seedZ`); "degree at most $j+2$ … parity of~$j$" 08:95 → `PartDeg`; "sum of the translates … of a
polynomial in finitely many components" 08:95 → `PartConv`, and with "does not depend on the actions" → the constant of
`PartNorm`; "homogeneous parts of $Y_j$ are forms with a finite norm" 08:172 → `PartNorm`, and on the torus
`PartTorusNorm`; the periodic kernels 08:69-75 → `PartPer`; the domain, the Taylor coefficient 08:88 and
`Y_0` 08:90 → `PartTorus0`. Difference: the invariance under `bℤ⁴` is stated for the periods, the
translations that `P_L` reads. -/
def Stmt (N : ℕ) (ε : ℝ) (K : Construction N ε) : Prop :=
  PartDeg K ∧ PartConv K ∧ PartNorm K ∧ PartTorus K ∧ PartTorusNorm K ∧ PartPer K ∧ PartTorus0 K
end Vertices

/-! ## x.heatgauss -/

namespace HeatGauss
/-- `P_j` by the recursion on a torus is the cumulant expansion (e.cumulants) ("Proved (identification
with the paper)"; the module doc of `S8`): `PT = torusPj` for `L_f = b L_c`, with `K = D²W_0(1)` in the class (08:61).
-/
def PartP (K : Construction N ε) : Prop :=
  ∀ (c : ℝ) (Cj : ℕ → ℝ) (q : ℕ) (W : Fin (q + 1) → LocalAction N c Cj) (H : HaarChart N) (Lc Lf : ℕ+),
    (∃ η ν : ℝ, 0 < η ∧ η ≤ 1 ∧ 0 < ν ∧ InClass η ν (W 0).kernel) → (Lf : ℕ) = K.b * Lc →
      ∀ (j : ℕ) (B : Field (Torus Lc) (Lie N)),
        PT K H q (W 0).kernel (actionForms W) Lc Lf j (Finsupp.equivFunOnFinite.symm B) =
          torusPj K W H Lf j B

/-- The coefficients: `GprimeT` is the coordinate kernel of the symmetric form `G'_{h,l}` of (e.output) (08:104-109,
`torusGprime`), conventions `G'_{0,2} = K'`, `G'_{0,1} = 0` included. -/
def PartG (K : Construction N ε) : Prop :=
  ∀ (c : ℝ) (Cj : ℕ → ℝ) (q : ℕ) (W : Fin (q + 1) → LocalAction N c Cj) (H : HaarChart N) (Lc Lf : ℕ+),
    (∃ η ν : ℝ, 0 < η ∧ η ≤ 1 ∧ 0 < ν ∧ InClass η ν (W 0).kernel) → (Lf : ℕ) = K.b * Lc →
      ∀ (h l : ℕ), 1 ≤ l → ∀ Bs : Fin l → Field (Torus Lc) (Lie N),
        torusGprime K W H Lf h l Bs =
          ∑ f : Fin l → Link (Torus Lc), ∑ α : Fin l → LieIdx N,
            GprimeT K H q (W 0).kernel (actionForms W) Lc Lf h l (fun i => (f i, α i)) *
              ∏ i, inner ℝ (lieBasis N (α i)) (Bs i (f i))

/-- The heat semigroup is the Gaussian expectation ("$T_t f=\mathbb E f(A+\sqrt tZ,B)$"): for a polynomial
of degree at most `D` on the mixed slots of the torus, `t ≥ 0`. -/
def PartT (K : Construction N ε) : Prop :=
  ∀ (Kq : Kern) (Lc Lf : ℕ+), (∃ η ν : ℝ, 0 < η ∧ η ≤ 1 ∧ 0 < ν ∧ InClass η ν Kq) →
    (Lf : ℕ) = K.b * Lc → ∀ (P : MFam (FreeT K.b Lf) (Link (Torus Lc)) N) (D : ℕ) (t : ℝ), P.DegLE D →
      0 ≤ t → ∀ X : FreeT K.b Lf ⊕ Link (Torus Lc) → Lie N,
        polyEvalT (MFam.heat (gammaTor K Kq Lc Lf) t P) D X =
          gaussExpT (N := N) (gammaT K.params Lc Lf Kq) fun Z =>
            polyEvalT P D (fun e => X e + Sum.elim (fun x => Real.sqrt t • Z x.1) (fun _ => 0) e)

/-- `T_t f = E f(A+√tZ,B)` for every symmetric positive semidefinite covariance on the fine links of a torus and every
polynomial on the mixed slots (the generic form that x.polybridge reads, whose `Γ` is
any such covariance; "On a torus let \(Z\) be the centered Gaussian with covariance \(\Gamma\)"). -/
def PartTGen (N : ℕ) : Prop :=
  ∀ (Lc Lf : ℕ+) (Γ : Link (Torus Lf) → Link (Torus Lf) → ℝ), CovPSDT N Γ → (∀ e e', Γ e e' = Γ e' e) →
    ∀ (P : MFam (Link (Torus Lf)) (Link (Torus Lc)) N) (D : ℕ) (t : ℝ), P.DegLE D → 0 ≤ t →
      ∀ X : Link (Torus Lf) ⊕ Link (Torus Lc) → Lie N,
        polyEvalT (MFam.heat Γ t P) D X = gaussExpT (N := N) Γ fun Z =>
          polyEvalT P D (fun e => X e + Sum.elim (fun x => Real.sqrt t • Z x) (fun _ => 0) e)

/-- The torus objects of (e.cumulants) are the paper's: for `K = D²W_0(1)` in the
class and `L_f = b L_c`, `Γ^Λ` is positive semidefinite (08:77-79), the forms `D^lW_h(1)` are in the domain of the
periodisation, and the products of the vertices `Y_j(JB+Z,B)` are integrable (08:97-102; `FormalIntegrable` with `f =
1`, every order). -/
def PartDom (K : Construction N ε) : Prop :=
  ∀ (c : ℝ) (Cj : ℕ → ℝ) (q : ℕ) (W : Fin (q + 1) → LocalAction N c Cj) (H : HaarChart N) (Lc Lf : ℕ+),
    (∃ η ν : ℝ, 0 < η ∧ η ≤ 1 ∧ 0 < ν ∧ InClass η ν (W 0).kernel) → (Lf : ℕ) = K.b * Lc →
      CovPSDT N (gammaT K.params Lc Lf (W 0).kernel) ∧ (∀ n, HeatTorusDomain K q n (actionForms W) Lc Lf) ∧
      ∀ (n : ℕ) (B : Field (Torus Lc) (Lie N)), FormalIntegrable (gammaT K.params Lc Lf (W 0).kernel)
        (jmapT K.params Lc Lf (W 0).kernel) (fun i => torusYj K W H i) (fun _ _ => 1) n B

/-- **x.heatgauss** ("Proved (identification with the paper)"; in brief: "T_t f = E[f(A+√t Z, B)] on tori;
(1) at t = 1, A = JB gives -log E_B e^{-Y(s)}"). Clause map: `T_t f = E f(A+√tZ,B)` → `PartT` (the construction's
covariance on the free links) and `PartTGen` (any symmetric positive semidefinite covariance); "`U = -log S` satisfies
(1) … evaluating `A = JB, t = 1` and subtracting the value at `B = 0` gives precisely the formal logarithm in 08:95-100"
→ `PartP`; (e.output) for the torus forms → `PartG`; the domain of these objects → `PartDom`. Hypotheses: 08:61 (`K =
D²W_0(1)` in the class (e.class), by (e.derivnorm) from part (ii) of d.admissible; the class is the weaker hypothesis),
08:63 (`L` a multiple of `b`). Difference: the identification is stated for actions, the only inputs of the cumulant
objects `torusPj`, `torusGprime`; l.graphs is stated on the recursion for every input. -/
def Stmt (N : ℕ) (ε : ℝ) (K : Construction N ε) : Prop :=
  PartP K ∧ PartG K ∧ PartT K ∧ PartTGen N ∧ PartDom K
end HeatGauss

/-! ## l.graphs (i), (ii) -/

namespace GraphsBound
/-- "It depends only on~$K$ and on the forms $G_{h',l'}$ of weight at most~$j$" (08:185), for two orders `q`, `q'`: the
outputs of weight `j` agree when the forms that enter the seeds (`G_{h',l'}` for `h' ≤ q`, weight between `1` and `j`)
agree. No convergence is needed. -/
def PartDep (K : Construction N ε) : Prop :=
  ∀ (H : HaarChart N) (Kq : Kern) (q q' : ℕ) (G G' : ℕ → (l : ℕ) → Form N l) (j : ℕ), 1 ≤ j →
    (∀ h' l', 2 ≤ l' → 1 ≤ l' + 2 * h' - 2 → l' + 2 * h' - 2 ≤ j →
      (if h' ≤ q then G h' l' else 0) = (if h' ≤ q' then G' h' l' else 0)) →
      (∀ h l, 1 ≤ l → l + 2 * h - 2 = j → GprimeZ K H q Kq G h l = GprimeZ K H q' Kq G' h l) ∧
        PZ K H q Kq G j = PZ K H q' Kq G' j

/-- Parts (i) and (ii) with their common constants `ν'`, `C` (08:182). -/
def PartBounds (K : Construction N ε) : Prop :=
  ∀ (n : ℕ) (η ν : ℝ), 0 < η → η ≤ 1 → 0 < ν → ∃ ν' C : ℝ, 0 < ν' ∧
    (∀ (H : HaarChart N) (q : ℕ) (Kq : Kern) (G : ℕ → (l : ℕ) → Form N l),
      InClass η ν Kq → GraphsInput q n η ν G →
        HeatConvZ K H q Kq G n ∧
          ∀ h l, 1 ≤ l → 1 ≤ l + 2 * h - 2 → l + 2 * h - 2 ≤ n →
            (GprimeZ K H q Kq G h l).wnorm ν' ≤ ENNReal.ofReal C) ∧
    ∀ (H : HaarChart N) (q : ℕ) (Kq Kq' : Kern) (G G' : ℕ → (l : ℕ) → Form N l),
      InClass η ν Kq → InClass η ν Kq' → GraphsInput q n η ν G → GraphsInput q n η ν G' →
        ∀ h l, 1 ≤ l → 1 ≤ l + 2 * h - 2 → l + 2 * h - 2 ≤ n → ∀ δ : ℝ≥0∞,
          (Kq - Kq').wnorm ν ≤ δ →
          (∀ h' ≤ q, ∀ l', 2 ≤ l' → 1 ≤ l' + 2 * h' - 2 → l' + 2 * h' - 2 ≤ l + 2 * h - 2 →
            (G h' l' - G' h' l').wnorm ν ≤ δ) →
          (GprimeZ K H q Kq G h l - GprimeZ K H q Kq' G' h l).wnorm ν' ≤ ENNReal.ofReal C * δ

/-- **l.graphs (i)-(ii)** (08:178-191; proof 08:204-211). Clause map: "Let $n\ge1$,
$0<\eta\le1$ and $\nu>0$" → `∀ n η ν` (`n ≥ 1` dropped: for `n = 0` there is no pair); "$K$ satisfies (e.class)" →
`InClass η ν Kq`; "$\|G_{h,l}\|_\nu\le\eta^{-1}$ for all forms of weight at most~$n$" with 08:170 (symmetric,
translation invariant) → `GraphsInput q n η ν G` (only the forms that enter, `PartDep`); "There are $c,\nu'>0$ and~$C$,
depending only on $N$, $n$, $\eta$ and~$\nu$" → `∃ ν' C` after `n η ν`, before `H q Kq G` (uniform in `q` and the chart;
`c` belongs to (iv), `GraphsTorus`); "every pair $(h,l)$ with $h\ge0$, $l\ge1$ whose weight~$j$ lies between $1$
and~$n$" → `1 ≤ l`, `1 ≤ l + 2h - 2 ≤ n`; "$P_j$ is a finite sum of absolutely convergent graph sums" → `HeatConvZ`
(the graph sums are the ordered operations of the recursion); "depends only on~$K$ and on the forms … of
weight at most~$j$" → `PartDep`; "$\|G'_{h,l}\|_{\nu'}\le C$" → `Form.wnorm ν' ≤ C` (the coarse positions `b y` give the
rate `b ν'`, absorbed in `ν'`); (ii) → the second conjunct, the maximum written as a common bound `δ` (equivalent). -/
def Stmt (N : ℕ) (ε : ℝ) (K : Construction N ε) : Prop := PartDep K ∧ PartBounds K
end GraphsBound

/-! ## l.graphs (iii) -/

namespace GraphsChange
/-- "Of the forms $G_{h',l'}$ of weight~$j$, only those with $l'\ge l$ enter in~$G'_{h,l}$" (08:192): the output does
not change when the forms of weight `j` with `l' < l` change (with `K`, the forms of smaller weight and those of weight
`j` with `l' ≥ l` kept). No convergence is needed. -/
def PartLower (K : Construction N ε) : Prop :=
  ∀ (H : HaarChart N) (q : ℕ) (Kq : Kern) (G G' : ℕ → (l : ℕ) → Form N l) (h l : ℕ),
    1 ≤ l → 1 ≤ l + 2 * h - 2 →
    (∀ h' l', h' ≤ q → 2 ≤ l' → 1 ≤ l' + 2 * h' - 2 →
      (l' + 2 * h' - 2 < l + 2 * h - 2 ∨ (l' + 2 * h' - 2 = l + 2 * h - 2 ∧ l ≤ l')) →
        G' h' l' = G h' l') →
      GprimeZ K H q Kq G' h l = GprimeZ K H q Kq G h l

/-- "If $h\le q$ and $l\ge2$, then $G'_{h,l}$ is the sum of the form $J^*G_{h,l}$ … and of a form which does not depend
on~$G_{h,l}$" (08:192-196), in the form of its users (08:356): if `G'` differs from `G` only at `(h,l)` and both forms
there are symmetric with a finite norm (DES8A F6), then `G'_{h,l}(G) = J^*(G_{h,l} - G'_{h,l}) + G'_{h,l}(G')`, the
series of `J^*` converging absolutely. Valid for every `η` (applied at fixed `m` with `η` depending on
`m`). -/
def PartLinear (K : Construction N ε) : Prop :=
  ∀ (η ν : ℝ), 0 < η → η ≤ 1 → 0 < ν →
    ∀ (H : HaarChart N) (q : ℕ) (Kq : Kern) (G G' : ℕ → (l : ℕ) → Form N l) (h l : ℕ),
      InClass η ν Kq → h ≤ q → 2 ≤ l → 1 ≤ l + 2 * h - 2 →
      (G h l).IsSymm → (G' h l).IsSymm → (G h l).wnorm ν ≠ ⊤ → (G' h l).wnorm ν ≠ ⊤ →
      (∀ h' l', (h' ≠ h ∨ l' ≠ l) → G' h' l' = G h' l') →
        (∀ fs : Fin l → Link ℤ, Summable fun es : Fin l → Link ℤ =>
            ‖(∏ s, Kq.jmap K.params (es s) (fs s)) • (G h l - G' h l) es‖) ∧
          GprimeZ K H q Kq G h l =
            formPullK (Kq.jmap K.params) (G h l - G' h l) + GprimeZ K H q Kq G' h l

/-- **l.graphs (iii)** (08:192-196; proof 08:213-217). Clause map: first sentence →
`PartLower`; second sentence → `PartLinear` with `J^*` = `formPullK (Kq.jmap K.params)` (`J` vanishes on the tree links,
so the sum over all links is the sum over the free ones); the form "which does not depend on~$G_{h,l}$" is `GprimeZ` at
the inputs with `G_{h,l}` replaced (by `0`, or by `Ḡ_m` as at 08:356). Differences: no constants and no bound `n` (none
is needed); the norm hypothesis on the changed input (DES8A F6) and the absolute convergence of `J^*` are explicit; the
other inputs need no hypothesis. -/
def Stmt (N : ℕ) (ε : ℝ) (K : Construction N ε) : Prop := PartLower K ∧ PartLinear K
end GraphsChange

/-! ## l.graphs (iv) -/

namespace GraphsTorus
/-- **l.graphs (iv)** (08:198; proof 08:219-235). Clause map: "Let $\Lambda$ be a torus
whose side~$L$ is a multiple of~$b$" → `L_f = b L_c`; "the polynomials~\eqref{e.cumulants} formed on~$\Lambda$ with
$\Gamma^\Lambda$, $J^\Lambda$ and the forms $G_{h',l'}^\Lambda$" → `GprimeT`, the recursion on the torus, which is the
coordinate kernel of the cumulant form `torusGprime` by x.heatgauss `PartG` (and `PT = torusPj`, `PartP`) for `K =
D²W_0(1)` in the class (its domain `HeatTorusDomain` is a conclusion, so `GprimeT` is the paper's
object); "the coefficients … at $l$ links in a cube of the coarse lattice with side at most $L/(2b)$" → coordinates at
`s` with `2 · tupleDiam ≤ L_c`, the torus coefficient at the projected links, and the same in operator norm,
`CKern.toForm` of the torus coefficients composed with `projLink`; "differ by at most
$C\exp(-cL)$" → `C exp(-c L_f)`; hypotheses and pairs `(h,l)` as in (i); `c, C` depend only on `n, η, ν` (uniform in
`q`, the chart and `L`). The domain `HeatConvZ` of `GprimeZ` is l.graphs (i). Used at `m = ∞` by M3 (B:45). -/
def Stmt (N : ℕ) (ε : ℝ) (K : Construction N ε) : Prop :=
  ∀ (n : ℕ) (η ν : ℝ), 0 < η → η ≤ 1 → 0 < ν → ∃ c C : ℝ, 0 < c ∧
    ∀ (H : HaarChart N) (q : ℕ) (Kq : Kern) (G : ℕ → (l : ℕ) → Form N l) (Lc Lf : ℕ+),
      InClass η ν Kq → GraphsInput q n η ν G → (Lf : ℕ) = K.b * Lc →
        HeatTorusDomain K q n G Lc Lf ∧
          (∀ h l, 1 ≤ l → 1 ≤ l + 2 * h - 2 → l + 2 * h - 2 ≤ n →
            ∀ s : Fin l → Link ℤ × LieIdx N, 2 * tupleDiam (fun i => (s i).1) ≤ (Lc : ℕ) →
              |GprimeT K H q Kq G Lc Lf h l (fun i => (projLink Lc (s i).1, (s i).2)) -
                  Form.coordZ (GprimeZ K H q Kq G h l) s| ≤ C * Real.exp (-(c * (Lf : ℝ)))) ∧
          ∀ h l, 1 ≤ l → 1 ≤ l + 2 * h - 2 → l + 2 * h - 2 ≤ n →
            ∀ es : Fin l → Link ℤ, 2 * tupleDiam es ≤ (Lc : ℕ) →
              ‖CKern.toForm (fun s => GprimeT K H q Kq G Lc Lf h l (fun i => (projLink Lc (s i).1, (s i).2))) es -
                  GprimeZ K H q Kq G h l es‖ ≤ C * Real.exp (-(c * (Lf : ℝ)))
end GraphsTorus

/-! ## The `ℤ⁴` recursion with two covariances and its domain (x.formaltorus) -/

/-- **The covariance of a torus, periodised on `ℤ⁴`** (12:171, "the kernel $\Gamma$ of the torus is the sum of
$\Gamma(e,e'')$ over the translates~$e''$ of~$e'$ by the periods"; M1 Fluctuation (vi)): on the free fine links of `ℤ⁴`,
`Γ_per(x, y) = Σ_{y'} Γ(x, y')` over the free links `y'` above the same link of the torus of side `L_f` as `y`. A
`tsum`, absolutely convergent for the exponentially decaying `Γ = gammaZ K K_{m'}`. -/
def perGammaZ (K : Construction N ε) (Kq : Kern) (Lf : ℕ+) : FineZ K.b → FineZ K.b → ℝ := fun x y =>
  ∑' y' : {y' : FineZ K.b // projLink Lf y'.1 = projLink Lf y.1}, gammaZ K Kq x y'.1

section TwoCov

variable {Fi Co : Type} [DecidableEq Fi] [DecidableEq Co]

/-- `𝓜_G f = Σ_{x,y,α} Γ(x,y) f_{[x,α]} ∂_{(y,α)} G` (09:135; `MFam.MG`) with the covariance `Γ` in the sum and
`Γe` in the expectations which define `f_{[x]}` (`MFam.bracket`): the operator of 12:171-172, "only the
covariance~$\Gamma$ of the field~$Z$ in the expectations is replaced by its sum over the translates". For `Γe = Γ` it is
`MFam.MG Γ J`. -/
def mgPer (Γ Γe : Fi → Fi → ℝ) (J : Fi → Co → ℝ) (G f : MFam Fi Co N) : MFam Fi Co N := fun d =>
  MKern.sym fun s => ∑ a : Fin (d + 1), ∑' t : Fi × Fi × LieIdx N,
    Γ t.1 t.2.1 * MFam.bracket Γe J f t.1 t.2.2 a (splitL (p := a) (p' := d - a) (by omega) s) *
      MFam.dfine G t.2.1 t.2.2 (d - a) (splitR (p := a) (p' := d - a) (by omega) s)

/-- **The recursion (e.formalrec) on `ℤ⁴` with the periodised covariance in the expectations** (12:169-172): `⟨f⟩_0 =
E[f(JB+Z,B)]` with `Z` of covariance `Γe`, `⟨f⟩_{j+1} = -Σ_{i=0}^{j} ⟨𝓜_{Y_{i+1}} f⟩_{j-i}` with `mgPer Γ Γe`. For `Γe =
Γ` it is `formalAvgZ Γ J Y`. -/
def formalAvgZPer (Γ Γe : Fi → Fi → ℝ) (J : Fi → Co → ℝ) (Y : ℕ → MFam Fi Co N) :
    ℕ → MFam Fi Co N → (d : ℕ) → CKern Co N d
  | 0, f => MFam.gaussAvg Γe J f
  | j + 1, f => fun d s => -∑ i : Fin (j + 1), formalAvgZPer Γ Γe J Y (j - i) (mgPer Γ Γe J (Y (i + 1)) f) d s
termination_by j _ => j

/-- The sums of `MFam.heat` converge absolutely: the traces of every power of `𝓛`, in every degree (the scalar one
included: for a polynomial local at the origin it converges, 12:119-121). Relation: Flow's
`LocalCoeff.HeatSumm Γ P` is this predicate together with `∃ D, P.DegLE D` (`Iff.rfl`), strictly stronger on families
of unbounded degree; both are kept, each right for its users (rechecks M2C2B, M2C3A, M2C3B). -/
def HeatSumm (Γ : Fi → Fi → ℝ) (P : MFam Fi Co N) : Prop :=
  ∀ k d s, MKern.TraceSummable Γ (MKern.sym (((MFam.lapF Γ)^[k] P.symF) (d + 2))) s

/-- **The domain of the recursion (e.formalrec) on `ℤ⁴`** (12:118-127, "By the remarks before
Lemma~\ref{l.polynomials}"; S12Poly: "that the sums then converge is a statement"):
every sum of `formalAvgZPer Γ Γe J Y j f` converges absolutely: the traces of the heat semigroups, the substitutions
`S_J` and `ϑA + (1-ϑ)JB`, the link sums of `𝓜`; and the integrands in `ϑ` of `f_{[x]}` are integrable on `[0,1]`. For
`Γe = Γ` these are the sums of `formalAvgZ` (`mgPer Γ Γ = MFam.MG`). Relation:
Flow's `LocalCoeff.FormalSumm Γ J Y j f` implies `FormalConv Γ Γ J Y j f`, and conversely when `f` and the `Y_i` have
finite degree (`dfine`, `heat`, `bracket` and `MG` keep finite degree). Both are kept: x.formaltorus `PartExact` needs
`Γe ≠ Γ` (12:169-172), and Flow's adds the degree, which is a conclusion there. -/
def FormalConv (Γ Γe : Fi → Fi → ℝ) (J : Fi → Co → ℝ) (Y : ℕ → MFam Fi Co N) : ℕ → MFam Fi Co N → Prop
  | 0, f => HeatSumm Γe f ∧ ∀ d s, (MFam.heat Γe 1 f d).SubstSummable J s
  | j + 1, f => ∀ i : Fin (j + 1),
      (∀ x α, HeatSumm Γe (MFam.dfine f x α) ∧
        (∀ d s, IntervalIntegrable (fun ϑ => MKern.substSlots (slotTheta J ϑ)
          (MFam.heat Γe (1 - ϑ ^ 2) (MFam.dfine f x α) d) s) volume 0 1) ∧
        ∀ ϑ ∈ Set.Icc (0 : ℝ) 1, ∀ d (s : Fin d → MSlot Fi Co N), Summable fun e : Fin d → Fi ⊕ Co =>
          |(∏ k, slotTheta J ϑ (e k) (s k).1) *
            MFam.heat Γe (1 - ϑ ^ 2) (MFam.dfine f x α) d (fun k => (e k, (s k).2))|) ∧
      (∀ d (a : Fin (d + 1)) (s : Fin d → MSlot Fi Co N), Summable fun t : Fi × Fi × LieIdx N => |Γ t.1 t.2.1 *
        MFam.bracket Γe J f t.1 t.2.2 a (splitL (p := a) (p' := d - a) (by omega) s) *
          MFam.dfine (Y (i + 1)) t.2.1 t.2.2 (d - a) (splitR (p := a) (p' := d - a) (by omega) s)|) ∧
      FormalConv Γ Γe J Y (j - i) (mgPer Γ Γe J (Y (i + 1)) f)
termination_by j _ => j
end TwoCov

/-! ## x.formalz -/

namespace FormalZ
/-- (e.formalbound) (12:119-122): `‖⟨f⟩^{(m')}_j‖°_{ν'} ≤ C ‖f‖°_ν` for `f` of degree at most `d`, with `ν'`, `C`
depending on the flow, `d`, `j`, `ν` and not on `m'` ("Neither constant depends on~$m'$"). -/
def PartBound (K : Construction N ε) : Prop :=
  ∀ (n : ℕ) (Fd : PertFlow K n) (d j : ℕ) (ν : ℝ), 0 < ν → ∃ ν' C : ℝ, 0 < ν' ∧
    ∀ (H : HaarChart N) (m' : ℕ) (f : ZPoly N), f.DegLE d →
      ZPoly.wnorm ν' (avgLevel K H n Fd.W m' f j) ≤ ENNReal.ofReal C * ZPoly.wnorm ν f

/-- 12:125-127: degree at most `d + j`, parity `i + j` for `f` of parity `i` (`ZPolyParity`, Common), and `⟨f⟩_j = 0`
for constant `f` and `j ≥ 1`; and the kernels of `⟨f⟩_j` are symmetric (every operation symmetrises).
M2A2A finding 2). For every family of actions; no convergence is needed. -/
def PartAlg (K : Construction N ε) : Prop :=
  ∀ (c : ℝ) (Cj : ℕ → ℝ) (n : ℕ) (W : ℕ → Fin (n + 1) → LocalAction N c Cj) (H : HaarChart N)
    (m' : ℕ) (f : ZPoly N) (d j : ℕ),
    (f.DegLE d → (avgLevel K H n W m' f j).DegLE (d + j)) ∧
      (∀ i, ZPolyParity f i → ZPolyParity (avgLevel K H n W m' f j) (i + j)) ∧
      (f.DegLE 0 → 1 ≤ j → avgLevel K H n W m' f j = 0) ∧ (avgLevel K H n W m' f j).IsSymm

/-- Additivity on the polynomials of finite norm: the sums of
(e.formalrec) converge absolutely for `‖f‖°_ν < ∞` (12:119-122, 12:313 "as in (e.formalbound)"), so the formal average
is additive there; l.localcoeff uses it at 12:296-307 (`𝒮_{i,0}` is linear). -/
def PartLin (K : Construction N ε) : Prop :=
  ∀ (n : ℕ) (Fd : PertFlow K n) (H : HaarChart N) (m' : ℕ) (f g : ZPoly N) (d j : ℕ) (ν : ℝ),
    0 < ν → f.DegLE d → g.DegLE d → ZPoly.wnorm ν f ≠ ⊤ → ZPoly.wnorm ν g ≠ ⊤ →
      avgLevel K H n Fd.W m' (f + g) j = avgLevel K H n Fd.W m' f j + avgLevel K H n Fd.W m' g j

/-- The limit `m' → ∞` (12:310-316, the step (iii) of l.localcoeff: "The sums over the links
converge absolutely, as in (e.formalbound). So it suffices that each of these objects converges"): for every polynomial
of finite norm the formal averages of level `m'` converge as `m' → ∞`, in a norm whose rate is chosen before the chart
and `f`. -/
def PartLim (K : Construction N ε) : Prop :=
  ∀ (n : ℕ) (Fd : PertFlow K n) (d j : ℕ) (ν : ℝ), 0 < ν → ∃ ν' : ℝ, 0 < ν' ∧
    ∀ (H : HaarChart N) (f : ZPoly N), f.DegLE d → ZPoly.wnorm ν f ≠ ⊤ → ∃ g : ZPoly N,
      Filter.Tendsto (fun m' => ZPoly.wnorm ν' (avgLevel K H n Fd.W m' f j - g)) Filter.atTop (nhds 0)

/-- The order zero is the Gaussian expectation ((e.formalrec) 09:240, "$\langle
f\rangle_0=\E[f(JB+Z,B)]$", and (e.szero) 12:267, `𝒮_{i,0}P = 𝒥_{m+i,1}(P∘𝒲)_0`, which l.localcoeff reads with M1
ManySteps (12:302-305): for a polynomial `P` of finite norm and a field `B` of polynomial growth, the expectation of M1
`Jexp` (`E[P(J_{m'}B + Z_{m'})]`) is that of an absolutely convergent series and equals the value at `B` of the formal
average of order zero. -/
def PartWick (K : Construction N ε) : Prop :=
  ∀ (c : ℝ) (Cj : ℕ → ℝ) (n : ℕ) (W : ℕ → Fin (n + 1) → LocalAction N c Cj) (H : HaarChart N) (m' d : ℕ)
    (P : Poly N d) (ν : ℝ), 0 < ν → P.wnorm ν ≠ ⊤ → ∀ B : Field ℤ (Lie N), GrowsPoly B →
      GaussPolyAbsConv P ((Jmulti K.params m' 1).act B) (scalarCov (covMulti K.params m' 1)) ∧
      (avgLevel K H n W m' P.toZ 0).eval B = Jexp K.params m' 1 P B

/-- The domain (12:118-122, S12Poly "that the sums then converge is a statement"): for
`‖f‖°_ν < ∞` every sum of the recursion that defines `⟨f⟩^{(m')}_j` converges absolutely (`FormalConv` with `Γe = Γ`),
so `avgLevel` is the paper's polynomial and not a value of Lean's `tsum` default. -/
def PartConv (K : Construction N ε) : Prop :=
  ∀ (n : ℕ) (Fd : PertFlow K n) (H : HaarChart N) (m' : ℕ) (f : ZPoly N) (d j : ℕ) (ν : ℝ), 0 < ν → f.DegLE d →
    ZPoly.wnorm ν f ≠ ⊤ → FormalConv (gammaZ K (Kseq K.params m')) (gammaZ K (Kseq K.params m'))
      (jZ K (Kseq K.params m')) (fun i => seedZ K H n (actionForms (Fd.W m')) i) j (f.toFine K.b)

/-- **x.formalz** (12:116-127). Clause map: "the objects of Section~\ref{s.onestep} at
the level~$m'$, with the actions $W_{m',h}$, $0\le h\le n$, of Proposition~\ref{p.perturbative} for $n$ in place of~$q$"
→ `Fd : PertFlow K n` and `avgLevel` (its `K_{m'}`, `Γ_{m'}`, `J_{m'}`, `Y_j`); (e.formalbound) → `PartBound` for every
order `j` (so the orders through `4q+7` are covered), constants after `Fd` (M2DA F1) and before `m'`; reading (a) of
`f` local at the origin, degree `0` included, norm `‖·‖°_ν` = `ZPoly.wnorm`; reading (b), the vertices
extensive with the norm with one slot fixed, is the class of the `Y_j` of `avgLevel` (`Vertices.PartNorm`, l.flowseries
(ii)); degree, parity, constants 12:125-127 → `PartAlg`; the absolute convergence of the sums (12:119-122, 12:313) →
`PartConv`, `PartLin` (additivity) and `PartLim` (the limit `m' → ∞`, 12:310-316); `⟨f⟩_0 = E[f(JB+Z,B)]`
(09:240, 12:267) → `PartWick`. Difference: the bound needs no finiteness hypothesis (the right side is `∞`
otherwise). -/
def Stmt (N : ℕ) (ε : ℝ) (K : Construction N ε) : Prop :=
  PartBound K ∧ PartAlg K ∧ PartLin K ∧ PartLim K ∧ PartWick K ∧ PartConv K
end FormalZ

/-! ## x.formaltorus -/

namespace FormalTorus
/-- **The exact identity** (12:169-172; M2-LATE, M2DA2 check 8): for `L_f = b L_c`, the level `m'` and `‖f‖°_ν < ∞`, the
torus formal average of `f` (as in `PartBound`) at `B` is the paper's (`CovPSDT`, `FormalIntegrable`) and equals the
value at the periodic extension of `B` of the polynomial of (e.formalrec) on `ℤ⁴` with the periodised covariance in the
expectations (`formalAvgZPer`, `perGammaZ`; "Hence $\langle\tilde f_k\rangle_j(B)$ is the value at the periodic
extension of~$B$ of the polynomial …"). Its domain is a conclusion: the period sums of
`perGammaZ`, every sum of that recursion (`FormalConv`) and its value converge absolutely. No equality with `avgLevel`
is claimed (M2DA2): see `PartCoef`, `PartBound`. -/
def PartExact (N : ℕ) (ε : ℝ) (K : Construction N ε) : Prop :=
  ∀ (n : ℕ) (Fd : PertFlow K n) (H : HaarChart N) (m' : ℕ) (Lc Lf : ℕ+) (f : ZPoly N) (d j : ℕ) (ν : ℝ),
    (Lf : ℕ) = K.b * Lc → 0 < ν → f.DegLE d → ZPoly.wnorm ν f ≠ ⊤ → ∀ B : Field (Torus Lc) (Lie N),
      CovPSDT N (gammaT K.params Lc Lf (Kseq K.params m')) ∧
      (∀ x y : FineZ K.b, Summable fun y' : {y' : FineZ K.b // projLink Lf y'.1 = projLink Lf y.1} =>
        |gammaZ K (Kseq K.params m') x y'.1|) ∧
      FormalConv (gammaZ K (Kseq K.params m')) (perGammaZ K (Kseq K.params m') Lf) (jZ K (Kseq K.params m'))
        (fun i => seedZ K H n (actionForms (Fd.W m')) i) j (f.toFine K.b) ∧
      FormalIntegrable (gammaT K.params Lc Lf (Kseq K.params m'))
          (jmapT K.params Lc Lf (Kseq K.params m')) (fun i => torusYj K (Fd.W m') H i)
          (fun A _ => ZPoly.eval f (periodic Lf A)) j B ∧
      (∀ d' : ℕ, Summable fun s : Fin d' → Link ℤ × LieIdx N =>
        formalAvgZPer (gammaZ K (Kseq K.params m')) (perGammaZ K (Kseq K.params m') Lf)
            (jZ K (Kseq K.params m')) (fun i => seedZ K H n (actionForms (Fd.W m')) i) j
            (f.toFine K.b) d' s *
          ∏ i, inner ℝ (lieBasis N (s i).2) (periodic Lc B (s i).1)) ∧
      formalAvgT (gammaT K.params Lc Lf (Kseq K.params m')) (jmapT K.params Lc Lf (Kseq K.params m'))
          (fun i => torusYj K (Fd.W m') H i) (fun A _ => ZPoly.eval f (periodic Lf A)) j B =
        ZPoly.eval (formalAvgZPer (gammaZ K (Kseq K.params m')) (perGammaZ K (Kseq K.params m') Lf)
            (jZ K (Kseq K.params m')) (fun i => seedZ K H n (actionForms (Fd.W m')) i) j
            (f.toFine K.b)) (periodic Lc B)

/-- **The coefficient comparison** (12:171-175, "this changes the covariance at $(e,e')$ by at most … So the polynomial
changes by at most $C\exp(-cL')$ in a norm $\|\cdot\|^\circ_{\nu'}$ with $\nu'>0$"):
the polynomial with the periodised covariance in the expectations and `⟨f⟩^{(m')}_j` differ by `C e^{-c L_f}` in
`‖·‖°_{ν'}` for `‖f‖°_ν ≤ 1`; `ν', c, C` after `n, Fd, d, j, ν` (as `PartBound`), uniform in the chart, `m'` and the
torus. -/
def PartCoef (N : ℕ) (ε : ℝ) (K : Construction N ε) : Prop :=
  ∀ (n : ℕ) (Fd : PertFlow K n) (d j : ℕ) (ν : ℝ), 0 < ν → ∃ ν' c C : ℝ, 0 < ν' ∧ 0 < c ∧
    ∀ (H : HaarChart N) (m' : ℕ) (Lc Lf : ℕ+) (f : ZPoly N), (Lf : ℕ) = K.b * Lc → f.DegLE d →
      ZPoly.wnorm ν f ≤ 1 →
        ZPoly.wnorm ν' (formalAvgZPer (gammaZ K (Kseq K.params m')) (perGammaZ K (Kseq K.params m') Lf)
            (jZ K (Kseq K.params m')) (fun i => seedZ K H n (actionForms (Fd.W m')) i) j (f.toFine K.b) -
          avgLevel K H n Fd.W m' f j) ≤ ENNReal.ofReal (C * Real.exp (-(c * (Lf : ℝ))))

/-- **x.formaltorus, the bound** (12:167-177): for `L_f = b L_c`, the level `m'`, `‖f‖°_ν ≤ 1` and
`|B| ≤ ρ`, the torus formal average (`formalAvgT` with `Γ^Λ`, `J^Λ` of `K_{m'}`, the vertices `torusYj` of `W_{m',h}`)
of `f` at the periodic fields, the paper's object (`CovPSDT`, `FormalIntegrable`), and `⟨f⟩^{(m')}_j` at the periodic
extension of `B` differ by at most `C exp(-c L_f) (1 + ρ)^{d+j}`, constants uniform in `m'` and the torus. Clause map:
12:169-172 ("only the covariance~$\Gamma$ of the field~$Z$ in the expectations is replaced by its sum over the
translates") and 12:175 ("the polynomial changes by at most $C\exp(-cL')$") → this bound, through `PartExact` (job
M2INT) and `PartCoef`; the comparison of `B` with its periodic extension near the origin (12:176) is l.backstep's. -/
def PartBound (N : ℕ) (ε : ℝ) (K : Construction N ε) : Prop :=
  ∀ (n : ℕ) (Fd : PertFlow K n) (d j : ℕ) (ν : ℝ), 0 < ν → ∃ c C : ℝ, 0 < c ∧
    ∀ (H : HaarChart N) (m' : ℕ) (Lc Lf : ℕ+) (f : ZPoly N) (B : Field (Torus Lc) (Lie N)) (ρ : ℝ),
      (Lf : ℕ) = K.b * Lc → f.DegLE d → ZPoly.wnorm ν f ≤ 1 → 0 ≤ ρ → (∀ e, ‖B e‖ ≤ ρ) →
        CovPSDT N (gammaT K.params Lc Lf (Kseq K.params m')) ∧
        FormalIntegrable (gammaT K.params Lc Lf (Kseq K.params m'))
          (jmapT K.params Lc Lf (Kseq K.params m')) (fun i => torusYj K (Fd.W m') H i)
          (fun A _ => ZPoly.eval f (periodic Lf A)) j B ∧
        |formalAvgT (gammaT K.params Lc Lf (Kseq K.params m')) (jmapT K.params Lc Lf (Kseq K.params m'))
            (fun i => torusYj K (Fd.W m') H i) (fun A _ => ZPoly.eval f (periodic Lf A)) j B -
          ZPoly.eval (avgLevel K H n Fd.W m' f j) (periodic Lc B)| ≤
          C * Real.exp (-(c * (Lf : ℝ))) * (1 + ρ) ^ (d + j)

/-- **x.formaltorus** (12:167-177): the exact identity with the periodic fields and the periodised covariance
(`PartExact`, M2-LATE), the exponential error against `avgLevel` at the periodic extension (`PartBound`), and the
comparison of the coefficients 12:175 (`PartCoef`). -/
def Stmt (N : ℕ) (ε : ℝ) (K : Construction N ε) : Prop := PartExact N ε K ∧ PartBound N ε K ∧ PartCoef N ε K
end FormalTorus

/-! ## x.polybridge -/

namespace PolyBridge
/-- The function `(A, B) ↦ P(A, B)` of a polynomial on the mixed slots of a torus (all fine links, the slots of the
functions of `S9`), of degree at most `D`. -/
abbrev polyFn {Lc Lf : ℕ+} (P : MFam (Link (Torus Lf)) (Link (Torus Lc)) N) (D : ℕ) :
    Field (Torus Lf) (Lie N) → Field (Torus Lc) (Lie N) → ℝ :=
  fun A B => polyEvalT P D (Sum.elim A B)

/-- (e.interpolation) (09:110-127) on a torus for polynomials, for a centred Gaussian field with a positive semidefinite
symmetric covariance `Γ`: `f(A,B) - E f(JB+Z,B) = Σ_e ⟨(A-JB)_e, f_{[e]}⟩ - Σ_{e,e'} Γ(e,e') ∂_{e'} f_{[e]}` (the last
term with the colour sum `Σ_α ⟨u_α, ∂_{(e',α)} f_{[e]}⟩`). -/
def Interp (N : ℕ) : Prop :=
  ∀ (Lc Lf : ℕ+) (Γ : Link (Torus Lf) → Link (Torus Lf) → ℝ) (J : Link (Torus Lf) → Link (Torus Lc) → ℝ)
    (P : MFam (Link (Torus Lf)) (Link (Torus Lc)) N) (D : ℕ), CovPSDT N Γ → (∀ e e', Γ e e' = Γ e' e) →
    P.DegLE D → ∀ (A : Field (Torus Lf) (Lie N)) (B : Field (Torus Lc) (Lie N)),
      polyFn P D A B - gaussExpT (N := N) Γ (fun Z => polyFn P D (applyJT J B + Z) B) =
        ∑ e, inner ℝ (A e - applyJT J B e) (fBracket Γ J (polyFn P D) e A B) -
          ∑ e, ∑ e', Γ e e' * ∑ α : LieIdx N, inner ℝ (lieBasis N α)
            (fderiv ℝ (fun X : Lie N => fBracket Γ J (polyFn P D) e (A + atLink e' X) B) 0 (lieBasis N α))

/-- (e.covformula) (09:146) on a torus for polynomials: `cov[f, G] = E[𝓜_G f]` under the law of `JB+Z`. -/
def CovFormula (N : ℕ) : Prop :=
  ∀ (Lc Lf : ℕ+) (Γ : Link (Torus Lf) → Link (Torus Lf) → ℝ) (J : Link (Torus Lf) → Link (Torus Lc) → ℝ)
    (P Q : MFam (Link (Torus Lf)) (Link (Torus Lc)) N) (D D' : ℕ), CovPSDT N Γ →
    (∀ e e', Γ e e' = Γ e' e) → P.DegLE D → Q.DegLE D' → ∀ B : Field (Torus Lc) (Lie N),
      gaussExpT (N := N) Γ (fun Z => polyFn P D (applyJT J B + Z) B * polyFn Q D' (applyJT J B + Z) B) -
          gaussExpT (N := N) Γ (fun Z => polyFn P D (applyJT J B + Z) B) *
            gaussExpT (N := N) Γ (fun Z => polyFn Q D' (applyJT J B + Z) B) =
        gaussExpT (N := N) Γ (fun Z => MG Γ J (polyFn Q D') (polyFn P D) (applyJT J B + Z) B)

/-- (e.formalrec) (09:236-241) for the normalised functional (e.formalaverage) on a torus (`formalAvgT`, the division of
formal series): `⟨f⟩_{j+1} = -Σ_{i=1}^{j+1} ⟨𝓜_{Y_i} f⟩_{j+1-i}` for polynomials `f` and vertex polynomials `Y_i` of
degree at most `i + 2`. -/
def Rec (N : ℕ) : Prop :=
  ∀ (Lc Lf : ℕ+) (Γ : Link (Torus Lf) → Link (Torus Lf) → ℝ) (J : Link (Torus Lf) → Link (Torus Lc) → ℝ)
    (Ys : ℕ → MFam (Link (Torus Lf)) (Link (Torus Lc)) N) (P : MFam (Link (Torus Lf)) (Link (Torus Lc)) N)
    (D : ℕ), CovPSDT N Γ → (∀ e e', Γ e e' = Γ e' e) → (∀ i, (Ys i).DegLE (i + 2)) → P.DegLE D →
    ∀ (j : ℕ) (B : Field (Torus Lc) (Lie N)),
      formalAvgT Γ J (fun i => polyFn (Ys i) (i + 2)) (polyFn P D) (j + 1) B =
        -∑ i : Fin (j + 1), formalAvgT Γ J (fun i => polyFn (Ys i) (i + 2))
          (MG Γ J (polyFn (Ys ((i : ℕ) + 1)) ((i : ℕ) + 3)) (polyFn P D)) (j - (i : ℕ)) B

/-- The normalised coefficients are the kernel recursion ("$[s^j]M_s(f)$ … This is a polynomial computed
by $T_{1-\vartheta^2}$"): `formalAvgT` of a polynomial is the value of the kernels `formalAvgZ` (the generic recursion
of `S12Poly` with the torus `Γ`, `J`, `Y`), of degree at most `D + j`. -/
def Bridge (N : ℕ) : Prop :=
  ∀ (Lc Lf : ℕ+) (Γ : Link (Torus Lf) → Link (Torus Lf) → ℝ) (J : Link (Torus Lf) → Link (Torus Lc) → ℝ)
    (Ys : ℕ → MFam (Link (Torus Lf)) (Link (Torus Lc)) N) (P : MFam (Link (Torus Lf)) (Link (Torus Lc)) N)
    (D : ℕ), CovPSDT N Γ → (∀ e e', Γ e e' = Γ e' e) → (∀ i, (Ys i).DegLE (i + 2)) → P.DegLE D →
    ∀ (j : ℕ) (B : Field (Torus Lc) (Lie N)),
      formalAvgT Γ J (fun i => polyFn (Ys i) (i + 2)) (polyFn P D) j B =
        polyEvalT (formalAvgZ Γ J Ys j P) (D + j) B

/-- The locality bound (09:245-247; "Proved (locality …)"): if `Γ`, `J` and the coefficients of the `Y_i`
decay exponentially (constants `c₀`, `C₀`), then for `f` of degree at most `d`, `‖⟨f⟩_j‖_{loc,𝒴,ν'} ≤ C ‖f‖_{loc,𝒴,ν}`,
with `ν'`, `C` depending on `b, ν, c₀, C₀, d, j` only (uniform in the torus and the anchor set). -/
def Loc (N : ℕ) : Prop :=
  ∀ (b : ℕ) (ν c₀ C₀ : ℝ) (d j : ℕ), 0 < ν → 0 < c₀ → ∃ ν' C : ℝ, 0 < ν' ∧
    ∀ (Lc Lf : ℕ+) (Γ : Link (Torus Lf) → Link (Torus Lf) → ℝ) (J : Link (Torus Lf) → Link (Torus Lc) → ℝ)
      (Ys : ℕ → MFam (Link (Torus Lf)) (Link (Torus Lc)) N)
      (P : MFam (Link (Torus Lf)) (Link (Torus Lc)) N) (Yset : Finset (Pt (Torus Lf))),
      (Lf : ℕ) = b * Lc →
      (∀ e e', |Γ e e'| ≤ C₀ * Real.exp (-(c₀ * (pdist e.1 e'.1 : ℝ)))) →
      (∀ e f, |J e f| ≤ C₀ * Real.exp (-(c₀ * (pdist e.1 (coarsePosT b Lf f.1) : ℝ)))) →
      (∀ i, 1 ≤ i → i ≤ j → (Ys i).DegLE (i + 2) ∧
        ∀ d', kernANorm (posAllT b Lc Lf) c₀ (Ys i d') ≤ ENNReal.ofReal C₀) →
      P.DegLE d →
        polyLocNorm (posAllT b Lc Lf ∘ Sum.inr) Yset ν' (formalAvgZ Γ J Ys j P) ≤
          ENNReal.ofReal C * polyLocNorm (posAllT b Lc Lf) Yset ν P

/-- The locality of `𝓜_{Y_i} f` (09:247, "if $f$ is local at~$\mathcal Y$ with
rate~$\nu$, then $\mathcal M_{Y_j}f$ is $C(\nu,d,j)$ times a polynomial which is local at~$\mathcal Y$ with a rate
$\nu'(\nu,d,j)>0$"; used by l.polynomials, 09:254, to iterate (e.onerecursion)): under the decay hypotheses of `Loc` and
for a symmetric positive semidefinite `Γ`, `𝓜_Y f` (S9 `MG`) is a polynomial of degree at most `d + i` given by kernels
whose locality norm is at most `C` times that of `f`, with `ν'`, `C` depending on `b, ν, c₀, C₀, d, i` only. -/
def LocMG (N : ℕ) : Prop :=
  ∀ (b : ℕ) (ν c₀ C₀ : ℝ) (d i : ℕ), 0 < ν → 0 < c₀ → ∃ ν' C : ℝ, 0 < ν' ∧
    ∀ (Lc Lf : ℕ+) (Γ : Link (Torus Lf) → Link (Torus Lf) → ℝ) (J : Link (Torus Lf) → Link (Torus Lc) → ℝ)
      (Y P : MFam (Link (Torus Lf)) (Link (Torus Lc)) N) (Yset : Finset (Pt (Torus Lf))),
      (Lf : ℕ) = b * Lc → CovPSDT N Γ → (∀ e e', Γ e e' = Γ e' e) →
      (∀ e e', |Γ e e'| ≤ C₀ * Real.exp (-(c₀ * (pdist e.1 e'.1 : ℝ)))) →
      (∀ e f, |J e f| ≤ C₀ * Real.exp (-(c₀ * (pdist e.1 (coarsePosT b Lf f.1) : ℝ)))) →
      Y.DegLE (i + 2) → (∀ d', kernANorm (posAllT b Lc Lf) c₀ (Y d') ≤ ENNReal.ofReal C₀) →
      P.DegLE d →
        ∃ Q : MFam (Link (Torus Lf)) (Link (Torus Lc)) N, Q.DegLE (d + i) ∧
          (∀ (A : Field (Torus Lf) (Lie N)) (B : Field (Torus Lc) (Lie N)),
            polyFn Q (d + i) A B = MG Γ J (polyFn Y (i + 2)) (polyFn P d) A B) ∧
          polyLocNorm (posAllT b Lc Lf) Yset ν' Q ≤
            ENNReal.ofReal C * polyLocNorm (posAllT b Lc Lf) Yset ν P

/-- The bracket bound of a local polynomial (09:264, "Then $F_e\le C(\log\beta_m)^C
e^{-\nu'r}$ for some $\nu'>0$, where $r$ is the distance of~$e$ from~$b\mathcal Y$"; the premise of l.hsequation in
Step 1 of l.polynomials): under the hypotheses of `LocMG` on `Γ`, `J` and `f = P` of degree at most `d`, for every
`ρ ≥ 0` and free link `e`, `F_e` (S9 `FeSup` at the radius `ρ`) is at most `C(1+ρ)^d e^{-ν' r}` times the locality
norm of `P` at `𝒴`, `r` the distance of `e` from `𝒴` (`posDistTo`), with `ν'`, `C` depending on `b, ν, c₀, C₀, d`. -/
def FeLoc (N : ℕ) : Prop :=
  ∀ (b : ℕ) (ν c₀ C₀ : ℝ) (d : ℕ), 0 < ν → 0 < c₀ → ∃ ν' C : ℝ, 0 < ν' ∧ 0 < C ∧
    ∀ (Lc Lf : ℕ+) (Γ : Link (Torus Lf) → Link (Torus Lf) → ℝ) (J : Link (Torus Lf) → Link (Torus Lc) → ℝ)
      (P : MFam (Link (Torus Lf)) (Link (Torus Lc)) N) (Yset : Finset (Pt (Torus Lf))),
      (Lf : ℕ) = b * Lc → CovPSDT N Γ → (∀ e e', Γ e e' = Γ e' e) →
      (∀ e e', |Γ e e'| ≤ C₀ * Real.exp (-(c₀ * (pdist e.1 e'.1 : ℝ)))) →
      (∀ e f, |J e f| ≤ C₀ * Real.exp (-(c₀ * (pdist e.1 (coarsePosT b Lf f.1) : ℝ)))) → P.DegLE d →
      ∀ ρ : ℝ, 0 ≤ ρ → ∀ e : Link (Torus Lf), ¬ inTreeT b e →
        FeSup b Γ J (polyFn P d) ρ e ≤
          ENNReal.ofReal (C * (1 + ρ) ^ d * Real.exp (-(ν' * (posDistTo Yset e.1 : ℝ)))) *
            polyLocNorm (posAllT b Lc Lf) Yset ν P

/-- The insertion of `𝓡` (09:356-370; "the insertion"): modulo `(s^{n+1}, st, t²)` the coefficient of `t
s^0` of the normalised integral of `f` is `-cov[f, 𝓡]`, and that of `-log 𝒵_t` is `E[𝓡(JB+Z)]`: the derivatives at `t =
0` under the law of `JB+Z`, for `f` a polynomial and `𝓡` bounded and measurable. (The coefficients of `s^j t^0` are
`⟨f⟩_j`, `formalAvgT`, and the `P_j`, x.heatgauss.) -/
def Ins (N : ℕ) : Prop :=
  ∀ (Lc Lf : ℕ+) (Γ : Link (Torus Lf) → Link (Torus Lf) → ℝ) (J : Link (Torus Lf) → Link (Torus Lc) → ℝ)
    (P : MFam (Link (Torus Lf)) (Link (Torus Lc)) N) (D : ℕ) (R : Field (Torus Lf) (Lie N) → ℝ)
    (B : Field (Torus Lc) (Lie N)), CovPSDT N Γ → P.DegLE D → Measurable R → (∃ M, ∀ A, |R A| ≤ M) →
      HasDerivAt (fun t : ℝ =>
          gaussExpT (N := N) Γ (fun Z => polyFn P D (applyJT J B + Z) B *
            Real.exp (-(t * R (applyJT J B + Z)))) /
          gaussExpT (N := N) Γ (fun Z => Real.exp (-(t * R (applyJT J B + Z)))))
        (-(gaussExpT (N := N) Γ (fun Z => polyFn P D (applyJT J B + Z) B * R (applyJT J B + Z)) -
          gaussExpT (N := N) Γ (fun Z => polyFn P D (applyJT J B + Z) B) *
            gaussExpT (N := N) Γ (fun Z => R (applyJT J B + Z)))) 0 ∧
      HasDerivAt (fun t : ℝ => -Real.log (gaussExpT (N := N) Γ (fun Z => Real.exp (-(t * R (applyJT J B + Z))))))
        (gaussExpT (N := N) Γ (fun Z => R (applyJT J B + Z))) 0

/-- The torus formal average of polynomials is the paper's ((e.formalaverage)
09:232-236, "For a polynomial~$f$ let $\langle f\rangle_j$ be the coefficient of~$s^j$"; S9 `FormalIntegrable`): the
products of `formalNum` are integrable, for every covariance, vertices and order. -/
def Integ (N : ℕ) : Prop :=
  ∀ (Lc Lf : ℕ+) (Γ : Link (Torus Lf) → Link (Torus Lf) → ℝ) (J : Link (Torus Lf) → Link (Torus Lc) → ℝ)
    (Ys : ℕ → MFam (Link (Torus Lf)) (Link (Torus Lc)) N) (P : MFam (Link (Torus Lf)) (Link (Torus Lc)) N) (D j : ℕ)
    (B : Field (Torus Lc) (Lie N)), FormalIntegrable Γ J (fun i => polyFn (Ys i) (i + 2)) (polyFn P D) j B

/-- **x.polybridge** ("Proved on a torus", "Proved (locality …)", "Proved (the insertion …)"; 09:110-247;
in brief: "normalized coefficients, locality bound, interpolation identity; first-order insertion mod (s^{n+1}, sτ,
τ²)"). Clause map: (e.interpolation) → `Interp`; (e.covformula) → `CovFormula`; "$[s^0]M_s(f)=\mathcal E_Bf$,
$[s^j]M_s(f)=-\sum_{i=1}^j[s^{j-i}]M_s(\mathcal M_{Y_i}f)$" → `Rec` (the case `j = 0` is the definition of
`formalAvgT`); "a polynomial computed by $T_{1-\vartheta^2}$" → `Bridge`; locality 09:245-247 → `Loc` (for `⟨f⟩_j`) and
`LocMG` (for `𝓜_{Y_i}f`); insertion → `Ins`; the expectations of (e.formalaverage) for polynomials
(09:232-236) → `Integ`; the bound of `F_e` of 09:264 → `FeLoc`. Hypotheses: a centred Gaussian with a symmetric positive semidefinite covariance on
the torus (`CovPSDT`; for `Γ^Λ` this is l.fluctuation (vi)), polynomials given by kernels of bounded degree.
Differences: generic in `Γ`, `J`, the vertices (stronger); the derivative formulas 09:336-343 for the conditional law
are l.onevent's (report). -/
def Stmt (N : ℕ) : Prop :=
  Interp N ∧ CovFormula N ∧ Rec N ∧ Bridge N ∧ Loc N ∧ Ins N ∧ LocMG N ∧ Integ N ∧ FeLoc N
end PolyBridge
end M2
end YMFlow
