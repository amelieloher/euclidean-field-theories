module

public import SigmaModel.Defs.Exp.Regular

/-!
# The product before the expansion (paper, L1489-L1499)

Auxiliary formulas for the proof of the identity of p.exp.product: all tests of a pattern, the
product of the factors `1 + φ_λ`, the coordinates which a rotation of the output moves, and
conditions on a state.
-/

@[expose] public section

open scoped Matrix

namespace SigmaModel

namespace StepOn

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ} {G G' : Type} [AddCommGroup G] [AddCommGroup G']
  (X : StepOn 𝕜 n G G') (s : StepState n G G')

open Classical in
/-- All profiles of the region, without a distance to the marks: `1 - G` with the declared activity
at marked bonds, `1 - G` at marked blocks, `G` elsewhere, and the probabilities of the choices `A`.
-/
noncomputable def allTests (act : Finset (EdgeOf G)) (A : G' → Option Lattice) : ℝ :=
  let P := X.profile s.q s.V (X.chosen A s.q)
  (∏ e ∈ X.edges s.B, if Sum.inl e ∈ s.m then (1 - P (Sum.inl e)) *
      (if (e ∈ act ↔ X.u < ‖X.T.diff s.q e‖) then 1 else 0) else P (Sum.inl e)) *
    ∏ Y ∈ s.B, (if Sum.inr (Sum.inl Y) ∈ s.m then 1 - P (Sum.inr Y) else P (Sum.inr Y)) *
      X.choiceWeight A s.q Y

/-- The marked output bonds are exactly the long ones, inside the blocks `S`. -/
def IsTested (S : Finset G') : Prop :=
  ∀ f ∈ X.T'.bondsIn S, Sum.inr (Sum.inr f) ∈ s.m ↔ X.u' < ‖X.T'.diff s.V f‖

/-- The unmarked output bonds inside `S` have chords below `4u'`: this holds on the extension
(L1336) and for patterns with output marks which pass the tests. -/
def IsGood (S : Finset G') : Prop :=
  ∀ f ∈ X.T'.bondsIn S, Sum.inr (Sum.inr f) ∉ s.m → ‖X.T'.diff s.V f‖ < 4 * X.u'

/-- The free sites in the blocks `S` have chords at most `3 K_L u` from their parents, the support
of the second cutoffs. -/
def IsSmall (S : Finset G') : Prop :=
  ∀ x ∈ X.free s.B s.m, X.T.blockOf X.g X.T' x ∈ S → X.turnSq s.V s.q x ≤ (3 * X.Kc * X.u) ^ 2

open Classical in
/-- The assigned terms of (e.obs.energy) which are not selected (L1237, L1253): `F_e, B_Y` within
`5M/2` of the marks and the other terms within `5M`. -/
noncomputable def unselected (A : G' → Option Lattice) : ℝ :=
  let D := X.energyIn s.B (decide (hasOutput s.m)) s.q s.V (X.chosen A s.q)
  ∑ e : X.edges s.B, X.within s.m (5 / 2) (X.T.bondPlace e) (D.F e) +
    ∑ Y : s.B, X.within s.m (5 / 2) (X.g.blockPlace (X.T'.lift Y)) (D.B Y) +
    ∑ f : X.T'.bondsIn s.B, X.within s.m 5 (X.g.coarsePlace (X.T'.lift f.1.1, f.1.2))
      (D.C f + D.U f + D.Z f + ∑ i, D.N (Sum.inl (i, f))) +
    ∑ Y : X.T'.plaquettesIn s.B,
      X.within s.m 5 (X.g.plaquettePlace (X.T'.lift Y.1)) (D.N (Sum.inr Y))

open Classical in
/-- **The closed supports of the tests of the marks** (L1226-L1236, L1257, L1557): within `14M` of
the marks the marked bonds and blocks lie in the closed support of `1 - G` and the others in that of
`G`, the chosen directions are possible, and the output bonds pass the tests, or have chords at most
`4u'` if there is no output mark. This is `IsMarking` for a region and for the distances of `Place`.
-/
structure IsMarked (A : G' → Option Lattice) : Prop where
  /-- marked bonds -/
  fine : ∀ e, Sum.inl e ∈ s.m → X.u / 4 ≤ ‖X.T.diff s.q e‖
  /-- other bonds -/
  fine' : ∀ e ∈ X.edges s.B, Sum.inl e ∉ s.m → X.Near s.m 14 (X.T.bondPlace e) →
    ‖X.T.diff s.q e‖ ≤ X.u / 2
  /-- marked blocks -/
  block : ∀ Y, Sum.inr (Sum.inl Y) ∈ s.m → X.W * X.u ≤ ‖(s.V Y : Amb n) - X.chosen A s.q Y‖
  /-- other blocks -/
  block' : ∀ Y ∈ s.B, Sum.inr (Sum.inl Y) ∉ s.m → X.Near s.m 14 (X.g.blockPlace (X.T'.lift Y)) →
    ‖(s.V Y : Amb n) - X.chosen A s.q Y‖ ≤ 2 * X.W * X.u
  /-- directions -/
  direction : ∀ Y ∈ s.B, X.Near s.m 14 (X.g.blockPlace (X.T'.lift Y)) →
    X.g.IsDirection (fun k => (s.q (X.T.siteOf X.g X.T' Y k) : Amb n)) (X.chosen A s.q Y)
  /-- output bonds -/
  output : ∀ f ∈ X.T'.bondsIn s.B, X.Near s.m 14 (X.g.coarsePlace (X.T'.lift f.1, f.2)) →
    if hasOutput s.m then (Sum.inr (Sum.inr f) ∈ s.m ↔ X.u' < ‖X.T'.diff s.V f‖)
      else ‖X.T'.diff s.V f‖ ≤ 4 * X.u'

/-- The label of a mark. -/
def markLabel : Mark G G' → StepLabel G G' :=
  Sum.elim (fun e => .fineMark e true) (Sum.elim .blockMark .outMark)

/-- The `50M` neighbourhoods of the marks lie in the region. -/
def IsPlaced : Prop := ∀ k ∈ s.m, X.supp (markLabel k) ⊆ s.B

/-- The unmarked output bonds near the marks have chords below `4u'`. -/
def IsGoodAtMarks : Prop := ∀ k ∈ s.m, X.IsGood s (X.supp (markLabel k))

open Classical in
/-- **A failure** (L1571): the configuration lies in the closed support of the difference `G - 1` of
an unassigned profile, or of the difference of the chart cutoffs of a block. -/
def Fails : StepLabel G G' → Prop
  | .prof (.inl e) => ¬ X.Near s.m 14 (X.T.bondPlace e) ∧ X.u / 4 ≤ ‖X.T.diff s.q e‖
  | .prof (.inr Y) => ¬ X.Near s.m 14 (X.g.blockPlace (X.T'.lift Y)) ∧
      X.W * X.u ≤ ‖(s.V Y : Amb n) - X.chosen (fun _ => none) s.q Y‖
  | .chart o => ∃ x ∈ X.free s.B s.m, X.T.blockOf X.g X.T' x = o ∧
    ¬ X.Near s.m 14 (X.T.sitePlace x) ∧
      (X.Kc * X.u) ^ 2 ≤ X.turnSq s.V s.q x
  | _ => False

/-- The block `o` or, for a bond, the block of one of its ends. -/
def IsRowAt (h : RowOf G ⊕ G') (o : G') : Prop :=
  Sum.elim (fun ρ : RowOf G => X.T.blockOf X.g X.T' ρ.2.1 =
    o ∨ X.T.blockOf X.g X.T' (X.T.tip ρ.2) = o)
    (· = o) h

/-- The sum of all exponents of a set of kinds. -/
noncomputable def total [Fintype G'] (S : Finset TermKind) : 𝕜 :=
  ∑ κ ∈ S, ∑ o, ∑ P, X.expo s κ o P

open Classical in
/-- The product of all `1 + φ_λ` (L1445-L1469): profiles, chart cutoffs, and `1 + χ(e^W - 1)`. -/
noncomputable def opened [Fintype G] [Fintype G'] : 𝕜 :=
  (∏ a, (1 + X.factor s (.prof a))) * (∏ o, (1 + X.factor s (.chart o))) *
    ∏ p : TermKind × G' × Finset G',
      (1 + ((X.att s (X.place (.term p.1 p.2.1 p.2.2 0)) : ℝ) : 𝕜) *
        (NormedSpace.exp (X.expo s p.1 p.2.1 p.2.2) - 1))

/-! ### The motion of the input spins -/

open Classical in
/-- The motion of the input spins which goes with a rotation of the output (L1494-L1496): the spins
on `I₀` stay fixed, and at the other sites the spin turns with its parent, so that its tangent
coordinate is fixed in the moving frame. -/
noncomputable def moveInput {m : ℕ} (I₀ : Finset G) (A : Fin m → G' → Skew n) (z : Fin m → ℝ)
    (q : Config G n) : Config G n :=
  fun x => if x ∈ I₀ then q x else rotateSpins (fun j x => A j (X.T.blockOf X.g X.T' x)) z q x

/-! ### Bounds of the exponents -/

/-- `w` bounds the exponents of the kind `κ` (L1580, L1660): for every state whose region contains
the support, with unmarked output chords below `4u'` in the support and free spins on the second
cutoffs. The bound is for values, and for `r` derivatives in the output at fixed input spins if
there is no output mark. Terms with disconnected supports vanish. -/
structure KindBound (r : ℕ) (κ : TermKind) (w : G' → Finset G' → ℝ) : Prop where
  /-- not negative -/
  nonneg : ∀ o P, 0 ≤ w o P
  /-- connected supports -/
  conn : ∀ o P, w o P ≠ 0 → X.T'.Connected (X.supp (.term κ o P 0))
  /-- values -/
  value : ∀ (s : StepState n G G') (o : G') (P : Finset G'), X.supp (.term κ o P 0) ⊆ s.B →
    X.IsGood s (X.supp (.term κ o P 0)) →
      X.IsSmall s (wide X.g X.T' X.M 10 (X.place (.term κ o P 0))) →
      ‖X.expo s κ o P‖ ≤ w o P
  /-- derivatives -/
  jet : ∀ (s : StepState n G G') (o : G') (P : Finset G'), X.supp (.term κ o P 0) ⊆ s.B →
    X.IsGood s (X.supp (.term κ o P 0)) →
      X.IsSmall s (wide X.g X.T' X.M 10 (X.place (.term κ o P 0))) →
      ¬ hasOutput s.m → JetAt r X.u' (fun V => X.expo { s with V := V } κ o P) s.V (w o P)

/-- The exponents of the kind `κ` have a bound with site norm `ρ` at the exponent `t`. -/
def KindLe (r : ℕ) (κ : TermKind) (t ρ : ℝ) : Prop :=
  ∃ w, X.KindBound r κ w ∧
    SiteLe X.T' X.M' t (fun p : G' × Finset G' => X.supp (.term κ p.1 p.2 0)) (fun p => w p.1 p.2) ρ

end StepOn

/-! ### Maps of labels -/

open Classical in
/-- The image of a label under maps of the sites, the bonds, the blocks and the bonds of blocks: the
projection of the plane to a torus, or a symmetry of the plane. -/
noncomputable def StepLabel.map {G G' H H' : Type} (φ : G → H) (ψ : EdgeOf G → EdgeOf H)
    (φ' : G' → H') (ψ' : EdgeOf G' → EdgeOf H') : StepLabel G G' → StepLabel H H'
  | .fineMark e l => .fineMark (ψ e) l
  | .blockMark Y => .blockMark (φ' Y)
  | .outMark f => .outMark (ψ' f)
  | .old P J => .old (P.image φ) (J.image ψ)
  | .prof a => .prof (Sum.map ψ φ' a)
  | .chart o => .chart (φ' o)
  | .term κ o P r => .term κ (φ' o) (P.image φ') r

/-- The projection of the labels of the plane. -/
noncomputable def projLabel {G G' : Type} [AddCommGroup G] [AddCommGroup G'] (T : Periods G)
    (T' : Periods G') : StepLabel Lattice Lattice → StepLabel G G' :=
  StepLabel.map T.proj T.projEdge T'.proj T'.projEdge

/-- The square symmetry `h` about the centre of the block at zero, on sites: on the blocks it
induces `symMap h`, by `IsLawful.index_turn` for the quarter turn. -/
def StepGrid.symSite (g : StepGrid) (h : Bool × Bool × Bool) (x : Lattice) : Lattice := fun μ =>
  symMap h x μ + (g.twiceCentre μ - symMap h g.twiceCentre μ) / 2

/-- The same on bonds. -/
def StepGrid.symBond (g : StepGrid) (h : Bool × Bool × Bool)
    (e : EdgeOf Lattice) : EdgeOf Lattice :=
  (fun μ => (symEdge h e).1 μ + (g.twiceCentre μ - symMap h g.twiceCentre μ) / 2, (symEdge h e).2)

/-- A square symmetry on the labels of the plane. -/
noncomputable def symLabel (g : StepGrid) (h : Bool × Bool × Bool) :
    StepLabel Lattice Lattice → StepLabel Lattice Lattice :=
  StepLabel.map (g.symSite h) (g.symBond h) (symMap h) (symEdge h)

/-- A translation by `a` blocks on the labels of the plane. -/
noncomputable def shiftLabel (g : StepGrid) (a : Lattice) :
    StepLabel Lattice Lattice → StepLabel Lattice Lattice :=
  StepLabel.map (· + g.mat *ᵥ a) (fun e => (e.1 + g.mat *ᵥ a, e.2)) (· + a) fun f => (f.1 + a, f.2)

/-- The bounds `a_λ` of the factors (L1662-L1668): `e^{-p²/K}` for marks, profile and chart
differences, the supremum for old labels, `K v^{r+1}` for the power `r + 1` of an exponent with
bound `v`. -/
noncomputable def labelBound {G G' : Type} (K p : ℝ) (w : TermKind → G' → Finset G' → ℝ)
    (N : Finset G → Finset (EdgeOf G) → ℝ) : StepLabel G G' → ℝ
  | .old P J => K * N P J
  | .term κ o P r => K * w κ o P ^ ((r : ℕ) + 1)
  | _ => Real.exp (-p ^ 2 / K)

end SigmaModel
