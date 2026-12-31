module

public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Fintype.Option
public import SigmaModel.Defs.Exp.Selections
public import SigmaModel.Defs.Exp.Terms

/-!
# The factors, their supports and their integrals (paper, L1419-L1485, L1515-L1534)

`StepLabel` lists the factors of (e.exp.open) and the compulsory ones. On a torus the list is finite
and depends on the geometry only.

* Marks: a fine bond with its declared activity, a block, an output bond. The marks of a selection
  form its pattern `m`. The compulsory factor `marked` is one function of the whole pattern; it
  separates over marks which are far apart. A connected set of marks is not a label of its own: the
  marks join through their supports, as all factors do.
* `old P J`: an old signed weight. `prof a`: the difference `χ(G_a - 1)` of an unassigned profile.
  `chart o`: the product of the unassigned chart cutoffs of one block, minus one.
* `term κ o P r`: the exponent `W = X.expo κ o P` to the power `r + 1`. The three choices `χW`,
  `χW²/2`, `χ(e^W - 1 - W - W²/2)` add up to `χ(e^W - 1)`; at most one of them occurs (L1560, L1660;
  E3).

A factor which is assigned to the marks is zero as an optional factor, by the formula for `W`, so
there is no test for this. The support of a mark is the `50M`-neighbourhood, that of any other
factor the `20M`-neighbourhood of its blocks (L1471). The second cutoffs of a factor act on the free
sites within `10M` of its blocks. So the covariance at these sites does not depend on the region.
-/

@[expose] public section

open MeasureTheory
open scoped Matrix

namespace SigmaModel

/-- The labels of the factors. -/
inductive StepLabel (G G' : Type) : Type where
  /-- a marked fine bond, declared active (`r_e > u`) or not -/
  | fineMark (e : EdgeOf G) (long : Bool)
  /-- a marked block -/
  | blockMark (Y : G')
  /-- a marked output bond -/
  | outMark (f : EdgeOf G')
  /-- an old signed weight with support `P` and assigned bonds `J` -/
  | old (P : Finset G) (J : Finset (EdgeOf G))
  /-- the difference `G - 1` of a profile -/
  | prof (a : EdgeOf G ⊕ G')
  /-- the difference of the chart cutoffs of one block -/
  | chart (o : G')
  /-- the power `r + 1` of an exponent; for `r = 2` all higher powers -/
  | term (κ : TermKind) (o : G') (P : Finset G') (r : Fin 3)

namespace StepLabel

variable {G G' : Type}

/-- On finite tori the list is finite. -/
instance [Finite G] [Finite G'] : Finite (StepLabel G G') := by
  let f : StepLabel G G' → (EdgeOf G × Bool) ⊕ G' ⊕ EdgeOf G' ⊕ (Finset G × Finset (EdgeOf G)) ⊕
      (EdgeOf G ⊕ G') ⊕ G' ⊕ (TermKind × G' × Finset G' × Fin 3)
    | fineMark e l => .inl (e, l)
    | blockMark Y => .inr (.inl Y)
    | outMark f => .inr (.inr (.inl f))
    | old P J => .inr (.inr (.inr (.inl (P, J))))
    | prof a => .inr (.inr (.inr (.inr (.inl a))))
    | chart o => .inr (.inr (.inr (.inr (.inr (.inl o)))))
    | term κ o P r => .inr (.inr (.inr (.inr (.inr (.inr (κ, o, P, r))))))
  have : Finite (Finset G × Finset (EdgeOf G)) := by
    cases nonempty_fintype G
    infer_instance
  have : Finite (Finset G') := by
    cases nonempty_fintype G'
    infer_instance
  refine Finite.of_injective f fun a b h => ?_
  cases a <;> cases b <;> simp_all [f]

/-- See the instance above. -/
noncomputable instance [Finite G] [Finite G'] : Fintype (StepLabel G G') := Fintype.ofFinite _

/-- The label is a mark. -/
def IsMark : StepLabel G G' → Prop
  | fineMark _ _ | blockMark _ | outMark _ => True
  | _ => False

/-- The exceptional factors (L1527). -/
def IsExceptional : StepLabel G G' → Prop
  | term κ _ _ _ => κ.IsExceptional
  | _ => True

/-- The marks of a label. -/
def marks : StepLabel G G' → Finset (Mark G G')
  | fineMark e _ => {Sum.inl e}
  | blockMark Y => {Sum.inr (Sum.inl Y)}
  | outMark f => {Sum.inr (Sum.inr f)}
  | _ => ∅

/-- The marked output bonds of a label. -/
def outs : StepLabel G G' → Finset (EdgeOf G')
  | outMark f => {f}
  | _ => ∅

/-- The order (L1528-L1534), six for exceptional factors. -/
def order : StepLabel G G' → ℕ
  | term κ _ _ r => (r + 1) * κ.order
  | _ => 6

end StepLabel

namespace StepOn

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ} {G G' : Type} [AddCommGroup G] [AddCommGroup G']
  (X : StepOn 𝕜 n G G')

/-! ### Supports, anchors and tests -/

open Classical in
/-- The blocks at which a factor is placed. -/
noncomputable def place : StepLabel G G' → Finset G'
  | .fineMark e _ => {X.T.blockOf X.g X.T' e.1, X.T.blockOf X.g X.T' (X.T.tip e)}
  | .blockMark Y => {Y}
  | .outMark f => {f.1, X.T'.tip f}
  | .old P _ => if P = ∅ then {0} else blocksOf X.g X.T X.T' P
  | .prof (.inl e) => {X.T.blockOf X.g X.T' e.1, X.T.blockOf X.g X.T' (X.T.tip e)}
  | .prof (.inr Y) => {Y}
  | .chart o => {o}
  | .term _ o P _ => insert o P

open Classical in
/-- The support of a factor (L1471). -/
noncomputable def supp (l : StepLabel G G') : Finset G' :=
  wide X.g X.T' X.M (if l.IsMark then 50 else 20) (X.place l)

open Classical in
/-- The anchor of a factor (L1752), a probability weight on its blocks. -/
noncomputable def anchor : StepLabel G G' → G' → ℝ
  | .fineMark e _, o => endWeight X.g X.T X.T' e o
  | .blockMark Y, o => if Y = o then 1 else 0
  | .outMark f, o => coarseEndWeight X.T' f o
  | .old P J, o => if o ∈ X.place (.old P J) then ((X.place (.old P J)).card : ℝ)⁻¹ else 0
  | .prof (.inl e), o => endWeight X.g X.T X.T' e o
  | .prof (.inr Y), o => if Y = o then 1 else 0
  | .chart Y, o => if Y = o then 1 else 0
  | .term _ Y _ _, o => if Y = o then 1 else 0

open Classical in
/-- The pattern of a selection. -/
noncomputable def patternOf (C : Finset (StepLabel G G')) : Finset (Mark G G') :=
  C.biUnion StepLabel.marks

/-- **The tests of a selection** (L1485-L1486): a bond is not declared both active and inactive; the
old supports are disjoint and their assigned bonds are exactly the active bonds; at most one power
of each exponent occurs. -/
structure ValidSel (C : Finset (StepLabel G G')) : Prop where
  /-- one declaration for each bond -/
  declared : ∀ e, ¬ (StepLabel.fineMark e true ∈ C ∧ StepLabel.fineMark e false ∈ C)
  /-- old labels are signed weights of the form in d.obs.density -/
  old : ∀ P J, StepLabel.old P J ∈ C → J.Nonempty ∧ X.T.sites J ⊆ P
  /-- disjoint old supports -/
  disjoint : ∀ P J P' J', StepLabel.old P J ∈ C → StepLabel.old P' J' ∈ C → (P, J) ≠ (P', J') →
    Disjoint P P'
  /-- the assignments partition the active bonds -/
  assigned : ∀ e, StepLabel.fineMark e true ∈ C ↔ ∃ P J, StepLabel.old P J ∈ C ∧ e ∈ J
  /-- one power of each exponent -/
  power : ∀ κ o P r r', StepLabel.term κ o P r ∈ C → StepLabel.term κ o P r' ∈ C → r = r'

/-! ### Normalisation -/

open Classical in
/-- `ν_x = -(d/2)(log A_{Ω_x})_{xx}` (L1425). -/
noncomputable def nu (B : Finset G') (m : Finset (Mark G G')) (x : G) : ℝ :=
  ((n : ℝ) - 1) / 2 * windowLog X.prec X.T.dist (X.free B m) X.range x

end StepOn

open Classical in
/-- `ν_x^∘`: the same without fixed sites, with the window of the plane (L1427). -/
noncomputable def StepData.nuFree (X : StepData) (n : ℕ) (x : Lattice) : ℝ :=
  ((n : ℝ) - 1) / 2 *
    windowLog ((X.cutO.fold Periods.plane Periods.plane).gram Periods.plane.step X.S.c₀)
      Periods.plane.dist (planeBall x (3 * X.range + 3)) X.range x

/-- The volume scalar after the integration, before normalisation (e.exp.volume, L1428-L1431,
L2168): `ℓ² v + ℓ² log a_g + ∑_x ν_x^∘ - log z_d(b)`, with the sum over one block. -/
noncomputable def StepData.volOut {𝕜 : Type} [RCLike 𝕜] (X : StepData) (n : ℕ) (vol : 𝕜) : 𝕜 :=
  (X.g.side : 𝕜) ^ 2 * vol + (((X.g.side : ℝ) ^ 2 * Real.log (gaussVol n X.b) +
    ∑ k ∈ X.g.block, X.nuFree n k - Real.log (outNorm n X.b) : ℝ) : 𝕜)

namespace StepOn

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ} {G G' : Type} [AddCommGroup G] [AddCommGroup G']
  (X : StepOn 𝕜 n G G') (s : StepState n G G')

/-! ### Profiles and cutoffs -/

/-- The profile `G` of a fine bond, from one to zero over `[u/4, u/2]`, or of a block, over
`[Wu, 2Wu]` (L1226), for the directions `mhat`. -/
noncomputable def profile (q : Config G n) (V : Config G' n) (mhat : G' → Amb n) :
    EdgeOf G ⊕ G' → ℝ :=
  Sum.elim (fun e => Bg.descendingCutoff ((X.u / 4) ^ 2) ((X.u / 2) ^ 2) (‖X.T.diff q e‖ ^ 2))
    fun Y => Bg.descendingCutoff ((X.W * X.u) ^ 2) ((2 * X.W * X.u) ^ 2) (‖(V Y : Amb n) -
      mhat Y‖ ^ 2)

open Classical in
/-- The second cutoffs of the free sites within `10M` of the blocks `P` (`χ_λ`, L1435). -/
noncomputable def att (P : Finset G') : ℝ :=
  ∏ x ∈ (X.free s.B s.m).filter fun x => X.T.blockOf X.g X.T' x ∈ wide X.g X.T' X.M 10 P,
    X.cutB (X.turnSq s.V s.q x)

/-! ### The compulsory factor -/

open Classical in
/-- `v` if the place `a` is within `t M` of the marks, and zero otherwise. -/
noncomputable def within (m : Finset (Mark G G')) (t : ℝ) (a : Lattice) (v : ℝ) : ℝ :=
  if X.Near m t a then v else 0

open Classical in
/-- `B_P` (L1437, L1456): the terms of (e.obs.energy) within `5M` of the marks, minus the half
squares of `Dξ + F^a` for the selected rows, and the stationary squares within `8M`. For the
directions chosen by `A`; clipping and output masks are used if there is a marked output bond. -/
noncomputable def assigned (A : G' → Option Lattice) : ℝ :=
  let D := X.energyIn s.B (decide (hasOutput s.m)) s.q s.V (X.chosen A s.q)
  let sel := fun h : RowOf G ⊕ G' =>
    if h ∈ X.rows s.B s.m then ‖X.affineAt s (X.coord s.V s.q) h‖ ^ 2 / 2 else 0
  ∑ e : X.edges s.B, X.within s.m 5 (X.T.bondPlace e) (D.F e - ∑ i, sel (Sum.inl (i, e))) +
    ∑ Y : s.B, X.within s.m 5 (X.g.blockPlace (X.T'.lift Y)) (D.B Y - sel (Sum.inr Y)) +
    ∑ f : X.T'.bondsIn s.B, X.within s.m 5 (X.g.coarsePlace (X.T'.lift f.1.1, f.1.2))
      (D.C f + D.U f + D.Z f + ∑ i, D.N (Sum.inl (i, f))) +
    ∑ Y : X.T'.plaquettesIn s.B, X.within s.m 5 (X.g.plaquettePlace (X.T'.lift Y.1))
      (D.N (Sum.inr Y)) +
    ∑ h ∈ X.rows s.B s.m, X.within s.m 8 (rowPlace X.g X.T X.T' (Sum.map Prod.snd id h))
      (X.rowStat s h)

/-- The probability of the choice `A Y` in one block, given the spins (L764-L769). -/
noncomputable def choiceWeight (A : G' → Option Lattice) (q : Config G n) (Y : G') : ℝ :=
  let ψ := selector ‖X.g.mean fun k => (q (X.T.siteOf X.g X.T' Y k) : Amb n)‖
  match A Y with
  | none => ψ
  | some k => (1 - ψ) * X.g.weight k

open Classical in
/-- The tests of the marks within `14M` (L1226, L1441, L1444): `1 - G` with the declared activity at
a marked bond, `1 - G` at a marked block, `G` at the others, and marked output bonds are long. -/
noncomputable def markTests (act : Finset (EdgeOf G)) (A : G' → Option Lattice) : ℝ :=
  let P := X.profile s.q s.V (X.chosen A s.q)
  (∏ e ∈ (X.edges s.B).filter fun e => X.Near s.m 14 (X.T.bondPlace e),
      if Sum.inl e ∈ s.m then (1 - P (Sum.inl e)) *
        (if (e ∈ act ↔ X.u < ‖X.T.diff s.q e‖) then 1 else 0) else P (Sum.inl e)) *
    (∏ Y ∈ s.B.filter fun Y => X.Near s.m 14 (X.g.blockPlace (X.T'.lift Y)),
      (if Sum.inr (Sum.inl Y) ∈ s.m then 1 - P (Sum.inr Y) else P (Sum.inr Y)) *
        X.choiceWeight A s.q Y) *
    ∏ f ∈ X.T'.bondsIn s.B, if Sum.inr (Sum.inr f) ∈ s.m ∧ ‖X.T'.diff s.V f‖ ≤ X.u' then 0 else 1

open Classical in
/-- **The compulsory factor** of the pattern `m` (L1437-L1444): normalisation and changed windows,
the energy `B_P`, the tests, the chart cutoffs with the Jacobian within `14M`, and the second
cutoffs within `20M`. For `m = ∅` it is one. -/
noncomputable def marked (act : Finset (EdgeOf G)) (A : G' → Option Lattice) : ℝ :=
  (gaussVol n X.b)⁻¹ ^ (X.fixed s.B s.m).card *
    Real.exp (-X.b * X.assigned s A - ∑ x ∈ X.fixed s.B s.m, X.nuFree n (X.T.lift x) +
      ∑ x ∈ X.free s.B s.m, X.within s.m 4 (X.T.sitePlace x)
        (X.nu s.B s.m x - X.nuFree n (X.T.lift x))) *
    X.markTests s act A *
    (∏ x ∈ (X.free s.B s.m).filter fun x => X.Near s.m 14 (X.T.sitePlace x),
      X.cutA (X.turnSq s.V s.q x) * (inner ℝ (X.parent s.V x : Amb n) (s.q x))⁻¹) *
    ∏ x ∈ (X.free s.B s.m).filter fun x => X.Near s.m 20 (X.T.sitePlace x),
      X.cutB (X.turnSq s.V s.q x)

/-! ### The optional factors -/

/-- `w, w²/2, e^w - 1 - w - w²/2` for `r = 0, 1, 2`; the sum is `e^w - 1`. -/
noncomputable def powerPart (r : Fin 3) (w : 𝕜) : 𝕜 :=
  if r = 0 then w else if r = 1 then w ^ 2 / 2 else NormedSpace.exp w - 1 - w - w ^ 2 / 2

open Classical in
/-- **The optional factors** `φ_λ` (L1445-L1469), and one for a mark, whose factor is part of
`marked`. An assigned profile or chart cutoff gives zero. -/
noncomputable def factor : StepLabel G G' → 𝕜
  | .old P J => ((X.att s (X.place (.old P J)) : ℝ) : 𝕜) * X.K P J s.q
  | .prof a => ((X.beyond s.m 14 (rowPlace X.g X.T X.T' a) (X.att s (X.place (.prof a)) *
      (X.profile s.q s.V (X.chosen (fun _ => none) s.q) a - 1)) : ℝ) : 𝕜)
  | .chart o => (((∏ x ∈ (X.free s.B s.m).filter fun x => X.T.blockOf X.g X.T' x = o ∧
      ¬ X.Near s.m 14 (X.T.sitePlace x), X.cutA (X.turnSq s.V s.q x)) - 1 : ℝ) : 𝕜)
  | .term κ o P r => ((X.att s (X.place (.term κ o P r)) : ℝ) : 𝕜) * powerPart r (X.expo s κ o P)
  | _ => 1

/-! ### The integral of a selection -/

/-- The output is in the walk-series domain on each label's graph (L1336, L1485–L1487).
The test ignores marked bonds. Using individual graphs keeps it local to the labels. -/
def GoodOutput (C : Finset (StepLabel G G')) (V : Config G' n) : Prop :=
  ∀ l ∈ C, ∀ f ∈ X.T'.bondsIn (X.supp l),
    Sum.inr (Sum.inr f) ∉ patternOf C → ‖X.T'.diff V f‖ < 4 * X.u'

open Classical in
/-- The blocks within `14M` of the marks: only there the auxiliary draws matter. -/
noncomputable def drawn (B : Finset G') (m : Finset (Mark G G')) : Finset G' :=
  B.filter fun Y => X.Near m 14 (X.g.blockPlace (X.T'.lift Y))

open Classical in
/-- The choices of the auxiliary draws, extended by the mean. -/
noncomputable def choice (B : Finset G') (m : Finset (Mark G G')) (σ : X.drawn B m →
    Option X.g.block)
    (Y : G') : Option Lattice :=
  if h : Y ∈ X.drawn B m then (σ ⟨Y, h⟩).map Subtype.val else none

open Classical in
/-- The product of all factors of a selection `C` in the region `B`. -/
noncomputable def integrand (B : Finset G') (C : Finset (StepLabel G G')) (V : Config G' n)
    (A : G' → Option Lattice) (q : Config G n) : 𝕜 :=
  let s : StepState n G G' := ⟨B, patternOf C, V, q⟩
  let act := (X.edges B).filter fun e => StepLabel.fineMark e true ∈ C
  ((X.marked s act A : ℝ) : 𝕜) * ∏ l ∈ C, X.factor s l

open Classical in
/-- **The integral `𝔼[∏_λ φ_λ]` of a selection in the region `B`** (L1481-L1486): sum over the
auxiliary draws, integral over the fixed spins with product probability area and over the Gaussian
variables, on `GoodOutput`. See `IntegrandBounded` for measurability and boundedness.
The extension is zero off this domain. -/
noncomputable def weightIn (B : Finset G') (C : Finset (StepLabel G G')) (V : Config G' n) : 𝕜 :=
  if X.GoodOutput C V then
    ∑ σ : X.drawn B (patternOf C) → Option X.g.block,
      ∫ η, ∫ Z, X.integrand B C V (X.choice B (patternOf C) σ) (X.sample B (patternOf C) V η Z)
        ∂X.noise n B (patternOf C) ∂productUnif (X.fixed B (patternOf C)) n
  else 0

/-- **The selections of a step**: the weight of a selection is computed in the union of the supports
of its factors. -/
noncomputable def selections : Selections 𝕜 n G' (StepLabel G G') where
  supp := X.supp
  outs := StepLabel.outs
  order := StepLabel.order
  anchor := X.anchor
  valid := X.ValidSel
  weight C V := X.weightIn (Bg.Polymer.supportUnion X.supp C) C V

/-- The density tests (L1485) imply the local walk-series domain for every label. -/
theorem goodOutput_of_test {C : Finset (StepLabel G G')} {V : Config G' n}
    (hu : 0 < X.u') (h : X.selections.test X.T' X.u' V C) : X.GoodOutput C V := by
  classical
  intro l hl f hf hm
  have hgraph : f ∈ X.selections.graph X.T' C := Finset.mem_biUnion.mpr ⟨l, hl, hf⟩
  have hshort : ‖X.T'.diff V f‖ ≤ X.u' := by
    apply le_of_not_gt
    intro hlong
    obtain ⟨a, ha, haf⟩ := Finset.mem_biUnion.mp (h.2 f hgraph hlong)
    change f ∈ a.outs at haf
    have hmark : Sum.inr (Sum.inr f) ∈ a.marks := by
      cases a <;> simp_all [StepLabel.outs, StepLabel.marks]
    exact hm (Finset.mem_biUnion.mpr ⟨a, ha, hmark⟩)
  exact hshort.trans_lt (by linarith)

/-- The short-chord extension of a graph is inside the walk-series domain (L1336). -/
theorem goodOutput_of_shortGraph {C : Finset (StepLabel G G')} {V : Config G' n}
    (h : ∀ f ∈ X.selections.graph X.T' C, ‖X.T'.diff V f‖ < 4 * X.u') :
    X.GoodOutput C V := by
  classical
  intro l hl f hf _
  exact h f (Finset.mem_biUnion.mpr ⟨l, hl, hf⟩)

open Classical in
/-- On the tested output domain the guard leaves the integral of L1481–L1486. -/
theorem weightIn_of_test {B : Finset G'} {C : Finset (StepLabel G G')} {V : Config G' n}
    (hu : 0 < X.u') (h : X.selections.test X.T' X.u' V C) :
    X.weightIn B C V =
      ∑ σ : X.drawn B (patternOf C) → Option X.g.block,
        ∫ η, ∫ Z, X.integrand B C V (X.choice B (patternOf C) σ) (X.sample B (patternOf C) V η Z)
          ∂X.noise n B (patternOf C) ∂productUnif (X.fixed B (patternOf C)) n := by
  rw [weightIn, ite_eq_left (X.goodOutput_of_test hu h)]

/-- The smooth errors of the output, before normalisation (p.exp.log). -/
noncomputable def smoothOut : TermFamily 𝕜 n G' := X.selections.smoothOut X.T' X.u'

/-- The part of total order two and four. -/
noncomputable def lowOut : TermFamily 𝕜 n G' := X.selections.lowOut X.T' X.u'

/-- The part with an exceptional factor or of total order at least six. -/
noncomputable def highOut : TermFamily 𝕜 n G' := X.selections.highOut X.T' X.u'

/-- The signed weights of the output, before mask changes (p.exp.log). -/
noncomputable def coverOut : WeightFamily 𝕜 n G' := X.selections.coverOut X.T' X.u'

end StepOn

end SigmaModel

