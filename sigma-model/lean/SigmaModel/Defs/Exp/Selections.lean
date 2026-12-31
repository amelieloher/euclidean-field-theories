module

public import SigmaModel.Defs.Exp.Place
public import SigmaModel.Statements.Bg.Polymer.GasResummation

/-!
# Selections of factors, their logarithm and the signed cover (paper, L1519-L1534, L1678-L1753)

Everything after the Gaussian integral uses a list of labels with supports, orders, marked output
bonds, anchors, and a weight for each finite set of labels. `Selections` holds these data for an
arbitrary list, so the logarithm and the joining of supports are statements about finite sets, and
Section 16 can use them with other bounds.

* A selection is *in the background* if it is connected, admissible and has no marked output bond,
  and *in the cover* if it is connected, admissible and has one.
* `test`: marked output bonds are long, and the long output bonds in the graph of a label are
  marked. For a selection in the background this is the mask `1{X ∩ D_{u'} = ∅}` of its graph.
* `gas V`: the sum of L1483 over all admissible selections whose marks are exactly `D_{u'}(V)`.
* `smoothOut`: minus the terms `W_𝒞` of (e.exp.mayer) without masks, added by anchor, support and
  graph. `lowOut` holds the tuples of total order below six, `highOut` the others. The anchor of a
  tuple is the average of the anchors of its labels.
* `coverOut`: the weights of the new cover (L1714-L1719), added by support and assigned bonds. A
  member is a connected set of disjoint selections of the cover and of corrections `e^{-W} - 1`,
  each of which meets one of the selections.

All sums are finite on a torus, except the sum over tuples, which converges absolutely
(`LogBounds`). On the plane the sums at a given support are of the same kind.
-/

@[expose] public section

open MeasureTheory

namespace SigmaModel

/-- A list of factors with labels `Λ` and supports in `G'`. -/
structure Selections (𝕜 : Type) [RCLike 𝕜] (n : ℕ) (G' Λ : Type) where
  /-- the support of a factor -/
  supp : Λ → Finset G'
  /-- the marked output bonds of a factor -/
  outs : Λ → Finset (EdgeOf G')
  /-- the order (L1528-L1534), six for exceptional factors -/
  order : Λ → ℕ
  /-- the anchor, a probability weight on the support -/
  anchor : Λ → G' → ℝ
  /-- the tests on a selection which do not depend on the spins -/
  valid : Finset Λ → Prop
  /-- the integral `𝔼[∏_λ φ_λ]` without the mask of the graph -/
  weight : Finset Λ → Config G' n → 𝕜

namespace Selections

open Bg.Polymer

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ} {G' Λ : Type} [AddCommGroup G']
  (S : Selections 𝕜 n G' Λ) (T' : Periods G') (u' : ℝ)

/-- The support of a selection. -/
noncomputable def support (C : Finset Λ) : Finset G' := supportUnion S.supp C

open Classical in
/-- The graph of a selection: all internal bonds of the supports (L1471). -/
noncomputable def graph (C : Finset Λ) : Finset (EdgeOf G') :=
  C.biUnion fun l => T'.bondsIn (S.supp l)

open Classical in
/-- The marked output bonds of a selection. -/
noncomputable def outsOf (C : Finset Λ) : Finset (EdgeOf G') := C.biUnion S.outs

/-- The tests of a selection at the output `V`: marked bonds are long, and long bonds in the graph
of a label are marked. -/
def test (V : Config G' n) (C : Finset Λ) : Prop :=
  (∀ f ∈ S.outsOf C, u' < ‖T'.diff V f‖) ∧ ∀ f ∈ S.graph T' C, u' < ‖T'.diff V f‖ → f ∈ S.outsOf C

open Classical in
/-- A connected admissible selection without marked output bonds (L1680). -/
def IsBase (C : Finset Λ) : Prop :=
  connected S.supp C ∧ S.valid C ∧ S.outsOf C = ∅

open Classical in
/-- A connected admissible selection with marked output bonds (L1714). -/
def IsMember (C : Finset Λ) : Prop :=
  connected S.supp C ∧ S.valid C ∧ (S.outsOf C).Nonempty

open Classical in
/-- The sum over admissible selections with output marks `D_{u'}(V)` (L1481-L1485). -/
noncomputable def gas [Fintype Λ] [Fintype G'] (V : Config G' n) : 𝕜 :=
  ∑ C ∈ (Finset.univ : Finset (Finset Λ)).filter fun C =>
    S.valid C ∧ S.test T' u' V C ∧ S.outsOf C = Finset.univ.filter fun f => u' < ‖T'.diff V f‖,
    S.weight C V

/-! ### Tuples and the logarithm -/

/-- The support of an ordered tuple of selections. -/
noncomputable def tupleSupp (c : Tuple (Finset Λ)) : Finset G' :=
  tupleSupport S.support c

open Classical in
/-- The graph of a tuple. -/
noncomputable def tupleGraphOf (c : Tuple (Finset Λ)) : Finset (EdgeOf G') :=
  Finset.univ.biUnion fun i => S.graph T' (c.2 i)

/-- The total order of a tuple (L1534), with multiplicity. -/
def tupleOrder (c : Tuple (Finset Λ)) : ℕ := ∑ i, ∑ l ∈ c.2 i, S.order l

/-- The anchor of a tuple: the average of the anchors of its labels, with multiplicity. -/
noncomputable def tupleAnchor (c : Tuple (Finset Λ)) (o : G') : ℝ :=
  (∑ i, ∑ l ∈ c.2 i, S.anchor l o) / ∑ i, ((c.2 i).card : ℝ)

open Classical in
/-- `W_𝒞` of (e.exp.mayer), without masks. -/
noncomputable def tupleWeight (c : Tuple (Finset Λ)) (V : Config G' n) : 𝕜 :=
  ((factorialWeight c * ursell (tupleGraph S.support c) : ℝ) : 𝕜) *
    ∏ i, S.weight (c.2 i) V

open Classical in
/-- A summand before grouping the background logarithm by anchor, support and graph (L1680–L1684).
The sign of the logarithm is applied after the sum. -/
noncomputable def smoothSummand (sel : Tuple (Finset Λ) → Prop)
    (o : G') (P : Finset G') (E : Finset (EdgeOf G')) (c : Tuple (Finset Λ))
    (V : Config G' n) : 𝕜 :=
  if (∀ i, S.IsBase (c.2 i)) ∧ sel c ∧ S.tupleSupp c = P ∧ S.tupleGraphOf T' c = E
    then (S.tupleAnchor c o : 𝕜) * S.tupleWeight c V else 0

open Classical in
/-- Minus the terms `W_𝒞` of the background tuples with property `sel`, by anchor, support and
graph, on the extension to output chords below 4u'`, and zero outside. -/
noncomputable def smoothPart (sel : Tuple (Finset Λ) → Prop) : TermFamily 𝕜 n G' := fun o P E V =>
  if ∀ f ∈ E, ‖T'.diff V f‖ < 4 * u' then
    -∑' c, S.smoothSummand T' sel o P E c V
  else 0

/-- The smooth errors of the output, before normalisation. -/
noncomputable def smoothOut : TermFamily 𝕜 n G' := S.smoothPart T' u' fun _ => True

/-- The part of total order two and four. -/
noncomputable def lowOut : TermFamily 𝕜 n G' := S.smoothPart T' u' fun c => S.tupleOrder c < 6

/-- The part with an exceptional factor or of total order at least six (L1692). -/
noncomputable def highOut : TermFamily 𝕜 n G' := S.smoothPart T' u' fun c => 6 ≤ S.tupleOrder c

/-! ### The signed cover -/

/-- The key of a correction: support and graph of the tuples which are added. -/
abbrev CorrKey (G' : Type) : Type := Finset G' × Finset (EdgeOf G')

open Classical in
/-- `exp(-∑ W_𝒞) - 1` for all background tuples with the support and graph `l` (L1716), with their
mask.
-/
noncomputable def corr (l : CorrKey G') (V : Config G' n) : 𝕜 :=
  NormedSpace.exp (if T'.Short u' l.2 V then ∑ o ∈ l.1, S.smoothOut T' u' o l.1 l.2 V else 0) - 1

open Classical in
/-- The weight of a selection of the cover, with its tests. -/
noncomputable def member (C : Finset Λ) (V : Config G' n) : 𝕜 :=
  if S.test T' u' V C then S.weight C V else 0

/-- The support of a correction or of a selection. -/
noncomputable def joinSupp : CorrKey G' ⊕ Finset Λ → Finset G' := Sum.elim Prod.fst S.support

open Classical in
/-- A member of the new cover: connected, with disjoint selections of the cover, and with
corrections each of which meets one of them (L1719). -/
def IsJoined (D : Finset (CorrKey G' ⊕ Finset Λ)) : Prop :=
  connected S.joinSupp D ∧ pairwiseDisjoint S.support D.toRight ∧
    (∀ C ∈ D.toRight, S.IsMember C) ∧ ∀ l ∈ D.toLeft, ∃ C ∈ D.toRight, ¬ Disjoint l.1 (S.support C)

open Classical in
/-- A summand before grouping the signed cover by support and assigned bonds (L1714–L1719). -/
noncomputable def coverSummand (P : Finset G') (J : Finset (EdgeOf G'))
    (D : Finset (CorrKey G' ⊕ Finset Λ)) (V : Config G' n) : 𝕜 :=
  if S.IsJoined D ∧ supportUnion S.joinSupp D = P ∧ D.toRight.biUnion S.outsOf = J then
    ∏ x ∈ D, Sum.elim (fun l => S.corr T' u' l V) (fun C => S.member T' u' C V) x else 0

/-- The signed weights of the new cover (L1719), by support and assigned bonds. -/
noncomputable def coverOut : WeightFamily 𝕜 n G' :=
  fun P J V => ∑' D, S.coverSummand T' u' P J D V

open Classical in
/-- The summand for a joined cover with corrections `exp(D l) - 1` (L1743–L1748). -/
noncomputable def _root_.SigmaModel.joinCoverSummand {I : Type} (K : WeightFamily 𝕜 n G')
    (supp : I → Finset G') (D : I → Config G' n → 𝕜) (P : Finset G') (J : Finset (EdgeOf G'))
    (E : Finset (I ⊕ CorrKey G')) (V : Config G' n) : 𝕜 :=
  if connected (Sum.elim supp Prod.fst) E ∧ pairwiseDisjoint Prod.fst E.toRight ∧
      (∀ l ∈ E.toLeft, ∃ α ∈ E.toRight, ¬ Disjoint (supp l) α.1) ∧
      (∀ α ∈ E.toRight, α.2.Nonempty) ∧ supportUnion (Sum.elim supp Prod.fst) E = P ∧
      E.toRight.biUnion Prod.snd = J then
    ∏ x ∈ E, Sum.elim (fun l => NormedSpace.exp (D l V) - 1) (fun α => K α.1 α.2 V) x else 0

/-- The changed cover `Ξ exp(∑ D)` (L1743–L1748), by support and assigned bonds. -/
noncomputable def _root_.SigmaModel.joinCover {I : Type} (K : WeightFamily 𝕜 n G')
    (supp : I → Finset G') (D : I → Config G' n → 𝕜) : WeightFamily 𝕜 n G' :=
  fun P J V => ∑' E, joinCoverSummand K supp D P J E V

/-! ### What the logarithm needs -/

open Classical in
/-- The properties of the list which do not contain bounds: supports, anchors, and the separation of
the tests and of the integrals over components (p.exp.product, L1485). The integral separates at
every output which passes the tests. -/
structure IsLocal : Prop where
  /-- supports are not empty -/
  supp_nonempty : ∀ l, (S.supp l).Nonempty
  /-- every site of a support is the end of an internal bond -/
  sites : ∀ l, T'.sites (T'.bondsIn (S.supp l)) = S.supp l
  /-- marked output bonds are bonds of the support -/
  outs_sub : ∀ l, S.outs l ⊆ T'.bondsIn (S.supp l)
  /-- anchors lie in the support -/
  anchor_mem : ∀ l o, S.anchor l o ≠ 0 → o ∈ S.supp l
  /-- anchors are probability weights -/
  anchor_nonneg : ∀ l o, 0 ≤ S.anchor l o
  /-- see `anchor_nonneg` -/
  anchor_sum : ∀ l, ∑ o ∈ S.supp l, S.anchor l o = 1
  /-- the tests separate -/
  valid_iff : ∀ D, S.valid D ↔ ∀ C ∈ components S.supp D, S.valid C
  /-- the integrals separate -/
  weight_prod : ∀ (V : Config G' n) (D : Finset Λ), S.valid D → S.test T' u' V D →
    S.weight D V = ∏ C ∈ components S.supp D, S.weight C V
  /-- the weights use the output spins in the support only -/
  isLocal : ∀ C, S.valid C → DependsOn (S.weight C) (S.support C : Set G')
  /-- they are measurable -/
  measurable : ∀ C, Measurable (S.weight C)
  /-- they are invariant under simultaneous rotations -/
  invariant : ∀ C (h : Amb n ≃ₗᵢ[ℝ] Amb n) V, S.weight C (rotConfig h V) = S.weight C V

/-- The bounds of l.exp.weights (L1547-L1554), with factors `a`, exponents of the loads in units of
`M'`, and one polynomial `Q (X + ∑ h)^m` for each selection. Values only for selections with output
marks; `r` derivatives, on output chords below `4u'`, for the others. -/
structure HasBounds (r M' : ℕ) (Q X : ℝ) (m : ℕ) (a : Λ → ℝ) : Prop where
  /-- the bounds are not negative -/
  nonneg : ∀ l, 0 ≤ a l
  /-- the supports of the factors which occur are connected -/
  conn : ∀ l, a l ≠ 0 → T'.Connected (S.supp l)
  /-- smoothness on the extension -/
  smooth : ∀ C, S.IsBase C → ∀ V : Config G' n, (∀ f ∈ S.graph T' C, ‖T'.diff V f‖ < 4 * u') →
    ∀ (k : ℕ) (A : Fin k → G' → Skew n), ContDiffAt ℝ r (fun z => S.weight C (rotateSpins A z V)) 0
  /-- derivatives in directions anchored in the support -/
  jet : ∀ C, S.IsBase C → ∀ o ∈ S.support C, T'.JetLe r u' o (S.graph T' C) (S.weight C)
    (Q * (X + ∑ l ∈ C, (T'.load M' (S.supp l) : ℝ)) ^ m * ∏ l ∈ C, a l)
  /-- values for selections with output marks -/
  value : ∀ C, S.IsMember C → ∀ V, S.test T' u' V C →
    ‖S.weight C V‖ ≤ Q * (X + ∑ l ∈ C, (T'.load M' (S.supp l) : ℝ)) ^ m * ∏ l ∈ C, a l

end Selections

open Classical in
/-- The weighted site norm (e.exp.site): the sums over the labels whose support contains a site,
with weights `e^{s h}`, are at most `N`. -/
def SiteLe {G' Λ : Type} [AddCommGroup G'] (T' : Periods G') (M' : ℕ) (s : ℝ) (supp : Λ → Finset G')
    (a : Λ → ℝ) (N : ℝ) : Prop :=
  ∀ (y : G') (Y : Finset Λ), (∀ l ∈ Y, y ∈ supp l) →
    ∑ l ∈ Y, Real.exp (s * T'.load M' (supp l)) * a l ≤ N

end SigmaModel


