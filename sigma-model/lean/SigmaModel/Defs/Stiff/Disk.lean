module

public import SigmaModel.Defs.Stiff.Comparison
public import Mathlib.Combinatorics.SimpleGraph.Metric

/-!
# x.clk.glued-graph, P2:L2762–2784
Four endpoint tags. The two endpoints in each system share the whole grid;
the two systems share their common inner matching patch. Every fine bond
remains an edge after taking the quotient.
-/

@[expose] public section

open MeasureTheory SigmaModel.Compact

namespace SigmaModel.Stiff

noncomputable section

abbrev Endpoint (g g' : Grid) := (Bool × g.X) ⊕ (Bool × g'.X)

variable {g g' : Grid} {A : Finset g.Y} {A' : Finset g'.Y} {s : ℕ}
    {m : Match A A' s} (P : RulePatchMap g.index id g'.index id m)

def glueRel (a b : Endpoint g g') : Prop :=
  (∃ x : g.X, a = Sum.inl (false,x) ∧ b = Sum.inl (true,x)) ∨
  (∃ x : g'.X, a = Sum.inr (false,x) ∧ b = Sum.inr (true,x)) ∨
  (∃ (t : Bool) (x : {x : g.X // g.index x ∈ neighbourhood A s}),
    g.index x.val ∈ neighbourhood A (3*s/4) ∧
    a = Sum.inl (t,x.val) ∧ b = Sum.inr (t,(P.fine x).val))

def Glued := Quotient (Relation.EqvGen.setoid (glueRel P))

def glue (x : Endpoint g g') : Glued P := Quotient.mk _ x

def fineAdj : Endpoint g g' → Endpoint g g' → Prop
  | .inl (a,x), .inl (b,y) => a = b ∧ siteDist x y = 1
  | .inr (a,x), .inr (b,y) => a = b ∧ siteDist x y = 1
  | _, _ => False

def gluedGraph : SimpleGraph (Glued P) where
  Adj a b := a ≠ b ∧ ∃ u v : Endpoint g g',
    glue P u = a ∧ glue P v = b ∧ (fineAdj u v ∨ fineAdj v u)
  symm := ⟨by
    rintro a b ⟨h,u,v,hu,hv,he⟩
    exact ⟨h.symm,v,u,hv,hu,he.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

def diskRadius (σ : ℝ) : ℝ := Real.sqrt (1-(1-2*σ^2)^2)

def diskDomain {ι : Type} {d : ℕ} (σ : ℝ) : Set (EuclidCoords ι d) :=
  {z | ∀ x, ‖euclidSite z x‖ < diskRadius σ}

def diskBase {ι : Type} [Fintype ι] [DecidableEq ι] {d : ℕ}
    (D : ConditionalData g d) (V : Config g.Y (d+1)) (E : Frame d g.X)
    (emb : g.X ↪ ι) (z : EuclidCoords ι d) : ℝ := by
  classical
  exact let q := fun x => spinAt (D.centres V x : Amb (d+1)) (E x) (euclidSite z (emb x))
    normalizedExtension (fun q' =>
    D.incoming.U q' + g.Wzero D.φ q' V - Real.log (D.Z (q',V))/D.b) q +
    (∑ x, Real.log (1-‖euclidSite z (emb x)‖^2))/(2*D.b) +
    (∑ x : ι, if x ∈ Set.range emb then 0 else ‖euclidSite z x‖^2/2)

/-- The smooth extension of the endpoint less the singular site terms,
in a frame at its centre (P2:L2789–2796). -/
def centreExtension {d : ℕ} (D : ConditionalData g d) (V : Config g.Y (d+1))
    (E : Frame d g.X) (z : EuclidCoords g.X d) : ℝ :=
  let u := fun x => cutCoord D.trunc D.tests.τ (euclidSite z x)
  let q := fun x => spinAt (D.centres V x : Amb (d+1)) (E x) (u x)
  normalizedExtension (fun q' =>
    D.incoming.U q' + g.Wzero D.φ q' V - Real.log (D.Z (q',V))/D.b) q +
    D.quad E (euclidSite z) - D.quad E u +
    (∑ x, Real.log (1-‖u x‖^2))/(2*D.b)

def diskSite {d : ℕ} (t : Tests) (b : ℝ) (z : Amb d) : ℝ :=
  let s := 1-Real.sqrt (1-‖z‖^2)
  t.ζ*t.B (t.kpen*t.δ) (Real.sqrt (2*s)) + t.wall s/b

def diskMix {ι : Type} [Fintype ι] [DecidableEq ι] {d : ℕ}
    (G : Bool → Bool → EuclidCoords ι d → ℝ) (u v : ℝ) : EuclidCoords ι d → ℝ :=
  fun z => (1-u)*(1-v)*G false false z + u*(1-v)*G true false z +
    (1-u)*v*G false true z + u*v*G true true z

def diskPartition {ι : Type} [Fintype ι] {d : ℕ}
    (σ b : ℝ) (G : EuclidCoords ι d → ℝ) : ℝ :=
  ∫ z in diskDomain σ, Real.exp (-b*G z)

def diskLaw {ι : Type} [Fintype ι] {d : ℕ}
    (σ b : ℝ) (G : EuclidCoords ι d → ℝ) : Measure (EuclidCoords ι d) :=
  ENNReal.ofReal (diskPartition σ b G)⁻¹ •
    (volume.restrict (diskDomain σ)).withDensity (fun z => ENNReal.ofReal (Real.exp (-b*G z)))

end
end SigmaModel.Stiff
