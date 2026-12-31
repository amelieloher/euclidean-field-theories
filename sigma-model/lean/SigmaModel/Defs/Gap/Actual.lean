module

public import SigmaModel.Defs.Gap.Vertex
public import SigmaModel.Defs.Cal.Setup
public import SigmaModel.Defs.Stiff.Export

/-! # Actual and reference vertex law, P2:L5776–5778, L5819–5834. -/

@[expose] public section

open MeasureTheory

namespace SigmaModel.Gap

/-- The generic prescribed law uses exactly Cal's base and terminal energy. -/
noncomputable def actualVertexLaw {R K n : ℕ} [NeZero (R/K)] (hn : 0 < n)
    (S : Cal.Samplers n) (W : Config (Site R R) n → ℝ)
    (a₂ : ℝ) (cut : Compact.PassProfile 1 2)
    (hm : Measurable (Cal.energy (K := K) S W a₂ cut)) : VertexLaw (Cal.Vertex n) := by
  letI := isProbabilityMeasure_sphUnif hn
  exact {
    w := R/K
    w_pos := inferInstance
    base := (sphUnif n).prod (Measure.pi fun _ : Fin 3 => (volume : Measure unitInterval))
    base_prob := inferInstance
    energy := Cal.energy S W a₂ cut
    measurable_energy := hm
  }

/-- Read a square in cyclic order, using the same local labels on different periods. -/
def squareRead {w h : ℕ} {X : Type*} (o : Site w w) (q : Site w w → X) :
    Fin h × Fin h → X :=
  fun i => q (o + ((i.1.val : ZMod w), (i.2.val : ZMod w)))

open Compact Stiff

noncomputable def terminalW {s : Schedule} {hs : s.Valid} (D : Chain s hs)
    (t : Tests) (ref : Bool) :
    Config (Site (s.sideAt ref s.J) (s.sideAt ref s.J)) s.n → ℝ :=
  letI : NeZero (s.sideAt ref s.J) := s.levelNeZero hs ref (Fin.last s.J)
  Cal.terminalEnergy t (D.b s.J) ((D.laws ref).U (Fin.last s.J))
    (D.laws ref).Zterminal

/-- The actual chain law in the notation of the finite-product statements. -/
noncomputable def terminalVertex {s : Schedule} {hs : s.Valid} (D : Chain s hs)
    (t : Tests) (ref : Bool) (S : Cal.Samplers s.n) (a₂ : ℝ) (cut : PassProfile 1 2)
    [NeZero (s.sideAt ref s.J/t.mesh)]
    (hm : Measurable (Cal.energy (K := t.mesh) S (terminalW D t ref) a₂ cut)) :
    VertexLaw (Cal.Vertex s.n) :=
  actualVertexLaw (by have := hs.1; omega) S (terminalW D t ref) a₂ cut hm

/-- The scale margin used in sampling, increment matching and the final path.
P2:L1465–1469, L4606. -/
def TerminalMargin (s : Schedule) (hs : s.Valid) (t : Tests) (a₃ : ℝ) (s₀ : ℕ) : Prop :=
  2 ≤ t.mesh ∧
  ∀ ref : Bool, letI : NeZero (s.sideAt ref s.J) := s.levelNeZero hs ref (Fin.last s.J)
    2000*(10*t.mesh+s₀+1) < s.sideAt ref s.J ∧
    ∀ q : Config (Site (s.sideAt ref s.J) (s.sideAt ref s.J)) s.n,
      (∀ e : Bond (s.sideAt ref s.J), chord q e ≤ a₃/t.mesh) →
      q ∈ chart t.τ ∧ Ecut t.rate q < t.T/2

/-- The Cal experiment and its final vertex law, with the same mesh as the schedule. -/
noncomputable def referenceVertex {s : Schedule} {hs : s.Valid} {D : Chain s hs}
    {ref : Bool} (E : Cal.Reference D ref) (r : Cal.Rules)
    [NeZero (s.sideAt ref (Fin.last s.J)/s.mesh)]
    (hm : Measurable (Cal.energy (K := s.mesh) E.samplers
      (E.W r.t (Fin.last s.J)) r.a₂ r.cut)) : VertexLaw (Cal.Vertex s.n) :=
  actualVertexLaw (by have := hs.1; omega) E.samplers (E.W r.t (Fin.last s.J)) r.a₂ r.cut hm

end SigmaModel.Gap
