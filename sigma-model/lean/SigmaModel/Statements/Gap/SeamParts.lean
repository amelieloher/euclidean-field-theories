module

public import SigmaModel.Statements.Gap.Actual

/-!
# l.gap.average, comparison of the two grids, in parts, P2:L5817–5831
The increment of the energy difference decays with the distance from the edges of the square and
from the cut of the actual period. The reference grid has no irregular interval, so its cut does
not count.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace SigmaModel

open Gap Stiff Compact

/-- Distance from place i of the square at o to its edges and to the cut 0, w. P2:L5820. -/
def Gap.seamDepth {w h : ℕ} (o : Site w w) (i : Fin h × Fin h) : ℕ :=
  let x := o + ((i.1.val : ZMod w), (i.2.val : ZMod w))
  min (min (min i.1.val (h-1-i.1.val)) (min i.2.val (h-1-i.2.val)))
    (min (min x.1.val (w-1-x.1.val)) (min x.2.val (w-1-x.2.val)))

/-- Two finite laws on different periods: the ratio of the conditional densities of a square is
controlled by the matched increments. P2:L5826–5831. -/
def GapSquareOscillation.Stmt : Prop :=
  ∀ (X : Type) [MeasurableSpace X] (v v' : VertexLaw X), v.base = v'.base →
    ∀ C c : ℝ, v.increments C c → v'.increments C c →
    ∀ (o : Site v.w v.w) (o' : Site v'.w v'.w) (h : ℕ), 1 ≤ h → h ≤ v.w → h ≤ v'.w →
    ∀ e : Fin h × Fin h → ℝ,
      (∀ (i : Fin h × Fin h) (z : v.Array) (z' : v'.Array) (u : X),
        squareRead (h := h) o z = squareRead (h := h) o' z' →
        |(v.energy (Function.update z (o + ((i.1.val : ZMod v.w), (i.2.val : ZMod v.w))) u) -
            v.energy z) -
          (v'.energy (Function.update z' (o' + ((i.1.val : ZMod v'.w), (i.2.val : ZMod v'.w))) u) -
            v'.energy z')| ≤ e i) →
      ∀ (z : v.Array) (z' : v'.Array),
        squareRead (h := h) o z = squareRead (h := h) o' z' →
        |Real.log (v.conditionalDensity (square o h) (Finset.univ \ square o h) z /
          v'.conditionalDensity (square o' h) (Finset.univ \ square o' h) z')| ≤ ∑ i, e i

/-- At most O(h) places lie at each depth. P2:L5825–5828. -/
def GapSeamCount.Stmt : Prop :=
  ∀ c : ℝ, 0 < c → ∃ C : ℝ, 0 < C ∧ ∀ w : ℕ, 3 ≤ w → ∀ [NeZero w],
    ∀ (o : Site w w) (h : ℕ), h ≤ w →
      ∑ i : Fin h × Fin h, Real.exp (-c*seamDepth o i) ≤ C*h

/-- Matched increments of the terminal spin energy, P2:L5822–5824. The energy is the regular one
with the penalty and the logarithm of the history sum, on fields which pass all terminal tests. -/
def GapSeamSpin.Stmt : Prop :=
  ∀ r : Cal.Rules, r.Valid →
  ∃ H₀ : ℝ, 1 ≤ H₀ ∧ ∀ H ≥ H₀,
    ∃ (C c β₀ : ℝ) (l₀ : ℕ), 0 < C ∧ 0 < c ∧ H ≤ β₀ ∧
    ∀ (s : Schedule) (hs : s.Valid) (D : Chain s hs), s.H = H → β₀ ≤ s.β →
      ∀ (E : Cal.Reference D false) (E' : Cal.Reference D true),
        E.Valid r → E'.Valid r → D.TerminalMatched r.t r.Cmove r.Pmove r.s₀ →
      letI := s.levelNeZero hs false (Fin.last s.J)
      letI := s.levelNeZero hs true (Fin.last s.J)
      ∀ (A : Finset (s.LevelSite false (Fin.last s.J)))
        (A' : Finset (s.LevelSite true (Fin.last s.J))) (l : ℕ), A.Nonempty → l₀ ≤ l →
      ∀ m : Compact.Match A A' l, m.sameGrid = false → Chain.terminalAligned s.mesh m →
      ∀ (q₀ q₁ : Config (s.LevelSite false (Fin.last s.J)) s.n)
        (v₀ v₁ : Config (s.LevelSite true (Fin.last s.J)) s.n),
        Cal.outputAdmissible (K := s.mesh) r.a₂ q₀ → Cal.outputAdmissible (K := s.mesh) r.a₂ q₁ →
        Cal.outputAdmissible (K := s.mesh) r.a₂ v₀ → Cal.outputAdmissible (K := s.mesh) r.a₂ v₁ →
        (∀ x ∉ A, q₀ x = q₁ x) → (∀ x ∉ A', v₀ x = v₁ x) → m.agree q₀ v₀ → m.agree q₁ v₁ →
        |(E.W r.t (Fin.last s.J) q₁ - E.W r.t (Fin.last s.J) q₀) -
          (E'.W r.t (Fin.last s.J) v₁ - E'.W r.t (Fin.last s.J) v₀)| ≤
            C*A.card*Real.exp (-c*l)

/-- Matched increments of the vertex energies, P2:L5819–5825. At bounded depth use
CalSamplingIncrements, at large depth GapSeamSpin after a translation of the reference by whole
terminal intervals. -/
def GapSeamIncrement.Stmt : Prop :=
  ∀ r : Cal.Rules, r.Valid →
  ∃ H₀ : ℝ, 1 ≤ H₀ ∧ ∀ H ≥ H₀,
    ∃ C c β₀ : ℝ, 0 < C ∧ 0 < c ∧ H ≤ β₀ ∧
    ∀ (s : Schedule) (hs : s.Valid) (D : Chain s hs), s.H = H → β₀ ≤ s.β →
      ∀ (E : Cal.Reference D false) (E' : Cal.Reference D true),
        E.Valid r → E'.Valid r → E.samplers = E'.samplers →
          D.TerminalMatched r.t r.Cmove r.Pmove r.s₀ →
      ∀ [NeZero (s.sideAt false (Fin.last s.J)/s.mesh)]
        [NeZero (s.sideAt true (Fin.last s.J)/s.mesh)],
      ∀ (hm : Measurable (Cal.energy (K := s.mesh) E.samplers
          (E.W r.t (Fin.last s.J)) r.a₂ r.cut))
        (hm' : Measurable (Cal.energy (K := s.mesh) E'.samplers
          (E'.W r.t (Fin.last s.J)) r.a₂ r.cut)),
      let v := referenceVertex E r hm
      let v' := referenceVertex E' r hm'
      3 ≤ v.w ∧ v.increments C c ∧ v'.increments C c ∧
      ∀ (o : Site v.w v.w) (o' : Site v'.w v'.w) (h : ℕ), 1 ≤ h → 2*h ≤ v.w →
        2*h ≤ v'.w → ∀ (i : Fin h × Fin h) (z : v.Array) (z' : v'.Array) (u : Cal.Vertex s.n),
        squareRead (h := h) o z = squareRead (h := h) o' z' →
        |(v.energy (Function.update z (o + ((i.1.val : ZMod v.w), (i.2.val : ZMod v.w))) u) -
            v.energy z) -
          (v'.energy (Function.update z' (o' + ((i.1.val : ZMod v'.w), (i.2.val : ZMod v'.w))) u) -
            v'.energy z')| ≤ C*Real.exp (-c*seamDepth o i)

/-- The comparison of the two square densities. -/
theorem assembleGapSeam (inc : GapSeamIncrement.Stmt) (osc : GapSquareOscillation.Stmt)
    (count : GapSeamCount.Stmt) : GapSeam.Stmt := by
  intro r hr
  obtain ⟨H₀,hH₀,inc⟩ := inc r hr
  refine ⟨H₀,hH₀,fun H hH => ?_⟩
  obtain ⟨C,c,β₀,hC,hc,hβ,inc⟩ := inc H hH
  obtain ⟨C₁,hC₁,count⟩ := count c hc
  refine ⟨C*C₁,β₀,by positivity,hβ,?_⟩
  intro s hs D hsH hsβ E E' hE hE' hS hmat _ _ hm hm' v v' o o' h h1 h2 h3 z z' hz
  obtain ⟨hw,i1,i2,inc⟩ := inc s hs D hsH hsβ E E' hE hE' hS hmat hm hm'
  refine (osc (Cal.Vertex s.n) v v' rfl C c i1 i2 o o' h h1 (by omega) (by omega)
    (fun i => C*Real.exp (-c*seamDepth o i))
    (fun i z z' u hz => inc o o' h h1 h2 h3 i z z' u hz) z z' hz).trans ?_
  rw [← Finset.mul_sum]
  refine (mul_le_mul_of_nonneg_left (count v.w hw o h (by omega)) hC.le).trans (le_of_eq ?_)
  ring

end SigmaModel
