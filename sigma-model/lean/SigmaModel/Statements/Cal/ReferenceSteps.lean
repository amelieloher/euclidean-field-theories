module

public import SigmaModel.Statements.Cal.Reference

/-!
# The reference experiment in two pieces, P2:L4546–4552,L4573–4582,L4604,L4654
First the appended observation and the vertex draws of every level, then the reverse kernels,
their disintegration and the joint law of the run. The two pieces fill disjoint fields of
`Cal.Reference`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace SigmaModel

open Compact Stiff Cal

/-- The appended reverse kernels are the history kernels of the appended rules on the closed
output support. This is the third clause of `Reference.ReverseEquations`. P2:L4654. -/
def Cal.Reference.AppendFormula {s : Schedule} {hs : s.Valid} {D : Chain s hs} {ref : Bool}
    (E : Reference D ref) (a₂ : ℝ) (cut : PassProfile 1 2) : Prop :=
  ∀ i, letI := s.levelNeZero hs ref i
    letI := (E.appended i).order
    ∀ V, V ∈ outputSupport s ref i a₂ cut →
    E.appendReverse i V = ((E.appended i).data.weights ∅).reverse (Hist.spinState V)

/-- Appended observation and vertex draws at every level. Only the fields `samplers`,
`appended`, `appendReverse`, `observe`, `vertexBack` and `vertexSite` of `E` are read.
P2:L4573–4582, L4604. -/
def CalReferenceDraws.Stmt : Prop :=
  ∀ r : Rules, r.Valid →
    ∃ H₀ : ℝ, 1 ≤ H₀ ∧
    ∀ (s : Schedule) (hs : s.Valid) (D : Chain s hs), H₀ ≤ s.H → r.ChainInput D →
    ∀ ref : Bool, ∀ A : Appendix s ref, r.AppendInput D A →
    ∀ (S : Samplers s.n) (cK : ℝ), 0 < cK → S.PiecesValid s.mesh r.a₂ r.cut cK →
    ∃ E : Reference D ref, E.samplers = S ∧ E.appended = A ∧
      (∀ i, IsMarkovKernel (E.appendReverse i) ∧ IsMarkovKernel (E.observe i) ∧
        IsMarkovKernel (E.vertexBack i) ∧ ∀ y, IsMarkovKernel (E.vertexSite i y)) ∧
      E.AppendFormula r.a₂ r.cut ∧ E.DrawEquations r ∧ E.VertexEquations r ∧
      ∀ i V, V ∈ outputSupport s ref i r.a₂ r.cut →
        E.appendReverse i V (levelSupport D r.t ref i)ᶜ = 0

/-- Reverse kernels of the chain, conditional runs and the joint law, for any appended and
vertex draws. P2:L4546–4552, L4654. -/
def CalReferenceSpine.Stmt : Prop :=
  ∀ r : Rules, r.Valid →
    ∃ H₀ : ℝ, 1 ≤ H₀ ∧
    ∀ (s : Schedule) (hs : s.Valid) (D : Chain s hs), H₀ ≤ s.H → r.ChainInput D →
    ∀ ref : Bool, ∀ E₀ : Reference D ref, r.AppendInput D E₀.appended →
      (∀ i, IsMarkovKernel (E₀.appendReverse i)) → (∀ i, IsMarkovKernel (E₀.observe i)) →
      E₀.AppendFormula r.a₂ r.cut →
    ∃ (P : Measure (Run s ref)) (reverse : ReverseKernels s hs ref)
      (givenV : ∀ i : Fin (s.J+1), Kernel (Level s ref i) (Run s ref))
      (jointDraws : Kernel (Core s ref) (Draws s ref)),
      let E : Reference D ref :=
        { E₀ with P := P, reverse := reverse, givenV := givenV, jointDraws := jointDraws }
      IsProbabilityMeasure P ∧ IsMarkovKernel reverse.initial ∧
      IsMarkovKernel reverse.terminal ∧ (∀ i, IsMarkovKernel (reverse.steps i)) ∧
      (∀ i, IsMarkovKernel (givenV i)) ∧ IsMarkovKernel jointDraws ∧
      E.ReverseEquations r.φ r.t r.a₂ r.cut ∧ E.LawEquations r.t ∧
      ∀ i, (P.map (Run.v i)) (levelSupport D r.t ref i)ᶜ = 0

theorem calReferenceLaw_of (draws : CalReferenceDraws.Stmt) (spine : CalReferenceSpine.Stmt) :
    CalReferenceLaw.Stmt := by
  intro r hr
  obtain ⟨H₁, hH₁, draws⟩ := draws r hr
  obtain ⟨H₂, _, spine⟩ := spine r hr
  refine ⟨max H₁ H₂, hH₁.trans (le_max_left _ _), ?_⟩
  intro s hs D hH hD ref A hA S cK hcK hS
  obtain ⟨E₀, hS₀, hA₀, hM, hform, hdraw, hvert, hsupp⟩ :=
    draws s hs D ((le_max_left _ _).trans hH) hD ref A hA S cK hcK hS
  obtain ⟨P, rev, gV, jd, hP, h1, h2, h3, h4, h5, hrev, hlaw, hv⟩ :=
    spine s hs D ((le_max_right _ _).trans hH) hD ref E₀ (by rw [hA₀]; exact hA)
      (fun i => (hM i).1) (fun i => (hM i).2.1) hform
  refine ⟨{ E₀ with P := P, reverse := rev, givenV := gV, jointDraws := jd }, hS₀, hA₀, hD,
    ?_, ⟨cK, hcK, ?_⟩, ?_, hrev, hlaw, hdraw, hvert, hv, hsupp⟩
  · change r.AppendInput D E₀.appended
    rw [hA₀]; exact hA
  · change E₀.samplers.PiecesValid s.mesh r.a₂ r.cut cK
    rw [hS₀]; exact hS
  · exact ⟨hP, h1, h2, h3, fun i => (hM i).1, fun i => (hM i).2.1, h4,
      fun i => (hM i).2.2.1, fun i => (hM i).2.2.2, h5⟩

end SigmaModel
