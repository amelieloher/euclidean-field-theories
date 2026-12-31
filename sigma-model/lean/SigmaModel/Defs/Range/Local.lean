module

public import SigmaModel.Defs.Point.Range
public import SigmaModel.Defs.Range.Heat

/-!
# p.range.local: smooth local one-forms and the closed graph of `δ` and `d` (P2:L6492–L6499)

A smooth one-form in the spins of a finite set `J` of sites is `FormCalc.Smooth ℂ J n 1`, the
restriction to the spheres of a smooth ambient form. `rangeOneForm a` and `rangeTwoForm a` are `a`
and its exterior derivative `da` as fields on all configurations, zero at the labels off `J`. The
two-form keeps all ordered pairs of labels and of coordinates, so the square of the norm of `da` in
the paper (P1:L230, full contraction with the factor `1/2!`) is half the square of the norm of the
class in `TwoFormL2`.

`rangeFormGraph μ I J` is the closure, in the joint graph norm of `δ` and `d`, of the triples
`(a, da, δa)` for smooth one-forms `a` in the spins of `J` with labels in `I`. The divergence `δ` is
the adjoint of the closed gradient `gradGraph μ` on all functions, as in P1:L216–L226.
-/

@[expose] public section

open MeasureTheory

namespace SigmaModel

noncomputable section

variable {ι : Type*} {n : ℕ}

/-- Square integrable two-forms: fields of `n × n` arrays on ordered pairs of sites. All ordered
pairs are kept, so the norm of a two-form of the paper is `1/√2` times the norm here (P1:L230);
this is the factor in `Statements/Range/Local.lean`. -/
abbrev TwoFormL2 [MeasurableSpace ι] (μ : Measure (Config ι n)) : Type _ :=
  Lp (EuclideanSpace ℂ (Fin n × Fin n)) 2 (μ.prod (Measure.count : Measure (ι × ι)))

open Classical in
/-- A smooth one-form in the spins of `J`, as a field on all configurations and sites. -/
def rangeOneForm {J : Finset ι} (a : FormCalc.Smooth ℂ J n 1) (z : Config ι n × ι) :
    EuclideanSpace ℂ (Fin n) :=
  WithLp.toLp 2 fun i => if h : z.2 ∈ J then a.val (J.restrict z.1) fun _ => (⟨z.2, h⟩, i) else 0

open Classical in
/-- Its exterior derivative with unit speeds, as a field on all configurations and pairs of sites. -/
def rangeTwoForm {J : Finset ι} (a : FormCalc.Smooth ℂ J n 1) (z : Config ι n × ι × ι) :
    EuclideanSpace ℂ (Fin n × Fin n) :=
  WithLp.toLp 2 fun i => if h : z.2.1 ∈ J ∧ z.2.2 ∈ J then
    a.ext (fun _ => 1) (J.restrict z.1) ![(⟨z.2.1, h.1⟩, i.1), (⟨z.2.2, h.2⟩, i.2)] else 0

variable [MeasurableSpace ι]

/-- `(V, T, h) = (a, da, δa)` for a smooth one-form `a` in the spins of `J` with labels in `I`. -/
def IsSmoothRangeForm (μ : Measure (Config ι n)) (I J : Finset ι)
    (p : FormL2 μ × TwoFormL2 μ × FunL2 μ) : Prop :=
  ∃ a : FormCalc.Smooth ℂ J n 1, (∀ q (x : J) (i : Fin n), (x : ι) ∉ I → a.val q (fun _ => (x, i)) = 0) ∧
    p.1 =ᵐ[μ.prod Measure.count] rangeOneForm a ∧
    p.2.1 =ᵐ[μ.prod Measure.count] rangeTwoForm a ∧
    Bg.GraphAdjoint (gradGraph μ) p.1 p.2.2

/-- Limits of such triples in the joint graph norm of `δ` and `d`. -/
def rangeFormGraph (μ : Measure (Config ι n)) (I J : Finset ι) :
    Set (FormL2 μ × TwoFormL2 μ × FunL2 μ) :=
  closure {p | IsSmoothRangeForm μ I J p}

end

end SigmaModel
