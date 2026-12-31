module

public import SigmaModel.Defs.Cal.Setup
public import SigmaModel.Statements.Hist.Kernels
public import SigmaModel.Statements.Prob.Disintegration

/-!
# Homogeneous experiment, d.tilt.sampling and l.cal.sampling
P2:L4546–4612,L4654,L4712–4721. Finite products of the marked history
kernels and the sampling posterior identify the unmarked spin/vertex law.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal

namespace SigmaModel

open Compact Stiff Cal

/-- The pointwise reference experiment, with appended terminal tests at every
level. The two grids can use the same ordered-shape sampler.
P2:L4573–4582,L4604,L4654. -/
def CalReferenceLaw.Stmt : Prop :=
  ∀ r : Rules, r.Valid →
    ∃ H₀ : ℝ, 1 ≤ H₀ ∧
    ∀ (s : Schedule) (hs : s.Valid) (D : Chain s hs), H₀ ≤ s.H → r.ChainInput D →
    ∀ ref : Bool, ∀ A : Appendix s ref, r.AppendInput D A →
    ∀ (S : Samplers s.n) (cK : ℝ), 0 < cK → S.PiecesValid s.mesh r.a₂ r.cut cK →
    ∃ E : Reference D ref, E.samplers = S ∧ E.appended = A ∧ E.Valid r

/-- Both a single-site and a mixed-site energy increment are uniform over all
vertex replacements. P2:L4586–4592,L4606; k is reverse depth. -/
def CalSamplingIncrements.Stmt : Prop :=
  ∀ r : Rules, r.Valid →
    ∃ H₀ : ℝ, 1 ≤ H₀ ∧ ∀ H ≥ H₀, ∀ k : ℕ,
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
    ∀ (s : Schedule) (hs : s.Valid) (D : Chain s hs), s.H = H →
    ∀ (ref : Bool) (E : Reference D ref), E.Valid r →
    ∀ i : Fin (s.J+1), depth i = k →
    ∀ [NeZero (s.sideAt ref i / s.mesh)],
    let A := energy (K := s.mesh) E.samplers (E.W r.t i) r.a₂ r.cut
    Measurable A ∧
    ∀ (ω : VArray s ref i) (z w : Site (s.sideAt ref i/s.mesh) (s.sideAt ref i/s.mesh))
      (u v : Vertex s.n), z ≠ w →
      let ωz := Function.update ω z u
      let ωw := Function.update ω w v
      let ωzw := Function.update ωz w v
      |A ωz - A ω| +
        Real.exp (c * siteDist z w) * |A ωzw - A ωw - A ωz + A ω| ≤ C

/-- Retaining a marginal and restoring the reference kernel contracts entropy.
The fine prefix is common to T₀ and Uₖ, including the endpoints. P2:L4712–4721. -/
def CalTiltProjection.Stmt : Prop :=
  ∀ (r : Rules) (s : Schedule) (hs : s.Valid) (D : Chain s hs)
    (E : Reference D true), E.Valid r →
    ∀ T : Measure (Run s true), IsProbabilityMeasure T → T ≪ E.P →
    ∀ i : Fin (s.J+1),
      IsProbabilityMeasure (E.T0 T) ∧ IsProbabilityMeasure (E.Uk i T) ∧
      E.T0 T ≪ E.P ∧ E.Uk i T ≪ E.P ∧
      (E.T0 T).map (Run.v (Fin.last s.J)) = T.map (Run.v (Fin.last s.J)) ∧
      (E.Uk i T).map (Run.v i) = (E.T0 T).map (Run.v i) ∧
      (E.Uk i T).map (Run.prefix i) = (E.T0 T).map (Run.prefix i) ∧
      klDiv (E.T0 T) E.P ≤ klDiv T E.P ∧ klDiv (E.Uk i T) E.P ≤ klDiv T E.P

end SigmaModel
