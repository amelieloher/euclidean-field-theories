module

public import SigmaModel.Defs.Cal.Setup
public import SigmaModel.Statements.Hist.Kernels

/-!
# u.cal.reverse-support, P2:L4654,L4891
Pointwise reverse measures retain their support by weak continuity up to
cutoff zeros. Constant configurations lie in the compact support.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace SigmaModel

open Compact Stiff Cal

noncomputable section

/-- The regular reverse kernel is a probability on the preceding compact
support for every supported coarse configuration. Weak continuity is
expressed with bounded continuous tests. P2:L4654. -/
def CalReverseStepSupport.Stmt : Prop :=
  ∀ r : Rules, r.Valid →
    ∃ H₀ : ℝ, 1 ≤ H₀ ∧
    ∀ (s : Schedule) (hs : s.Valid) (D : Chain s hs), H₀ ≤ s.H → r.ChainInput D →
    ∀ ref : Bool, ∀ i : Fin s.J, letI := (D.steps ref i).order
    let g := s.grid hs ref i
    let K := fun V => (g.reverseJoint r.φ r.t (D.b i.val) ((D.laws ref).U i.castSucc)
      ((D.laws ref).centres i) ((D.steps ref i).data.weights ∅) V).map
      (fun z => ((D.steps ref i).data.weights ∅).undo z.1 z.2)
    (∀ V ∈ levelSupport D r.t ref i.succ,
      IsProbabilityMeasure (K V) ∧ K V (levelSupport D r.t ref i.castSucc)ᶜ = 0) ∧
    ∀ f : Level s ref i.castSucc → ℝ, Continuous f → (∃ B, ∀ q, |f q| ≤ B) →
      ContinuousOn (fun V => ∫ q, f q ∂K V) (levelSupport D r.t ref i.succ)

/-- The same closed-support property for the initial and appended cutoffs.
The final cutoff uses the appended rule data at the terminal index.
P2:L4654,L4573–4582. -/
def CalReverseCutoffSupport.Stmt : Prop :=
  ∀ r : Rules, r.Valid →
    ∃ H₀ : ℝ, 1 ≤ H₀ ∧
    ∀ (s : Schedule) (hs : s.Valid) (D : Chain s hs), H₀ ≤ s.H → r.ChainInput D →
    ∀ ref : Bool, ∀ A : Appendix s ref, r.AppendInput D A →
    (letI := s.levelNeZero hs ref (0 : Fin (s.J+1))
     letI : NeZero (s.sideAt ref 0) := s.levelNeZero hs ref 0
     letI := (D.initial ref).order
     let K := fun V : Level s ref 0 =>
       ((D.initial ref).data.weights ∅).reverse (Hist.spinState V)
     (∀ V ∈ levelSupport D r.t ref 0, IsProbabilityMeasure (K V)) ∧
      ∀ f : Level s ref 0 → ℝ, Continuous f → (∃ B, ∀ q, |f q| ≤ B) →
        ContinuousOn (fun V => ∫ q, f q ∂K V) (levelSupport D r.t ref 0)) ∧
    ∀ i : Fin (s.J+1), letI := s.levelNeZero hs ref i
      letI := (A i).order
      let K := fun V : Level s ref i =>
        ((A i).data.weights ∅).reverse (Hist.spinState V)
      (∀ V ∈ outputSupport s ref i r.a₂ r.cut,
        IsProbabilityMeasure (K V) ∧ K V (levelSupport D r.t ref i)ᶜ = 0) ∧
      ∀ f : Level s ref i → ℝ, Continuous f → (∃ B, ∀ q, |f q| ≤ B) →
        ContinuousOn (fun V => ∫ q, f q ∂K V) (outputSupport s ref i r.a₂ r.cut)

/-- Positive compact density at constants and flat-cutoff inputs.
P2:L4891,L5013. The energy is finite on the open chart. -/
def CalConstantSupport.Stmt : Prop :=
  ∀ (s : Schedule) (hs : s.Valid) (D : Chain s hs) (r : Rules),
    r.Valid → r.ChainInput D →
    ∀ ref (i : Fin (s.J+1)), letI := s.levelNeZero hs ref i
      ∀ V : Level s ref i, V ∈ chart r.t.τ → (∀ x, r.t.χ V x = 1) →
        V ∈ levelSupport D r.t ref i

/-- Every seed of a valid reference has its output in the support, by the strict positivity in
`Samplers.PiecesValid`: sides and faces cover all bonds since every terminal interval has length
between K and 2K and there are at least three of them. The body is that of
`Tilt.PointwiseOutputSupport E r`. P2:L4567, L5310–5312. -/
def CalOutputSupport.Stmt : Prop :=
  ∀ r : Rules, r.Valid → ∀ (s : Schedule) (hs : s.Valid) (D : Chain s hs)
    (E : Reference D true), E.Valid r →
    ∀ (i : Fin (s.J+1)) (ω : VArray s true i),
      output (K := s.mesh) E.samplers ω ∈ outputSupport s true i r.a₂ r.cut

end
end SigmaModel
