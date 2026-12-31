module

public import KPZ.Statements.Sec11.Invariant

/-! # General max-update and compact-open facts used in the deduction of Theorem C -/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal Topology

namespace KPZ.Foundations

/-- Two elementary growth conversions used in Section 11. These hold for every
continuous spatial profile and use the exact weights of `[f]_T` and (10.7). -/
def HeightGrowthConversions.Stmt : Prop :=
  (∀ f : Height, IsSublinear f → Tendsto (initialGrowth f) atTop (𝓝 0)) ∧
  ∀ f : Height, weightedHeight f < ⊤ → IsSublinear f

/-- Measurable normalised update for kernels with a quadratic upper bound and sublinear inputs.
A measurable map can be formed by the rational supremum at
a countable dense set and Borel reconstruction, as in Lemma 11.16. Coercivity on compact sets
gives attained maxima and continuity. The source of the quadratic bound for the unit
slice is Lemma 11.5, with `α < 1`. -/
def MeasurableCenteredMaxUpdate.Stmt : Prop :=
  ∃ U : KernelSlice × Height → Height, Measurable U ∧
    ∀ K f, IsSublinear f →
      (∃ C : ℝ, ∀ x y : Plane, K (x, y) ≤ C * (1 + ‖x‖ + ‖y‖) - ‖x - y‖ ^ 2 / 2) →
      IsCenteredMaxUpdate K f (U (K, f))

/-- Iteration of an invariant unit update under the max-composition law.
The output from an integer time in the past has the same law, and is
a centred attained update of that initial profile by the whole interval's slice.
The independent extra initial height is realised on the product space. Independence is
needed only for finite consecutive unit intervals. -/
def InvariantMaxUpdateIteration.Stmt : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (Z : Ω → Landscape × LimitHeight), Measurable Z →
    (∀ᵐ ω ∂P, ∀ (s u t : ℝ) (hsu : s < u) (hut : u < t),
      HasMaxCompositionAt (Z ω).1 s u t hsu hut) →
    (∀ (n : ℕ) (I : Fin n → Set ℝ), (∀ i, OrdConnected (I i)) →
      Pairwise (fun i j => Disjoint (interior (I i)) (interior (I j))) →
      iIndep (fun i => landscapeSigma (fun ω => (Z ω).1) (I i)) P) →
    (∀ (a : ℝ) (b : Plane), P.map (fun ω => translateLimit a b (Z ω)) = P.map Z) →
    ∀ (admissible : Height → Prop) (μ : Measure Height),
      IsLimitInvariantLaw (limitUnitLaw P Z) admissible μ →
      ∀ (n : ℕ) (hn : (0 : ℝ) < n),
        ∃ g : Ω × Height → Height, Measurable g ∧ (P.prod μ).map g = μ ∧
          ∀ᵐ z ∂P.prod μ, IsCenteredMaxUpdate
            (kernelSlice (Z z.1).1 ⟨(-(n : ℝ), 0), neg_lt_zero.mpr hn⟩) z.2 (g z)

end KPZ.Foundations
