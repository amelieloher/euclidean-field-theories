module

public import SigmaModel.Defs.Euclid.Response
public import SigmaModel.Defs.Euclid.TreeRecursion

/-!
# Response induction before tree summation
b.clk-stationary-coupling, P2:L2627–2641.
Separate analytic induction, the root chain rule, and finite combinatorics.
The reciprocal Hölder exponents add at a vertex because the exceptional
linear term was removed from the differentiated force.
-/

@[expose] public section

open MeasureTheory Finset
open scoped NNReal ENNReal

namespace SigmaModel

noncomputable section

/-- Scalar component response estimates. A subtree with |J| labels has at most
2|J|-1 vertices. Using p=2(m+1)/(2|J|-1) keeps every product within the
available jet moment of order 2(m+1). The base marginal is stationary. -/
def EuclidResponseMoment.Stmt : Prop :=
  ∀ {ι κ : Type} [Fintype ι] [DecidableEq ι] [PseudoMetricSpace ι]
    [Fintype κ] [DecidableEq κ] (d : ℕ) (γ a M b : ℝ)
    (U : Set (κ → ℝ)) (W : (κ → ℝ) → EuclidCoords ι d → ℝ)
    (N : EuclidNoise ι d) (X : EuclidParamFlow κ N),
    0 < b → N.IsBrownian b → EuclidFamily U W γ → X.IsSolution N U W →
    letI := N.space
    ∀ θ ∈ U, ∀ B : ι → ι → ℝ, EuclidRange (W θ) B a M →
      ∀ (m : ℕ) (label : Fin (m+1) → κ) (A : List κ → List ι → ℝ),
        EuclidJetBound b W θ (m+1) (2 * ((m+1 : ℕ) : ℝ≥0)) A →
        ∀ (J : Finset (Fin (m+1))) (r : ℕ), J.Nonempty → J.card ≤ m → J.card ≤ r →
          let p : ℝ≥0 := (2 * ((m+1 : ℕ) : ℝ≥0)) / ((2*J.card-1 : ℕ) : ℝ≥0)
          let ν := (euclidLaw b (W θ)).prod N.law
          ∀ t c, 0 ≤ t →
            let f := fun z : EuclidCoords ι d × N.Ω =>
              euclidParamPartial (fun u => X u z.2 z.1 t c) (J.toList.map label) θ
            MemLp f (p : ℝ≥0∞) ν ∧
            euclidLp ν p f ≤
              euclidResponseMajorant d label (euclidKernel γ a M) A r J c.1

/-- Apply the chain rule to the first derivative of the potential at the moving
field. Hölder and the response induction give the positive root recursion. -/
def EuclidRootEstimate.Stmt : Prop :=
  ∀ {ι κ : Type} [Fintype ι] [DecidableEq ι] [PseudoMetricSpace ι]
    [Fintype κ] [DecidableEq κ] (d : ℕ) (γ a M b : ℝ)
    (U : Set (κ → ℝ)) (W : (κ → ℝ) → EuclidCoords ι d → ℝ)
    (N : EuclidNoise ι d) (X : EuclidParamFlow κ N),
    0 < b → N.IsBrownian b → EuclidFamily U W γ → X.IsSolution N U W →
    ∀ θ ∈ U, ∀ B : ι → ι → ℝ, EuclidRange (W θ) B a M →
      ∀ (m : ℕ) (label : Fin (m+1) → κ) (A : List κ → List ι → ℝ),
        EuclidJetBound b W θ (m+1) (2 * ((m+1 : ℕ) : ℝ≥0)) A →
        ∀ t : ℝ, 0 ≤ t →
          |euclidParamPartial (euclidFlowMean b W N X θ (label (Fin.last m)) t)
              (List.ofFn (fun i : Fin m => label i.castSucc)) θ -
            (∫ z, euclidJet W (List.ofFn label) [] θ z ∂euclidLaw b (W θ))| ≤
            euclidRootMajorant d label (euclidKernel γ a M) A

/-- Label vertices topologically in the recursively expanded trees. Sorting
children by the smallest occurrence in their disjoint label sets provides an
injective numbering. Permutation symmetry makes the incidental argument order
at a vertex irrelevant. All summands are nonnegative. -/
def EuclidRecursionToTree.Stmt : Prop :=
  ∀ {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (d m : ℕ) (label : Fin (m+1) → κ) (K : ι → ι → ℝ) (A : List κ → List ι → ℝ),
    (∀ x y, 0 ≤ K x y) → (∀ D C, 0 ≤ A D C) →
    (∀ D D' C C', List.Perm D D' → List.Perm C C' → A D C = A D' C') →
    euclidRootMajorant d label K A ≤ euclidTreeMajorant d label K A

end

end SigmaModel
