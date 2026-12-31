module

public import SigmaModel.Defs.Euclid.Response

/-!
# Differentiating the finite-time response
b.clk-stationary-coupling, P2:L2625–2641, L2643–2652, L2679–2694.
The base initialization is independent of the parameter being differentiated.
This avoids differentiating a pullback stationary solution from time -∞.
-/

@[expose] public section

open MeasureTheory Finset Filter
open scoped ContDiff ENNReal NNReal Topology

namespace SigmaModel

noncomputable section

/-- Parameter-dependent pathwise integral equation, with a smooth local chart
and a jointly measurable choice of the finite-time flow. -/
def EuclidParamFlowExists.Stmt : Prop :=
  ∀ {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (d : ℕ) (γ b : ℝ) (U : Set (κ → ℝ))
    (W : (κ → ℝ) → EuclidCoords ι d → ℝ) (N : EuclidNoise ι d),
    0 < b → N.IsBrownian b → EuclidFamily U W γ →
    ∃ X : EuclidParamFlow κ N, X.IsSolution N U W

/-- P2:L2627–2633, with lower time zero. The initial value is constant with
respect to the parameter. Every differentiated subgroup is strictly smaller. -/
def EuclidParamDuhamel.Stmt : Prop :=
  ∀ {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (d : ℕ) (γ b : ℝ) (U : Set (κ → ℝ))
    (W : (κ → ℝ) → EuclidCoords ι d → ℝ) (N : EuclidNoise ι d) (X : EuclidParamFlow κ N),
    0 < b → N.IsBrownian b → EuclidFamily U W γ → X.IsSolution N U W →
    letI := N.space
    ∀ θ ∈ U, ∀ G : EuclidPropagator (N.Ω × EuclidCoords ι d) ι d,
      G.IsSolution (W θ) (fun p => X θ p.1 p.2) →
      ∀ (m : ℕ) (label : Fin m → κ) (J : Finset (Fin m)), J.Nonempty →
        ∀ ξ z t c, 0 ≤ t →
          let f := fun s => ∑ e, G (ξ,z) t s c e *
            euclidResponseSource W (fun u => X u ξ z s) label J θ e
          IntervalIntegrable f volume 0 t ∧
          euclidParamPartial (fun u => X u ξ z t c) (J.toList.map label) θ =
            -(∫ s in 0..t, f s)

/-- Local uniform moment bounds at fixed volume, for arbitrary finite derivative
orders. Use contraction against the invariant law for order zero and Duhamel
induction for the remaining derivatives. The constants may depend on the base
parameter, volume, b and derivative orders. -/
def EuclidParamUniformMoments.Stmt : Prop :=
  ∀ {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (d : ℕ) (γ b : ℝ) (U : Set (κ → ℝ))
    (W : (κ → ℝ) → EuclidCoords ι d → ℝ) (N : EuclidNoise ι d) (X : EuclidParamFlow κ N),
    0 < b → N.IsBrownian b → EuclidFamily U W γ → X.IsSolution N U W →
    letI := N.space
    ∀ θ ∈ U, ∃ ε : ℝ, 0 < ε ∧ Metric.ball θ ε ⊆ U ∧
      ∀ (J : List κ) (p : ℝ≥0), 2 ≤ p → ∃ C : ℝ, 0 ≤ C ∧
        ∀ θ' ∈ Metric.ball θ ε, ∀ t c, 0 ≤ t →
          let ν := (euclidLaw b (W θ)).prod N.law
          let f := fun z : EuclidCoords ι d × N.Ω =>
            euclidParamPartial (fun u => X u z.2 z.1 t c) J θ'
          MemLp f (p : ℝ≥0∞) ν ∧ euclidLp ν p f ≤ C

/-- Derivatives of the finite-time mean converge to those of the Gibbs mean.
The scalar contraction proves convergence of the means, and the local uniform
higher derivative bounds give convergence of each finite-order derivative
by finite differences. This replaces P2:L2635's differentiated pullback limit. -/
def EuclidParamMeanLimit.Stmt : Prop :=
  ∀ {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (d : ℕ) (γ b : ℝ) (U : Set (κ → ℝ))
    (W : (κ → ℝ) → EuclidCoords ι d → ℝ) (N : EuclidNoise ι d) (X : EuclidParamFlow κ N),
    0 < b → N.IsBrownian b → EuclidFamily U W γ → X.IsSolution N U W →
    ∀ θ ∈ U, ∀ k : κ,
      (∀ t, 0 ≤ t → ContDiffOn ℝ ∞ (euclidFlowMean b W N X θ k t) U) ∧
      ∀ J : List κ,
        Tendsto (fun t => euclidParamPartial (euclidFlowMean b W N X θ k t) J θ)
          atTop (𝓝 (euclidParamPartial
            (fun u => ∫ z, euclidJet W [k] [] u z ∂euclidLaw b (W u)) J θ))

/-- P2:L2633–2641: the finite-time tree estimate with stationary base marginal.
The root term is the bare derivative, and the edged part has an explicit
positive tree majorant. Hölder uses at most 2(m+1) vertex factors. -/
def EuclidFiniteTree.Stmt : Prop :=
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
            euclidTreeMajorant d label (euclidKernel γ a M) A

/-- P2:L2643–2652, L2679–2694: uniform response bound for the actual free energy.
The explicit majorant retains each vertex envelope separately, including small
low-order leaves, marked interpolation derivatives and the bare mean term. -/
def EuclidLogTree.Stmt : Prop :=
  ∀ {ι κ : Type} [Fintype ι] [DecidableEq ι] [PseudoMetricSpace ι]
    [Fintype κ] [DecidableEq κ] (d : ℕ) (γ a M b : ℝ)
    (U : Set (κ → ℝ)) (W : (κ → ℝ) → EuclidCoords ι d → ℝ),
    0 < b → EuclidFamily U W γ →
    ∀ θ ∈ U, ∀ B : ι → ι → ℝ, EuclidRange (W θ) B a M →
      ∀ (m : ℕ) (label : Fin (m+1) → κ) (A : List κ → List ι → ℝ),
        EuclidJetBound b W θ (m+1) (2 * ((m+1 : ℕ) : ℝ≥0)) A →
        |euclidParamPartial (fun u => euclidFreeEnergy b (W u)) (List.ofFn label) θ -
          (∫ z, euclidJet W (List.ofFn label) [] θ z ∂euclidLaw b (W θ))| ≤
          euclidTreeMajorant d label (euclidKernel γ a M) A

end

end SigmaModel
