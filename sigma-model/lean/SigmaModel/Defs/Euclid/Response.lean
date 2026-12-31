module

public import SigmaModel.Defs.Euclid.Flow
public import SigmaModel.Defs.Euclid.Parameters

/-!
# Finite-time parameter response
b.clk-stationary-coupling, P2:L2625–2641.
Start with the Gibbs law at the base parameter, kept fixed when differentiating.
The finite-time trees have zero initial response and the base law is stationary.
Local polynomial estimates allow passage to derivatives of the limiting means.
-/

@[expose] public section

open MeasureTheory Finset
open scoped ContDiff

namespace SigmaModel

noncomputable section

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] {d : ℕ}

abbrev EuclidParamFlow (κ : Type) (N : EuclidNoise ι d) :=
  (κ → ℝ) → EuclidFlow N

def EuclidParamFlow.IsSolution (N : EuclidNoise ι d) (U : Set (κ → ℝ))
    (W : (κ → ℝ) → EuclidCoords ι d → ℝ) (X : EuclidParamFlow κ N) : Prop :=
  letI := N.space
  Measurable (fun p : (κ → ℝ) × N.Ω × EuclidCoords ι d × ℝ =>
    X p.1 p.2.1 p.2.2.1 p.2.2.2) ∧
  (∀ θ ∈ U, (X θ).IsSolution N (W θ)) ∧
  ∀ ξ z t, 0 ≤ t → ContDiffOn ℝ ∞ (fun θ => X θ ξ z t) U

/-- The differentiated force, omitting the linear term W_zz ∂_J X.
The nonempty blocks of the partition distinguish repeated occurrences. -/
def euclidResponseSource {m : ℕ} (W : (κ → ℝ) → EuclidCoords ι d → ℝ)
    (P : (κ → ℝ) → EuclidCoords ι d) (label : Fin m → κ)
    (J : Finset (Fin m)) (θ : κ → ℝ) (e : EuclidCoord ι d) : ℝ := by
  classical
  exact ∑ D ∈ J.powerset, ∑ π : Finpartition (J \ D),
    if D = ∅ ∧ π.parts = {J} then 0 else
      ∑ C : π.parts → EuclidCoord ι d,
        euclidJet W (D.toList.map label) (e :: (π.parts.attach.toList.map C)) θ (P θ) *
          ∏ B : π.parts, euclidParamPartial (fun t => P t (C B)) (B.1.toList.map label) θ

/-- Fixed initial law, variable parameter and ordinary one-sided noise.
The test here is the first derivative of the potential at the moving point. -/
def euclidFlowMean (b : ℝ) (W : (κ → ℝ) → EuclidCoords ι d → ℝ)
    (N : EuclidNoise ι d) (X : EuclidParamFlow κ N)
    (base : κ → ℝ) (k : κ) (t : ℝ) (θ : κ → ℝ) : ℝ :=
  letI := N.space
  ∫ p : EuclidCoords ι d × N.Ω,
    euclidJet W [k] [] θ (X θ p.2 p.1 t) ∂((euclidLaw b (W base)).prod N.law)

end

end SigmaModel
