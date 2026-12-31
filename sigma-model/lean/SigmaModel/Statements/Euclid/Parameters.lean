module

public import SigmaModel.Defs.Euclid.Parameters
public import Mathlib.MeasureTheory.Measure.GiryMonad

/-!
# Derivatives of normalized Euclidean integrals
b.clk-euclidean-ibp, u.clk.log-derivative, b.grad.euclideanCore.
P2:L2516–2518, L2559–2564, L2610–2614, L2670–2677, L2697–2700,
L3141–3145. Formal cumulants use the Paper 1 labeled partition definition,
without requiring exponential moments of the mixed jets.
-/

@[expose] public section

open MeasureTheory Finset Filter
open scoped ContDiff ENNReal NNReal Topology

namespace SigmaModel

noncomputable section

/-- The actual normalized law is a measurable kernel on the open parameter chart.
No measurable choice of a coupling of two such kernels is needed by Section 7. -/
def EuclidLawKernel.Stmt : Prop :=
  ∀ {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (d : ℕ) (γ b : ℝ) (U : Set (κ → ℝ))
    (W : (κ → ℝ) → EuclidCoords ι d → ℝ),
    0 < b → EuclidFamily U W γ →
    Measurable (fun θ : U => euclidLaw b (W θ))

/-- Restrict a mixed jet to an interior parameter. The finite-dimensional
coordinate bounds give polynomial bounds in all continuous multilinear norms. -/
def EuclidFamilyJets.Stmt : Prop :=
  ∀ {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (d : ℕ) (U : Set (κ → ℝ)) (F : (κ → ℝ) → EuclidCoords ι d → ℝ),
    EuclidParamTest U F → ∀ θ ∈ U, ∀ D C, Bg.HasPolynomialJets (euclidJet F D C θ)

/-- Gibbs integrals with moving smooth tests. The covariance has exactly the
factor b and the sign used for the conditional velocity. -/
def EuclidExpectationDerivative.Stmt : Prop :=
  ∀ {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (d : ℕ) (γ b : ℝ) (U : Set (κ → ℝ))
    (W F : (κ → ℝ) → EuclidCoords ι d → ℝ),
    0 < b → EuclidFamily U W γ → EuclidParamTest U F →
    let E := fun θ => ∫ z, F θ z ∂euclidLaw b (W θ)
    ContDiffOn ℝ ∞ E U ∧
    ∀ θ ∈ U, ∀ k,
      Bg.coordDeriv k E θ =
        (∫ z, euclidJet F [k] [] θ z ∂euclidLaw b (W θ)) -
          b * euclidCov (euclidLaw b (W θ)) (euclidJet W [k] [] θ) (F θ)

/-- Smooth, positive normalizers and the first derivative of the free energy. -/
def EuclidLogDerivative.Stmt : Prop :=
  ∀ {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (d : ℕ) (γ b : ℝ) (U : Set (κ → ℝ))
    (W : (κ → ℝ) → EuclidCoords ι d → ℝ),
    0 < b → EuclidFamily U W γ →
    let L := fun θ => euclidFreeEnergy b (W θ)
    ContDiffOn ℝ ∞ L U ∧
    ∀ θ ∈ U, ∀ k, Bg.coordDeriv k L θ =
      ∫ z, euclidJet W [k] [] θ z ∂euclidLaw b (W θ)

/-- P2:L2610–2614, including all integrable subproducts. A partition is of the
occurrences, never of the distinct parameter coordinates. -/
def EuclidLogCumulants.Stmt : Prop :=
  ∀ {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (d : ℕ) (γ b : ℝ) (U : Set (κ → ℝ))
    (W : (κ → ℝ) → EuclidCoords ι d → ℝ),
    0 < b → EuclidFamily U W γ →
    ∀ θ ∈ U, ∀ (m : ℕ) (label : Fin m → κ), 0 < m →
      let μ := euclidLaw b (W θ)
      let L := fun t => euclidFreeEnergy b (W t)
      (∀ π : Finpartition (univ : Finset (Fin m)), ∀ s : Finset π.parts,
        Integrable (fun z => ∏ B ∈ s, euclidJet W (B.1.toList.map label) [] θ z) μ) ∧
      euclidParamPartial L (List.ofFn label) θ =
        ∑ π : Finpartition (univ : Finset (Fin m)),
          (-b) ^ (π.parts.card-1) *
            Bg.jointCumulant μ (fun B : π.parts => euclidJet W (B.1.toList.map label) [] θ)

/-- Fixed-volume dominated convergence of integrals and their external derivatives.
Use with the smooth integrands, including the wall factor, through order eight.
Order nine is available when the pure external derivatives have their own envelopes.
No uniform-volume limit rate is asserted. -/
def EuclidDominatedJetLimit.Stmt : Prop :=
  ∀ {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (d r : ℕ) (U : Set (κ → ℝ))
    (F : ℕ → (κ → ℝ) → EuclidCoords ι d → ℝ)
    (G : (κ → ℝ) → EuclidCoords ι d → ℝ),
    IsOpen U →
    (∀ n z, ContDiffOn ℝ (r : WithTop ℕ∞) (fun θ => F n θ z) U) →
    (∀ z, ContDiffOn ℝ (r : WithTop ℕ∞) (fun θ => G θ z) U) →
    let DF := fun n J θ z => euclidParamPartial (fun t => F n t z) J θ
    let DG := fun J θ z => euclidParamPartial (fun t => G t z) J θ
    (∀ θ ∈ U, ∀ J : List κ, J.length ≤ r →
      (∀ n, Measurable (DF n J θ)) ∧ Measurable (DG J θ) ∧
      (∀ᵐ z ∂(volume : Measure (EuclidCoords ι d)),
        Tendsto (fun n => DF n J θ z) atTop (𝓝 (DG J θ z)))) →
    (∀ θ ∈ U, ∃ ε : ℝ, 0 < ε ∧ Metric.ball θ ε ⊆ U ∧
      ∀ J : List κ, J.length ≤ r →
        ∃ A : EuclidCoords ι d → ℝ, Integrable A ∧
          ∀ z t, t ∈ Metric.ball θ ε →
            (∀ n, |DF n J t z| ≤ A z) ∧ |DG J t z| ≤ A z) →
    ∀ θ ∈ U, ∀ J : List κ, J.length ≤ r →
      let I := fun n t => ∫ z, F n t z
      let I0 := fun t => ∫ z, G t z
      (∀ n, Integrable (DF n J θ)) ∧ Integrable (DG J θ) ∧
      (∀ n, euclidParamPartial (I n) J θ = ∫ z, DF n J θ z) ∧
      euclidParamPartial I0 J θ = ∫ z, DG J θ z ∧
      Tendsto (fun n => euclidParamPartial (I n) J θ) atTop
        (𝓝 (euclidParamPartial I0 J θ))

/-- P2:L3083, L3141–3145: the exact conditional velocity is the inverse of the
gradient of the score derivative, taken with a minus sign in the velocity.
The solution is fixed before
the choice of moving test. Smooth spin maps are later composed with this formula. -/
def EuclidVelocityIdentity.Stmt : Prop :=
  ∀ {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (d : ℕ) (γ b : ℝ) (U : Set (κ → ℝ))
    (W : (κ → ℝ) → EuclidCoords ι d → ℝ),
    0 < b → EuclidFamily U W γ →
    ∀ θ ∈ U, ∀ k,
      ∃ u du, StronglyMeasurable u ∧ StronglyMeasurable du ∧
        EuclidSolves (j := 1) b (W θ)
          (fun z A => euclidGrad (euclidJet W [k] [] θ) z (A 0)) u du ∧
        ∀ F : (κ → ℝ) → EuclidCoords ι d → ℝ, EuclidParamTest U F →
          Bg.coordDeriv k (fun t => ∫ z, F t z ∂euclidLaw b (W t)) θ =
            ∫ z, (euclidJet F [k] [] θ z -
              ∑ A, u z A * euclidGrad (F θ) z (A 0)) ∂euclidLaw b (W θ)


end

end SigmaModel
