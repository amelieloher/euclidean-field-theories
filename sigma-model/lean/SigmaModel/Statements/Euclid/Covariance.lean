module

public import SigmaModel.Defs.Euclid.Flow

/-!
# Exact vector response and covariance
b.clk-tensor-resolvent, b.grad.euclideanCore, b.grad.covariance.
P2:L2581–2586, L2616–2624, L2784–2798, L3083, L3141–3145, L3597–3601.
The weak inverse is identified with a one-sided future-noise integral.
-/

@[expose] public section

open MeasureTheory Finset
open scoped ContDiff ENNReal NNReal

namespace SigmaModel

noncomputable section

/-- Multiplicativity of the pathwise variational equation and the Markov restart
give the analogous vector semigroup. -/
def EuclidVectorHeatSemigroup.Stmt : Prop :=
  ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (d : ℕ) (γ b : ℝ)
    (W : EuclidCoords ι d → ℝ) (f : EuclidCoords ι d → EuclidCoords ι d)
    (N : EuclidNoise ι d) (X : EuclidFlow N),
    0 < b → N.IsBrownian b → EuclidPotential W γ → X.IsSolution N W →
    (∀ c, Bg.HasPolynomialJets (fun z => f z c)) →
    letI := N.space
    ∀ G : EuclidPropagator (N.Ω × EuclidCoords ι d) ι d,
      G.IsSolution W (fun p => X p.1 p.2) →
      ∀ s t, 0 ≤ s → 0 ≤ t →
        euclidVectorHeat N X G f (s+t) =
          euclidVectorHeat N X G (euclidVectorHeat N X G f t) s

/-- Heat equation on vectors. The Hessian term comes from the short-time
variational equation. Domination on compact time intervals legitimizes integration
of the equation in the weak form. -/
def EuclidVectorHeatEquation.Stmt : Prop :=
  ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (d : ℕ) (γ b : ℝ)
    (W : EuclidCoords ι d → ℝ) (f : EuclidCoords ι d → EuclidCoords ι d)
    (N : EuclidNoise ι d) (X : EuclidFlow N),
    0 < b → N.IsBrownian b → EuclidPotential W γ → X.IsSolution N W →
    (∀ c, Bg.HasPolynomialJets (fun z => f z c)) →
    letI := N.space
    ∀ G : EuclidPropagator (N.Ω × EuclidCoords ι d) ι d,
      G.IsSolution W (fun p => X p.1 p.2) →
      let T := euclidVectorHeat N X G f
      (∀ t, 0 ≤ t → ∀ c, Bg.HasPolynomialJets (fun z => T t z c)) ∧
      (∀ z t c, 0 ≤ t →
        HasDerivWithinAt (fun s => T s z c)
          (-(euclidGenerator b W (fun u => T t u c) z +
            ∑ e, euclidHess W z c e * T t z e)) (Set.Ici 0) t) ∧
      ∀ (r : ℕ) (T0 : ℝ), 0 ≤ T0 → ∃ (C : ℝ) (k : ℕ), 0 ≤ C ∧
        ∀ z t c, t ∈ Set.Icc 0 T0 →
          ‖iteratedFDeriv ℝ r (fun u => T t u c) z‖ ≤ C * (1 + ‖z‖) ^ k

/-- Identification of the weak solution with the time integral. Integrate the
vector heat equation up to T and take its limit in the form norm, using decay
and uniqueness. No pointwise differentiability of an arbitrary L² source is assumed. -/
def EuclidResponseRepresentation.Stmt : Prop :=
  ∀ {ι : Type} [Fintype ι] [DecidableEq ι] [PseudoMetricSpace ι]
    (d : ℕ) (γ a M b : ℝ) (W : EuclidCoords ι d → ℝ) (B : ι → ι → ℝ)
    (N : EuclidNoise ι d) (X : EuclidFlow N),
    0 < b → N.IsBrownian b → EuclidPotential W γ → EuclidRange W B a M →
    X.IsSolution N W →
    letI := N.space
    ∀ G : EuclidPropagator (N.Ω × EuclidCoords ι d) ι d,
      G.IsSolution W (fun p => X p.1 p.2) →
      ∀ (f : EuclidCoords ι d → EuclidCoords ι d),
        (∀ c, Bg.HasPolynomialJets (fun z => f z c)) →
        ∀ u du, EuclidSolves (j := 1) b W (fun z A => f z (A 0)) u du →
          (∀ z c t, 0 ≤ t →
            Integrable (fun ξ => ∑ e, G (ξ,z) t 0 e c * f (X ξ z t) e) N.law) ∧
          (∀ z c, IntegrableOn (fun t => euclidVectorHeat N X G f t z c) (Set.Ioi 0)) ∧
          ∀ᵐ z ∂euclidLaw b W, ∀ A, u z A = euclidResponseIntegral N X G f z (A 0)

/-- Gradient commutation on polynomial tests via differentiation of the ordinary
flow in its initial condition. This is the core identity in P2:L2616. -/
def EuclidHeatGradient.Stmt : Prop :=
  ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (d : ℕ) (γ b : ℝ)
    (W f : EuclidCoords ι d → ℝ) (N : EuclidNoise ι d) (X : EuclidFlow N),
    0 < b → N.IsBrownian b → EuclidPotential W γ → X.IsSolution N W →
    Bg.HasPolynomialJets f →
    letI := N.space
    ∀ G : EuclidPropagator (N.Ω × EuclidCoords ι d) ι d,
      G.IsSolution W (fun p => X p.1 p.2) →
      ∀ t z c, 0 ≤ t →
        euclidGrad (euclidHeat N X f t) z c =
          euclidVectorHeat N X G (euclidGrad f) t z c

/-- P2:L2616–2624 and L3141–3145: exact Helffer–Sjöstrand identity on the actual
weak domain. The scalar heat flow converges to the mean by synchronous contraction;
integrate its differentiated pairing with h. No spatial-decay assumption is needed. -/
def EuclidCovarianceIdentity.Stmt : Prop :=
  ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (d : ℕ)
    (γ b : ℝ) (W f h : EuclidCoords ι d → ℝ),
    0 < b → EuclidPotential W γ → Bg.HasPolynomialJets f → Bg.HasPolynomialJets h →
    ∀ u du, EuclidSolves (j := 1) b W (fun z A => euclidGrad f z (A 0)) u du →
      b * euclidCov (euclidLaw b W) f h =
        ∫ z, ∑ A, u z A * euclidGrad h z (A 0) ∂euclidLaw b W

/-- P2:L2786–2788: entrywise covariance bound with the sharp spatial scale. -/
def EuclidWeightedCovariance.Stmt : Prop :=
  ∀ {ι : Type} [Fintype ι] [DecidableEq ι] [PseudoMetricSpace ι]
    (d : ℕ) (γ a M b : ℝ) (W f h : EuclidCoords ι d → ℝ) (B : ι → ι → ℝ),
    0 < b → EuclidPotential W γ → EuclidRange W B a M →
    Bg.HasPolynomialJets f → Bg.HasPolynomialJets h →
    let μ := euclidLaw b W
    b * |euclidCov μ f h| ≤
      ∑ x, ∑ y, euclidKernel γ a M x y *
        euclidLp μ 2 (fun z => euclidSite (euclidGrad f z) x) *
        euclidLp μ 2 (fun z => euclidSite (euclidGrad h z) y)

/-- P2:L3597–3601: the variance loss is 1/(bγ) times the gradient energy. -/
def EuclidPoincare.Stmt : Prop :=
  ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (d : ℕ)
    (γ b : ℝ) (W f : EuclidCoords ι d → ℝ),
    0 < b → EuclidPotential W γ → Bg.HasPolynomialJets f →
    let μ := euclidLaw b W
    b * euclidCov μ f f ≤ γ⁻¹ * ∫ z, ∑ c, euclidGrad f z c ^ 2 ∂μ

end

end SigmaModel
