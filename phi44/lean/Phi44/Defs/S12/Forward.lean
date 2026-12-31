module

public import Phi44.Defs.S12.Chain

/-!
# The forward conditional laws of the chain (paper, lines 274–284, 396, 3831–3835)

`φ_0 = Bφ + ξ` with `ξ` centred Gaussian of covariance `B/64` independent of `φ` (line 396), and `φ_{j+1} = Tφ_j + ξ` with `ξ` a
standard Gaussian independent of `φ_j` (line 280). `stepForward C e φ` is the law of the field at the extended level `e + 1` given
the field `φ` at the extended level `e`, and `forwardLaw C e d φ` the law at the extended level `e + d` (composition, Markov
property). `condExpDown C e d f φ = E[f(φ_m) | φ_i = φ]` (`e = i + 1`, `e + d = m + 1`).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped Matrix

namespace Phi44

namespace ObservationChain

variable (C : ObservationChain)

/-- The covariance of the noise of the step from the extended level `e` to `e + 1`: `B/64` from the spins to `φ_0` (line 396),
the identity from `φ_j` to `φ_{j+1}` (line 280). -/
noncomputable def noiseCov : (e : ℕ) → Matrix (TorusSite (C.extSide (e + 1))) (TorusSite (C.extSide (e + 1))) ℝ
  | 0 => (64 : ℝ)⁻¹ • smoothing (C.side 0)
  | _ + 1 => 1

/-- The law of the field at the extended level `e + 1` given the field `φ` at the extended level `e`: the law of
`stepMean e φ + ξ` with `ξ` centred Gaussian of covariance `noiseCov e`. -/
noncomputable def stepForward (e : ℕ) (h : e ≤ C.M) (φ : TorusField (C.extSide e)) :
    Measure (TorusField (C.extSide (e + 1))) :=
  (multivariateGaussian 0 (C.noiseCov e)).map fun ξ => C.stepMean e h *ᵥ φ + WithLp.ofLp ξ

/-- The law of the field at the extended level `e + d` given the field `φ` at the extended level `e`. -/
noncomputable def forwardLaw (e : ℕ) : (d : ℕ) → e + d ≤ C.M + 1 → TorusField (C.extSide e) →
    Measure (TorusField (C.extSide (e + d)))
  | 0, _, φ => Measure.dirac φ
  | d + 1, h, φ => (forwardLaw e d (by omega) φ).bind (C.stepForward (e + d) (by omega))

/-- `E[f(φ_m) | φ_i = φ]` for a complex function `f` of the field at the extended level `e + d`. Domain: for `f` in
`L¹` of the law of the later level of `depthChain` this is a true integral at every `φ`, `ForwardDomination.Stmt`
(`S12/Background/Existence.lean`); for `d = 0` the law is the Dirac mass at `φ`. -/
noncomputable def condExpDown (e d : ℕ) (h : e + d ≤ C.M + 1) (f : TorusField (C.extSide (e + d)) → ℂ)
    (φ : TorusField (C.extSide e)) : ℂ :=
  ∫ ψ, f ψ ∂C.forwardLaw e d h φ

end ObservationChain

/-- A complex function of the field of class `C¹` whose derivative grows at most exponentially (the complex analogue of
`HasExpGradient`). -/
def HasExpGradientC {ι : Type*} [Fintype ι] (f : (ι → ℝ) → ℂ) : Prop :=
  ContDiff ℝ 1 f ∧ ∃ K a : ℝ, ∀ φ, ‖fderiv ℝ f φ‖ ≤ K * Real.exp (a * ‖φ‖)

end Phi44
