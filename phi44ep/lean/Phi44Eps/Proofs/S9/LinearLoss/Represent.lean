module

public import Phi44Eps.Proofs.S9.LinearLoss.Amplitude
public import Phi44Eps.Statements.S9.Transfer
public import Phi44Eps.Proofs.S10.Calculus.Tests
import Mathlib.MeasureTheory.Constructions.Pi

/-!
# Values of a function of the source at integrals of unit tests

Paper `paper/phi44eps.tex`, lines 3255 and 3268. In units of `r`, the directions are integrals `∫ a_i(b) (q_{i,b})^r db` of unit tests `q_{i,b}` at `b`. A functional of the source and of the directions is bounded by a function `G` of the centres
(`IsBoundedBy`), if its value at such directions is at most `∫ ∏|a_i(b_i)| G(b) (1+max_i [f]_{b_i})^{40ℓ} db`. By `JetSeriesIntegral.Stmt`, applied to the tests after an orthogonal transformation, the values of `T_r` in situation (a) are bounded in this
sense by the integrand of the norm (`twoLawValue_bounded`).
-/

public section

open MeasureTheory Finset
open scoped ENNReal

namespace Phi44Eps.Proofs.LinearLoss

variable {l : ℕ} {ε : ℝ}

/-- `f^r` for functions on `ℝ³`. -/
@[expose] noncomputable def scaled (ε r : ℝ) (f : Space → ℝ) : Space → ℝ := pointSource ε r (fun x => x) f

/-- Directions `v_i = ∫ a_i(b) (q_{i,b})^r db`: the weights are bounded by an exponential, the `q_{i,b}` are unit tests at `b`. -/
structure IsFamily (a : Fin l → Space → ℝ) (q : Fin l → Space → Space → ℝ) : Prop where
  decay : ∃ A c : ℝ, 0 < c ∧ ∀ i b, |a i b| ≤ A * Real.exp (-(c * ‖b‖))
  measurable_weight : ∀ i, Measurable (a i)
  test : ∀ i b, IsUnitTest b (q i b)
  measurable_test : ∀ i, Measurable (Function.uncurry (q i))

/-- The directions of a family in units of `r`. -/
@[expose] noncomputable def direction (ε r : ℝ) (a : Fin l → Space → ℝ) (q : Fin l → Space → Space → ℝ) : Fin l → Space → ℝ := fun i x => ∫ b, a i b * scaled ε r (q i b) x

/-- The functional `Φ` of the source and of `ℓ` directions is bounded, in units of `r`, by the function `G` of the centres. -/
@[expose] def IsBoundedBy (ε r : ℝ) (Φ : (Space → ℝ) → (Fin l → Space → ℝ) → ℝ) (G : (Fin l → Space) → ℝ≥0∞) : Prop :=
  ∀ f, IsC2Source f → ∀ a q, IsFamily a q → ENNReal.ofReal |Φ (scaled ε r f) (direction ε r a q)| ≤ ∫⁻ b : Fin l → Space, (∏ i, ENNReal.ofReal |a i (b i)|) * (G b * amp f b)

end Phi44Eps.Proofs.LinearLoss
