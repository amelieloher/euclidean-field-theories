module

public import Phi44Eps.Statements.S8.GaussianCutoff
public import Phi44Eps.Proofs.S8.Cutoff.ExpMoment
import Phi44Eps.Proofs.Foundations.Fourier.Lattice
import Phi44Eps.Proofs.Foundations.Green.Inverse
import Phi44Eps.Proofs.S8.Cutoff.Neumann
import Phi44Eps.Proofs.S8.Cutoff.Profile
import Phi44Eps.Proofs.S8.Cutoff.Symbol

/-!
# The covariance `G_R⁰` at one length

`G_R⁰` is nonnegative, with the sum `1/d_R`, the symbol `1/(ω + D̂_R)`, and it is the inverse of `A + D_R` (`paper/phi44eps.tex`, lines 2482–2489). Its exponential moments at the length `R` are
bounded by `2/d_R`.
-/

public section

open MeasureTheory Set

namespace Phi44Eps.Proofs.Cutoff

/-- The symbol of `A + D_R` as a function of `-Δ`. -/
@[expose] noncomputable def cutSymbol (ε R u : ℝ) : ℝ := u ^ (alphaExp ε / 2) + cutMultiplier ε R u

theorem gaussianCutKernel_eq (ε R : ℝ) : gaussianCutKernel ε R = laplaceKernel fun u => (cutSymbol ε R u)⁻¹ := rfl

section

variable {ε : ℝ} (hε : 0 ≤ ε) (hε1 : ε ≤ 1 / 5) {R : ℝ} (hR : 0 < R)
include hε hε1

theorem continuous_kineticSymbol : Continuous fun u : ℝ => u ^ (alphaExp ε / 2) :=
  Real.continuous_rpow_const (by linarith [(half_alphaExp_bounds hε hε1).1])

include hR

theorem continuousOn_cutSymbol : ContinuousOn (cutSymbol ε R) (Ici 0) :=
  (continuous_kineticSymbol hε hε1).continuousOn.add (continuousOn_cutMultiplier hε hε1 hR)

/-- `ω + D̂_R ≥ d_R`, since `F ≥ F(0)`. -/
theorem cutMass_le_cutSymbol {u : ℝ} (hu : 0 ≤ u) : cutMass ε R ≤ cutSymbol ε R u := by
  rw [cutSymbol, symbol_eq hε hε1 hR hu, cutMass_eq_mul_cutoffProfile]
  exact mul_le_mul_of_nonneg_left (monotone_cutoffProfile hε hε1 (by positivity)) (Real.rpow_nonneg hR.le _)

theorem cutSymbol_pos {u : ℝ} (hu : 0 ≤ u) : 0 < cutSymbol ε R u := (cutMass_pos hε hε1 hR).trans_le (cutMass_le_cutSymbol hε hε1 hR hu)

theorem continuousOn_inv_cutSymbol : ContinuousOn (fun u => (cutSymbol ε R u)⁻¹) (Ici 0) :=
  (continuousOn_cutSymbol hε hε1 hR).inv₀ fun _ hu => (cutSymbol_pos hε hε1 hR hu).ne'

theorem laplaceKernel_cutSymbol (x : Site) : laplaceKernel (cutSymbol ε R) x = kineticKernel ε x + cutKernel ε R x := by
  rw [cutKernel_eq_laplaceKernel hε hε1 hR]
  exact laplaceKernel_add (continuous_kineticSymbol hε hε1).continuousOn (continuousOn_cutMultiplier hε hε1 hR) x

theorem summable_cutSymbol : Summable (laplaceKernel (cutSymbol ε R)) :=
  ((Green.summable_kineticKernel hε (by linarith)).add (summable_cutKernel hε hε1 hR)).congr fun x => (laplaceKernel_cutSymbol hε hε1 hR x).symm

/-- `G_R⁰` is nonnegative, and its exponential moments at the length `R` are bounded. -/
theorem gaussianCutKernel_nonneg_and_sum_le {θ : Fin 3 → ℝ} (hθ : R ^ 2 * expRate θ ≤ 1 / 10) :
    (∀ x, 0 ≤ gaussianCutKernel ε R x) ∧ ∀ s : Finset Site, ∑ x ∈ s, gaussianCutKernel ε R x * expWeight θ x ≤ (cutMass ε R / 2)⁻¹ :=
  inverse_nonneg_and_sum_le (expWeight_nonneg θ) (expWeight_add θ) (expWeight_zero θ) (continuousOn_cutSymbol hε hε1 hR)
    (summable_cutSymbol hε hε1 hR) (fun x hx => (laplaceKernel_cutSymbol hε hε1 hR x).trans_le (symbolKernel_nonpos hε hε1 hR hx))
    (cutMass_pos hε hε1 hR) (fun p => cutMass_le_cutSymbol hε hε1 hR (Fourier.lapSymbol_nonneg p)) (half_pos (cutMass_pos hε hε1 hR))
    fun s hs => by
      simp only [laplaceKernel_cutSymbol hε hε1 hR]
      exact sum_symbolKernel_ge hε hε1 hR hθ s hs

theorem gaussianCutKernel_nonneg (x : Site) : 0 ≤ gaussianCutKernel ε R x :=
  (gaussianCutKernel_nonneg_and_sum_le hε hε1 hR (θ := 0) (by simp [expRate])).1 x

theorem summable_gaussianCutKernel : Summable (gaussianCutKernel ε R) :=
  summable_of_sum_le (gaussianCutKernel_nonneg hε hε1 hR) fun s => by
    simpa [expWeight] using (gaussianCutKernel_nonneg_and_sum_le hε hε1 hR (θ := 0) (by simp [expRate])).2 s

/-- The symbol of `G_R⁰`. -/
theorem hasSum_gaussianCutKernel_mul_cos (p : Space) :
    HasSum (fun x => gaussianCutKernel ε R x * Real.cos (momentumDot p x)) (cutSymbol ε R (lapSymbol p))⁻¹ :=
  hasSum_laplaceKernel_mul_cos (continuousOn_inv_cutSymbol hε hε1 hR) (summable_gaussianCutKernel hε hε1 hR) p

/-- `∑ₓ G_R⁰(x) = 1/d_R`. -/
theorem hasSum_gaussianCutKernel : HasSum (gaussianCutKernel ε R) (cutMass ε R)⁻¹ := by
  have h := hasSum_gaussianCutKernel_mul_cos hε hε1 hR 0
  have h0 : lapSymbol 0 = 0 := by simp [lapSymbol]
  have h1 : cutSymbol ε R 0 = cutMass ε R := by
    rw [cutSymbol, Real.zero_rpow (by linarith [(half_alphaExp_bounds hε hε1).1]), zero_add, cutMultiplier_zero hε hR]
  rw [h0, h1] at h
  exact h.congr_fun fun x => by simp [momentumDot]

/-- `G_R⁰` is the inverse of `A + D_R`. -/
theorem hasSum_symbolKernel_mul_gaussianCutKernel (x : Site) :
    HasSum (fun y => (kineticKernel ε (x - y) + cutKernel ε R (x - y)) * gaussianCutKernel ε R y) (if x = 0 then 1 else 0) := by
  have h := hasSum_laplaceKernel_mul (continuousOn_cutSymbol hε hε1 hR) (summable_cutSymbol hε hε1 hR)
    (integrableOn_comp_lapSymbol (continuousOn_inv_cutSymbol hε hε1 hR)) x
  rw [laplaceKernel_congr (H := fun _ => 1) (fun u hu => mul_inv_cancel₀ (cutSymbol_pos hε hε1 hR hu).ne'), laplaceKernel_one] at h
  refine h.congr_fun fun y => ?_
  rw [laplaceKernel_cutSymbol hε hε1 hR, gaussianCutKernel_eq]

end

end Phi44Eps.Proofs.Cutoff
