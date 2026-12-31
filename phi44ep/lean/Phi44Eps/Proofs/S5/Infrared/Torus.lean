module

public import Phi44Eps.Statements.S5.CriticalStatements
import Phi44Eps.Proofs.Foundations.Fourier.Torus
import Phi44Eps.Proofs.Foundations.GaussianDomination.Main
import Phi44Eps.Proofs.S5.Field.Monotone
import Phi44Eps.Proofs.S5.Infrared.SecondMoment

/-!
# Lemma 5.9(i): the infrared bound on tori

Paper `paper/phi44eps.tex`, lines 1078–1095. For `∑f = 0` and `v = t A⁻¹f` one has `Av = tf`, so Gaussian domination reads `E[e^{t⟨f,φ⟩}] ≤ exp(½t²⟨f,A⁻¹f⟩)`. The terms of order `t²` give the
bound, for the second moment and hence for the variance.

* `torus_secondMoment_le`: `E[⟨f,φ⟩²] ≤ ⟨f,A⁻¹f⟩` for `∑f = 0`, in every uniform field;
* `infraredBoundTorus`: the target.
-/

public section

open Finset MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace Phi44Eps.Proofs

namespace Infrared

variable {N : ℕ} [NeZero N]

/-- `A A⁻¹ f = f` for a function `f` on the torus with the sum zero. -/
private theorem kinetic_green (ε : ℝ) (f : TorusField N) (hf : ∑ x, f x = 0) (x : TorusSite N) :
    ∑ y, torusKineticKernel N ε (x - y) * ∑ z, torusGreenKernel N ε (y - z) * f z = f x := by
  obtain ⟨hinv, -, hmul, -, -, -, -, h0⟩ := Proofs.torusFourier N
  have hk (k : TorusSite N) :
      Phi44Eps.torusFourier (fun x => ∑ y, torusKineticKernel N ε (x - y) * ∑ z, torusGreenKernel N ε (y - z) * f z) k = Phi44Eps.torusFourier f k := by
    have h1 := hmul (fun s => s ^ (alphaExp ε / 2)) (fun y => ∑ z, torusGreenKernel N ε (y - z) * f z) k
    have h2 := hmul (fun s => (s ^ (alphaExp ε / 2))⁻¹) f k
    simp only [torusKineticKernel, torusGreenKernel] at h1 h2 ⊢
    rw [h1, h2, ← mul_assoc]
    by_cases hk0 : k = 0
    · subst hk0
      have hm : torusMomentum (0 : TorusSite N) = 0 := by
        ext i
        simp [torusMomentum]
      have hz : Phi44Eps.torusFourier f 0 = 0 := by
        simp only [Phi44Eps.torusFourier, hm, momentumDot, PiLp.zero_apply, zero_mul, sum_const_zero, Complex.ofReal_zero, neg_zero, Complex.exp_zero, mul_one]
        exact_mod_cast hf
      rw [hz, mul_zero]
    · have hpos : 0 < lapSymbol (torusMomentum k) :=
        lt_of_le_of_ne (mul_nonneg zero_le_two (sum_nonneg fun i _ => sub_nonneg.2 (Real.cos_le_one _))) fun h => hk0 ((h0 k).1 h.symm)
      rw [← Complex.ofReal_mul, mul_inv_cancel₀ (Real.rpow_pos_of_pos hpos _).ne', Complex.ofReal_one, one_mul]
  have h1 := hinv (fun x => ∑ y, torusKineticKernel N ε (x - y) * ∑ z, torusGreenKernel N ε (y - z) * f z) x
  simp only [hk] at h1
  exact_mod_cast h1.trans (hinv f x).symm

variable {ε : ℝ} {g : ℝ≥0∞} {lam : ℝ}

/-- `E[⟨f,φ⟩²] ≤ ⟨f,A⁻¹f⟩` on a torus of even side, in a uniform field, if `∑f = 0`. -/
theorem torus_secondMoment_le (hε : ε ∈ Set.Icc (0 : ℝ) (1 / 5)) (hgb : IsFerroParam g (-lam)) (h : ℝ) (hN : Even N) (f : TorusField N) (hf : ∑ x, f x = 0) :
    ∫ φ, (∑ x, f x * φ x) ^ 2 ∂(torusLaw N ε g lam 0 fun _ => h) ≤ ∑ x, ∑ y, f x * torusGreenKernel N ε (x - y) * f y := by
  have hP : IsProbabilityMeasure (torusLaw N ε g lam 0 fun _ => h) := (hasExpMoments_ferroLaw hgb.1 _ _ _).1
  refine (secondMoment_le_of_expIntegral_le (fun φ : TorusField N => ∑ x, f x * φ x) (by fun_prop) _ fun t => ?_).2
  have hsum : ∑ x, t * f x = 0 := by rw [← mul_sum, hf, mul_zero]
  have H := gaussianDomination ε hε g lam h hgb N hN fun y => ∑ z, torusGreenKernel N ε (y - z) * (t * f z)
  simp only [kinetic_green ε (fun x => t * f x) hsum] at H
  have h1 (φ : TorusField N) : ∑ x, t * f x * φ x = t * ∑ x, f x * φ x := by
    rw [mul_sum]
    exact sum_congr rfl fun x _ => mul_assoc _ _ _
  have h2 : (∑ x, (∑ z, torusGreenKernel N ε (x - z) * (t * f z)) * (t * f x)) / 2 = t ^ 2 / 2 * ∑ x, ∑ y, f x * torusGreenKernel N ε (x - y) * f y := by
    rw [mul_sum, sum_div]
    refine sum_congr rfl fun x _ => ?_
    rw [mul_sum, sum_mul, sum_div]
    exact sum_congr rfl fun y _ => by ring
  simpa only [h1, h2] using H

end Infrared

/-- **Lemma 5.9(i)** (`l.ferro.ir`, line 1078). -/
theorem infraredBoundTorus : Phi44Eps.InfraredBound.partTorus.Stmt := by
  intro ε hε g lam h hgb N _ hN
  have hμ : HasExpMoments (torusLaw N ε g lam 0 fun _ => h) := hasExpMoments_ferroLaw hgb.1 _ _ _
  refine ⟨hμ, fun f hf => ?_⟩
  have := hμ.1
  refine (variance_le_expectation_sq (Continuous.aestronglyMeasurable (by fun_prop))).trans ?_
  simpa only [Pi.pow_apply] using Infrared.torus_secondMoment_le hε hgb h hN f hf

end Phi44Eps.Proofs
