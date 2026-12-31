module

public import Phi44Eps.Defs.S5.Moments
public import Phi44Eps.Proofs.S1314.UniformField.Partition
import Phi44Eps.Proofs.Foundations.FerroLaw.Probability
import Phi44Eps.Proofs.S5.FieldCovariance.Basic
import Mathlib.Probability.Moments.Covariance

/-!
# Jensen's inequality for two ferromagnets on the same finite set

Paper `paper/phi44eps.tex`, lines 4752–4764. With `Z(J,h) = partitionIntegral g b J h`,
`log Z(K,h') ≥ log Z(J,h) + E_{J,h}[½⟨φ,(K-J)φ⟩ + ⟨h'-h,φ⟩]`. If the fields are uniform and all spins have the mean `m`, the expectation is `½ ∑ (K-J)(x,y) (m² + cov(φ(x),φ(y))) + |X|(h'-h)m`.
The first proof is that of `log_partitionIntegral_le` in `S1314/UniformField/Partition.lean`, with two fields.
-/

public section

open Finset MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace Phi44Eps.Proofs.PressureComparison

open UniformField

variable {X : Type} [Fintype X] {g : ℝ≥0∞}

private theorem log_partition_jensen (hg : 0 < g) (b : ℝ) (J K : Matrix X X ℝ) (h h' : X → ℝ) :
    Real.log (partitionIntegral g b J h) + ∫ φ, ferroExponent (K - J) (h' - h) φ ∂ferroLaw g b J h ≤ Real.log (partitionIntegral g b K h') := by
  have hJ : 0 < partitionIntegral g b J h := integral_exp_ferroExponent_pos hg b J h
  have hE (φ : X → ℝ) : ferroExponent K h' φ = ferroExponent J h φ + ferroExponent (K - J) (h' - h) φ := by
    simp only [ferroExponent, Matrix.sub_apply, Pi.sub_apply, sub_mul, sum_sub_distrib]
    ring
  set a := ∫ φ, ferroExponent (K - J) (h' - h) φ ∂ferroLaw g b J h with ha
  have hi := integrable_mul_exp_ferroExponent hg b J h (continuous_ferroExponent (K - J) (h' - h)) (expBounded_ferroExponent (K - J) (h' - h))
  have hi0 := integrable_exp_ferroExponent hg b J h
  have e1 : ∫ φ, ferroExponent (K - J) (h' - h) φ * Real.exp (ferroExponent J h φ) ∂ferroRef g b X = a * partitionIntegral g b J h := by
    rw [ha, integral_ferroLaw hg, partitionIntegral, div_mul_cancel₀ _ (integral_exp_ferroExponent_pos hg b J h).ne']
  have h2 : Real.exp a * partitionIntegral g b J h ≤ partitionIntegral g b K h' := by
    calc Real.exp a * partitionIntegral g b J h
        = ∫ φ, (Real.exp a * (1 - a) * Real.exp (ferroExponent J h φ) +
            Real.exp a * (ferroExponent (K - J) (h' - h) φ * Real.exp (ferroExponent J h φ))) ∂ferroRef g b X := by
          rw [integral_add (hi0.const_mul _) (hi.const_mul _), integral_const_mul, integral_const_mul, e1, partitionIntegral]
          ring
      _ ≤ partitionIntegral g b K h' := by
          refine integral_mono ((hi0.const_mul _).add (hi.const_mul _)) (integrable_exp_ferroExponent hg b K h') fun φ => ?_
          have h3 := Real.add_one_le_exp (ferroExponent (K - J) (h' - h) φ - a)
          have e2 : Real.exp (ferroExponent K h' φ) = Real.exp a * Real.exp (ferroExponent J h φ) * Real.exp (ferroExponent (K - J) (h' - h) φ - a) := by
            rw [hE φ, ← Real.exp_add, ← Real.exp_add]
            congr 1
            ring
          have h4 := mul_le_mul_of_nonneg_left h3 (mul_pos (Real.exp_pos a) (Real.exp_pos (ferroExponent J h φ))).le
          simp only [e2]
          linarith only [h4]
  have h5 := Real.log_le_log (mul_pos (Real.exp_pos _) hJ) h2
  rw [Real.log_mul (Real.exp_pos _).ne' hJ.ne', Real.log_exp] at h5
  linarith

/-- The energy in a law in which all spins have the mean `m`. -/
private theorem integral_exponent (hg : 0 < g) (b : ℝ) (J A : Matrix X X ℝ) (h s : ℝ) {m : ℝ} (hm : ∀ x, fieldMean (ferroLaw g b J fun _ => h) x = m) :
    ∫ φ, ferroExponent A (fun _ => s) φ ∂(ferroLaw g b J fun _ => h) =
      (∑ x, ∑ y, A x y * (m ^ 2 + fieldCov (ferroLaw g b J fun _ => h) x y)) / 2 + Fintype.card X * (s * m) := by
  have hP := isProbabilityMeasure_ferroLaw hg b J fun _ => h
  have hL := FieldCovariance.memLp_apply hg b J fun _ => h
  have hi (x y : X) : Integrable (fun φ : X → ℝ => φ x * φ y) (ferroLaw g b J fun _ => h) := (hL x).integrable_mul (hL y)
  have hi1 (x : X) : Integrable (fun φ : X → ℝ => φ x) (ferroLaw g b J fun _ => h) := (hL x).integrable one_le_two
  have e2 (x y : X) : ∫ φ, φ x * φ y ∂(ferroLaw g b J fun _ => h) = m ^ 2 + fieldCov (ferroLaw g b J fun _ => h) x y := by
    have h1 := covariance_eq_sub (hL x) (hL y)
    have hx := hm x
    have hy := hm y
    rw [fieldMean] at hx hy
    rw [hx, hy] at h1
    rw [fieldCov, h1]
    simp only [Pi.mul_apply]
    ring
  have hq (x y : X) : Integrable (fun φ : X → ℝ => A x y * φ x * φ y) (ferroLaw g b J fun _ => h) := by
    simpa only [mul_assoc] using (hi x y).const_mul (A x y)
  simp only [ferroExponent]
  rw [integral_add ((integrable_finsetSum _ fun x _ => integrable_finsetSum _ fun y _ => hq x y).div_const 2) (integrable_finsetSum _ fun x _ => (hi1 x).const_mul s),
    integral_div, integral_finsetSum _ fun x _ => integrable_finsetSum _ fun y _ => hq x y, integral_finsetSum _ fun x _ => (hi1 x).const_mul s]
  congr 1
  · congr 1
    refine sum_congr rfl fun x _ => ?_
    rw [integral_finsetSum _ fun y _ => hq x y]
    refine sum_congr rfl fun y _ => ?_
    simp only [mul_assoc]
    rw [integral_const_mul, e2]
  · have e (x : X) : ∫ φ, s * φ x ∂(ferroLaw g b J fun _ => h) = s * m := by
      rw [integral_const_mul, ← hm x, fieldMean]
    simp only [e, sum_const, card_univ, nsmul_eq_mul]

/-- Jensen's inequality for uniform fields, if all spins have the mean `m`. -/
theorem log_partition_uniform (hg : 0 < g) (b : ℝ) (J K : Matrix X X ℝ) (h h' : ℝ) {m : ℝ} (hm : ∀ x, fieldMean (ferroLaw g b J fun _ => h) x = m) :
    Real.log (partitionIntegral g b J fun _ => h) + ((∑ x, ∑ y, (K x y - J x y) * (m ^ 2 + fieldCov (ferroLaw g b J fun _ => h) x y)) / 2 +
      Fintype.card X * ((h' - h) * m)) ≤ Real.log (partitionIntegral g b K fun _ => h') := by
  have h1 := log_partition_jensen hg b J K (fun _ => h) fun _ => h'
  have h2 := integral_exponent hg b J (K - J) h (h' - h) hm
  simp only [Matrix.sub_apply] at h2
  rw [← h2]
  exact h1

end Phi44Eps.Proofs.PressureComparison
