module

public import Phi44Eps.Defs.S5.Moments
public import Phi44Eps.Proofs.S1314.UniformField.Partition
public import Mathlib.Analysis.Calculus.Deriv.Basic
import Phi44Eps.Proofs.Foundations.FerroLaw.Derivative
import Phi44Eps.Proofs.S5.FieldCovariance.Basic
import Phi44Eps.Proofs.S5.Griffiths.Moments
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# The mean of the sum of the spins is the derivative of `log Z` in the uniform field

Paper `paper/phi44eps.tex`, line 4641: the mean of `X = ∑_x φ(x)` in the field `h` is `∂_h log E[e^{hX}]`.

* `hasDerivAt_log_partitionIntegral`: the derivative of `log Z(h)` is the sum of the means;
* `integral_exp_mul_sum`: `E_0[e^{hX}] = Z(h)/Z(0)`;
* `fieldMean_nonneg`, `fieldMean_mono`: for `h ≥ 0` the means are nonnegative and do not decrease in `h`.
-/

public section

open Finset MeasureTheory
open scoped ENNReal

namespace Phi44Eps.Proofs.UniformLeeYang

open UniformField

section Derivative

variable {X : Type*} [Fintype X] {g : ℝ≥0∞}

private theorem ferroExponent_uniform (J : Matrix X X ℝ) (h : ℝ) (φ : X → ℝ) : ferroExponent J (fun _ => h) φ = h * ∑ x, φ x + ferroExponent J 0 φ := by
  simp only [ferroExponent, Pi.zero_apply, zero_mul, sum_const_zero, add_zero, mul_sum]
  ring

/-- The derivative of `log Z` in the uniform field is the sum of the means. -/
theorem hasDerivAt_log_partitionIntegral (hg : 0 < g) (b : ℝ) (J : Matrix X X ℝ) (h : ℝ) :
    HasDerivAt (fun h : ℝ => Real.log (partitionIntegral g b J fun _ => h)) (∑ x, fieldMean (ferroLaw g b J fun _ => h) x) h := by
  have h1 := hasDerivAt_integral_mul_exp hg b (J := fun _ => J) (h := fun s _ => s) (J' := 0) (h' := fun _ => 1) (s₀ := h)
    (fun x y => hasDerivAt_const h (J x y)) (fun _ => hasDerivAt_id h) (F := fun _ => 1) continuous_const (expBounded_const 1)
  simp only [one_mul] at h1
  have hZ : 0 < partitionIntegral g b J fun _ => h := integral_exp_ferroExponent_pos hg b J _
  refine (h1.log hZ.ne').congr_deriv ?_
  have e (φ : X → ℝ) : ferroExponent 0 (fun _ => 1) φ = ∑ x, φ x := by simp [ferroExponent]
  simp only [e, fieldMean]
  rw [← integral_finsetSum _ fun x _ => integrable_ferroLaw hg b J _ (continuous_apply x) (FieldCovariance.expBounded_apply x), integral_ferroLaw hg]

/-- `E_0[e^{hX}] = Z(h)/Z(0)`. -/
theorem integral_exp_mul_sum (hg : 0 < g) (b : ℝ) (J : Matrix X X ℝ) (h : ℝ) :
    ∫ φ, Real.exp (h * ∑ x, φ x) ∂ferroLaw g b J 0 = (partitionIntegral g b J fun _ => h) / partitionIntegral g b J 0 := by
  rw [integral_ferroLaw hg]
  simp only [← Real.exp_add, ← ferroExponent_uniform, partitionIntegral]

end Derivative

section Monotone

variable {X : Type} [Fintype X] {g : ℝ≥0∞} {b : ℝ} {J : Matrix X X ℝ}

omit [Fintype X] in
private theorem spinMoment_one (μ : Measure (X → ℝ)) (x : X) : spinMoment μ univ (fun _ : Fin 1 => x) = fieldMean μ x := by
  simp [spinMoment, fieldMean]

theorem fieldMean_nonneg (hgb : IsFerroParam g b) (hJ : IsFerromagnetic J) (x : X) {h : ℝ} (hh : 0 ≤ h) : 0 ≤ fieldMean (ferroLaw g b J fun _ => h) x := by
  rw [← spinMoment_one]
  exact (griffithsInequalities_ferroLaw hgb.1 b hJ (fun _ => hh) 1 0 (fun _ => x) Fin.elim0).1

theorem fieldMean_mono (hgb : IsFerroParam g b) (hJ : IsFerromagnetic J) (x : X) : MonotoneOn (fun h : ℝ => fieldMean (ferroLaw g b J fun _ => h) x) (Set.Ici 0) := by
  intro h hh h' _ hle
  simp only [← spinMoment_one]
  exact spinMoment_mono hgb hJ hJ (fun _ => hh) le_rfl (fun _ _ => le_rfl) (fun _ => hle) _

end Monotone

end Phi44Eps.Proofs.UniformLeeYang
