module

public import SigmaModel.Proofs.Exp.WeightFactor.Normalization
public import SigmaModel.Proofs.Exp.WeightFactor.SmoothMatrix

/-! # Uniform resolvent-entry perturbation including the integration variable (L7073–L7078). -/

public section

namespace SigmaModel.WeightFactor

open ObsWindow

variable {V : Type} [DecidableEq V] {A D d : V → V → ℝ} {cs Cs a r t : ℝ}

/-- Every shifted lower spectral bound retains the same inverse-linear decay. -/
theorem shifted_inverse_bound (hc : 0 < cs) {v : ℝ} (hv : 0 ≤ v) :
    (cs+v)⁻¹ ≤ (min cs 1)⁻¹/(1+v) := by
  let c := min cs 1
  have hc' : 0 < c := lt_min hc zero_lt_one
  have hcv : c*(1+v) ≤ cs+v := by
    have h := mul_le_of_le_one_left hv (min_le_right cs 1)
    dsimp [c] at *
    linarith [min_le_left cs 1]
  rw [div_eq_mul_inv,← mul_inv]
  exact (inv_le_inv₀ (by linarith) (by positivity : 0 < c*(1+v))).2 hcv

/-- Both covariance and defect perturbations have a common inverse-linear bound in the
resolvent variable. -/
theorem window_decay_difference (hA : IsWindowPrecision A d cs Cs a r)
    (hD : IsWindowPrecision D d cs Cs a r) (hc : 0 < cs) (ht : 0 ≤ t)
    (hAD : ∀ i j, |A i j-D i j| ≤ t) {B : ℝ} (hB : 0 ≤ B)
    (hDb : ∀ i j, |D i j| ≤ B) (E : Finset V) (v : ℝ) (hv : 0 ≤ v) (x y : V) :
    |windowCov A d E r v x y-windowCov D d E r v x y| ≤
      ((E.card : ℝ)^2 * ((min cs 1)⁻¹)^2)*t/(1+v) ∧
    |windowDefect A d E r v x y-windowDefect D d E r v x y| ≤
      ((E.card : ℝ)*((min cs 1)⁻¹+max 1 B*(E.card : ℝ)^2*((min cs 1)⁻¹)^2))*t/(1+v) := by
  let c := (min cs 1)⁻¹
  have hc₀ : 0 ≤ c := inv_nonneg.mpr (le_min hc.le zero_le_one)
  let N : ℝ := E.card
  have hN : 0 ≤ N := by dsimp [N]; positivity
  have hv₁ : 0 < 1+v := by linarith
  have hi : (cs+v)⁻¹ ≤ c/(1+v) := shifted_inverse_bound hc hv
  have hisq : ((cs+v)⁻¹)^2 ≤ c^2/(1+v)^2 := by
    rw [← div_pow]
    exact pow_le_pow_left₀ (by positivity) hi 2
  have hden : (1+v)⁻¹ ^ 2 ≤ (1+v)⁻¹ := by
    rw [pow_two]
    exact mul_le_of_le_one_right (by positivity) (inv_le_one_of_one_le₀ (by linarith))
  have hvB : B+v ≤ max 1 B*(1+v) := by
    have h1 := le_max_right 1 B
    have h2 := le_max_left 1 B
    nlinarith [mul_le_mul_of_nonneg_right h2 hv]
  constructor
  · refine (windowCov_difference hA hD hc ht hAD E v hv x y).trans ?_
    change N^2 * ((cs+v)⁻¹)^2 * t ≤ N^2*c^2*t/(1+v)
    calc
      _ ≤ N^2*(c^2/(1+v)^2)*t :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hisq (sq_nonneg _)) ht
      _ = (N^2*c^2*t)*((1+v)⁻¹)^2 := by field_simp
      _ ≤ _ := by
        rw [div_eq_mul_inv]
        exact mul_le_mul_of_nonneg_left hden (by positivity)
  · refine (windowDefect_difference hA hD hc ht hAD hB hDb E v hv x y).trans ?_
    change N*(t*(cs+v)⁻¹+(B+v)*(N^2*((cs+v)⁻¹)^2*t)) ≤
      N*(c+max 1 B*N^2*c^2)*t/(1+v)
    calc
      _ ≤ N*(t*(c/(1+v))+(max 1 B*(1+v))*(N^2*(c^2/(1+v)^2)*t)) := by
        apply mul_le_mul_of_nonneg_left _ hN
        exact add_le_add (mul_le_mul_of_nonneg_left hi ht)
          (mul_le_mul hvB (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hisq (sq_nonneg _)) ht) (by positivity) (by positivity))
      _ = _ := by field_simp

end SigmaModel.WeightFactor
