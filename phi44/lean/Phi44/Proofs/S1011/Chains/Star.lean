module

public import Phi44.Defs.S1011.Chains
import Mathlib.Analysis.Calculus.MeanValue

/-! Growth and integrability of an observable in the star norm (paper line 3513). -/

open Finset MeasureTheory

namespace Phi44.Proofs

variable {X : Type*} [Fintype X] [DecidableEq X]
variable {F : (X → ℝ) → ℝ} {f : X → X → ℝ}

private theorem chains_fderiv_sites (φ v : X → ℝ) :
    fderiv ℝ F φ v = ∑ x, v x * sitePartial x F φ := by
  have he : (∑ x : X, v x • Pi.single x (1 : ℝ)) = v := by
    ext y
    simp [Pi.single_apply]
  conv_lhs => rw [← he]
  simp only [map_sum, map_smul, smul_eq_mul, sitePartial]

/-- The star bound implies the growth condition for the gradient identity. -/
public theorem chains_star_exp_gradient (hf : IsStarBound F f) : HasExpGradient F := by
  obtain ⟨hF, h₀, h⟩ := hf
  have hsum : 0 ≤ starSum f := sum_nonneg fun x _ => sum_nonneg fun z _ => h₀ x z
  refine ⟨hF.differentiable (by norm_num), ⟨starSum f, 4, fun φ => ?_⟩⟩
  apply ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hsum (Real.exp_nonneg _))
  intro v
  rw [Real.norm_eq_abs, chains_fderiv_sites]
  calc
    _ ≤ ∑ x, |v x * sitePartial x F φ| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ x, ∑ z, f x z * Real.exp (4 * ‖φ‖) * ‖v‖ := by
      apply sum_le_sum
      intro x _
      rw [abs_mul, ← sum_mul]
      have hv : |v x| ≤ ‖v‖ := by simpa only [Real.norm_eq_abs] using norm_le_pi_norm v x
      have hφ (z) : |φ z| ≤ ‖φ‖ := by simpa only [Real.norm_eq_abs] using norm_le_pi_norm φ z
      have hh := (h x φ).trans (sum_le_sum fun z _ =>
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
          (mul_le_mul_of_nonneg_left (hφ z) (by norm_num))) (h₀ x z))
      rw [mul_comm _ ‖v‖]
      exact mul_le_mul hv hh (abs_nonneg _) (norm_nonneg _)
    _ = _ := by simp only [starSum, ← sum_mul]

/-- Along the segment from zero to the field, all growth factors are bounded at the endpoint. -/
public theorem chains_star_sub_zero (hf : IsStarBound F f) (φ : X → ℝ) :
    |F φ - F 0| ≤ ∑ x, ∑ z, f x z * (|φ x| * Real.exp (4 * |φ z|)) := by
  obtain ⟨hF, h₀, h⟩ := hf
  let g (t : ℝ) := F (t • φ)
  have hg (t : ℝ) : HasDerivAt g (fderiv ℝ F (t • φ) φ) t := by
    have hl : HasDerivAt (fun s : ℝ => s • φ) φ t := by
      simpa only [id_eq, one_smul] using (hasDerivAt_id t).smul_const φ
    exact (hF.differentiable (by norm_num) _).hasFDerivAt.comp_hasDerivAt t hl
  have hh := norm_image_sub_le_of_norm_deriv_le_segment_01'
    (fun t _ => (hg t).hasDerivWithinAt)
    (C := ∑ x, ∑ z, f x z * (|φ x| * Real.exp (4 * |φ z|))) (fun t ht => by
      rw [Real.norm_eq_abs, chains_fderiv_sites]
      refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun x _ => ?_)
      rw [abs_mul]
      refine (mul_le_mul_of_nonneg_left (h x (t • φ)) (abs_nonneg _)).trans ?_
      rw [mul_sum]
      apply sum_le_sum
      intro z _
      rw [Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_nonneg ht.1,
        show |φ x| * (f x z * Real.exp (4 * (t * |φ z|))) =
          f x z * (|φ x| * Real.exp (4 * (t * |φ z|))) by ring]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
          (mul_le_of_le_one_left (abs_nonneg _) ht.2.le) (by norm_num))) (abs_nonneg _)) (h₀ x z))
  simpa only [g, one_smul, zero_smul, Real.norm_eq_abs] using hh

private theorem chains_star_exponential_majorant (hf : IsStarBound F f) (φ : X → ℝ) :
    |F φ - F 0| ≤ ∑ x, ∑ z, f x z *
      ((Real.exp (8 * |φ x|) + Real.exp (8 * |φ z|)) / 2) := by
  refine (chains_star_sub_zero hf φ).trans (sum_le_sum fun x _ => sum_le_sum fun z _ => ?_)
  apply mul_le_mul_of_nonneg_left _ (hf.2.1 _ _)
  have hx : |φ x| ≤ Real.exp (4 * |φ x|) :=
    (show |φ x| ≤ 4 * |φ x| + 1 by linarith only [abs_nonneg (φ x)]).trans
      (Real.add_one_le_exp _)
  refine (mul_le_mul_of_nonneg_right hx (Real.exp_nonneg _)).trans ?_
  have hsq (u : X) : Real.exp (4 * |φ u|) ^ 2 = Real.exp (8 * |φ u|) := by
    rw [pow_two, ← Real.exp_add]
    congr 1
    ring
  linarith only [sq_nonneg (Real.exp (4 * |φ x|) - Real.exp (4 * |φ z|)), hsq x, hsq z]

/-- The star estimate at a single marginal, assuming the sitewise eighth exponential moment. -/
public theorem chains_star_integral {μ : Measure (X → ℝ)} [IsProbabilityMeasure μ]
    {CH : ℝ} (hM : ∀ x, (∫⁻ φ, ENNReal.ofReal (Real.exp (8 * |φ x|)) ∂μ) ≤ ENNReal.ofReal CH)
    (hf : IsStarBound F f) :
    Integrable F μ ∧ |(∫ φ, F φ ∂μ) - F 0| ≤ CH * starSum f := by
  let E (x : X) (φ : X → ℝ) := Real.exp (8 * |φ x|)
  have hp (x φ) : 0 ≤ E x φ := Real.exp_nonneg _
  have hE (x) : Measurable (E x) := by dsimp [E]; fun_prop
  have hi (x) : Integrable (E x) μ := by
    have ho := integrable_toReal_of_lintegral_ne_top (μ := μ)
      (ENNReal.measurable_ofReal.comp (hE x)).aemeasurable
      ((hM x).trans_lt ENNReal.ofReal_lt_top).ne
    have he : (fun φ => ((ENNReal.ofReal ∘ E x) φ).toReal) = E x :=
      funext fun φ => ENNReal.toReal_ofReal (hp x φ)
    rwa [he] at ho
  have hCe (x) : ∫ φ, E x φ ∂μ ≤ max 0 CH := by
    have hh := hM x
    change (∫⁻ φ, ENNReal.ofReal (E x φ) ∂μ) ≤ _ at hh
    rw [← ofReal_integral_eq_lintegral_ofReal (hi x) (ae_of_all _ (hp x))] at hh
    exact (ENNReal.ofReal_le_ofReal_iff (le_max_left 0 CH)).mp
      (hh.trans (ENNReal.ofReal_le_ofReal (le_max_right 0 CH)))
  have hCe' (x) : ∫ φ, E x φ ∂μ ≤ CH := by
    have hOne : 1 ≤ ∫ φ, E x φ ∂μ := by
      simpa using integral_mono (integrable_const (1 : ℝ)) (hi x)
        (fun φ => Real.one_le_exp (by positivity : 0 ≤ 8 * |φ x|))
    have hCH : 0 ≤ CH := by
      by_contra! h
      rw [max_eq_left h.le] at hCe
      linarith only [hOne, hCe x]
    simpa only [max_eq_right hCH] using hCe x
  let W (x z : X) (φ : X → ℝ) := f x z * ((E x φ + E z φ) / 2)
  have hW (x z) : Integrable (W x z) μ :=
    (((hi x).add (hi z)).div_const 2).const_mul _
  have hWW (x) : Integrable (fun φ => ∑ z, W x z φ) μ :=
    integrable_finsetSum _ (fun z _ => hW x z)
  have hSum : Integrable (fun φ => ∑ x, ∑ z, W x z φ) μ :=
    integrable_finsetSum _ (fun x _ => hWW x)
  have hF0 : Integrable (fun φ => F φ - F 0) μ :=
    hSum.mono' (hf.1.continuous.sub continuous_const).aestronglyMeasurable
      (ae_of_all _ fun φ => by simpa only [Real.norm_eq_abs] using chains_star_exponential_majorant hf φ)
  have hF : Integrable F μ := by
    have he : ((fun φ => F φ - F 0) + fun _ => F 0) = F := funext fun φ => sub_add_cancel (F φ) (F 0)
    rw [← he]
    exact hF0.add (integrable_const (F 0))
  refine ⟨hF, ?_⟩
  rw [← show (∫ φ, F φ - F 0 ∂μ) = (∫ φ, F φ ∂μ) - F 0 by
    rw [integral_sub hF (integrable_const _), integral_const]; simp]
  refine abs_integral_le_integral_abs.trans
    ((integral_mono hF0.abs hSum (chains_star_exponential_majorant hf)).trans ?_)
  rw [integral_finsetSum _ (fun x _ => hWW x)]
  unfold starSum
  rw [mul_sum]
  refine sum_le_sum fun x _ => ?_
  rw [integral_finsetSum _ (fun z _ => hW x z), mul_sum]
  refine sum_le_sum fun z _ => ?_
  rw [show (∫ φ, W x z φ ∂μ) =
      f x z * (((∫ φ, E x φ ∂μ) + ∫ φ, E z φ ∂μ) / 2) by
    unfold W
    rw [integral_const_mul, integral_div, integral_add (hi x) (hi z)]]
  rw [mul_comm CH]
  exact mul_le_mul_of_nonneg_left (by linarith only [hCe' x, hCe' z]) (hf.2.1 x z)

end Phi44.Proofs
