module

public import Phi44Eps.Statements.S1112.ScalingFacts
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Second moments of weighted source errors

Paper lines 4064–4070 and 4094–4098. The sum of the weights is bounded
uniformly, so a uniform second moment at each site bounds the second
moment of the weighted sum.
-/

public section

open MeasureTheory
open scoped ENNReal

namespace Phi44Eps.Proofs.AverageRates

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}

private theorem lintegral_pair_le (u : Ω → Site → ℝ)
    (hu : ∀ x, Measurable fun ω => u ω x) {M : ℝ≥0∞}
    (h : ∀ x, ∫⁻ ω, ENNReal.ofReal ((u ω x) ^ 2) ∂P ≤ M) (x y : Site) :
    ∫⁻ ω, ENNReal.ofReal |u ω x| * ENNReal.ofReal |u ω y| ∂P ≤ M := by
  calc
    _ ≤ ∫⁻ ω, (2 : ℝ≥0∞)⁻¹ * (ENNReal.ofReal ((u ω x) ^ 2) + ENNReal.ofReal ((u ω y) ^ 2)) ∂P := by
      refine lintegral_mono fun ω => ?_
      rw [← ENNReal.ofReal_mul (abs_nonneg _), ← ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _)]
      rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num, ← ENNReal.ofReal_inv_of_pos (by norm_num : (0 : ℝ) < 2), ← ENNReal.ofReal_mul (by positivity)]
      apply ENNReal.ofReal_le_ofReal
      nlinarith [sq_abs (u ω x), sq_abs (u ω y), sq_nonneg (|u ω x| - |u ω y|)]
    _ = (2 : ℝ≥0∞)⁻¹ * ((∫⁻ ω, ENNReal.ofReal ((u ω x) ^ 2) ∂P) +
        ∫⁻ ω, ENNReal.ofReal ((u ω y) ^ 2) ∂P) := by
      have hm : Measurable (fun ω => ENNReal.ofReal ((u ω x) ^ 2) + ENNReal.ofReal ((u ω y) ^ 2)) :=
        ((hu x).pow_const 2).ennreal_ofReal.add ((hu y).pow_const 2).ennreal_ofReal
      rw [lintegral_const_mul _ hm, lintegral_add_left ((hu x).pow_const 2).ennreal_ofReal]
    _ ≤ _ := by
      calc _ ≤ (2 : ℝ≥0∞)⁻¹ * (M + M) := mul_le_mul_right (add_le_add (h x) (h y)) _
           _ = M := by rw [← two_mul, ← mul_assoc, ENNReal.inv_mul_cancel (by norm_num) (by norm_num), one_mul]

theorem lintegral_weighted_sq_le (w : Site → ℝ≥0∞) (u : Ω → Site → ℝ)
    (hu : ∀ x, Measurable fun ω => u ω x) {M : ℝ≥0∞}
    (h : ∀ x, ∫⁻ ω, ENNReal.ofReal ((u ω x) ^ 2) ∂P ≤ M) :
    ∫⁻ ω, (∑' x, w x * ENNReal.ofReal |u ω x|) ^ 2 ∂P ≤ M * (∑' x, w x) ^ 2 := by
  have he (ω : Ω) : (∑' x, w x * ENNReal.ofReal |u ω x|) ^ 2 =
      ∑' x, ∑' y, (w x * w y) * (ENNReal.ofReal |u ω x| * ENNReal.ofReal |u ω y|) := by
    rw [pow_two, ← ENNReal.tsum_mul_right]
    refine tsum_congr fun x => ?_
    rw [← ENNReal.tsum_mul_left]
    exact tsum_congr fun y => by ring
  have hm (x y : Site) : Measurable fun ω => ENNReal.ofReal |u ω x| * ENNReal.ofReal |u ω y| :=
    (continuous_abs.measurable.comp (hu x)).ennreal_ofReal.mul (continuous_abs.measurable.comp (hu y)).ennreal_ofReal
  simp only [he]
  rw [lintegral_tsum fun x => (Measurable.tsum fun y => (hm x y).const_mul _).aemeasurable]
  simp only [lintegral_tsum fun y => ((hm _ y).const_mul _).aemeasurable, lintegral_const_mul _ (hm _ _)]
  calc
    _ ≤ ∑' x, ∑' y, (w x * w y) * M :=
      ENNReal.tsum_le_tsum fun x => ENNReal.tsum_le_tsum fun y => mul_le_mul_right (lintegral_pair_le u hu h x y) _
    _ = _ := by
      simp only [ENNReal.tsum_mul_right, ENNReal.tsum_mul_left]
      rw [pow_two, mul_comm M]

theorem sq_bound_of_lintegral {F : Ω → ℝ} (hF : Measurable F) {B : ℝ} (hB : 0 ≤ B)
    (h : ∫⁻ ω, ENNReal.ofReal (F ω ^ 2) ∂P ≤ ENNReal.ofReal B) :
    Integrable (fun ω => F ω ^ 2) P ∧ ∫ ω, F ω ^ 2 ∂P ≤ B := by
  have hm : AEStronglyMeasurable (fun ω => F ω ^ 2) P := (hF.pow_const 2).aestronglyMeasurable
  have hn := ae_of_all P fun ω => sq_nonneg (F ω)
  have hi : Integrable (fun ω => F ω ^ 2) P :=
    ⟨hm, (hasFiniteIntegral_iff_ofReal hn).2 (h.trans_lt ENNReal.ofReal_lt_top)⟩
  refine ⟨hi, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae hn hm]
  exact ENNReal.toReal_le_of_le_ofReal hB h

/-- A square bound for a sum of two nonnegative functions, in the lower integral. -/
theorem lintegral_add_sq_le {F G : Ω → ℝ≥0∞} (hF : Measurable F) (hG : Measurable G) :
    ∫⁻ ω, (F ω + G ω) ^ 2 ∂P ≤ 2 * ((∫⁻ ω, F ω ^ 2 ∂P) + ∫⁻ ω, G ω ^ 2 ∂P) := by
  have hb (x y : ℝ≥0∞) : (x + y) ^ 2 ≤ 2 * (x ^ 2 + y ^ 2) := by
    by_cases hx : x = ⊤
    · simp [hx]
    by_cases hy : y = ⊤
    · simp [hy]
    refine (ENNReal.toReal_le_toReal (ENNReal.pow_ne_top (ENNReal.add_ne_top.2 ⟨hx, hy⟩)) (ENNReal.mul_ne_top (by norm_num) (ENNReal.add_ne_top.2 ⟨ENNReal.pow_ne_top hx, ENNReal.pow_ne_top hy⟩))).1 ?_
    rw [ENNReal.toReal_mul, ENNReal.toReal_add (ENNReal.pow_ne_top hx) (ENNReal.pow_ne_top hy),
        ENNReal.toReal_pow, ENNReal.toReal_pow, ENNReal.toReal_pow, ENNReal.toReal_add hx hy]
    norm_num
    nlinarith [sq_nonneg (x.toReal - y.toReal)]
  refine (lintegral_mono fun ω => hb (F ω) (G ω)).trans_eq ?_
  have hm : Measurable (fun ω => F ω ^ 2 + G ω ^ 2) := (hF.pow_const 2).add (hG.pow_const 2)
  rw [lintegral_const_mul _ hm, lintegral_add_left (hF.pow_const 2)]

/-- Bounds for products of real random variables with second moments.
The strictly positive scale can be chosen to be the common rate. -/
theorem integral_abs_mul_le {F G : Ω → ℝ} (hF : Measurable F) (hG : Measurable G)
    {d A B : ℝ} (hd : 0 < d)
    (hFs : Integrable (fun ω => F ω ^ 2) P) (hGs : Integrable (fun ω => G ω ^ 2) P)
    (hFB : ∫ ω, F ω ^ 2 ∂P ≤ A * d ^ 2) (hGB : ∫ ω, G ω ^ 2 ∂P ≤ B) :
    Integrable (fun ω => |F ω * G ω|) P ∧
      ∫ ω, |F ω * G ω| ∂P ≤ (A + B) / 2 * d := by
  have hp := ((memLp_two_iff_integrable_sq hF.aestronglyMeasurable).2 hFs).integrable_mul
    ((memLp_two_iff_integrable_sq hG.aestronglyMeasurable).2 hGs)
  have hmaj (ω : Ω) : |F ω * G ω| ≤ (F ω ^ 2 / d + d * G ω ^ 2) / 2 := by
    rw [abs_mul]
    apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 2)).2
    have h := sq_nonneg (|F ω| - d * |G ω|)
    rw [← sq_abs (F ω), ← sq_abs (G ω)]
    have he : |F ω| ^ 2 / d + d * |G ω| ^ 2 = (|F ω| ^ 2 + d ^ 2 * |G ω| ^ 2) / d := by field_simp
    rw [he]
    apply (le_div_iff₀ hd).2
    nlinarith
  refine ⟨hp.abs, (integral_mono hp.abs ((hFs.div_const d).add (hGs.const_mul d) |>.div_const 2) hmaj).trans ?_⟩
  rw [integral_div]
  change (∫ ω, F ω ^ 2 / d + d * G ω ^ 2 ∂P) / 2 ≤ _
  rw [integral_add (hFs.div_const _) (hGs.const_mul _), integral_div, integral_const_mul]
  have h1 := (div_le_div_iff_of_pos_right hd).2 hFB
  field_simp [hd.ne'] at h1 ⊢
  nlinarith

end Phi44Eps.Proofs.AverageRates
