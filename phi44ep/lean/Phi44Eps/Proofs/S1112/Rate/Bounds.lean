module

public import Phi44Eps.Proofs.S1112.Rate.Pair
public import Phi44Eps.Proofs.S1112.Rate.Squares
import Phi44Eps.Proofs.S9.BackwardPath.Extension

/-!
# Bounds for the random errors

Paper lines 4064–4066. The weighted observation difference and the
polynomial in the amplitude each have a second moment of the required
order.
-/

public section

open MeasureTheory
open scoped ENNReal

namespace Phi44Eps.Proofs.AverageRates

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
variable {ε R a : ℝ} {g : ℝ≥0∞}

theorem measurable_discrepancy {k : Ω → Field} (hk : Measurable k)
    {h : Ω → Space → ℝ} (hh : ∀ x, Measurable fun ω => h ω x) (z : Site) :
    Measurable fun ω => sourceDiscrepancy ε R (k ω) (h ω) z := by
  unfold sourceDiscrepancy
  exact (((measurable_pi_apply z).comp hk).const_mul (R ^ ((3 + alphaExp ε) / 2))).sub (hh (scaledSite R z))

theorem measurable_observationError {k : Ω → Field} (hk : Measurable k)
    {h : Ω → Space → ℝ} (hh : ∀ x, Measurable fun ω => h ω x) (f : Space → ℝ) :
    Measurable fun ω => observationError ε g R a f (k ω) (h ω) := by
  unfold observationError
  exact Measurable.tsum fun z => ((continuous_abs.measurable.comp (measurable_discrepancy (ε := ε) (R := R) hk hh z)).ennreal_ofReal).const_mul (influenceWeight ε g R a f z)

theorem observationError_sq_le {k : Ω → Field} (hk : Measurable k)
    {h : Ω → Space → ℝ} (hh : ∀ x, Measurable fun ω => h ω x)
    {f : Space → ℝ} {C W d : ℝ} (hC : 0 ≤ C) (hW : 0 ≤ W)
    (hw : ∑' z, influenceWeight ε g R a f z ≤ ENNReal.ofReal W)
    (hb : ∀ z, ∫⁻ ω, ENNReal.ofReal (|sourceDiscrepancy ε R (k ω) (h ω) z| ^ (2 : ℝ)) ∂P ≤ ENNReal.ofReal (C * d ^ (2 : ℝ))) :
    ∫⁻ ω, (observationError ε g R a f (k ω) (h ω)) ^ 2 ∂P ≤ ENNReal.ofReal (C * W ^ 2 * d ^ 2) := by
  have hb' (z : Site) : ∫⁻ ω, ENNReal.ofReal (sourceDiscrepancy ε R (k ω) (h ω) z ^ 2) ∂P ≤ ENNReal.ofReal (C * d ^ 2) := by
    simpa only [Real.rpow_two, sq_abs] using hb z
  unfold observationError
  refine (lintegral_weighted_sq_le (influenceWeight ε g R a f) (fun ω z => sourceDiscrepancy ε R (k ω) (h ω) z)
    (fun z => measurable_discrepancy hk hh z) hb').trans ?_
  refine (mul_le_mul_right (pow_le_pow_left₀ zero_le hw 2) _).trans_eq ?_
  rw [← ENNReal.ofReal_pow hW, ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  ring

theorem amplitude_power_sq_le [IsProbabilityMeasure P] {A : Ω → ℝ}
    (hA : Measurable A) (hA0 : ∀ ω, 0 ≤ A ω) {a C : ℝ} (ha : 0 ≤ a) (hC : 0 ≤ C)
    (hb : ∫⁻ ω, ENNReal.ofReal (A ω ^ (160 : ℝ)) ∂P ≤ ENNReal.ofReal C) :
    ∫⁻ ω, ENNReal.ofReal (((1 + a + A ω) ^ 80) ^ 2) ∂P ≤
      ENNReal.ofReal ((2 + a) ^ 160 * (1 + C)) := by
  have hp (ω : Ω) : 1 + a + A ω ≤ (2 + a) * max 1 (A ω) := by
    rcases le_total (A ω) 1 with h | h
    · rw [max_eq_left h]; linarith
    · rw [max_eq_right h]; nlinarith [mul_nonneg ha (sub_nonneg.2 h)]
  have he (ω : Ω) : ((1 + a + A ω) ^ 80) ^ 2 ≤ (2 + a) ^ 160 * (1 + A ω ^ 160) := by
    rw [← pow_mul]
    norm_num
    refine (pow_le_pow_left₀ (by linarith [hA0 ω]) (hp ω) 160).trans ?_
    rw [mul_pow]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rcases le_total (A ω) 1 with h | h
    · rw [max_eq_left h, one_pow]; exact le_add_of_nonneg_right (pow_nonneg (hA0 ω) 160)
    · rw [max_eq_right h]; linarith
  calc
    _ ≤ ∫⁻ ω, ENNReal.ofReal ((2 + a) ^ 160 * (1 + A ω ^ 160)) ∂P :=
      lintegral_mono fun ω => ENNReal.ofReal_le_ofReal (he ω)
    _ = ENNReal.ofReal ((2 + a) ^ 160) * (1 + ∫⁻ ω, ENNReal.ofReal (A ω ^ 160) ∂P) := by
      simp only [ENNReal.ofReal_mul (by positivity : 0 ≤ (2 + a) ^ (160 : ℕ)), ENNReal.ofReal_add zero_le_one (pow_nonneg (hA0 _) _), ENNReal.ofReal_one]
      have hm : Measurable fun ω => 1 + ENNReal.ofReal (A ω ^ 160) := ((hA.pow_const 160).ennreal_ofReal).const_add _
      rw [lintegral_const_mul _ hm, lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one]
    _ ≤ _ := by
      have hb' : ∫⁻ ω, ENNReal.ofReal (A ω ^ 160) ∂P ≤ ENNReal.ofReal C := by
        convert hb using 1
        congr 1
        funext ω
        rw [← Real.rpow_natCast]
        norm_num
      refine (mul_le_mul_right (add_le_add le_rfl hb') _).trans_eq ?_
      rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one hC, ← ENNReal.ofReal_mul (by positivity)]

/-- Combining the three errors of the comparison at two lengths. -/
theorem combined_sq_bound {F : Ω → ℝ} (hFm : Measurable F) {D E G : Ω → ℝ≥0∞}
    (hDm : Measurable D) (hEm : Measurable E) (hGm : Measurable G)
    {A B d e : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hd : 0 ≤ d) (he : 0 ≤ e)
    (hD : ∫⁻ ω, D ω ^ 2 ∂P ≤ ENNReal.ofReal (A * d ^ 2))
    (hE : ∫⁻ ω, E ω ^ 2 ∂P ≤ ENNReal.ofReal (A * e ^ 2))
    (hG : ∫⁻ ω, G ω ^ 2 ∂P ≤ ENNReal.ofReal (B * (d + e) ^ 2))
    (h : ∀ᵐ ω ∂P, ENNReal.ofReal |F ω| ≤ D ω + E ω + G ω) :
    Integrable (fun ω => F ω ^ 2) P ∧ ∫ ω, F ω ^ 2 ∂P ≤ (4 * A + 2 * B) * (d + e) ^ 2 := by
  apply sq_bound_of_lintegral hFm (by positivity)
  have h2 := lintegral_add_sq_le (P := P) (hDm.add hEm) hGm
  have h1 := lintegral_add_sq_le (P := P) hDm hEm
  calc
    _ ≤ ∫⁻ ω, (D ω + E ω + G ω) ^ 2 ∂P := by
      apply lintegral_mono_ae
      filter_upwards [h] with ω hω
      rw [← sq_abs (F ω), ENNReal.ofReal_pow (abs_nonneg _)]
      exact pow_le_pow_left₀ zero_le hω 2
    _ ≤ 2 * (2 * ((∫⁻ ω, D ω ^ 2 ∂P) + (∫⁻ ω, E ω ^ 2 ∂P)) + ∫⁻ ω, G ω ^ 2 ∂P) :=
      h2.trans (mul_le_mul_right (add_le_add h1 le_rfl) _)
    _ ≤ 2 * (2 * (ENNReal.ofReal (A * d ^ 2) + ENNReal.ofReal (A * e ^ 2)) + ENNReal.ofReal (B * (d + e) ^ 2)) :=
      mul_le_mul_right (add_le_add (mul_le_mul_right (add_le_add hD hE) _) hG) _
    _ ≤ _ := by
      rw [← ENNReal.ofReal_add (by positivity) (by positivity), show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num,
        ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2),
        ← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
      apply ENNReal.ofReal_le_ofReal
      nlinarith [mul_nonneg hA (mul_nonneg hd he)]

end Phi44Eps.Proofs.AverageRates
