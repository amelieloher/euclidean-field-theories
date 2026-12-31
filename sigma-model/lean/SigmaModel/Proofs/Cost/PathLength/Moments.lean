module

public import SigmaModel.Defs.Cost.Path
public import Mathlib.Analysis.MeanInequalitiesPow
public import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
public import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp

/-!
# Spatial moment estimates, L5074–L5077 and L5083

Hölder over the history and the normalized counting measure on the test square.
-/

public section

open MeasureTheory
open scoped ENNReal

namespace SigmaModel.CostPathLength

theorem eLpNorm_real_mul {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {p : ℝ} (hp : 0 < p) {f g : Ω → ℝ} (hf : AEStronglyMeasurable f μ)
    (hg : AEStronglyMeasurable g μ) :
    eLpNorm (fun ω => f ω * g ω) (ENNReal.ofReal p) μ ≤
      eLpNorm f (ENNReal.ofReal (2 * p)) μ * eLpNorm g (ENNReal.ofReal (2 * p)) μ := by
  let : ENNReal.HolderTriple (ENNReal.ofReal (2 * p)) (ENNReal.ofReal (2 * p))
      (ENNReal.ofReal p) := ⟨by
    rw [← ENNReal.ofReal_inv_of_pos (by positivity : 0 < 2 * p),
      ← ENNReal.ofReal_add (by positivity : 0 ≤ (2 * p)⁻¹) (by positivity),
      ← ENNReal.ofReal_inv_of_pos hp]
    congr 1
    field_simp
    norm_num⟩
  exact eLpNorm_smul_le_mul_eLpNorm hf hg

theorem costSpatialMoment_eq {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {p : ℝ} (hp : 0 < p) (Q : Finset ι) (f : ι → Ω → ℝ)
    (hf : ∀ x ∈ Q, AEStronglyMeasurable (f x) μ) :
    costSpatialMoment μ p Q f =
      ((Q.card : ℝ≥0∞)⁻¹ * ∑ x ∈ Q, eLpNorm (f x) (ENNReal.ofReal p) μ ^ p) ^ p⁻¹ := by
  unfold costSpatialMoment
  congr 2
  apply Finset.sum_congr rfl
  intro x hx
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by simpa using hp)
    ENNReal.ofReal_ne_top (hf x hx), ENNReal.toReal_ofReal hp.le, one_div,
    ← ENNReal.rpow_mul, inv_mul_cancel₀ hp.ne', ENNReal.rpow_one]
  congr 1
  funext ω
  rw [← ofReal_norm, Real.norm_eq_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hp.le]

/-- A spatial average of lower moments is bounded by a higher spatial moment. -/
theorem spatial_square_mean {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {p : ℝ} (hp : 1 ≤ p) (Q : Finset ι) (hQ : Q.Nonempty) (f : ι → Ω → ℝ)
    (hf : ∀ x ∈ Q, AEStronglyMeasurable (f x) μ) :
    (Q.card : ℝ≥0∞)⁻¹ * ∑ x ∈ Q, eLpNorm (f x) (ENNReal.ofReal (4 * p)) μ ^ 2 ≤
      costSpatialMoment μ (4 * p) Q f ^ 2 := by
  have hp' : 0 < 4 * p := by positivity
  rw [costSpatialMoment_eq hp' Q f hf, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
  norm_num only [Nat.cast_ofNat]
  have he : (4 * p)⁻¹ * 2 = (2 * p)⁻¹ := by field_simp; ring
  rw [he]
  apply (ENNReal.le_rpow_inv_iff (show 0 < 2 * p by positivity)).mpr
  have hw : (∑ x ∈ Q, (Q.card : ℝ≥0∞)⁻¹) = 1 := by
    rw [Finset.sum_const, nsmul_eq_mul, ENNReal.mul_inv_cancel]
    · exact_mod_cast hQ.card_ne_zero
    · simp
  have hj := ENNReal.rpow_arith_mean_le_arith_mean_rpow Q
    (fun _ => (Q.card : ℝ≥0∞)⁻¹)
    (fun x => eLpNorm (f x) (ENNReal.ofReal (4 * p)) μ ^ (2 : ℝ)) hw
    (show 1 ≤ 2 * p by linarith)
  have hpow (r : ℝ≥0∞) : (r ^ (2 : ℕ)) ^ (2 * p) = r ^ (4 * p) := by
    rw [← ENNReal.rpow_two, ← ENNReal.rpow_mul, show (2 : ℝ) * (2 * p) = 4 * p by ring]
  simp only [← Finset.mul_sum, ENNReal.rpow_two, hpow] at hj
  exact hj

/-- Hölder for an averaged directional-length defect. The higher moment of
the coefficient is taken over both the sites of the square and the histories. -/
theorem spatial_sq_mul_bound {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {p : ℝ} (hp : 1 ≤ p) (Q : Finset ι) (hQ : Q.Nonempty)
    (f D : ι → Ω → ℝ) (hf : ∀ x ∈ Q, AEStronglyMeasurable (f x) μ)
    (hD : ∀ x ∈ Q, AEStronglyMeasurable (D x) μ) {K : ℝ≥0∞}
    (hbound : ∀ x ∈ Q, eLpNorm (D x) (ENNReal.ofReal (2 * p)) μ ≤ K) :
    eLpNorm (fun ω => (Q.card : ℝ)⁻¹ * ∑ x ∈ Q, f x ω ^ 2 * D x ω)
      (ENNReal.ofReal p) μ ≤ costSpatialMoment μ (4 * p) Q f ^ 2 * K := by
  have hp' : 0 < p := by linarith
  have hcoeff : ‖(Q.card : ℝ)⁻¹‖ₑ = (Q.card : ℝ≥0∞)⁻¹ := by
    rw [Real.enorm_eq_ofReal (by positivity), ENNReal.ofReal_inv_of_pos (by
      exact_mod_cast hQ.card_pos)]
    simp
  change eLpNorm ((Q.card : ℝ)⁻¹ •
    (fun ω => ∑ x ∈ Q, f x ω ^ 2 * D x ω)) (ENNReal.ofReal p) μ ≤ _
  rw [eLpNorm_const_smul, hcoeff]
  have hb (x : ι) (hx : x ∈ Q) :
      eLpNorm (fun ω => f x ω ^ 2 * D x ω) (ENNReal.ofReal p) μ ≤
        eLpNorm (f x) (ENNReal.ofReal (4 * p)) μ ^ 2 * K := by
    have h := eLpNorm_real_mul hp' ((hf x hx).pow 2) (hD x hx)
    have he := eLpNorm_norm_rpow (p := ENNReal.ofReal (2 * p)) (f x) (hf x hx)
      (show (0 : ℝ) < 2 by norm_num)
    have he' : (fun ω => ‖f x ω‖ ^ (2 : ℝ)) = fun ω => f x ω ^ 2 := by
      funext ω
      rw [Real.rpow_two, Real.norm_eq_abs, sq_abs]
    rw [he', ENNReal.rpow_two, ← ENNReal.ofReal_mul (by positivity : 0 ≤ 2 * p),
      show 2 * p * 2 = 4 * p by ring] at he
    change eLpNorm (fun ω => f x ω ^ 2 * D x ω) _ μ ≤
      eLpNorm (fun ω => f x ω ^ 2) _ μ * _ at h
    rw [he] at h
    exact h.trans (by gcongr; exact hbound x hx)
  calc
    _ ≤ (Q.card : ℝ≥0∞)⁻¹ * ∑ x ∈ Q,
      eLpNorm (fun ω => f x ω ^ 2 * D x ω) (ENNReal.ofReal p) μ := by
      gcongr
      have he : (fun ω => ∑ x ∈ Q, f x ω ^ 2 * D x ω) =
          ∑ x ∈ Q, fun ω => f x ω ^ 2 * D x ω := by
        funext ω
        rw [Finset.sum_apply]
      rw [he]
      exact eLpNorm_sum_le (ENNReal.one_le_ofReal.mpr hp)
    _ ≤ (Q.card : ℝ≥0∞)⁻¹ * ∑ x ∈ Q,
      eLpNorm (f x) (ENNReal.ofReal (4 * p)) μ ^ 2 * K :=
      by gcongr; exact hb _ (by assumption)
    _ ≤ _ := by
      rw [← Finset.sum_mul, ← mul_assoc]
      gcongr
      exact spatial_square_mean hp Q hQ f hf

end SigmaModel.CostPathLength
