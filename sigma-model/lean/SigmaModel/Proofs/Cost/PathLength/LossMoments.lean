module

public import SigmaModel.Proofs.Cost.PathLength.Moments

/-!
# Spatial Hölder for the discarded rotations, L5083–L5085
-/

public section

open MeasureTheory
open scoped ENNReal

namespace SigmaModel.CostPathLength

theorem spatial_mono {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {p : ℝ} (hp : 0 ≤ p) (Q : Finset ι) {f g : ι → Ω → ℝ}
    (h : ∀ x ∈ Q, ∀ ω, |f x ω| ≤ |g x ω|) :
    costSpatialMoment μ p Q f ≤ costSpatialMoment μ p Q g := by
  unfold costSpatialMoment
  apply ENNReal.rpow_le_rpow _ (inv_nonneg.mpr hp)
  apply mul_le_mul_of_nonneg_left _ bot_le
  apply Finset.sum_le_sum
  intro x hx
  apply lintegral_mono
  intro ω
  exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (abs_nonneg _) (h x hx ω) hp)

theorem spatial_const_le {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {p : ℝ} (hp : 0 < p) (Q : Finset ι) (hQ : Q.Nonempty)
    (f : ι → Ω → ℝ) (C : ℝ) (hC : 0 ≤ C) (h : ∀ x ∈ Q, ∀ ω, |f x ω| ≤ C) :
    costSpatialMoment μ p Q f ≤ ENNReal.ofReal C := by
  refine (spatial_mono hp.le Q (g := fun _ _ => C) (fun x hx ω => by
    rw [abs_of_nonneg hC]; exact h x hx ω)).trans_eq ?_
  unfold costSpatialMoment
  simp only [abs_of_nonneg hC, lintegral_const, measure_univ, mul_one,
    Finset.sum_const, nsmul_eq_mul, ← mul_assoc]
  have hc : (Q.card : ℝ≥0∞) ≠ 0 := by exact_mod_cast hQ.card_ne_zero
  rw [ENNReal.inv_mul_cancel hc (by simp), one_mul,
    ← ENNReal.ofReal_rpow_of_nonneg hC hp.le, ENNReal.rpow_rpow_inv hp.ne']

/-- Spatial moments respect multiplication by a constant. -/
theorem spatial_smul {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {p : ℝ} (hp : 0 < p) (Q : Finset ι) (f : ι → Ω → ℝ)
    (hf : ∀ x ∈ Q, AEStronglyMeasurable (f x) μ) (a : ℝ) (ha : 0 ≤ a) :
    costSpatialMoment μ p Q (fun x ω => a * f x ω) =
      ENNReal.ofReal a * costSpatialMoment μ p Q f := by
  have hmeas (x : ι) (hx : x ∈ Q) : AEStronglyMeasurable (fun ω => a * f x ω) μ :=
    aestronglyMeasurable_const.mul (hf x hx)
  rw [costSpatialMoment_eq hp Q _ hmeas,
    costSpatialMoment_eq hp Q f hf]
  have he (x : ι) : eLpNorm (fun ω => a * f x ω) (ENNReal.ofReal p) μ =
      ENNReal.ofReal a * eLpNorm (f x) (ENNReal.ofReal p) μ := by
    change eLpNorm (a • f x) _ μ = _
    rw [eLpNorm_const_smul, Real.enorm_eq_ofReal ha]
  simp only [he, ENNReal.mul_rpow_of_nonneg _ _ hp.le, ← Finset.mul_sum]
  rw [mul_left_comm, ENNReal.mul_rpow_of_nonneg _ _ (inv_nonneg.mpr hp.le),
    ENNReal.rpow_rpow_inv hp.ne']

/-- A sitewise multiplying factor with a uniform history moment costs its
bound and twice the spatial moment order of the coefficient. -/
theorem spatial_mul_uniform {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {p : ℝ} (hp : 0 < p) (Q : Finset ι) (f g : ι → Ω → ℝ)
    (hf : ∀ x ∈ Q, AEStronglyMeasurable (f x) μ)
    (hg : ∀ x ∈ Q, AEStronglyMeasurable (g x) μ) (K : ℝ≥0∞)
    (hK : ∀ x ∈ Q, eLpNorm (g x) (ENNReal.ofReal (2 * p)) μ ≤ K) :
    costSpatialMoment μ p Q (fun x ω => f x ω * g x ω) ≤
      costSpatialMoment μ (2 * p) Q f * K := by
  have hmeas (x : ι) (hx : x ∈ Q) : AEStronglyMeasurable (fun ω => f x ω * g x ω) μ :=
    (hf x hx).mul (hg x hx)
  rw [costSpatialMoment_eq hp Q _ hmeas,
    costSpatialMoment_eq (show 0 < 2 * p by positivity) Q f hf]
  have hb (x : ι) (hx : x ∈ Q) :
      eLpNorm (fun ω => f x ω * g x ω) (ENNReal.ofReal p) μ ≤
        eLpNorm (f x) (ENNReal.ofReal (2 * p)) μ * K :=
    (eLpNorm_real_mul hp (hf x hx) (hg x hx)).trans (by gcongr; exact hK x hx)
  calc
    _ ≤ ((Q.card : ℝ≥0∞)⁻¹ * ∑ x ∈ Q,
      (eLpNorm (f x) (ENNReal.ofReal (2 * p)) μ * K) ^ p) ^ p⁻¹ := by
        gcongr
        exact hb _ (by assumption)
    _ = (((Q.card : ℝ≥0∞)⁻¹ * ∑ x ∈ Q,
      eLpNorm (f x) (ENNReal.ofReal (2 * p)) μ ^ p) ^ p⁻¹) * K := by
        simp only [ENNReal.mul_rpow_of_nonneg _ _ hp.le, ← Finset.sum_mul]
        rw [← mul_assoc, ENNReal.mul_rpow_of_nonneg _ _ (inv_nonneg.mpr hp.le),
          ENNReal.rpow_rpow_inv hp.ne']
    _ ≤ _ := by
      have hcard : (Q.card : ℝ≥0∞) ≠ 0 ∨ Q = ∅ := by
        by_cases h : Q = ∅
        · exact Or.inr h
        · exact Or.inl (by exact_mod_cast (Finset.nonempty_iff_ne_empty.mpr h).card_ne_zero)
      rcases hcard with hcard | rfl
      · have hw : ∑ _x ∈ Q, (Q.card : ℝ≥0∞)⁻¹ = 1 := by
          rw [Finset.sum_const, nsmul_eq_mul, ENNReal.mul_inv_cancel hcard (by simp)]
        have he := ENNReal.rpow_arith_mean_le_arith_mean_rpow Q
          (fun _ => (Q.card : ℝ≥0∞)⁻¹) (fun x => eLpNorm (f x) (ENNReal.ofReal (2 * p)) μ ^ p)
          hw (by norm_num : (1 : ℝ) ≤ 2)
        have hpow (r : ℝ≥0∞) : (r ^ p) ^ (2 : ℝ) = r ^ (2 * p) := by
          rw [← ENNReal.rpow_mul, mul_comm]
        simp only [← Finset.mul_sum, hpow] at he
        have h' := ENNReal.rpow_le_rpow he (show 0 ≤ (2 * p)⁻¹ by positivity)
        rw [← ENNReal.rpow_mul, show (2 : ℝ) * (2 * p)⁻¹ = p⁻¹ by field_simp] at h'
        gcongr
      · simp [ENNReal.zero_rpow_of_pos (inv_pos.mpr hp)]

end SigmaModel.CostPathLength

