module

public import SigmaModel.Proofs.Loc.Chords.Moments
public import Mathlib.Analysis.MeanInequalitiesPow
public import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp

/-! Weighted norms for removing the chord factor in L4276–L4281.
The finite sum is estimated in the measure with density |f|^p. -/

public section

open MeasureTheory
open scoped ENNReal

namespace SigmaModel.LiftChordProof

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

theorem weighted_test_memLp {p : ℝ} (hp : 0 < p) {f : Ω → ℝ}
    (hf : MemLp f (ENNReal.ofReal (2 * p)) μ) :
    MemLp (fun x => |f x| ^ p) 2 μ ∧
      eLpNorm (fun x => |f x| ^ p) 2 μ = eLpNorm f (ENNReal.ofReal (2 * p)) μ ^ p := by
  have he := eLpNorm_norm_rpow (μ := μ) (p := (2 : ℝ≥0∞)) f hf.aestronglyMeasurable hp
  rw [← ENNReal.ofReal_ofNat (n := 2), ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)] at he
  rw [ENNReal.ofReal_ofNat] at he
  simp only [Real.norm_eq_abs] at he
  refine ⟨?_, he⟩
  rw [memLp_iff, he]
  exact ENNReal.rpow_lt_top_of_nonneg hp.le hf.eLpNorm_ne_top

theorem weighted_product_norm {p : ℝ} (hp : 0 < p) {f Y : Ω → ℝ}
    (hf : Measurable f) (hY : Measurable Y) :
    eLpNorm (fun x => Y x * f x) (ENNReal.ofReal p) μ =
      locMoment μ p (fun x => |f x| ^ p) Y := by
  change eLpNorm (Y * f) (ENNReal.ofReal p) μ = _
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (ENNReal.ofReal_pos.mpr hp).ne'
    ENNReal.ofReal_ne_top (hY.mul hf).aestronglyMeasurable,
    ENNReal.toReal_ofReal hp.le, one_div, locMoment]
  congr 1
  apply lintegral_congr
  intro x
  change ‖Y x * f x‖ₑ ^ p = _
  rw [← ofReal_norm, Real.norm_eq_abs, abs_mul, ENNReal.ofReal_mul (abs_nonneg _),
    ENNReal.mul_rpow_of_nonneg _ _ hp.le, ← ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _)
      hp.le, mul_comm]

theorem power_integral_eq {p : ℝ} (hp : 0 < p) {f : Ω → ℝ} (hf : Measurable f) :
    (∫⁻ x, ENNReal.ofReal (|f x| ^ p) ∂μ) = eLpNorm f (ENNReal.ofReal p) μ ^ p := by
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (ENNReal.ofReal_pos.mpr hp).ne'
    ENNReal.ofReal_ne_top hf.aestronglyMeasurable, ENNReal.toReal_ofReal hp.le, one_div,
    ENNReal.rpow_inv_rpow hp.ne']
  apply lintegral_congr
  intro x
  rw [← ofReal_norm, Real.norm_eq_abs, ← ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hp.le]

/-- Convert a weighted power bound to the Lp norm of the squared test times f. -/
theorem squared_product_bound {p A E : ℝ} (hp : 1 ≤ p) (hA : 0 ≤ A) (hE : 0 ≤ E)
    {f Y : Ω → ℝ} (hf : Measurable f) (hY : Measurable Y)
    (hf₂ : MemLp f (ENNReal.ofReal (2 * p)) μ)
    (h : (∫⁻ x, ENNReal.ofReal (|f x| ^ p) * ENNReal.ofReal |Y x| ^ (2 * p) ∂μ) ≤
      ENNReal.ofReal A * (∫⁻ x, ENNReal.ofReal (|f x| ^ p) ∂μ) +
        ENNReal.ofReal E * eLpNorm (fun x => |f x| ^ p) 2 μ) :
    eLpNorm (fun x => Y x ^ 2 * f x) (ENNReal.ofReal p) μ ≤
      ENNReal.ofReal (A ^ p⁻¹) * eLpNorm f (ENNReal.ofReal p) μ +
      ENNReal.ofReal (E ^ p⁻¹) * eLpNorm f (ENNReal.ofReal (2 * p)) μ := by
  have hp₀ : 0 < p := by linarith
  rw [weighted_product_norm hp₀ hf (hY.pow_const 2), locMoment]
  have he : ∀ x, ENNReal.ofReal |Y x ^ 2| ^ p = ENNReal.ofReal |Y x| ^ (2 * p) := by
    intro x
    rw [abs_pow, ENNReal.ofReal_pow (abs_nonneg _), ← ENNReal.rpow_natCast,
      ← ENNReal.rpow_mul]
    norm_num
  simp only [he]
  rw [power_integral_eq hp₀ hf, (weighted_test_memLp hp₀ hf₂).2] at h
  refine (ENNReal.rpow_le_rpow h (inv_nonneg.mpr hp₀.le)).trans ?_
  refine (ENNReal.rpow_add_le_add_rpow _ _ (inv_nonneg.mpr hp₀.le)
    (inv_le_one_of_one_le₀ hp)).trans_eq ?_
  simp only [ENNReal.mul_rpow_of_nonneg _ _ (inv_nonneg.mpr hp₀.le),
    ENNReal.rpow_rpow_inv hp₀.ne', ← ENNReal.ofReal_rpow_of_nonneg hA (inv_nonneg.mpr hp₀.le),
    ← ENNReal.ofReal_rpow_of_nonneg hE (inv_nonneg.mpr hp₀.le)]

/-- A finite weighted sum of squared observables controls the clipped sum to power one
or two. The index family includes the constant term when one is present. -/
theorem clipped_sum_bound {I : Type*} [Fintype I] {p s M : ℝ} (hp : 1 ≤ p)
    (hs : 1 ≤ s) (hM : 0 ≤ M) (w : I → ℝ) (Y : I → Ω → ℝ)
    (hw : ∀ i, 0 ≤ w i)
    (hZ : ∀ x, 1 ≤ ∑ i, w i * Y i x) (hmass : ∑ i, w i ≤ M)
    {f : Ω → ℝ} (hf : Measurable f) (hYm : ∀ i, Measurable (Y i))
    (B : ℝ≥0∞) (hB : B ≠ ∞)
    (hb : ∀ i, eLpNorm (fun x => Y i x ^ 2 * f x) (ENNReal.ofReal p) μ ≤ B)
    (r : ℕ) (hr : r = 1 ∨ r = 2) :
    let z := fun x => min s (∑ i, w i * Y i x) ^ r * f x
    MemLp z (ENNReal.ofReal p) μ ∧
      eLpNorm z (ENNReal.ofReal p) μ ≤ ENNReal.ofReal (M ^ 2) * B := by
  classical
  intro z
  let Z := fun x => ∑ i, w i * Y i x
  let U := fun x => ∑ i, w i * Y i x ^ 2
  have hzm : Measurable z := by
    dsimp [z]
    exact ((measurable_const.min (Finset.measurable_sum _ fun i _ =>
      measurable_const.mul (hYm i))).pow_const r).mul hf
  have hsq (x : Ω) : Z x ^ 2 ≤ M * U x := by
    have h := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul Finset.univ
      (r := fun i => w i * Y i x) (f := w) (g := fun i => w i * Y i x ^ 2)
      (fun i _ => hw i) (fun i _ => mul_nonneg (hw i) (sq_nonneg _))
      (fun i _ => by ring_nf; exact le_rfl)
    exact h.trans (mul_le_mul_of_nonneg_right hmass
      (Finset.sum_nonneg fun i _ => mul_nonneg (hw i) (sq_nonneg _)))
  have hnorm : eLpNorm z (ENNReal.ofReal p) μ ≤
      eLpNorm (fun x => M * (U x * f x)) (ENNReal.ofReal p) μ := by
    apply eLpNorm_mono_ae hzm.aestronglyMeasurable
    filter_upwards [] with x
    change |min s (Z x) ^ r * f x| ≤ |M * (U x * f x)|
    simp only [abs_mul]
    have hmin : 1 ≤ min s (Z x) := le_min hs (hZ x)
    have hU : 0 ≤ U x := Finset.sum_nonneg fun i _ => mul_nonneg (hw i) (sq_nonneg _)
    rw [abs_of_nonneg hM, abs_of_nonneg hU]
    rw [abs_of_nonneg (pow_nonneg (by linarith) _)]
    rw [← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
    refine le_trans ?_ (hsq x)
    rcases hr with rfl | rfl
    · simpa only [pow_one] using (min_le_right s (Z x)).trans
        (by nlinarith [hZ x] : Z x ≤ Z x ^ 2)
    · exact pow_le_pow_left₀ (by linarith) (min_le_right _ _) _
  have hsum : eLpNorm (fun x => U x * f x) (ENNReal.ofReal p) μ ≤ ENNReal.ofReal M * B := by
    have he : (fun x => U x * f x) = ∑ i, fun x => w i * (Y i x ^ 2 * f x) := by
      funext x
      simp only [U, Finset.sum_mul, mul_assoc, Finset.sum_apply]
    rw [he]
    have hp' : 1 ≤ ENNReal.ofReal p := by
      simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hp
    refine (eLpNorm_sum_le hp').trans ?_
    calc
      _ ≤ ∑ i, ENNReal.ofReal (w i) * B := by
        apply Finset.sum_le_sum
        intro i _
        change eLpNorm (w i • (fun x => Y i x ^ 2 * f x)) _ _ ≤ _
        rw [eLpNorm_const_smul, Real.enorm_eq_ofReal (hw i)]
        exact mul_le_mul_right (hb i) _
      _ = ENNReal.ofReal (∑ i, w i) * B := by
        rw [← Finset.sum_mul, ENNReal.ofReal_sum_of_nonneg (fun i _ => hw i)]
      _ ≤ _ := mul_le_mul_left (ENNReal.ofReal_le_ofReal hmass) _
  have hfinal : eLpNorm z (ENNReal.ofReal p) μ ≤ ENNReal.ofReal (M ^ 2) * B := by
    refine hnorm.trans ?_
    change eLpNorm (M • (fun x => U x * f x)) _ _ ≤ _
    rw [eLpNorm_const_smul, Real.enorm_eq_ofReal hM, ENNReal.ofReal_pow hM, pow_two, mul_assoc]
    exact mul_le_mul_right hsum _
  exact ⟨hfinal.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hB.lt_top), hfinal⟩

end SigmaModel.LiftChordProof
