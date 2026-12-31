module

public import Phi44Eps.Statements.S8.GaussianCutoff
import Phi44Eps.Proofs.S5.KernelBounds.Heat
import Phi44Eps.Proofs.S8.Cutoff.ExpMoment
import Phi44Eps.Proofs.S8.Cutoff.Kernel
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# The moments of `P_R⁰`

The target is `gaussianProfileMoments` (`paper/phi44eps.tex`, line 2489). The paper differentiates the characteristic function. Here `P_R⁰` has the exponential moments
`∫ e^{±z_k/5} dP_R⁰ ≤ 2` for `R ≥ 1`, and these bound all moments.
-/

public section

open MeasureTheory Set

namespace Phi44Eps.Proofs

namespace Cutoff

/-- The rate of a weight in one coordinate at the length `R ≥ 1`. -/
private theorem expRate_single_le {R : ℝ} (hR : 1 ≤ R) (i : Fin 3) {a : ℝ} (ha : a ^ 2 = (1 / (5 * R)) ^ 2) :
    R ^ 2 * expRate (Pi.single i a) ≤ 1 / 10 := by
  have hR0 : 0 < R := one_pos.trans_le hR
  have hrate : expRate (Pi.single i a) = 2 * (Real.cosh a - 1) := by
    rw [expRate, Finset.sum_eq_single i (fun k _ hk => by rw [Pi.single_eq_of_ne hk, Real.cosh_zero, sub_self, mul_zero])
      (fun h => absurd (Finset.mem_univ i) h), Pi.single_eq_same]
  have hR2 : R ^ 2 * a ^ 2 = 1 / 25 := by
    rw [ha]
    field_simp
    norm_num
  have ha1 : a ^ 2 ≤ 1 / 25 := by
    rw [← hR2]
    exact le_mul_of_one_le_left (sq_nonneg a) (one_le_pow₀ hR)
  have hcosh : Real.cosh a - 1 ≤ a ^ 2 := by
    have h1 := Real.cosh_le_exp_half_sq a
    have h2 := Real.add_one_le_exp (-(a ^ 2 / 2))
    have h3 : Real.exp (-(a ^ 2 / 2)) * Real.exp (a ^ 2 / 2) = 1 := by rw [← Real.exp_add]; simp
    have h4 := mul_le_mul_of_nonneg_right h2 (Real.exp_pos (a ^ 2 / 2)).le
    rw [h3] at h4
    have h5 : Real.exp (a ^ 2 / 2) ≤ 2 := by
      have := mul_le_mul_of_nonneg_right (by linarith : (1 / 2 : ℝ) ≤ -(a ^ 2 / 2) + 1) (Real.exp_pos (a ^ 2 / 2)).le
      linarith
    have h6 := mul_le_mul_of_nonneg_left h5 (by positivity : 0 ≤ a ^ 2 / 2)
    linarith
  rw [hrate]
  have := mul_le_mul_of_nonneg_left hcosh (sq_nonneg R)
  linarith

private theorem expWeight_single (i : Fin 3) (a : ℝ) (x : Site) : expWeight (Pi.single i a) x = Real.exp (a * x i) := by
  rw [expWeight, Finset.sum_eq_single i (fun k _ hk => by rw [Pi.single_eq_of_ne hk, zero_mul]) (fun h => absurd (Finset.mem_univ i) h),
    Pi.single_eq_same]

/-- Powers of the distance are bounded by the exponential weights. -/
private theorem norm_scaledSite_pow_le {R : ℝ} (hR : 0 < R) (k : ℕ) (x : Site) :
    ‖scaledSite R x‖ ^ k ≤ 15 ^ k * k.factorial *
      ∑ i, (expWeight (Pi.single i (1 / (5 * R))) x + expWeight (Pi.single i (-(1 / (5 * R)))) x) := by
  have hterm (i : Fin 3) : (|(x i : ℝ)| / R) ^ k ≤ 5 ^ k * k.factorial *
      (expWeight (Pi.single i (1 / (5 * R))) x + expWeight (Pi.single i (-(1 / (5 * R)))) x) := by
    have h0 : 0 ≤ |(x i : ℝ)| / (5 * R) := by positivity
    have h1 := Real.pow_div_factorial_le_exp _ h0 k
    rw [div_le_iff₀ (by positivity)] at h1
    have h2 : Real.exp (|(x i : ℝ)| / (5 * R)) ≤ expWeight (Pi.single i (1 / (5 * R))) x + expWeight (Pi.single i (-(1 / (5 * R)))) x := by
      rw [expWeight_single, expWeight_single]
      rcases abs_cases (x i : ℝ) with h | h <;> rw [h.1]
      · rw [show (x i : ℝ) / (5 * R) = 1 / (5 * R) * x i by ring]
        exact le_add_of_nonneg_right (Real.exp_pos _).le
      · rw [show -(x i : ℝ) / (5 * R) = -(1 / (5 * R)) * x i by ring]
        exact le_add_of_nonneg_left (Real.exp_pos _).le
    calc (|(x i : ℝ)| / R) ^ k = 5 ^ k * (|(x i : ℝ)| / (5 * R)) ^ k := by
          rw [← mul_pow]
          congr 1
          field_simp
      _ ≤ 5 ^ k * (Real.exp (|(x i : ℝ)| / (5 * R)) * k.factorial) := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ ≤ 5 ^ k * ((expWeight (Pi.single i (1 / (5 * R))) x + expWeight (Pi.single i (-(1 / (5 * R)))) x) * k.factorial) := by gcongr
      _ = _ := by ring
  have hnorm : ‖scaledSite R x‖ ≤ ∑ i, |(x i : ℝ)| / R := by
    rw [scaledSite, norm_smul, Real.norm_of_nonneg (inv_pos.mpr hR).le, ← Finset.sum_div, div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_left (KernelBounds.siteNorm_le_sum x) (inv_pos.mpr hR).le
  obtain ⟨j, -, hj⟩ := Finset.exists_max_image Finset.univ (fun i : Fin 3 => |(x i : ℝ)| / R) Finset.univ_nonempty
  have hmax : ∑ i, |(x i : ℝ)| / R ≤ 3 * (|(x j : ℝ)| / R) := by
    refine (Finset.sum_le_card_nsmul _ _ _ hj).trans_eq ?_
    simp
  calc ‖scaledSite R x‖ ^ k ≤ (3 * (|(x j : ℝ)| / R)) ^ k := pow_le_pow_left₀ (norm_nonneg _) (hnorm.trans hmax) k
    _ = 3 ^ k * (|(x j : ℝ)| / R) ^ k := mul_pow _ _ _
    _ ≤ 3 ^ k * ∑ i, (|(x i : ℝ)| / R) ^ k := by
        gcongr
        exact Finset.single_le_sum (f := fun i => (|(x i : ℝ)| / R) ^ k) (fun i _ => by positivity) (Finset.mem_univ j)
    _ ≤ 3 ^ k * ∑ i, 5 ^ k * k.factorial * (expWeight (Pi.single i (1 / (5 * R))) x + expWeight (Pi.single i (-(1 / (5 * R)))) x) := by
        gcongr with i _
        exact hterm i
    _ = _ := by
        rw [← Finset.mul_sum, show (15 : ℝ) ^ k = 3 ^ k * 5 ^ k by rw [← mul_pow]; norm_num]
        ring

section

variable {ε : ℝ} (hε : 0 ≤ ε) (hε1 : ε ≤ 1 / 5) {R : ℝ}
include hε hε1

private theorem sum_moment_le (hR : 1 ≤ R) (k : ℕ) (s : Finset Site) :
    ∑ x ∈ s, cutMass ε R * gaussianCutKernel ε R x * ‖scaledSite R x‖ ^ k ≤ 12 * (15 ^ k * k.factorial) := by
  have hR0 : 0 < R := one_pos.trans_le hR
  have hd := cutMass_pos hε hε1 hR0
  have hw (i : Fin 3) {a : ℝ} (ha : a ^ 2 = (1 / (5 * R)) ^ 2) :
      cutMass ε R * ∑ x ∈ s, gaussianCutKernel ε R x * expWeight (Pi.single i a) x ≤ 2 := by
    have h := mul_le_mul_of_nonneg_left ((gaussianCutKernel_nonneg_and_sum_le hε hε1 hR0 (expRate_single_le hR i ha)).2 s) hd.le
    refine h.trans_eq ?_
    field_simp
  calc _ ≤ ∑ x ∈ s, cutMass ε R * gaussianCutKernel ε R x * (15 ^ k * k.factorial *
        ∑ i, (expWeight (Pi.single i (1 / (5 * R))) x + expWeight (Pi.single i (-(1 / (5 * R)))) x)) :=
        Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (norm_scaledSite_pow_le hR0 k x)
          (mul_nonneg hd.le (gaussianCutKernel_nonneg hε hε1 hR0 x))
    _ = 15 ^ k * k.factorial * ∑ i : Fin 3, (cutMass ε R * ∑ x ∈ s, gaussianCutKernel ε R x * expWeight (Pi.single i (1 / (5 * R))) x +
        cutMass ε R * ∑ x ∈ s, gaussianCutKernel ε R x * expWeight (Pi.single i (-(1 / (5 * R)))) x) := by
        simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun x _ => ?_
        ring
    _ ≤ 15 ^ k * k.factorial * ∑ _i : Fin 3, (2 + 2 : ℝ) := by
        gcongr with i _
        · exact hw i rfl
        · exact hw i (neg_sq _)
    _ = _ := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        push_cast
        ring

end

end Cutoff

open Cutoff

/-- **The moments of `P_R⁰`** (`Phi44Eps.GaussianProfileMoments.Stmt`, line 2489). -/
theorem gaussianProfileMoments : Phi44Eps.GaussianProfileMoments.Stmt := by
  intro k
  refine ⟨12 * (15 ^ k * k.factorial), fun ε hε hε1 R hR => ?_⟩
  have hR0 : 0 < R := one_pos.trans_le hR
  have hd := cutMass_pos hε hε1 hR0
  have hp (x : Site) : 0 ≤ cutMass ε R * gaussianCutKernel ε R x := mul_nonneg hd.le (gaussianCutKernel_nonneg hε hε1 hR0 x)
  have hone := (hasSum_gaussianCutKernel hε hε1 hR0).mul_left (cutMass ε R)
  rw [mul_inv_cancel₀ hd.ne'] at hone
  have hg0 (x : Site) : 0 ≤ cutMass ε R * gaussianCutKernel ε R x * ‖scaledSite R x‖ ^ k := mul_nonneg (hp x) (by positivity)
  have hsum : Summable fun x => cutMass ε R * gaussianCutKernel ε R x * ‖scaledSite R x‖ ^ k :=
    summable_of_sum_le hg0 (sum_moment_le hε hε1 hR k)
  have hint : Integrable (fun z : Space => ‖z‖ ^ k) (gaussianProfile ε R) := by
    refine ⟨(continuous_norm.pow k).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (.of_forall fun z => by positivity), gaussianProfile, lintegral_sum_measure]
    simp only [lintegral_smul_measure, lintegral_dirac, smul_eq_mul]
    simp_rw [← ENNReal.ofReal_mul (hp _)]
    rw [← ENNReal.ofReal_tsum_of_nonneg hg0 hsum]
    exact ENNReal.ofReal_lt_top
  refine ⟨⟨?_⟩, hint, ?_⟩
  · rw [gaussianProfile, Measure.sum_apply _ MeasurableSet.univ]
    simp only [Measure.smul_apply, measure_univ, smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_tsum_of_nonneg hp hone.summable, hone.tsum_eq, ENNReal.ofReal_one]
  · have h := hasSum_integral_measure hint
    refine hasSum_le_of_sum_le h fun s => ?_
    refine (Finset.sum_congr rfl fun x _ => ?_).trans_le (sum_moment_le hε hε1 hR k s)
    rw [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal (hp x), smul_eq_mul]

end Phi44Eps.Proofs
