module

public import Phi44.Statements.S1011.BlockCumulant
public import Phi44.Defs.S1011.Chains
import Mathlib.Analysis.Normed.Group.InfiniteSum

/-! # The cumulant normalization and summation from infinity

The Wick identity is line 3585, the normalization is line 3773, and
the telescoping estimate is line 3799.
-/

open Filter MeasureTheory
open scoped Topology

namespace Phi44.Proofs

/-- Fourth cumulants written as diagonal Wick moments and a second-moment correction. -/
public theorem block_cum4_wick_identity {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (U : Ω → ℝ) (v : ℝ)
    (h4 : Integrable (fun ω => U ω ^ 4) μ) (h2 : Integrable (fun ω => U ω ^ 2) μ) :
    cum4 μ U = (∫ ω, U ω ^ 4 - 6 * v * U ω ^ 2 + 3 * v ^ 2 ∂μ) -
      3 * ((∫ ω, U ω ^ 2 ∂μ) - v) ^ 2 := by
  have h := h2.const_mul (6 * v)
  have hh := integral_add (h4.sub h) (integrable_const (3 * v ^ 2))
  simp only [Pi.sub_apply] at hh
  rw [cum4, hh,
    integral_sub h4 h, integral_const_mul, integral_const, probReal_univ, one_smul]
  ring

/-- Both Wick estimates give a fourth-cumulant bound with a quadratic correction. -/
public theorem block_cum4_abs_of_wick {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (U : Ω → ℝ) (v a : ℝ)
    (h4 : Integrable (fun ω => U ω ^ 4) μ) (h2 : Integrable (fun ω => U ω ^ 2) μ)
    (hW4 : |∫ ω, U ω ^ 4 - 6 * v * U ω ^ 2 + 3 * v ^ 2 ∂μ| ≤ a)
    (hW2 : |∫ ω, U ω ^ 2 - v ∂μ| ≤ a) :
    |cum4 μ U| ≤ a + 3 * a ^ 2 := by
  rw [integral_sub h2 (integrable_const v), integral_const, probReal_univ, one_smul] at hW2
  rw [block_cum4_wick_identity μ U v h4 h2]
  refine (abs_sub_le _ 0 _).trans ?_
  have hm : 0 ≤ 3 * ((∫ ω, U ω ^ 2 ∂μ) - v) ^ 2 := by positivity
  rw [sub_zero, zero_sub, abs_neg, abs_of_nonneg hm]
  have hs := pow_le_pow_left₀ (abs_nonneg _) hW2 2
  rw [sq_abs] at hs
  exact add_le_add hW4 (mul_le_mul_of_nonneg_left hs (show (0 : ℝ) ≤ 3 by norm_num))

/-- The measured stiffness cancels from the definition at line 151. -/
public theorem blockDiscrepancy_cum4 {D : TunedSetup} {g : ℝ} (T : TunedFlow D g)
    (hν : StiffnessDefined g) (hI : BlockIntegralIsFinitePositive) (m : ℕ) :
    (6 * blockIntegral) * blockDiscrepancy T m =
      -(T.critNu m ^ 2 * cum4 (criticalLaw g) (blockAverage D.b m)) -
        (6 * blockIntegral) * T.critG m := by
  have hn := hν.1.ne'
  have hi := hI.2.2.ne'
  unfold blockDiscrepancy renormalizedCoupling cum4
  field_simp

/-- The tail of a summable envelope for the increments bounds a sequence tending to zero. -/
public theorem block_abs_le_increment_tail {e a : ℕ → ℝ} (h0 : Tendsto e atTop (𝓝 0))
    (m : ℕ) (ha : Summable a) (hstep : ∀ i, |e (m + i + 1) - e (m + i)| ≤ a i) :
    |e m| ≤ ∑' i, a i := by
  have ht := (h0.comp (tendsto_add_atTop_nat m)).sub_const (e m)
  have ht' : Tendsto (fun n => |e (m + n) - e m|) atTop (𝓝 |e m|) := by
    simpa only [Function.comp_apply, Nat.add_comm, zero_sub, abs_neg] using ht.abs
  refine le_of_tendsto_of_tendsto ht' ha.hasSum.tendsto_sum_nat
    (Eventually.of_forall fun n => ?_)
  have he := Finset.sum_range_sub (fun i => e (m + i)) n
  simp only [Nat.add_zero] at he
  change |e (m + n) - e m| ≤ _
  rw [← he]
  exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => by
    simpa only [Nat.add_assoc] using hstep i)

/-- The factor `ν⁻⁴` in the reference sum cancels the stiffness factors in
the consecutive-torus quartic coefficient, up to a cubic error. -/
public theorem block_cum4_increment
    {g g' ν ν' s s' I J K : ℝ} (hg : 0 ≤ g) (hK : 1 ≤ K)
    (hν : ν ∈ Set.Icc (1 / 2 : ℝ) 2) (hν' : ν' ∈ Set.Icc (1 / 2 : ℝ) 2)
    (hνstep : |ν' - ν| ≤ K * g ^ 2) (hgstep : |g' - g| ≤ K * g ^ 2)
    (hs : |s| ≤ K * g) (hJ : |J| ≤ K) (hIJ : |I - J| ≤ K * g)
    (hstep : |s' - s + 6 * (ν' ^ 2 * g' - ν ^ 2 * g) * (ν'⁻¹ ^ 4 * J)| ≤ K * g ^ 3) :
    |ν' ^ 2 * s' - ν ^ 2 * s + 6 * I * (g' - g)| ≤ 120 * K ^ 2 * g ^ 3 := by
  let δ := ν' ^ 2 - ν ^ 2
  let E := s' - s + 6 * (ν' ^ 2 * g' - ν ^ 2 * g) * (ν'⁻¹ ^ 4 * J)
  have hK0 : 0 ≤ K := zero_le_one.trans hK
  have hn : 0 < ν' := (by norm_num : (0 : ℝ) < 1 / 2).trans_le hν'.1
  have hsq : ν' ^ 2 ≤ 4 := by
    exact (pow_le_pow_left₀ hn.le hν'.2 2).trans_eq (by norm_num)
  have hinv : (ν' ^ 2)⁻¹ ≤ 4 := by
    have hh := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1 / 2) hν'.1 2
    exact (inv_anti₀ (by norm_num) hh).trans_eq (by norm_num)
  have hδ : |δ| ≤ 4 * K * g ^ 2 := by
    rw [show δ = (ν' - ν) * (ν' + ν) by unfold δ; ring, abs_mul,
      abs_of_nonneg (show 0 ≤ ν' + ν by linarith only [hν.1, hν'.1])]
    exact (mul_le_mul hνstep (show ν' + ν ≤ 4 by linarith only [hν.2, hν'.2])
      (by linarith only [hν.1, hν'.1]) (by positivity)).trans_eq (by ring)
  have he : ν' ^ 2 * s' - ν ^ 2 * s + 6 * I * (g' - g) =
      (ν' ^ 2 * E + δ * s) + (6 * (I - J) * (g' - g) - 6 * J * δ * g * (ν' ^ 2)⁻¹) := by
    unfold E δ
    field_simp [hn.ne']
    ring
  have hE : |ν' ^ 2 * E| ≤ 4 * K * g ^ 3 := by
    rw [abs_mul, abs_of_nonneg (sq_nonneg _)]
    exact (mul_le_mul hsq hstep (abs_nonneg _) (by norm_num)).trans_eq (by ring)
  have hS : |δ * s| ≤ 4 * K ^ 2 * g ^ 3 := by
    rw [abs_mul]
    exact (mul_le_mul hδ hs (abs_nonneg _) (by positivity)).trans_eq (by ring)
  have hQ : |6 * (I - J) * (g' - g)| ≤ 6 * K ^ 2 * g ^ 3 := by
    rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 6)]
    exact (mul_le_mul (mul_le_mul_of_nonneg_left hIJ (by norm_num)) hgstep (abs_nonneg _)
      (by positivity)).trans_eq (by ring)
  have hR : |6 * J * δ * g * (ν' ^ 2)⁻¹| ≤ 96 * K ^ 2 * g ^ 3 := by
    rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 6),
      abs_of_nonneg hg, abs_of_nonneg (by positivity : 0 ≤ (ν' ^ 2)⁻¹)]
    have hh : 6 * |J| * |δ| ≤ 6 * K * (4 * K * g ^ 2) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hJ (by norm_num)) hδ (abs_nonneg _) (by positivity)
    have hh' := mul_le_mul (mul_le_mul_of_nonneg_right hh hg) hinv
      (show 0 ≤ (ν' ^ 2)⁻¹ by positivity) (show 0 ≤ 6 * K * (4 * K * g ^ 2) * g by positivity)
    exact hh'.trans_eq (by ring)
  have hQR : |6 * (I - J) * (g' - g) - 6 * J * δ * g * (ν' ^ 2)⁻¹| ≤
      6 * K ^ 2 * g ^ 3 + 96 * K ^ 2 * g ^ 3 := by
    have hh := abs_sub_le (6 * (I - J) * (g' - g)) 0 (6 * J * δ * g * (ν' ^ 2)⁻¹)
    simp only [sub_zero, zero_sub, abs_neg] at hh
    exact hh.trans (add_le_add hQ hR)
  rw [he]
  refine (abs_add_le _ _).trans ((add_le_add
    ((abs_add_le _ _).trans (add_le_add hE hS)) hQR).trans ?_)
  have hk2 : K ≤ K ^ 2 := by nlinarith only [mul_nonneg hK0 (sub_nonneg.mpr hK)]
  have hh := mul_le_mul_of_nonneg_right hk2 (show 0 ≤ g ^ 3 by positivity)
  have hn' : 0 ≤ K ^ 2 * g ^ 3 := by positivity
  linarith only [hh, hn']

end Phi44.Proofs
