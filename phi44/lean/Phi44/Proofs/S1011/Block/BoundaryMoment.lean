module

public import Phi44.Defs.S1011.Chains
import Mathlib.MeasureTheory.Function.L2Space

/-! # The cumulant comparison by Hölder's inequality

As in line 3779, the error is linear in the square root of the second
moment of the difference when sixth moments stay bounded.
-/

noncomputable section

open MeasureTheory
open scoped ENNReal

namespace Phi44.Proofs

private theorem abs_mul_integral_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f g : Ω → ℝ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    (∫ x, |f x| * |g x| ∂μ) ≤
      Real.sqrt (∫ x, f x ^ 2 ∂μ) * Real.sqrt (∫ x, g x ^ 2 ∂μ) := by
  have hp : (2 : ℝ).HolderConjugate 2 := Real.holderConjugate_iff.mpr (by norm_num)
  have he : ENNReal.ofReal (2 : ℝ) = 2 := by norm_num
  have h := integral_mul_norm_le_Lp_mul_Lq hp (by simpa only [he] using hf)
    (by simpa only [he] using hg)
  simpa only [Real.norm_eq_abs, Real.rpow_two, sq_abs, Real.sqrt_eq_rpow] using h

private theorem moment_difference_bound {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {U V : Ω → ℝ} (p : ℕ) (hU : Integrable (fun x => U x ^ p) μ)
    (hV : Integrable (fun x => V x ^ p) μ)
    (hZ : MemLp (fun x => U x - V x) 2 μ)
    (hUp : MemLp (fun x => U x ^ (p - 1)) 2 μ)
    (hVp : MemLp (fun x => V x ^ (p - 1)) 2 μ) :
    |(∫ x, U x ^ p ∂μ) - ∫ x, V x ^ p ∂μ| ≤
      p * (Real.sqrt (∫ x, (U x - V x) ^ 2 ∂μ) *
        (Real.sqrt (∫ x, (U x ^ (p - 1)) ^ 2 ∂μ) +
          Real.sqrt (∫ x, (V x ^ (p - 1)) ^ 2 ∂μ))) := by
  let A (x : Ω) := |U x - V x| * |U x ^ (p - 1)|
  let B (x : Ω) := |U x - V x| * |V x ^ (p - 1)|
  have hA : Integrable A μ := hZ.abs.integrable_mul hUp.abs
  have hB : Integrable B μ := hZ.abs.integrable_mul hVp.abs
  have hpoint (x : Ω) : |U x ^ p - V x ^ p| ≤ (p : ℝ) * (A x + B x) := by
    have hh := abs_pow_sub_pow_le (U x) (V x) p
    have hmax : max |U x| |V x| ^ (p - 1) ≤ |U x ^ (p - 1)| + |V x ^ (p - 1)| := by
      rw [abs_pow, abs_pow]
      rcases le_total |U x| |V x| with h | h
      · rw [max_eq_right h]
        exact le_add_of_nonneg_left (pow_nonneg (abs_nonneg _) _)
      · rw [max_eq_left h]
        exact le_add_of_nonneg_right (pow_nonneg (abs_nonneg _) _)
    refine hh.trans ((mul_le_mul_of_nonneg_left hmax (by positivity)).trans_eq ?_)
    unfold A B
    ring
  have hA' := abs_mul_integral_le hZ hUp
  have hB' := abs_mul_integral_le hZ hVp
  rw [← integral_sub hU hV]
  calc
    _ ≤ ∫ x, |U x ^ p - V x ^ p| ∂μ := abs_integral_le_integral_abs
    _ ≤ ∫ x, (p : ℝ) * (A x + B x) ∂μ :=
      integral_mono (hU.sub hV).abs ((hA.add hB).const_mul _) hpoint
    _ = (p : ℝ) * ((∫ x, A x ∂μ) + ∫ x, B x ∂μ) := by
      rw [integral_const_mul, integral_add hA hB]
    _ ≤ _ := by
      simpa only [← mul_add] using mul_le_mul_of_nonneg_left (add_le_add hA' hB') (Nat.cast_nonneg p)

private theorem memLp_pow_integrable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {U : Ω → ℝ} {p : ℕ} (h : MemLp U p μ) :
    Integrable (fun x => U x ^ p) μ := by
  have hh : AEStronglyMeasurable (fun x => U x ^ p) μ := h.aestronglyMeasurable.pow p
  exact (integrable_norm_iff hh).mp (by simpa only [norm_pow] using h.integrable_norm_pow')

private theorem integral_second_le_of_sixth {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {U : Ω → ℝ} (h : MemLp U 6 μ) :
    (∫ x, U x ^ 2 ∂μ) ≤ 1 + ∫ x, U x ^ 6 ∂μ := by
  have h2 := memLp_pow_integrable (h.mono_exponent (show (2 : ℝ≥0∞) ≤ 6 by norm_num))
  have h6 := memLp_pow_integrable h
  have he (x : Ω) : U x ^ 2 ≤ 1 + U x ^ 6 := by
    by_cases hx : U x ^ 2 ≤ 1
    · nlinarith only [hx, pow_nonneg (sq_nonneg (U x)) 3]
    · have hq : U x ^ 2 ≤ (U x ^ 2) ^ 3 := le_self_pow₀ (lt_of_not_ge hx).le (by decide)
      nlinarith only [hq]
  have hi := integral_mono h2 ((integrable_const (1 : ℝ)).add h6) he
  simp only [Pi.add_apply, integral_add (integrable_const (1 : ℝ)) h6, integral_const, probReal_univ, one_smul] at hi
  exact hi

/-- Two observables with bounded sixth moments have fourth cumulants within a
constant times the `L²` size of their difference. -/
public theorem block_cum4_comparison {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {U V : Ω → ℝ} (hu : MemLp U 6 μ) (hv : MemLp V 6 μ)
    {H : ℝ} (hH : 0 ≤ H) (hU : (∫ x, U x ^ 6 ∂μ) ≤ H) (hV : (∫ x, V x ^ 6 ∂μ) ≤ H) :
    |cum4 μ U - cum4 μ V| ≤
      (8 * Real.sqrt H + 24 * (1 + H) * Real.sqrt (1 + H)) *
      Real.sqrt (∫ x, (U x - V x) ^ 2 ∂μ) := by
  have hu2 := hu.mono_exponent (show (2 : ℝ≥0∞) ≤ 6 by norm_num)
  have hv2 := hv.mono_exponent (show (2 : ℝ≥0∞) ≤ 6 by norm_num)
  have hu4 := hu.mono_exponent (show (4 : ℝ≥0∞) ≤ 6 by norm_num)
  have hv4 := hv.mono_exponent (show (4 : ℝ≥0∞) ≤ 6 by norm_num)
  have hu3 : MemLp (fun x => U x ^ 3) 2 μ := by
    exact (memLp_two_iff_integrable_sq (hu.aestronglyMeasurable.pow 3)).mpr
      (by simpa only [Pi.pow_apply, ← pow_mul] using memLp_pow_integrable hu)
  have hv3 : MemLp (fun x => V x ^ 3) 2 μ := by
    exact (memLp_two_iff_integrable_sq (hv.aestronglyMeasurable.pow 3)).mpr
      (by simpa only [Pi.pow_apply, ← pow_mul] using memLp_pow_integrable hv)
  have hZ : MemLp (fun x => U x - V x) 2 μ := hu2.sub hv2
  have hu2I := (integral_second_le_of_sixth hu).trans (add_le_add le_rfl hU)
  have hv2I := (integral_second_le_of_sixth hv).trans (add_le_add le_rfl hV)
  let d := Real.sqrt (∫ x, (U x - V x) ^ 2 ∂μ)
  have hd : 0 ≤ d := Real.sqrt_nonneg _
  have hdiff4 :
      |(∫ x, U x ^ 4 ∂μ) - ∫ x, V x ^ 4 ∂μ| ≤ 8 * Real.sqrt H * d := by
    have hb := moment_difference_bound 4 (memLp_pow_integrable hu4) (memLp_pow_integrable hv4) hZ hu3 hv3
    norm_num only [Nat.cast_ofNat, Nat.reduceSub, ← pow_mul, Nat.reduceMul] at hb
    refine hb.trans ?_
    calc
      _ ≤ 4 * (d * (Real.sqrt H + Real.sqrt H)) := by
        gcongr
      _ = _ := by ring
  have hdiff2 :
      |(∫ x, U x ^ 2 ∂μ) - ∫ x, V x ^ 2 ∂μ| ≤ 4 * d * Real.sqrt (1 + H) := by
    have hu1 : MemLp (fun x => U x ^ (2 - 1 : ℕ)) 2 μ := by simpa only [Nat.reduceSub, pow_one] using hu2
    have hv1 : MemLp (fun x => V x ^ (2 - 1 : ℕ)) 2 μ := by simpa only [Nat.reduceSub, pow_one] using hv2
    have hb := moment_difference_bound 2 (memLp_pow_integrable hu2) (memLp_pow_integrable hv2) hZ hu1 hv1
    norm_num only [Nat.cast_ofNat, Nat.reduceSub, pow_one] at hb
    refine hb.trans ?_
    calc
      _ ≤ 2 * (d * (Real.sqrt (1 + H) + Real.sqrt (1 + H))) := by
        gcongr
      _ = _ := by ring
  let a := ∫ x, U x ^ 2 ∂μ
  let b := ∫ x, V x ^ 2 ∂μ
  have hab : 0 ≤ a + b := add_nonneg
    (integral_nonneg fun x => sq_nonneg (U x)) (integral_nonneg fun x => sq_nonneg (V x))
  have hs : |a ^ 2 - b ^ 2| ≤ (4 * d * Real.sqrt (1 + H)) * (2 * (1 + H)) := by
    rw [show a ^ 2 - b ^ 2 = (a - b) * (a + b) by ring, abs_mul, abs_of_nonneg hab]
    exact mul_le_mul hdiff2 (by linarith only [hu2I, hv2I]) hab (by positivity)
  change |((∫ x, U x ^ 4 ∂μ) - 3 * a ^ 2) - ((∫ x, V x ^ 4 ∂μ) - 3 * b ^ 2)| ≤ _
  rw [show ((∫ x, U x ^ 4 ∂μ) - 3 * a ^ 2) - ((∫ x, V x ^ 4 ∂μ) - 3 * b ^ 2) =
    ((∫ x, U x ^ 4 ∂μ) - (∫ x, V x ^ 4 ∂μ)) - 3 * (a ^ 2 - b ^ 2) by ring]
  have ht := abs_sub_le
    ((∫ x, U x ^ 4 ∂μ) - (∫ x, V x ^ 4 ∂μ)) 0 (3 * (a ^ 2 - b ^ 2))
  rw [sub_zero, zero_sub, abs_neg, abs_mul, abs_of_nonneg (show (0 : ℝ) ≤ 3 by norm_num)] at ht
  change _ ≤ (8 * Real.sqrt H + 24 * (1 + H) * Real.sqrt (1 + H)) * d
  exact ht.trans ((add_le_add hdiff4 (mul_le_mul_of_nonneg_left hs (by norm_num))).trans_eq (by ring))

end Phi44.Proofs
