module

public import Phi44Eps.Statements.S1112.ScalingFacts
import Mathlib.Analysis.Calculus.ContDiff.Polynomial
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.Topology.Algebra.Polynomial

/-! Regularity and derivative estimates for the kernel in paper lines 4146–4160. -/

noncomputable section

open Real Polynomial Polynomial.Chebyshev Filter
open scoped Topology

namespace Phi44Eps.Proofs.KernelCalculus

private def mode (k : ℕ) (t : ℝ) : ℝ := (T ℝ k).eval t

private lemma mode_eq (k : ℕ) {t : ℝ} (ht : |t| ≤ 1) :
    mode k t = cos (k * arccos t) := by
  have h := abs_le.mp ht
  have he := T_real_cos (θ := arccos t) (n := (k : ℤ))
  simpa only [cos_arccos h.1 h.2, Int.cast_natCast, mode] using he

private def weight (t : ℝ) : ℝ := (1 - t ^ 2) ^ (5 / 2 : ℝ)

private lemma halfPower (a : ℝ) (m : ℕ) :
    a ^ (1 / 2 + m : ℝ) = √a * a ^ m := by
  by_cases ha : a = 0
  · subst a
    rw [zero_rpow (by positivity : (1 / 2 + (m : ℝ)) ≠ 0), sqrt_zero, zero_mul]
  · rw [rpow_add_natCast ha, sqrt_eq_rpow]

private lemma weight_eq (t : ℝ) : weight t = √(1 - t ^ 2) * (1 - t ^ 2) ^ 2 := by
  unfold weight
  convert halfPower (1 - t ^ 2) 2 using 2
  norm_num

private lemma weight_contDiff : ContDiff ℝ 2 weight := by
  exact (contDiff_rpow_const_of_le (n := 2) (by norm_num)).comp
    (contDiff_const.sub (contDiff_id.pow 2))

private lemma mode_contDiff (k : ℕ) : ContDiff ℝ 2 (mode k) :=
  (T ℝ k).contDiff_aeval 2

private lemma baseDeriv (t : ℝ) :
    HasDerivAt (fun u : ℝ => 1 - u ^ 2) (-2 * t) t := by
  convert ((hasDerivAt_id t).pow 2).const_sub (1 : ℝ) using 1
  · rfl
  · norm_num [id]

private lemma weight_first (t : ℝ) :
    HasDerivAt weight (-5 * t * (1 - t ^ 2) ^ (3 / 2 : ℝ)) t := by
  unfold weight
  convert (baseDeriv t).rpow_const (p := (5 / 2 : ℝ)) (Or.inr (by norm_num)) using 1
  rw [show (5 / 2 - 1 : ℝ) = 3 / 2 by norm_num]
  ring

private lemma weight_second (t : ℝ) :
    HasDerivAt (deriv weight)
      (-5 * (1 - t ^ 2) ^ (3 / 2 : ℝ) + 15 * t ^ 2 * √(1 - t ^ 2)) t := by
  rw [show deriv weight = fun u => -5 * u * (1 - u ^ 2) ^ (3 / 2 : ℝ) from
    funext fun u => (weight_first u).deriv]
  have h := (baseDeriv t).rpow_const (p := (3 / 2 : ℝ)) (Or.inr (by norm_num))
  convert ((hasDerivAt_id t).const_mul (-5 : ℝ)).mul h using 1
  · rfl
  · rw [show (3 / 2 - 1 : ℝ) = 1 / 2 by norm_num, ← sqrt_eq_rpow, id_eq]
    ring

private lemma mode_first (k : ℕ) {t : ℝ} (ht : |t| < 1) :
    HasDerivAt (mode k) (k * sin (k * arccos t) / √(1 - t ^ 2)) t := by
  have h := abs_lt.mp ht
  have ha := (hasDerivAt_arccos h.1.ne' h.2.ne).const_mul (k : ℝ)
  have he : (fun u => cos (k * arccos u)) =ᶠ[𝓝 t] mode k := by
    filter_upwards [(continuous_abs.continuousAt.eventually_lt continuousAt_const ht)] with u hu
    exact (mode_eq k hu.le).symm
  convert ha.cos.congr_of_eventuallyEq he.symm using 1
  ring

private lemma mode_second (k : ℕ) {t : ℝ} (ht : |t| < 1) :
    HasDerivAt (deriv (mode k))
      ((t * k * sin (k * arccos t)) / √(1 - t ^ 2) ^ 3 -
        (k : ℝ) ^ 2 * cos (k * arccos t) / √(1 - t ^ 2) ^ 2) t := by
  have h := abs_lt.mp ht
  have hp : 0 < 1 - t ^ 2 := by nlinarith [sq_abs t, abs_lt.mp ht]
  have hs : 0 < √(1 - t ^ 2) := sqrt_pos.2 hp
  have ha := (hasDerivAt_arccos h.1.ne' h.2.ne).const_mul (k : ℝ)
  have hr := (baseDeriv t).sqrt hp.ne'
  have he : deriv (mode k) =ᶠ[𝓝 t] fun u => k * sin (k * arccos u) / √(1 - u ^ 2) := by
    filter_upwards [(continuous_abs.continuousAt.eventually_lt continuousAt_const ht)] with u hu
    exact (mode_first k hu).deriv
  convert ((ha.sin.const_mul (k : ℝ)).div hr hs.ne').congr_of_eventuallyEq he using 1
  field_simp
  ring

private def weightedMode (k : ℕ) (t : ℝ) : ℝ := weight t * mode k t

private lemma weightedMode_contDiff (k : ℕ) : ContDiff ℝ 2 (weightedMode k) :=
  weight_contDiff.mul (mode_contDiff k)

private lemma weightedMode_first (k : ℕ) (t : ℝ) :
    deriv (weightedMode k) t = deriv weight t * mode k t + weight t * deriv (mode k) t := by
  exact ((weight_first t).mul ((mode_contDiff k).differentiable (by norm_num) t).hasDerivAt).deriv.trans
    (by rw [(weight_first t).deriv])

private lemma weightedMode_second (k : ℕ) (t : ℝ) :
    deriv (deriv (weightedMode k)) t =
      deriv (deriv weight) t * mode k t + 2 * deriv weight t * deriv (mode k) t +
        weight t * deriv (deriv (mode k)) t := by
  have hk := (mode_contDiff k).differentiable (by norm_num) t
  have hk' := (mode_contDiff k).differentiable_deriv_two t
  simp_rw [show deriv (weightedMode k) = _ from funext (weightedMode_first k)]
  convert (((weight_second t).mul hk.hasDerivAt).add
    ((weight_first t).mul hk'.hasDerivAt)).deriv using 1
  rw [(weight_first t).deriv, (weight_second t).deriv]
  ring

private lemma bounds (k : ℕ) (t : ℝ) :
    |weightedMode k t| ≤ 1 ∧ |deriv (weightedMode k) t| ≤ 5 + k ∧
      |deriv (deriv (weightedMode k)) t| ≤ 20 + 9 * k + (k : ℝ) ^ 2 := by
  by_cases ht : |t| < 1
  · let s := √(1 - t ^ 2)
    let c := cos (k * arccos t)
    let u := sin (k * arccos t)
    have hp : 0 < 1 - t ^ 2 := by nlinarith [sq_abs t, abs_lt.mp ht]
    have hs : 0 < s := sqrt_pos.2 hp
    have hs2 : s ^ 2 = 1 - t ^ 2 := sq_sqrt hp.le
    have hs1 : s ≤ 1 := by nlinarith [sq_nonneg t]
    have hw : weight t = s ^ 5 := by
      rw [weight_eq]
      change s * (1 - t ^ 2) ^ 2 = _
      rw [← hs2]
      ring
    have hw' : deriv weight t = -5 * t * s ^ 3 := by
      rw [(weight_first t).deriv]
      have h := halfPower (1 - t ^ 2) 1
      norm_num at h
      rw [h]
      change -5 * t * (s * (1 - t ^ 2)) = _
      rw [← hs2]
      ring
    have hw'' : deriv (deriv weight) t = -5 * s ^ 3 + 15 * t ^ 2 * s := by
      rw [(weight_second t).deriv]
      have h := halfPower (1 - t ^ 2) 1
      norm_num at h
      rw [h]
      change -5 * (s * (1 - t ^ 2)) + 15 * t ^ 2 * s = _
      rw [← hs2]
      ring
    have h₀ : weightedMode k t = s ^ 5 * c := by rw [weightedMode, hw, mode_eq k ht.le]
    have h₁ : deriv (weightedMode k) t = -5 * t * s ^ 3 * c + s ^ 4 * (k * u) := by
      rw [weightedMode_first, hw, hw', mode_eq k ht.le, (mode_first k ht).deriv]
      change -5 * t * s ^ 3 * c + s ^ 5 * (k * u / s) = _
      field_simp
    have h₂ : deriv (deriv (weightedMode k)) t =
        -(5 * s ^ 3 * c) + 15 * t ^ 2 * s * c -
          9 * t * s ^ 2 * (k * u) - s ^ 3 * ((k : ℝ) ^ 2 * c) := by
      rw [weightedMode_second, hw, hw', hw'', mode_eq k ht.le, (mode_first k ht).deriv,
        (mode_second k ht).deriv]
      change (-5 * s ^ 3 + 15 * t ^ 2 * s) * c + 2 * (-5 * t * s ^ 3) * (k * u / s) +
        s ^ 5 * (t * k * u / s ^ 3 - (k : ℝ) ^ 2 * c / s ^ 2) = _
      field_simp
      ring
    have hc : |c| ≤ 1 := abs_cos_le_one _
    have hu : |u| ≤ 1 := abs_sin_le_one _
    have hsPow (j : ℕ) : |s ^ j| ≤ 1 := by
      rw [abs_of_nonneg (pow_nonneg hs.le _)]
      exact pow_le_one₀ hs.le hs1
    have ht2 : |t ^ 2| ≤ 1 := by
      rw [abs_pow]
      exact pow_le_one₀ (abs_nonneg t) ht.le
    have hk : 0 ≤ (k : ℝ) := Nat.cast_nonneg _
    refine ⟨?_, ?_, ?_⟩
    · rw [h₀, abs_mul]
      nlinarith [mul_nonneg (sub_nonneg.mpr (hsPow 5)) (abs_nonneg c)]
    · rw [h₁]
      calc
        _ ≤ |-5 * t * s ^ 3 * c| + |s ^ 4 * (k * u)| := abs_add_le _ _
        _ ≤ 5 * 1 * 1 * 1 + 1 * (k * 1) := by
          simp only [abs_mul, abs_neg, Nat.abs_ofNat, abs_of_nonneg hk]
          gcongr <;> first | exact ht.le | exact hc | exact hu | apply hsPow
        _ = _ := by ring
    · rw [h₂]
      calc
        _ ≤ |-(5 * s ^ 3 * c)| + |15 * t ^ 2 * s * c| +
            |9 * t * s ^ 2 * (k * u)| + |s ^ 3 * ((k : ℝ) ^ 2 * c)| := by
          exact (abs_sub _ _).trans (add_le_add_left
            ((abs_sub _ _).trans (add_le_add_left (abs_add_le _ _) _)) _)
        _ ≤ 5 * 1 * 1 + 15 * 1 * 1 * 1 + 9 * 1 * 1 * (k * 1) + 1 * ((k : ℝ) ^ 2 * 1) := by
          simp only [abs_neg, abs_mul, Nat.abs_ofNat, abs_of_nonneg hk, abs_of_nonneg (sq_nonneg (k : ℝ))]
          rw [abs_of_nonneg hs.le]
          gcongr <;> first | exact ht.le | exact hc | exact hu | exact ht2 | exact hs1 | apply hsPow
        _ = _ := by ring
  · have ht' := le_of_not_gt ht
    have hz : √(1 - t ^ 2) = 0 := sqrt_eq_zero_of_nonpos (by nlinarith [sq_abs t])
    have hr : (1 - t ^ 2) ^ (3 / 2 : ℝ) = 0 := by
      have h := halfPower (1 - t ^ 2) 1
      norm_num at h
      rw [h, hz, zero_mul]
    have hw : weight t = 0 := by rw [weight_eq, hz, zero_mul]
    have hw' : deriv weight t = 0 := by rw [(weight_first t).deriv, hr, mul_zero]
    have hw'' : deriv (deriv weight) t = 0 := by
      rw [(weight_second t).deriv, hr, hz, mul_zero, mul_zero, zero_add]
    rw [weightedMode, weightedMode_second, weightedMode_first, hw, hw', hw'']
    simp only [zero_mul, mul_zero, zero_add, abs_zero]
    exact ⟨zero_le_one, by positivity, by positivity⟩

private lemma kernel_formula (n : ℕ) :
    Phi44Eps.reproducingKernel n = fun t =>
      (1 / π) * (weightedMode 0 t +
        2 * ∑ k ∈ Finset.Icc 1 (n + 6), mode k 0 * weightedMode k t) := by
  funext t
  unfold Phi44Eps.reproducingKernel
  split_ifs with ht
  · have hz (k : ℕ) : mode k 0 = cos (k * π / 2) := by
      simpa only [arccos_zero, mul_div_assoc] using mode_eq k (t := 0) (by norm_num)
    have hsum : (∑ k ∈ Finset.Icc 1 (n + 6), mode k 0 * weightedMode k t) =
        weight t * ∑ k ∈ Finset.Icc 1 (n + 6), cos (k * π / 2) * cos (k * arccos t) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k _
      rw [weightedMode, hz, mode_eq k ht.le]
      ring
    rw [hsum, weightedMode, show mode 0 t = 1 by simp [mode]]
    unfold weight
    ring
  · have ht' := le_of_not_gt ht
    have hz : weight t = 0 := by
      rw [weight_eq, sqrt_eq_zero_of_nonpos (by nlinarith [sq_abs t]), zero_mul]
    simp [weightedMode, hz]

public theorem kernelDifferentiabilityAndBounds :
    ∃ C : ℝ, ∀ n : ℕ, 1 ≤ n → ContDiff ℝ 2 (Phi44Eps.reproducingKernel n) ∧
      ∀ j : ℕ, j ≤ 2 → ∀ t : ℝ,
        |iteratedDeriv j (Phi44Eps.reproducingKernel n) t| ≤ C * (1 + n) ^ (1 + j) := by
  refine ⟨10000, ?_⟩
  intro n hn
  rw [kernel_formula]
  have hs : ContDiff ℝ 2 (fun t => ∑ k ∈ Finset.Icc 1 (n + 6), mode k 0 * weightedMode k t) :=
    by simpa only [Finset.sum_apply] using
      (ContDiff.sum (s := Finset.Icc 1 (n + 6)) (f := fun k t => mode k 0 * weightedMode k t)
        (fun k _ => contDiff_const.mul (weightedMode_contDiff k)))
  have h₀ := weightedMode_contDiff 0
  have hb (j : ℕ) (hj : j ≤ 2) (k : ℕ) (hk : k ≤ n + 6) (t : ℝ) :
      |iteratedDeriv j (weightedMode k) t| ≤ 200 * (1 + (n : ℝ)) ^ j := by
    have hkn : (k : ℝ) ≤ n + 6 := by exact_mod_cast hk
    have hkn' : (k : ℝ) ≤ 6 * (1 + (n : ℝ)) := by linarith [Nat.cast_nonneg (α := ℝ) n]
    have hn0 := Nat.cast_nonneg (α := ℝ) n
    obtain ⟨b₀, b₁, b₂⟩ := bounds k t
    interval_cases j
    · simpa only [iteratedDeriv_zero, pow_zero, mul_one] using b₀.trans (by norm_num : (1 : ℝ) ≤ 200)
    · rw [iteratedDeriv_one, pow_one]
      exact b₁.trans (by linarith)
    · rw [show (2 : ℕ) = 1 + 1 by rfl, iteratedDeriv_succ, iteratedDeriv_one]
      refine b₂.trans ?_
      have hsq := pow_le_pow_left₀ (Nat.cast_nonneg (α := ℝ) k) hkn' 2
      norm_num at ⊢
      nlinarith [sq_nonneg (n : ℝ)]
  refine ⟨contDiff_const.mul (h₀.add (contDiff_const.mul hs)), ?_⟩
  intro j hj t
  have hj' : (j : WithTop ℕ∞) ≤ 2 := by exact_mod_cast hj
  rw [iteratedDeriv_const_mul_field,
    iteratedDeriv_fun_add (h₀.of_le hj').contDiffAt ((contDiff_const.mul hs).of_le hj').contDiffAt,
    iteratedDeriv_const_mul_field, iteratedDeriv_fun_sum]
  · have hm (k : ℕ) : |mode k 0| ≤ 1 := by
      rw [mode_eq k (by norm_num : |(0 : ℝ)| ≤ 1)]
      exact abs_cos_le_one _
    have hcard : ((Finset.Icc 1 (n + 6)).card : ℝ) = n + 6 := by
      rw [Nat.card_Icc]
      norm_num
    have hsum : |∑ k ∈ Finset.Icc 1 (n + 6), iteratedDeriv j
        (fun x => mode k 0 * weightedMode k x) t| ≤ (n + 6) * (200 * (1 + (n : ℝ)) ^ j) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      rw [← hcard, ← nsmul_eq_mul, ← Finset.sum_const]
      refine Finset.sum_le_sum fun k hk => ?_
      rw [iteratedDeriv_const_mul_field, abs_mul]
      exact mul_le_of_le_one_left (abs_nonneg _) (hm k) |>.trans (hb j hj k (Finset.mem_Icc.mp hk).2 t)
    have hπ : |1 / π| ≤ 1 := by rw [abs_of_nonneg (by positivity)]; exact (div_le_one pi_pos).2 (by linarith [one_le_pi_div_two])
    calc
      _ = |1 / π| * |iteratedDeriv j (weightedMode 0) t + 2 *
          ∑ k ∈ Finset.Icc 1 (n + 6), iteratedDeriv j (fun x => mode k 0 * weightedMode k x) t| := abs_mul _ _
      _ ≤ |iteratedDeriv j (weightedMode 0) t + 2 *
          ∑ k ∈ Finset.Icc 1 (n + 6), iteratedDeriv j (fun x => mode k 0 * weightedMode k x) t| :=
        mul_le_of_le_one_left (abs_nonneg _) hπ
      _ ≤ 200 * (1 + (n : ℝ)) ^ j + 2 * ((n + 6) * (200 * (1 + (n : ℝ)) ^ j)) := by
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
        exact add_le_add (hb j hj 0 (Nat.zero_le _) t) (mul_le_mul_of_nonneg_left hsum (by norm_num))
      _ ≤ _ := by
        rw [pow_add, pow_one]
        calc
          _ = (200 + 400 * (n + 6)) * (1 + (n : ℝ)) ^ j := by ring
          _ ≤ (10000 * (1 + (n : ℝ))) * (1 + (n : ℝ)) ^ j := by
            gcongr
            linarith [Nat.cast_nonneg (α := ℝ) n]
          _ = _ := by ring
  · exact fun k _ => ((contDiff_const.mul (weightedMode_contDiff k)).of_le hj').contDiffAt

end Phi44Eps.Proofs.KernelCalculus
