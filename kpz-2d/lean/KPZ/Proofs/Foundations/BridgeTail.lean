module

public import KPZ.Statements.Foundations.Bridge
import KPZ.Proofs.Foundations.Bridge.Convergence
import Mathlib.Analysis.Complex.ExponentialBounds
import KPZ.Proofs.Foundations.BridgeTail.Level
import KPZ.Proofs.Foundations.BridgeTail.Measure

/-!
# Gaussian tail of the standard bridge

`stdBridge {b | ∃ θ, z ≤ ‖b θ‖} ≤ C e^{-c z²}` with `C = e^{16}` and `c = 1/128`.

Proof (Lemma 8.3, Step 3 of the proof of Lemma 9.19): by the Lévy–Ciesielski series, the sup norm
is at most `∑_n 2^{-n/2-1} max_k ‖g_{n,k}‖`. Splitting `z/2` into weights `w_n = (z/8)(3/4)^n`, the
bridge leaves the disk of radius `z` only if some level has `amp_n · max_k ‖g_{n,k}‖ > w_n`, which
has probability at most `4 · 2ⁿ e^{-t_n²/8}` with `t_n = w_n/amp_n`. The factor `(9/8)^n ≥ 1 + n/8`
makes the sum over `n` geometric when `z² ≥ 2048`; below that the bound is trivial. The reflection
principle, which gives better constants, is not used.
-/

namespace KPZ.Foundations

open KPZ Bridge BridgeTail MeasureTheory
open scoped unitInterval ENNReal

noncomputable section

private theorem ratio_eq (z : ℝ) (n : ℕ) :
    z / 8 * (3 / 4 : ℝ) ^ n / schauderAmp n = z / 4 * (3 * Real.sqrt 2 / 4) ^ n := by
  have h2 : (0 : ℝ) < Real.sqrt 2 := by positivity
  unfold schauderAmp
  simp only [inv_pow, mul_pow, div_pow]
  field_simp
  ring

private theorem ratio_sq (z : ℝ) (n : ℕ) :
    (z / 4 * (3 * Real.sqrt 2 / 4) ^ n) ^ 2 = z ^ 2 / 16 * (9 / 8 : ℝ) ^ n := by
  have h : (3 * Real.sqrt 2 / 4) ^ 2 = (9 / 8 : ℝ) := by
    rw [div_pow, mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
  rw [mul_pow, ← pow_mul, mul_comm n 2, pow_mul, h]
  ring

private theorem level_bound {z : ℝ} (hz0 : 0 ≤ z) (hz : 2048 ≤ z ^ 2) (n : ℕ) :
    coefficientMeasure {g | z / 4 * (3 * Real.sqrt 2 / 4) ^ n < lvlMax g n} ≤
      ENNReal.ofReal (4 * Real.exp (-(z ^ 2 / 128)) * (1 / 2) ^ n) := by
  refine (measure_lvlMax_gt_le n (by positivity)).trans (ENNReal.ofReal_le_ofReal ?_)
  rw [ratio_sq]
  have hb : 1 + (n : ℝ) / 8 ≤ (9 / 8 : ℝ) ^ n := by
    have := one_add_mul_le_pow (a := (1 / 8 : ℝ)) (by norm_num) n
    linarith
  have h1 : z ^ 2 / 128 * (1 + (n : ℝ) / 8) ≤ z ^ 2 / 16 * (9 / 8 : ℝ) ^ n / 8 := by
    have := mul_le_mul_of_nonneg_left hb (by positivity : (0 : ℝ) ≤ z ^ 2 / 128)
    linarith
  have h2 : Real.exp (-(z ^ 2 / 16 * (9 / 8 : ℝ) ^ n / 8)) ≤
      Real.exp (-(z ^ 2 / 128)) * (1 / 4) ^ n := by
    have he : Real.exp (-(z ^ 2 / 1024)) ≤ 1 / 4 := by
      have h4 : (4 : ℝ) ≤ Real.exp 2 := by
        have := Real.exp_one_gt_two
        rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
        nlinarith [Real.exp_pos 1]
      rw [Real.exp_neg]
      calc (Real.exp (z ^ 2 / 1024))⁻¹ ≤ (Real.exp 2)⁻¹ :=
            inv_anti₀ (Real.exp_pos _) (Real.exp_le_exp.2 (by linarith))
        _ ≤ 1 / 4 := by rw [one_div]; exact inv_anti₀ (by norm_num) h4
    calc Real.exp (-(z ^ 2 / 16 * (9 / 8 : ℝ) ^ n / 8))
        ≤ Real.exp (-(z ^ 2 / 128 * (1 + (n : ℝ) / 8))) := Real.exp_le_exp.2 (by linarith)
      _ = Real.exp (-(z ^ 2 / 128)) * Real.exp (-(z ^ 2 / 1024)) ^ n := by
        rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; ring
      _ ≤ _ := by gcongr
  calc 4 * (2 : ℝ) ^ n * Real.exp (-(z ^ 2 / 16 * (9 / 8 : ℝ) ^ n / 8))
      ≤ 4 * 2 ^ n * (Real.exp (-(z ^ 2 / 128)) * (1 / 4) ^ n) := by gcongr
    _ = 4 * Real.exp (-(z ^ 2 / 128)) * ((2 : ℝ) ^ n * (1 / 4) ^ n) := by ring
    _ = 4 * Real.exp (-(z ^ 2 / 128)) * (1 / 2) ^ n := by
      rw [← mul_pow]; norm_num

private theorem tail_large {z : ℝ} (hz0 : 0 ≤ z) (hz : 2048 ≤ z ^ 2) :
    coefficientMeasure {g | z ≤ ‖levyCiesielski g‖} ≤
      ENNReal.ofReal (8 * Real.exp (-(z ^ 2 / 128))) := by
  have hzpos : 0 < z := by
    rcases hz0.lt_or_eq with h | h
    · exact h
    · rw [← h] at hz; norm_num at hz
  have hw : HasSum (fun n : ℕ => z / 8 * (3 / 4 : ℝ) ^ n) (z / 2) := by
    have := (hasSum_geometric_of_lt_one (r := (3 / 4 : ℝ)) (by norm_num) (by norm_num)).mul_left
      (z / 8)
    convert this using 1
    norm_num
    ring
  have hsub : {g | z ≤ ‖levyCiesielski g‖} ⊆
      {g | ¬ Summable (fun m => schauderPath (m + 1) (g m))} ∪
        ⋃ n : ℕ, {g | z / 4 * (3 * Real.sqrt 2 / 4) ^ n < lvlMax g n} := by
    intro g hg
    by_cases hs : Summable (fun m => schauderPath (m + 1) (g m))
    · right
      by_contra hn
      have hle : ∀ n, schauderAmp n * lvlMax g n ≤ z / 8 * (3 / 4 : ℝ) ^ n := by
        intro n
        have h1 : lvlMax g n ≤ z / 4 * (3 * Real.sqrt 2 / 4) ^ n := by
          by_contra hlt
          exact hn (Set.mem_iUnion.2 ⟨n, not_le.1 hlt⟩)
        calc schauderAmp n * lvlMax g n ≤ schauderAmp n * (z / 8 * (3 / 4 : ℝ) ^ n /
            schauderAmp n) := by rw [ratio_eq]; gcongr; exact (schauderAmp_pos n).le
          _ = _ := by field_simp [(schauderAmp_pos n).ne']
      have := norm_levyCiesielski_le g hs hw hle
      have hg' : z ≤ ‖levyCiesielski g‖ := hg
      linarith
    · exact Or.inl hs
  have hnull : coefficientMeasure {g | ¬ Summable (fun m => schauderPath (m + 1) (g m))} = 0 :=
    ae_iff.1 ae_summable_schauderPath
  have hsum : Summable fun n : ℕ => 4 * Real.exp (-(z ^ 2 / 128)) * (1 / 2 : ℝ) ^ n :=
    summable_geometric_two.mul_left _
  calc coefficientMeasure {g | z ≤ ‖levyCiesielski g‖}
      ≤ coefficientMeasure ({g | ¬ Summable (fun m => schauderPath (m + 1) (g m))} ∪
        ⋃ n : ℕ, {g | z / 4 * (3 * Real.sqrt 2 / 4) ^ n < lvlMax g n}) := measure_mono hsub
    _ ≤ coefficientMeasure {g | ¬ Summable (fun m => schauderPath (m + 1) (g m))} +
        coefficientMeasure (⋃ n : ℕ, {g | z / 4 * (3 * Real.sqrt 2 / 4) ^ n < lvlMax g n}) :=
      measure_union_le _ _
    _ ≤ 0 + ∑' n : ℕ, coefficientMeasure {g | z / 4 * (3 * Real.sqrt 2 / 4) ^ n < lvlMax g n} := by
      rw [hnull]; exact add_le_add le_rfl (measure_iUnion_le _)
    _ ≤ 0 + ∑' n : ℕ, ENNReal.ofReal (4 * Real.exp (-(z ^ 2 / 128)) * (1 / 2) ^ n) :=
      add_le_add le_rfl (ENNReal.tsum_le_tsum (level_bound hz0 hz))
    _ = ENNReal.ofReal (8 * Real.exp (-(z ^ 2 / 128))) := by
      rw [zero_add, ← ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) hsum,
        tsum_mul_left, tsum_geometric_two]
      congr 1; ring

public theorem stdBridgeTail : StdBridgeTail.Stmt := by
  refine ⟨Real.exp 16, 1 / 128, by norm_num, fun z hz => ?_⟩
  have hmeas : MeasurableSet {b : C(unitInterval, Plane) | z ≤ ‖b‖} :=
    (isClosed_le continuous_const continuous_norm).measurableSet
  have hsub : {b : C(unitInterval, Plane) | ∃ θ, z ≤ ‖b θ‖} ⊆ {b | z ≤ ‖b‖} := fun b ⟨θ, hθ⟩ =>
    hθ.trans (b.norm_coe_le_norm θ)
  have : IsProbabilityMeasure stdBridge := inferInstanceAs
    (IsProbabilityMeasure (coefficientMeasure.map levyCiesielski))
  have hpre : stdBridge {b : C(unitInterval, Plane) | z ≤ ‖b‖} =
      coefficientMeasure {g | z ≤ ‖levyCiesielski g‖} :=
    Measure.map_apply_of_aemeasurable aemeasurable_levyCiesielski hmeas
  refine (measure_mono hsub).trans ?_
  by_cases hz2 : 2048 ≤ z ^ 2
  · rw [hpre]
    refine (tail_large hz hz2).trans (ENNReal.ofReal_le_ofReal ?_)
    have : (8 : ℝ) ≤ Real.exp 16 := by linarith [Real.add_one_le_exp (16 : ℝ)]
    rw [neg_mul, one_div, ← div_eq_inv_mul]
    gcongr
  · push Not at hz2
    refine (prob_le_one).trans ?_
    rw [← ENNReal.ofReal_one]
    apply ENNReal.ofReal_le_ofReal
    rw [← Real.exp_add]
    apply Real.one_le_exp
    linarith

end

end KPZ.Foundations
