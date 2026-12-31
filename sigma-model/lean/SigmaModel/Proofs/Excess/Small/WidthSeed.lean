module

public import SigmaModel.Statements.Excess.Count
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! `CountWidthSeed.Stmt`, L7241–L7247.
-/

public section

open Filter

namespace SigmaModel

private theorem weight_mem {n w : ℕ} {β : ℝ} (D : CountSpectrum n β w) (i : D.Index) :
    0 ≤ D.weight i ∧ D.weight i ≤ 1 :=
  ⟨div_nonneg (D.isEigenbasis i).1.1 D.norm_pos.le,
    (div_le_one D.norm_pos).2 (D.isEigenbasis i).1.2⟩

private theorem summable_weight {n w : ℕ} {β : ℝ} (D : CountSpectrum n β w) {t : ℝ}
    (ht : 2 ≤ t) : Summable fun i : {i : D.Index // i ≠ D.top} => D.weight i.val ^ t := by
  have h2 : Summable fun i => D.weight i ^ 2 := by
    simpa only [CountSpectrum.weight, div_pow] using D.summable_sq.div_const (‖D.operator‖ ^ 2)
  refine Summable.of_nonneg_of_le (fun _ => Real.rpow_nonneg (weight_mem D _).1 _) (fun i => ?_)
    (h2.subtype _)
  change _ ≤ D.weight i.val ^ 2
  rw [← Real.rpow_natCast]
  exact Real.rpow_le_rpow_of_exponent_ge' (weight_mem D _).1 (weight_mem D _).2 (by norm_num)
    (by exact_mod_cast ht)

private theorem excited_nonneg {n w : ℕ} {β : ℝ} (D : CountSpectrum n β w) (t : ℝ) :
    0 ≤ D.excited t := tsum_nonneg fun _ => Real.rpow_nonneg (weight_mem D _).1 _

private theorem eventually_small_exponent {A δ c : ℝ} (hA : 0 < A) (hδ : 0 < δ)
    (hc : 0 < c) :
    ∀ᶠ K : ℝ in atTop, A * K ^ (1 - δ) - c * K / 4 ≤ Real.log (1 / 200) := by
  have ho := (tendsto_rpow_neg_atTop hδ).eventually_le_const
    (show 0 < c / (8 * A) by positivity)
  filter_upwards [ho, eventually_gt_atTop 0,
    eventually_ge_atTop (8 / c * -Real.log (1 / 200))] with K h1 h2 h3
  have h4 : A * K ^ (1 - δ) ≤ c * K / 8 := by
    rw [sub_eq_add_neg, Real.rpow_add h2, Real.rpow_one]
    calc _ = A * K * K ^ (-δ) := by ring
      _ ≤ A * K * (c / (8 * A)) := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = _ := by field_simp
  have h5 : -Real.log (1 / 200) ≤ c * K / 8 := by
    calc _ = c / 8 * (8 / c * -Real.log (1 / 200)) := by field_simp
      _ ≤ c / 8 * K := mul_le_mul_of_nonneg_left h3 (by positivity)
      _ = _ := by ring
  linarith

theorem CountWidthSeed.proof : CountWidthSeed.Stmt := by
  intro A δ c hA hδ _ hc
  have hlim := eventually_small_exponent hA hδ hc
  obtain ⟨K₁, hK₁⟩ := eventually_atTop.1 hlim
  refine ⟨max K₁ 1, le_max_right _ _, ?_⟩
  intro K hK n β h b hh hb _ hlo _ D hgap hs
  have hK1 := hK₁ K ((le_max_left _ _).trans hK)
  have hh0 : (0 : ℝ) < h := by exact_mod_cast hh
  have hb8 : (8 : ℝ) ≤ b := by exact_mod_cast hb
  have hstep : D.excited ((b : ℝ) / 2) ≤
      Real.exp (-(c / h)) ^ ((b : ℝ) / 4) * D.excited ((b : ℝ) / 4) := by
    unfold CountSpectrum.excited
    rw [← tsum_mul_left]
    refine (summable_weight D (by linarith)).tsum_le_tsum (fun i => ?_)
      ((summable_weight D (by linarith)).mul_left _)
    rw [show (b : ℝ) / 2 = b / 4 + b / 4 by ring,
      Real.rpow_add_of_nonneg (weight_mem D _).1 (by positivity) (by positivity)]
    exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (weight_mem D _).1 (hgap _ i.2)
      (by positivity)) (Real.rpow_nonneg (weight_mem D _).1 _)
  have hq : Real.exp (-(c / h)) ^ ((b : ℝ) / 4) ≤ Real.exp (-(c * K / 4)) := by
    rw [← Real.exp_mul]
    apply Real.exp_le_exp.mpr
    have : K ≤ b / h := (le_div_iff₀ hh0).2 hlo
    have := mul_le_mul_of_nonneg_left this (show 0 ≤ c / 4 by positivity)
    calc _ = -(c / 4 * (b / h)) := by ring
      _ ≤ _ := by linarith
  have hE : D.excited ((b : ℝ) / 4) ≤ Real.exp (A * K ^ (1 - δ)) := by
    have := (Real.log_le_iff_le_exp (by linarith [excited_nonneg D ((b : ℝ) / 4)])).1 hs
    linarith
  have hsmall : D.excited ((b : ℝ) / 2) ≤ 1 / 200 := by
    calc _ ≤ Real.exp (-(c * K / 4)) * Real.exp (A * K ^ (1 - δ)) :=
          hstep.trans (mul_le_mul hq hE (excited_nonneg D _) (Real.exp_nonneg _))
      _ = Real.exp (A * K ^ (1 - δ) - c * K / 4) := by rw [← Real.exp_add]; ring_nf
      _ ≤ Real.exp (Real.log (1 / 200)) := Real.exp_le_exp.mpr hK1
      _ = 1 / 200 := Real.exp_log (by norm_num)
  have h1 := Real.log_le_sub_one_of_pos (show 0 < 1 + D.excited ((b : ℝ) / 2) by
    linarith [excited_nonneg D ((b : ℝ) / 2)])
  have h2 := Real.log_nonneg (show 1 ≤ 1 + D.excited b by linarith [excited_nonneg D b])
  linarith

end SigmaModel
