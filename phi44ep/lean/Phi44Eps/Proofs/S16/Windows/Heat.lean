module

public import Phi44Eps.Statements.S16.Facts
import Phi44Eps.Proofs.Foundations.HeatLine.Basic
import Phi44Eps.Proofs.Foundations.HeatLine.Bounds
import Phi44Eps.Proofs.Foundations.HeatShape.Shape
import Phi44Eps.Proofs.Foundations.HeatLine.Product
import Phi44Eps.Proofs.Foundations.Periodisation.Images

/-!
# Pointwise comparison of heat kernels

For the claim at paper lines 6068–6072, compare the line kernels first.
In the convolution at a distant site, the local lower bound supplies a
uniform mass on an interval of length comparable to the diffusion length.
-/

namespace Phi44Eps.Proofs

open HeatLine
open scoped BigOperators

private theorem lineHeat_le_one_comparison {t : ℝ} (ht : 0 ≤ t) (n : ℤ) :
    lineHeatKernel t n ≤ 1 :=
  le_hasSum (hasSum_lineHeatKernel_one t) n fun i _ => lineHeatKernel_nonneg ht i

private theorem lineHeat_comparison_upper :
    ∃ U > (0 : ℝ), ∀ t : ℝ, 0 < t → ∀ n : ℤ, lineHeatKernel t n ≤ U / √t := by
  obtain ⟨U, hU⟩ := lineHeatKernelBounds.1 0 1 one_pos
  refine ⟨max 1 U, lt_of_lt_of_le one_pos (le_max_left _ _), ?_⟩
  intro t ht n
  by_cases ht1 : 1 ≤ t
  · have h := hU t ht1 n
    simp only [Function.iterate_zero, id_eq, Nat.cast_zero, add_zero,
      abs_of_nonneg (lineHeatKernel_nonneg ht.le n)] at h
    rw [Real.rpow_neg ht.le, ← Real.sqrt_eq_rpow, ← div_eq_mul_inv] at h
    have hexp : Real.exp (-(1 * |(n : ℝ)| / √t)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
    have hU0 : 0 ≤ U := by
      have hh := hU 1 le_rfl 0
      simpa using (abs_nonneg _).trans hh
    exact h.trans ((mul_le_of_le_one_right (div_nonneg hU0 (Real.sqrt_nonneg _)) hexp).trans
      (div_le_div_of_nonneg_right (le_max_right _ _) (Real.sqrt_nonneg _)))
  · refine (lineHeat_le_one_comparison ht.le n).trans ((le_div_iff₀ (Real.sqrt_pos.2 ht)).2 ?_)
    simpa only [one_mul] using (Real.sqrt_le_one.mpr (le_of_not_ge ht1)).trans (le_max_left 1 U)

private theorem lineHeat_small_zero {t : ℝ} (ht : 0 ≤ t) (ht1 : t ≤ 1) :
    Real.exp (-2) ≤ lineHeatKernel t 0 := by
  have h := pairWeight_le_lineHeatKernel ht (0 : ℤ)
  simp only [Int.toNat_zero, neg_zero, HeatLine.pairWeight, add_zero, pow_zero,
    Nat.factorial_zero, Nat.cast_one, mul_one, div_one] at h
  exact (Real.exp_le_exp.mpr (by linarith)).trans h

private theorem lineHeat_small_near {t : ℝ} (ht : 1 / 2 ≤ t) (ht1 : t ≤ 1)
    {n : ℤ} (hn : |n| ≤ 3) : Real.exp (-2) / 48 ≤ lineHeatKernel t n := by
  have ht0 : 0 ≤ t := by linarith
  have h := pairWeight_le_lineHeatKernel ht0 (3 : ℤ)
  have he : Real.exp (-2) ≤ Real.exp (-(2 * t)) := Real.exp_le_exp.mpr (by linarith)
  have hp := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1 / 2) ht 3
  have hh : Real.exp (-2) / 48 ≤ pairWeight t (3, 0) := by
    unfold HeatLine.pairWeight
    norm_num
    have hm := mul_le_mul he hp (by positivity : 0 ≤ (1 / 2 : ℝ) ^ 3) (Real.exp_pos _).le
    linarith only [hm]
  have hmono := (lineHeatKernelShape t ht0).2 n 3 (by simpa using hn)
  exact hh.trans ((by simpa using h : pairWeight t (3, 0) ≤ lineHeatKernel t 3).trans hmono)

private theorem lineHeat_central_mass {L : ℝ} (hL : 0 < L)
    (hlower : ∀ t : ℝ, 1 ≤ t → ∀ n : ℤ, |(n : ℝ)| ≤ 3 * √t → L / √t ≤ lineHeatKernel t n)
    {b : ℝ} (hb : 1 ≤ b) :
    L ≤ ∑ i ∈ Finset.Icc (0 : ℤ) (⌊√b⌋₊ : ℤ), lineHeatKernel b i := by
  let k := ⌊√b⌋₊
  have hroot : 0 < √b := Real.sqrt_pos.2 (zero_lt_one.trans_le hb)
  have hk : (k : ℝ) ≤ √b := Nat.floor_le hroot.le
  have hcard : (Finset.Icc (0 : ℤ) (k : ℤ)).card = k + 1 := by rw [Int.card_Icc]; omega
  calc
    L = √b * (L / √b) := by field_simp
    _ ≤ ((k : ℝ) + 1) * (L / √b) :=
      mul_le_mul_of_nonneg_right (Nat.lt_floor_add_one (√b)).le (div_nonneg hL.le hroot.le)
    _ = ∑ _i ∈ Finset.Icc (0 : ℤ) (k : ℤ), L / √b := by
      simp only [Finset.sum_const, nsmul_eq_mul, hcard, Nat.cast_add, Nat.cast_one]
    _ ≤ _ := Finset.sum_le_sum fun i hi => by
      obtain ⟨hi0, hik⟩ := Finset.mem_Icc.mp hi
      have hi0' : 0 ≤ (i : ℝ) := by exact_mod_cast hi0
      have hik' : (i : ℝ) ≤ k := by exact_mod_cast hik
      apply hlower b hb i
      rw [abs_of_nonneg hi0']
      linarith only [hik', hk, hroot]

private theorem lineHeat_far {L : ℝ} (hL : 0 < L)
    (hlower : ∀ t : ℝ, 1 ≤ t → ∀ n : ℤ, |(n : ℝ)| ≤ 3 * √t → L / √t ≤ lineHeatKernel t n)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) {n : ℤ} (hn : 0 ≤ n) (hfar : √b ≤ n) :
    min (Real.exp (-2)) L * lineHeatKernel a n ≤ lineHeatKernel (b + a) n := by
  have hq := lineHeatKernel_nonneg ha n
  have hsum := hasSum_lineHeatKernel_mul hb a n
  have hn0 : ∀ i : ℤ, 0 ≤ lineHeatKernel b i * lineHeatKernel a (n - i) :=
    fun i => mul_nonneg (lineHeatKernel_nonneg hb i) (lineHeatKernel_nonneg ha _)
  by_cases hb1 : 1 ≤ b
  · let k := ⌊√b⌋₊
    have hkn : (k : ℤ) ≤ n := by
      have hk : (k : ℝ) ≤ √b := Nat.floor_le (Real.sqrt_nonneg _)
      exact_mod_cast hk.trans hfar
    calc
      _ ≤ L * lineHeatKernel a n := mul_le_mul_of_nonneg_right (min_le_right _ _) hq
      _ ≤ (∑ i ∈ Finset.Icc (0 : ℤ) (k : ℤ), lineHeatKernel b i) * lineHeatKernel a n :=
        mul_le_mul_of_nonneg_right (lineHeat_central_mass hL hlower hb1) hq
      _ = ∑ i ∈ Finset.Icc (0 : ℤ) (k : ℤ), lineHeatKernel b i * lineHeatKernel a n :=
        Finset.sum_mul ..
      _ ≤ ∑ i ∈ Finset.Icc (0 : ℤ) (k : ℤ), lineHeatKernel b i * lineHeatKernel a (n - i) := by
        apply Finset.sum_le_sum
        intro i hi
        obtain ⟨hi0, hik⟩ := Finset.mem_Icc.mp hi
        apply mul_le_mul_of_nonneg_left _ (lineHeatKernel_nonneg hb i)
        apply (lineHeatKernelShape a ha).2
        rw [abs_of_nonneg (sub_nonneg.mpr (hik.trans hkn)), abs_of_nonneg hn]
        omega
      _ ≤ _ := sum_le_hasSum _ (fun i _ => hn0 i) hsum
  · calc
      _ ≤ Real.exp (-2) * lineHeatKernel a n := mul_le_mul_of_nonneg_right (min_le_left _ _) hq
      _ ≤ lineHeatKernel b 0 * lineHeatKernel a n :=
        mul_le_mul_of_nonneg_right (lineHeat_small_zero hb (le_of_not_ge hb1)) hq
      _ ≤ _ := by
        simpa only [sub_zero] using le_hasSum hsum 0 (fun i _ => hn0 i)

private theorem lineHeat_time_comparison :
    ∃ c > (0 : ℝ), ∀ (a a' : ℝ), 1 / 2 ≤ a → a ≤ a' → a' ≤ 9 * a →
      ∀ n : ℤ, c * lineHeatKernel a n ≤ lineHeatKernel a' n := by
  obtain ⟨U, hU, hupper⟩ := lineHeat_comparison_upper
  obtain ⟨L, hL, hl⟩ := lineHeatKernelBounds.2.1 3 (by norm_num)
  have hlower (t : ℝ) (ht : 1 ≤ t) (n : ℤ) (hn : |(n : ℝ)| ≤ 3 * √t) :
      L / √t ≤ lineHeatKernel t n := by
    have ht0 : 0 ≤ t := zero_le_one.trans ht
    have hp : t ^ (-(1 / 2 : ℝ)) = (√t)⁻¹ := by
      rw [Real.rpow_neg ht0, Real.sqrt_eq_rpow]
    rw [div_eq_mul_inv, ← hp]
    exact hl t ht n hn
  let c := min (L / (3 * U)) (min (Real.exp (-2) / 48) (min (Real.exp (-2)) L))
  have hc : 0 < c := by dsimp [c]; positivity
  refine ⟨c, hc, ?_⟩
  intro a a' ha ha' h9 n
  have ha0 : 0 < a := by linarith
  have ha'0 := ha0.trans_le ha'
  have hq := lineHeatKernel_nonneg ha0.le n
  have hsqrt9 : √(9 : ℝ) = 3 := by
    rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  by_cases hn : √(8 * a) ≤ |(n : ℝ)|
  · let b := a' - a
    have hb : 0 ≤ b := sub_nonneg.mpr ha'
    have hfar : √b ≤ (|n| : ℤ) := by
      rw [Int.cast_abs]
      exact (Real.sqrt_le_sqrt (by dsimp [b]; linarith)).trans hn
    have h := lineHeat_far hL hlower ha0.le hb (abs_nonneg n) hfar
    have hab : b + a = a' := sub_add_cancel _ _
    rw [hab] at h
    have heven (t : ℝ) : lineHeatKernel t |n| = lineHeatKernel t n := by
      rcases le_total 0 n with hn0 | hn0
      · rw [abs_of_nonneg hn0]
      · rw [abs_of_nonpos hn0, lineHeatKernel_neg]
    rw [heven, heven] at h
    exact (mul_le_mul_of_nonneg_right ((min_le_right _ _).trans (min_le_right _ _)) hq).trans h
  · have hs : |(n : ℝ)| ≤ 3 * √a' := by
      apply (le_of_not_ge hn).trans
      calc
        √(8 * a) ≤ √(9 * a') := Real.sqrt_le_sqrt (by linarith)
        _ = 3 * √a' := by rw [Real.sqrt_mul (by norm_num), hsqrt9]
    by_cases ha'1 : 1 ≤ a'
    · have hroot : √a' ≤ 3 * √a := by
        calc
          √a' ≤ √(9 * a) := Real.sqrt_le_sqrt h9
          _ = 3 * √a := by rw [Real.sqrt_mul (by norm_num), hsqrt9]
      calc
        c * lineHeatKernel a n ≤ (L / (3 * U)) * (U / √a) :=
          mul_le_mul (min_le_left _ _) (hupper a ha0 n) hq (by positivity)
        _ = L / (3 * √a) := by field_simp
        _ ≤ L / √a' := div_le_div_of_nonneg_left hL.le (Real.sqrt_pos.2 ha'0) hroot
        _ ≤ _ := hlower a' ha'1 n hs
    · have hroot := Real.sqrt_le_one.mpr (le_of_not_ge ha'1)
      have hn3 : |n| ≤ 3 := by
        have hreal : |(n : ℝ)| ≤ 3 := by linarith only [hs, hroot]
        exact_mod_cast hreal
      calc
        c * lineHeatKernel a n ≤ c := mul_le_of_le_one_right hc.le (lineHeat_le_one_comparison ha0.le n)
        _ ≤ Real.exp (-2) / 48 := (min_le_right _ _).trans (min_le_left _ _)
        _ ≤ _ := lineHeat_small_near (ha.trans ha') (le_of_not_ge ha'1) hn3

/-- The comparison at lines 6068–6072, with a constant uniform in the torus. -/
public theorem heatKernelComparison : HeatKernelComparison.Stmt := by
  obtain ⟨c, hc, h⟩ := lineHeat_time_comparison
  refine ⟨(c ^ 3)⁻¹, ?_⟩
  intro N _ a a' ha ha' h9 x
  have ha0 : 0 ≤ a := by linarith
  have hsa := (torusKernelPeriodisation N x).1 a ha0
  have hsa' := (torusKernelPeriodisation N x).1 a' (ha0.trans ha')
  have hsite (y : Site) : c ^ 3 * heatKernel a y ≤ heatKernel a' y := by
    rw [heatKernelProduct, heatKernelProduct]
    calc
      _ = ∏ k : Fin 3, c * lineHeatKernel a (y k) := by
        rw [Finset.prod_mul_distrib]
        simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      _ ≤ _ := Finset.prod_le_prod₀ (fun k _ => mul_nonneg hc.le (lineHeatKernel_nonneg ha0 _))
        (fun k _ => h a a' ha ha' h9 (y k))
  apply (le_inv_mul_iff₀ (pow_pos hc 3)).2
  exact hasSum_le (fun z => hsite (torusRep x + (N : ℤ) • z)) (hsa.mul_left (c ^ 3)) hsa'

end Phi44Eps.Proofs
