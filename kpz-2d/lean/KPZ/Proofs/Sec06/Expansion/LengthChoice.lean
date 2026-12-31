module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Algebra.Order.Floor.Semiring

/-! The logarithmic choice of the recursion length in Step 3 of the proof of Theorem 6.4. -/

open Filter
open scoped Topology

namespace KPZ.Expansion

private theorem linear_rpow_mul_exp_tendsto {b : ℝ} (hb : 0 < b) (D : ℝ) :
    Tendsto (fun t : ℝ => (2 + b * t) ^ D * Real.exp (-t)) atTop (𝓝 0) := by
  have ht := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero D (1/b)
    (div_pos zero_lt_one hb)).comp
      (tendsto_atTop_add_const_left atTop (2 : ℝ) (tendsto_id.const_mul_atTop hb))
  have hh := ht.const_mul (Real.exp (2/b))
  rw [mul_zero] at hh
  refine hh.congr fun t => ?_
  simp only [Function.comp_apply, id_eq]
  rw [← mul_assoc, mul_comm (Real.exp (2/b)), mul_assoc, ← Real.exp_add]
  congr 2
  field_simp [hb.ne']
  ring

/-- At sufficiently small positive strength, choose a length that satisfies the
weak-window condition and makes both finite-polynomial errors of order `u^K`. -/
public theorem logarithmic_length (K N₀ : ℕ) {c₀ u₀ c c₁ D : ℝ}
    (hc₀ : 0 < c₀) (hu₀ : 0 < u₀) (hc : 0 < c) (hc₁ : 0 < c₁) (hD : 0 ≤ D) :
    ∃ ū : ℝ, 0 < ū ∧ ū ≤ u₀ ∧ ū ≤ 1 ∧ ∀ u ∈ Set.Ioc (0 : ℝ) ū,
      ∃ N : ℕ, N₀ ≤ N ∧ u * (1 + N) ≤ c₀ ∧
        Real.exp (-c₁ * N) ≤ u ^ K ∧
        (1 + (N : ℝ)) ^ D * (u ^ (K + 1) + Real.exp (-c * N)) ≤ 2 * u ^ K := by
  let b := max ((((K : ℝ) + 1) / c)) (((K : ℝ) + 1) / c₁)
  have hb : 0 < b := (div_pos (by positivity) hc).trans_le (le_max_left _ _)
  have hbc : (K : ℝ) + 1 ≤ c * b := by
    rw [mul_comm c]
    exact (div_le_iff₀ hc).mp (le_max_left _ _)
  have hbc₁ : (K : ℝ) ≤ c₁ * b := by
    rw [mul_comm c₁]
    exact (le_add_of_nonneg_right zero_le_one).trans ((div_le_iff₀ hc₁).mp (le_max_right _ _))
  have hT := (linear_rpow_mul_exp_tendsto hb D).eventually (gt_mem_nhds zero_lt_one)
  have hT' := (linear_rpow_mul_exp_tendsto hb 1).eventually (gt_mem_nhds hc₀)
  obtain ⟨t₀,ht₀⟩ := eventually_atTop.1 (hT.and hT')
  let t₁ := max 0 (max t₀ ((N₀ : ℝ) / b))
  let ū := min 1 (min u₀ (Real.exp (-t₁)))
  refine ⟨ū,lt_min zero_lt_one (lt_min hu₀ (Real.exp_pos _)),
    (min_le_right _ _).trans (min_le_left _ _),min_le_left _ _,?_⟩
  intro u hu
  let t := -Real.log u
  have hut : Real.exp (-t) = u := by rw [show -t = Real.log u by simp [t], Real.exp_log hu.1]
  have htt : t₁ ≤ t := by
    have hh := Real.log_le_log hu.1 (hu.2.trans ((min_le_right _ _).trans (min_le_right _ _)))
    rw [Real.log_exp] at hh
    simpa only [neg_neg] using neg_le_neg hh
  have ht : 0 ≤ t := (le_max_left _ _).trans htt
  obtain ⟨hpow,huN⟩ := ht₀ t ((le_max_left _ _).trans ((le_max_right _ _).trans htt))
  let N := ⌈b * t⌉₊
  have hN₁ : b * t ≤ (N : ℝ) := Nat.le_ceil _
  have hN₂ : (N : ℝ) < b * t + 1 := Nat.ceil_lt_add_one (by positivity)
  have hbase : 1 + (N : ℝ) ≤ 2 + b * t := by linarith only [hN₂]
  have hN₀ : N₀ ≤ N := by
    have he : (N₀ : ℝ) ≤ b * t := by
      rw [mul_comm b]
      exact (div_le_iff₀ hb).mp ((le_max_right _ _).trans ((le_max_right _ _).trans htt))
    exact_mod_cast he.trans hN₁
  have hcoupl : u * (1 + (N : ℝ)) ≤ c₀ := by
    rw [Real.rpow_one] at huN
    rw [← hut, mul_comm]
    exact (mul_le_mul_of_nonneg_right hbase (Real.exp_pos _).le).trans huN.le
  have hrate (a : ℝ) (ha : 0 ≤ a) (j : ℕ) (haj : (j : ℝ) ≤ a * b) :
      Real.exp (-a * N) ≤ u ^ j := by
    rw [← hut, ← Real.exp_nat_mul]
    apply Real.exp_le_exp.mpr
    have he : (j : ℝ) * t ≤ a * N :=
      (mul_le_mul_of_nonneg_right haj ht).trans (by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left hN₁ ha)
    linarith only [he]
  refine ⟨N,hN₀,hcoupl,hrate c₁ hc₁.le K hbc₁,?_⟩
  have hrate' : Real.exp (-c * N) ≤ u ^ (K + 1) :=
    hrate c hc.le (K+1) (by exact_mod_cast hbc)
  have hp : (1 + (N : ℝ)) ^ D * u ≤ 1 := by
    rw [← hut]
    exact (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (by positivity) hbase hD)
      (Real.exp_pos _).le).trans hpow.le
  calc
    _ ≤ (1 + (N : ℝ)) ^ D * (u ^ (K+1) + u ^ (K+1)) :=
      mul_le_mul_of_nonneg_left (add_le_add_right hrate' _) (by positivity)
    _ = ((1 + (N : ℝ)) ^ D * u) * (2 * u ^ K) := by rw [pow_succ]; ring
    _ ≤ _ := mul_le_of_le_one_left (mul_nonneg (by norm_num) (pow_nonneg hu.1.le _)) hp

end KPZ.Expansion
