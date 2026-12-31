module

public import SigmaModel.Statements.Compact.Profiles
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import Mathlib.Analysis.SpecialFunctions.Exp

/-! # CompactTruncationChoice (P2:L901–904). -/

public section

open Filter Set
namespace SigmaModel
open Compact

private theorem shell_summable {rate : ℝ} (hr : 0 < rate) :
    Summable (fun j : ℕ => (j + 1 : ℕ) * Real.exp (-rate * j)) := by
  have h₁ := Real.summable_pow_mul_exp_neg_nat_mul 1 hr
  have h₀ := Real.summable_pow_mul_exp_neg_nat_mul 0 hr
  convert h₁.add h₀ using 1
  funext j
  simp only [Nat.cast_add, Nat.cast_one, pow_one, pow_zero]
  ring

private theorem tail_tendsto (f : ℕ → ℝ) (hf : Summable f) :
    Tendsto (fun r : ℕ => ∑' j : ℕ, if r < j then f j else 0) atTop (nhds 0) := by
  have ht := tendsto_const_nhds (x := ∑' j, f j) |>.sub
    (hf.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1))
  have ht' : Tendsto (fun r : ℕ => (∑' j, f j) -
      ∑ j ∈ Finset.range (r + 1), f j) atTop (nhds 0) := by
    simpa only [sub_self, Function.comp_apply] using ht
  apply ht'.congr
  intro r
  have hsplit := hf.sum_add_tsum_compl (s := Finset.range (r + 1))
  rw [tsum_subtype] at hsplit
  have he : ((↑(Finset.range (r + 1)) : Set ℕ)ᶜ).indicator f =
      (fun j => if r < j then f j else 0) := by
    funext j
    simp only [indicator, mem_compl_iff, Finset.mem_coe, Finset.mem_range]
    split_ifs <;> first | rfl | omega
  rw [he] at hsplit
  linarith

theorem CompactTruncationChoice.proof : CompactTruncationChoice.Stmt := by
  intro C T rate _ hT hr _
  have ht := (tail_tendsto _ (shell_summable hr)).const_mul C
  have ht' : Tendsto (fun r : ℕ => C * (∑' j : ℕ, if r < j then
      (j + 1 : ℕ) * Real.exp (-rate * j) else 0)) atTop (nhds 0) := by
    simpa only [mul_zero] using ht
  have hl : ∀ᶠ r : ℕ in atTop,
      C * (∑' j : ℕ, if r < j then (j + 1 : ℕ) * Real.exp (-rate * j) else 0) <
        T / 200 := (tendsto_order.mp ht').2 _ (by positivity)
  obtain ⟨r, hrl⟩ := hl.exists
  have hc : Continuous (fun x : ℝ => C * rate⁻¹ ^ 2 * (2 * x) ^ p) :=
    continuous_const.mul ((Real.continuous_rpow_const (by norm_num [p])).comp
      (continuous_const.mul continuous_id))
  have he : ∀ᶠ x : ℝ in nhdsWithin 0 (Ioi 0),
      C * rate⁻¹ ^ 2 * (2 * x) ^ p < T / 200 := by
    apply (hc.continuousAt.eventually_lt continuousAt_const ?_).filter_mono nhdsWithin_le_nhds
    norm_num [p, Real.zero_rpow (by norm_num : (5 / 2 : ℝ) ≠ 0)]
    positivity
  have hp : ∀ᶠ x : ℝ in nhdsWithin 0 (Ioi 0), 0 < x := self_mem_nhdsWithin
  obtain ⟨ε, hε, he⟩ := (hp.and he).exists
  exact ⟨r, ε, hε, by linarith⟩

end SigmaModel

