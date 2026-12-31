module

public import SigmaModel.Proofs.Pred.Distance.BlockProfile
public import SigmaModel.Proofs.Compact.Margins.Grid

/-! Broad, narrow and inverse square root strip averages, P2:L3253–3256. -/

public section

namespace SigmaModel.Pred.Distance

open Compact

private theorem width_factor {g : Grid} (hg : g.Legal) : (g.L+1 : ℝ) ≤ 2*g.L := by
  have h : (2 : ℝ) ≤ g.L := by exact_mod_cast hg.2.1
  linarith

private theorem block_card_real (g : Grid) (hg : g.Legal) (Y : g.Y) :
    ((g.block Y).card : ℝ) ≤ 4*(g.L : ℝ)^2 := by
  have h : ((g.block Y).card : ℝ) ≤ (g.L+1 : ℝ)^2 := by
    exact_mod_cast CompactMargins.block_card g hg Y
  exact h.trans (by nlinarith [width_factor hg])

private theorem block_cut_lower (g : Grid) (hg : g.Legal) {Y : g.Y} {x : g.X}
    (hx : x ∈ g.block Y) :
    (g.L : ℝ) * ((cutDistance Y : ℝ)-1) ≤ cutDistance x := by
  have h := cutDistance_lower g hg x
  rw [(Finset.mem_filter.mp hx).2] at h
  exact h

theorem broad_average {α : ℝ} (hα : 0 < α) (g : Grid) (hg : g.Legal) (Y : g.Y) :
    (∑ x ∈ g.block Y, Real.exp (-α * cutDistance x / g.L)) ≤
      (4 * Real.exp α) * (g.L : ℝ)^2 * Real.exp (-α * cutDistance Y) := by
  have hL : (0 : ℝ) < g.L := by exact_mod_cast (show 0 < g.L by have := hg.2.1; omega)
  have hle (x : g.X) (hx : x ∈ g.block Y) :
      Real.exp (-α * cutDistance x / g.L) ≤ Real.exp α * Real.exp (-α * cutDistance Y) := by
    rw [← Real.exp_add, Real.exp_le_exp, div_le_iff₀ hL]
    have h := block_cut_lower g hg hx
    nlinarith [mul_le_mul_of_nonneg_left h hα.le]
  calc
    _ ≤ ∑ x ∈ g.block Y, Real.exp α * Real.exp (-α * cutDistance Y) :=
      Finset.sum_le_sum hle
    _ = ((g.block Y).card : ℝ) * (Real.exp α * Real.exp (-α * cutDistance Y)) := by simp
    _ ≤ _ := by
      have h := mul_le_mul_of_nonneg_right (block_card_real g hg Y)
        (show 0 ≤ Real.exp α * Real.exp (-α * cutDistance Y) by positivity)
      convert h using 1
      ring

theorem narrow_average {α : ℝ} (hα : 0 < α) (g : Grid) (hg : g.Legal) (Y : g.Y) :
    (∑ x ∈ g.block Y, Real.exp (-α * cutDistance x)) ≤
      (8 * Real.exp α * (∑' k : ℕ, Real.exp (-(α/2) * k))) *
        g.L * Real.exp (-α * cutDistance Y) := by
  let f (k : ℕ) := Real.exp (-(α/2) * k)
  have hf (k : ℕ) : 0 ≤ f k := Real.exp_nonneg _
  have hm : Antitone f := fun i j hij =>
    Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left (by exact_mod_cast hij) (by linarith))
  have hs : Summable f := by
    have h := summable_geometric_of_lt_one (Real.exp_pos (-(α/2))).le
      (Real.exp_lt_one_iff.mpr (by linarith : -(α/2) < 0))
    simpa only [f, ← Real.exp_nat_mul, mul_comm (-(α/2))] using h
  have hL : (2 : ℝ) ≤ g.L := by exact_mod_cast hg.2.1
  have hle (x : g.X) (hx : x ∈ g.block Y) :
      Real.exp (-α * cutDistance x) ≤
        (Real.exp α * Real.exp (-α * cutDistance Y)) * f (cutDistance x) := by
    unfold f
    rw [← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
    have h := block_cut_lower g hg hx
    have hd : 2*((cutDistance Y : ℝ)-1) ≤ cutDistance x := by
      by_cases hc : (cutDistance Y : ℝ) ≤ 1
      · linarith [Nat.cast_nonneg (α := ℝ) (cutDistance x)]
      · nlinarith
    nlinarith [mul_le_mul_of_nonneg_left hd hα.le]
  have hn := block_profile_mass g hg Y f hf hm
  have hsum : ∑ k ∈ Finset.range (g.L+1), f k ≤ ∑' k, f k :=
    hs.sum_le_tsum _ (fun k _ => hf k)
  calc
    _ ≤ ∑ x ∈ g.block Y, (Real.exp α * Real.exp (-α * cutDistance Y)) * f (cutDistance x) :=
      Finset.sum_le_sum hle
    _ = (Real.exp α * Real.exp (-α * cutDistance Y)) * ∑ x ∈ g.block Y, f (cutDistance x) :=
      (Finset.mul_sum ..).symm
    _ ≤ _ := by
      have h := mul_le_mul_of_nonneg_left hn
        (show 0 ≤ Real.exp α * Real.exp (-α * cutDistance Y) by positivity)
      refine h.trans ?_
      have h' : 4*(g.L+1 : ℝ)*(∑ k ∈ Finset.range (g.L+1), f k) ≤
          8*g.L*(∑' k, f k) := by
        have h'' := mul_le_mul (width_factor hg) hsum
          (Finset.sum_nonneg fun k _ => hf k) (by positivity : 0 ≤ 2*(g.L : ℝ))
        nlinarith
      have h'' := mul_le_mul_of_nonneg_left h'
        (show 0 ≤ Real.exp α * Real.exp (-α * cutDistance Y) by positivity)
      convert h'' using 1
      unfold f
      ring

private theorem sqrt_profile_sum (n : ℕ) :
    (∑ k ∈ Finset.range n, (Real.sqrt (1+k : ℝ))⁻¹) ≤ 2 * Real.sqrt n := by
  have hstep (k : ℕ) : (Real.sqrt (1+k : ℝ))⁻¹ ≤
      2 * (Real.sqrt (k+1 : ℝ)-Real.sqrt k) := by
    have hpos : 0 < Real.sqrt (1+k : ℝ) := Real.sqrt_pos.2 (by positivity)
    have hmon := Real.sqrt_le_sqrt (show (k : ℝ) ≤ 1+k by linarith)
    rw [← one_div, div_le_iff₀ hpos]
    rw [add_comm (k : ℝ) 1]
    nlinarith [Real.sq_sqrt (show 0 ≤ (1+k : ℝ) by positivity),
      Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) k),
      sq_nonneg (Real.sqrt (1+k : ℝ)-Real.sqrt k)]
  calc
    _ ≤ ∑ k ∈ Finset.range n, 2 * (Real.sqrt (k+1 : ℝ)-Real.sqrt k) :=
      Finset.sum_le_sum fun k _ => hstep k
    _ = _ := by
      rw [← Finset.mul_sum]
      have h := Finset.sum_range_sub (fun k : ℕ => Real.sqrt k) n
      simpa only [Nat.cast_succ, Nat.cast_zero, Real.sqrt_zero, sub_zero] using
        congrArg (fun r : ℝ => 2*r) h

private theorem power_eq (L : ℕ) (hL : 0 < L) :
    (L : ℝ)^(3/2 : ℝ) = L * Real.sqrt L := by
  rw [show (3/2 : ℝ) = 1+1/2 by norm_num, Real.rpow_add (by positivity),
    Real.rpow_one, Real.sqrt_eq_rpow]

theorem sqrt_average (g : Grid) (hg : g.Legal) (Y : g.Y) :
    (∑ x ∈ g.block Y, (Real.sqrt (1+cutDistance x : ℝ))⁻¹) ≤
      64 * (g.L : ℝ)^(3/2 : ℝ) * (Real.sqrt (1+cutDistance Y : ℝ))⁻¹ := by
  have hL : 0 < g.L := by have := hg.2.1; omega
  have hLp : (0 : ℝ) < g.L := by exact_mod_cast hL
  let d := cutDistance Y
  have hdpos : 0 < Real.sqrt (1+(d : ℝ)) := Real.sqrt_pos.2 (by positivity)
  rw [power_eq _ hL]
  by_cases hd : d ≤ 1
  · let f (k : ℕ) := (Real.sqrt (1+k : ℝ))⁻¹
    have hf (k : ℕ) : 0 ≤ f k := by positivity
    have hm : Antitone f := by
      intro i j hij
      exact inv_anti₀ (Real.sqrt_pos.2 (by positivity))
        (Real.sqrt_le_sqrt (by exact_mod_cast Nat.add_le_add_left hij 1))
    have h := block_profile_mass g hg Y f hf hm
    have hs := sqrt_profile_sum (g.L+1)
    have hsqrt : Real.sqrt (g.L+1 : ℝ) ≤ 2*Real.sqrt g.L := by
      apply (Real.sqrt_le_iff).2
      refine ⟨by positivity, ?_⟩
      nlinarith [Real.sq_sqrt hLp.le, width_factor hg]
    have hsmall : Real.sqrt (1+(d : ℝ)) ≤ 2 := by
      apply (Real.sqrt_le_iff).2
      have hd' : (d : ℝ) ≤ 1 := by exact_mod_cast hd
      exact ⟨by norm_num, by linarith⟩
    have hsum : (∑ x ∈ g.block Y, f (cutDistance x)) ≤ 32*g.L*Real.sqrt g.L := by
      refine h.trans ?_
      have h₁ := mul_le_mul_of_nonneg_left hs (show 0 ≤ 4*(g.L+1 : ℝ) by positivity)
      have h₂ := mul_le_mul (width_factor hg) hsqrt
        (Real.sqrt_nonneg _) (by positivity : 0 ≤ 2*(g.L : ℝ))
      exact h₁.trans (by push_cast; nlinarith)
    refine hsum.trans ?_
    rw [← div_eq_mul_inv, le_div_iff₀ hdpos]
    nlinarith [mul_le_mul_of_nonneg_left hsmall
      (show 0 ≤ 32*(g.L : ℝ)*Real.sqrt g.L by positivity)]
  · have hd' : (2 : ℝ) ≤ d := by exact_mod_cast (show 2 ≤ d by omega)
    have hle (x : g.X) (hx : x ∈ g.block Y) :
        (Real.sqrt (1+cutDistance x : ℝ))⁻¹ ≤
          2 * (Real.sqrt g.L)⁻¹ * (Real.sqrt (1+(d : ℝ)))⁻¹ := by
      have hl := block_cut_lower g hg hx
      change (g.L : ℝ) * ((d : ℝ)-1) ≤ cutDistance x at hl
      have hsq : (g.L : ℝ)*(1+(d : ℝ)) ≤ 4*(1+(cutDistance x : ℝ)) := by nlinarith
      have hh := Real.sqrt_le_sqrt hsq
      rw [Real.sqrt_mul hLp.le, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4)] at hh
      rw [show (4 : ℝ) = 2^2 by norm_num, Real.sqrt_sq (by norm_num)] at hh
      have hxpos : 0 < Real.sqrt (1+cutDistance x : ℝ) := Real.sqrt_pos.2 (by positivity)
      have hLsqrt : 0 < Real.sqrt (g.L : ℝ) := Real.sqrt_pos.2 hLp
      rw [show 2 * (Real.sqrt g.L)⁻¹ * (Real.sqrt (1+(d : ℝ)))⁻¹ =
        2 / (Real.sqrt g.L * Real.sqrt (1+(d : ℝ))) by
          field_simp]
      rw [le_div_iff₀ (mul_pos hLsqrt hdpos), ← div_eq_inv_mul, div_le_iff₀ hxpos]
      exact hh
    calc
      _ ≤ ∑ x ∈ g.block Y, 2 * (Real.sqrt g.L)⁻¹ * (Real.sqrt (1+(d : ℝ)))⁻¹ :=
        Finset.sum_le_sum hle
      _ = ((g.block Y).card : ℝ) *
          (2 * (Real.sqrt g.L)⁻¹ * (Real.sqrt (1+(d : ℝ)))⁻¹) := by simp
      _ ≤ _ := by
        refine (mul_le_mul_of_nonneg_right (block_card_real g hg Y) (by positivity)).trans ?_
        have hLsqrt : 0 < Real.sqrt (g.L : ℝ) := Real.sqrt_pos.2 hLp
        have hsq := Real.sq_sqrt hLp.le
        change 4*(g.L : ℝ)^2 * (2 * (Real.sqrt g.L)⁻¹ * (Real.sqrt (1+(d : ℝ)))⁻¹) ≤
          64 * ((g.L : ℝ) * Real.sqrt g.L) * (Real.sqrt (1+(d : ℝ)))⁻¹
        have H : 4*(g.L : ℝ)^2 * (2 * (Real.sqrt g.L)⁻¹) ≤
            64 * ((g.L : ℝ)*Real.sqrt g.L) := by
          rw [← mul_assoc, ← div_eq_mul_inv, div_le_iff₀ hLsqrt]
          nlinarith [mul_nonneg hLp.le hLp.le]
        simpa only [mul_assoc] using mul_le_mul_of_nonneg_right H (inv_nonneg.mpr hdpos.le)

end SigmaModel.Pred.Distance
