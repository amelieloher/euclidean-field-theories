module

public import Phi44.Proofs.S7.Ref.StripPrecision
import Phi44.Proofs.S7.Capacity.ClearedBound
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Rescaled reference precision on the aliases

Paper line 1062. In the cleared chart for the fine precision, scaling
its numerator by the square of the blocking factor composes the two
widths and multiplies the mass by the same square.
-/

open Complex
open scoped BigOperators

namespace Phi44.Proofs

private theorem capacity_alias_momentum_near {b : ℕ} [NeZero b]
    {q : Fin 4 → ℂ} {x : Fin 4 → ℝ} {r : ℝ} (hq : ∀ j, ‖q j - (x j : ℂ)‖ ≤ r)
    (k : Site) (j : Fin 4) :
    ‖complexAliasMomentum b q k j - (((x j + (k j : ℝ) * (2 * Real.pi)) / b : ℝ) : ℂ)‖ ≤
      r / b := by
  simp only [complexAliasMomentum, ofReal_div, ofReal_add, ofReal_mul, ofReal_natCast,
    ofReal_intCast, ofReal_ofNat, ← sub_div, add_sub_add_right_eq_sub, norm_div, norm_natCast]
  exact div_le_div_of_nonneg_right (hq j) (Nat.cast_nonneg _)

private theorem capacity_alias_momentum_real_le_pi {b : ℕ} [NeZero b]
    {x : Fin 4 → ℝ} (hx : ∀ j, |x j| ≤ Real.pi)
    {k : Site} (hk : ∀ j, 2 * (k j).natAbs + 1 ≤ b) (j : Fin 4) :
    |(x j + (k j : ℝ) * (2 * Real.pi)) / b| ≤ Real.pi := by
  have hb : (0 : ℝ) < b := Nat.cast_pos.mpr (NeZero.pos _)
  have hk' : 2 * |(k j : ℝ)| + 1 ≤ (b : ℝ) := by
    rw [← Int.cast_abs, Int.abs_eq_natAbs]
    exact_mod_cast hk j
  rw [abs_div, abs_of_pos hb, div_le_iff₀ hb]
  refine (abs_add_le ..).trans ?_
  rw [abs_mul, abs_of_pos Real.two_pi_pos]
  calc
    |x j| + |(k j : ℝ)| * (2 * Real.pi) ≤ Real.pi + |(k j : ℝ)| * (2 * Real.pi) :=
      add_le_add (hx j) le_rfl
    _ ≤ Real.pi * b := by
      nlinarith only [mul_le_mul_of_nonneg_right hk' Real.pi_pos.le]

private theorem capacity_alias_scaled_omega_compose
    (b s : ℕ) [NeZero b] [NeZero s] (q : Fin 4 → ℂ) (k : Site) :
    (b : ℂ) ^ 2 * complexScaledOmega s (complexAliasMomentum b q k) 0 =
      complexScaledOmega (b * s) q k := by
  have hb : (b : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne _)
  have hs : (s : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne _)
  unfold complexScaledOmega
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have h : complexAliasMomentum s (complexAliasMomentum b q k) 0 j =
      complexAliasMomentum (b * s) q k j := by
    simp only [complexAliasMomentum, Pi.zero_apply, Int.cast_zero, zero_mul, add_zero,
      Nat.cast_mul]
    field_simp
  rw [h, Nat.cast_mul]
  ring

/-- Composition of the two alias widths scales the cleared numerator by the square of the first width. -/
public theorem capacity_alias_denominator_compose
    (b s : ℕ) [NeZero b] [NeZero s] (q : Fin 4 → ℂ) (k : Site) (ν t : ℂ) :
    (b : ℂ) ^ 2 * complexAliasDenominator s ν t (complexAliasMomentum b q k) 0 =
      complexAliasDenominator (b * s) ν ((b : ℂ) ^ 2 * t) q k := by
  have hb : (b : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne _)
  have hs : (s : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne _)
  unfold complexAliasDenominator
  rw [mul_add, ← mul_left_comm, capacity_alias_scaled_omega_compose]
  congr 2
  push_cast
  field_simp

/-- Rescaled reference precision is bounded at the central alias, and
its noncentral values dominate the squared alias radius. -/
public theorem capacity_scaled_precision_strip :
    ∃ r c C : ℝ, 0 < r ∧ r ≤ 1 / 256 ∧ 0 < c ∧ 0 < C ∧
      ∀ (b s : ℕ) [NeZero b] [NeZero s], Odd s → ∀ τ ∈ Set.Icc (0 : ℝ) 2,
      ∀ ν ∈ Set.Icc (1 / 2 : ℝ) 2, ∀ t > (0 : ℝ), (b : ℝ) ^ 2 * t ≤ 1 →
      ∀ (x : Fin 4 → ℝ), (∀ j, |x j| ≤ Real.pi) →
      ∀ (q : Fin 4 → ℂ), (∀ j, ‖q j - (x j : ℂ)‖ ≤ r) →
      let L := fun k => (b : ℂ) ^ 2 * periodicRefPrecision s τ ν t (complexAliasMomentum b q k)
      ‖L 0‖ ≤ C ∧ ∀ k ∈ (centredBlock b).erase 0, c * (∑ j, (k j : ℝ) ^ 2) ≤ ‖L k‖ := by
  obtain ⟨r, hr, hr', hDlow⟩ := clearedReferenceDenom_uniform_re_ge
  obtain ⟨B, hB, hDupp⟩ := capacity_clearedReferenceDenom_norm_le
  refine ⟨r, 1 / B, 600 * 1024, hr, hr', one_div_pos.mpr hB, by norm_num, ?_⟩
  intro b s _ _ hs τ hτ ν hν t ht hm x hx q hq L
  have hb₁ : (1 : ℝ) ≤ b := Nat.one_le_cast_iff_ne_zero.mpr (NeZero.ne b)
  have hb₂ : 1 ≤ (b : ℝ) ^ 2 := by nlinarith only [hb₁, sq_nonneg ((b : ℝ) - 1)]
  have ht' : t ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨ht.le, (le_mul_of_one_le_left ht.le hb₂).trans hm⟩
  have hm' : (b : ℝ) ^ 2 * t ∈ Set.Icc (0 : ℝ) 1 := ⟨by positivity, hm⟩
  let p (k : Site) : Fin 4 → ℂ := complexAliasMomentum b q k
  let y (k : Site) (j : Fin 4) : ℝ := (x j + (k j : ℝ) * (2 * Real.pi)) / b
  let D (k : Site) := clearedReferenceDenom s τ ν t (p k)
  have hchart (k : Site) (hk : ∀ j, 2 * (k j).natAbs + 1 ≤ b) :
      1 / 1024 ≤ (D k).re ∧ ‖D k‖ ≤ B ∧
      L k = complexAliasDenominator (b * s) ν ((b : ℂ) ^ 2 * t) q k / D k := by
    have hy : ∀ j, |y k j| ≤ Real.pi := capacity_alias_momentum_real_le_pi hx hk
    have hp : ∀ j, ‖p k j - (y k j : ℂ)‖ ≤ r := fun j =>
      (capacity_alias_momentum_near hq k j).trans (div_le_self hr.le hb₁)
    have hlow : 1 / 1024 ≤ (D k).re :=
      hDlow s hs τ hτ (y k) hy (p k) hp ν t hν ht' ν t
        (by simpa only [sub_self, norm_zero] using hr.le)
        (by simpa only [sub_self, norm_zero] using hr.le)
    have hupp : ‖D k‖ ≤ B := hDupp s hs τ hτ (y k) hy (p k) (fun j => (hp j).trans hr')
      ν t hν ht' ν t (by simp) (by simp)
    have hne : D k ≠ 0 := by
      intro hz
      rw [hz, zero_re] at hlow
      norm_num at hlow
    have ha (a : Site) (ha : a ∈ (centredBlock s).erase 0) :
        complexAliasDenominator s ν t (p k) a ≠ 0 := by
      intro he
      have hh := complexAliasDenominator_re_ge (ν := (ν : ℂ)) (t := (t : ℂ)) hy (fun j => (hp j).trans hr')
        (cap_centered_alias_bound (Finset.mem_of_mem_erase ha)) (Finset.ne_of_mem_erase ha)
        hν ht' (by simp) (by simp)
      rw [he, zero_re] at hh
      exact (by norm_num : ¬(1 : ℝ) ≤ 0) ((cap_centered_alias_noncentral_ge (Finset.ne_of_mem_erase ha)).trans hh)
    refine ⟨hlow, hupp, ?_⟩
    change (b : ℂ) ^ 2 * periodicRefPrecision s τ ν t (p k) = _
    rw [periodicRefPrecision_eq_cleared hs τ ν t (p k) ha hne, ← mul_div_assoc,
      capacity_alias_denominator_compose]
  have hmass : (((b : ℝ) ^ 2 * t : ℝ) : ℂ) = (b : ℂ) ^ 2 * t := by push_cast; rfl
  have hνc : ‖(ν : ℂ) - (ν : ℂ)‖ ≤ 1 / 256 := by simp
  have htc : ‖(b : ℂ) ^ 2 * t - (((b : ℝ) ^ 2 * t : ℝ) : ℂ)‖ ≤ 1 / 256 := by
    rw [hmass, sub_self, norm_zero]
    norm_num
  constructor
  · have h0 (j : Fin 4) : 2 * ((0 : Site) j).natAbs + 1 ≤ b := by
      simpa using Nat.succ_le_of_lt (NeZero.pos b)
    obtain ⟨hlo, _, he⟩ := hchart 0 h0
    rw [he, norm_div]
    have hn := complexAliasDenominator_zero_norm_le (s := b * s) hx
      (fun j => (hq j).trans hr') hν hm' hνc htc
    exact (div_le_div₀ (by norm_num) hn (by norm_num) (hlo.trans (re_le_norm _))).trans_eq (by norm_num)
  · intro k hk
    have hkb := cap_centered_alias_bound (Finset.mem_of_mem_erase hk)
    have hks (j : Fin 4) := (hkb j).trans (Nat.le_mul_of_pos_right b (NeZero.pos s))
    obtain ⟨hlo, hupp, he⟩ := hchart k hkb
    have hn := complexAliasDenominator_re_ge (s := b * s) hx (fun j => (hq j).trans hr')
      hks (Finset.ne_of_mem_erase hk) hν hm' hνc htc
    rw [he, norm_div, one_div_mul_eq_div]
    exact div_le_div₀ (norm_nonneg _) (hn.trans (re_le_norm _))
      (lt_of_lt_of_le (by norm_num) (hlo.trans (re_le_norm _))) hupp

end Phi44.Proofs
