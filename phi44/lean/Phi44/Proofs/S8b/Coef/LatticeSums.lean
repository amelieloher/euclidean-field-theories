module

public import Phi44.Defs.P1.LatticeOps
public import Mathlib.Topology.Algebra.InfiniteSum.Basic
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Lattice sums for the annulus argument in Proposition 8.12

The two estimates at paper lines 2174–2176 use the exponential sum on a
variable scale and a convergent sixth inverse power. The proofs are adapted
from an earlier formalization.
-/

open Finset

namespace Phi44.Proofs

private theorem coef_siteNorm_nonneg (z : Site) : 0 ≤ siteNorm z := Real.sqrt_nonneg _

private theorem coef_siteNorm_sq (z : Site) : siteNorm z ^ 2 = ∑ i, ((z i : ℤ) : ℝ) ^ 2 :=
  Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)

private theorem coef_siteNorm_coord (z : Site) (i : Fin 4) : |(z i : ℝ)| ≤ siteNorm z :=
  Real.abs_le_sqrt (Finset.single_le_sum (f := fun j => ((z j : ℤ) : ℝ) ^ 2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ _))

private theorem coef_one_le_siteNorm {z : Site} (hz : z ≠ 0) : 1 ≤ siteNorm z := by
  obtain ⟨i, hi⟩ : ∃ i, z i ≠ 0 := by
    by_contra! h
    exact hz (funext h)
  have h1 : (1 : ℤ) ≤ |z i| := (abs_pos.mpr hi : (0 : ℤ) < |z i|)
  have h1' : (1 : ℝ) ≤ |(z i : ℝ)| := by exact_mod_cast h1
  exact h1'.trans (coef_siteNorm_coord z i)

private theorem coef_product_summable {g : ℤ → ℝ} (hg : ∀ k, 0 ≤ g k) (hs : Summable g) :
    Summable (fun z : Site => ∏ i, g (z i)) ∧
      ∑' z : Site, ∏ i, g (z i) ≤ (∑' k, g k) ^ 4 := by
  classical
  have h (s : Finset (Site)) : ∑ z ∈ s, ∏ i, g (z i) ≤ (∑' k, g k) ^ 4 := by
    have hsub : s ⊆ Fintype.piFinset fun i : Fin 4 => s.image fun z => z i := fun z hz =>
      Fintype.mem_piFinset.mpr fun i => mem_image_of_mem (fun z : Site => z i) hz
    refine (sum_le_sum_of_subset_of_nonneg hsub fun z _ _ => prod_nonneg fun i _ => hg _).trans ?_
    rw [← prod_univ_sum]
    refine (Finset.prod_le_prod₀ (fun i _ => sum_nonneg fun _ _ => hg _) fun i _ =>
      hs.sum_le_tsum _ fun _ _ => hg _).trans_eq ?_
    rw [prod_const, card_univ, Fintype.card_fin]
  exact ⟨summable_of_sum_le (fun z => prod_nonneg fun i _ => hg _) h,
    Real.tsum_le_of_sum_le (fun z => prod_nonneg fun i _ => hg _) h⟩

private theorem coef_l1_le (z : Site) : ∑ i, |(z i : ℝ)| ≤ 2 * siteNorm z := by
  refine (abs_le_of_sq_le_sq' ?_ (mul_nonneg two_pos.le (coef_siteNorm_nonneg z))).2
  have h := sq_sum_le_card_mul_sum_sq (s := (univ : Finset (Fin 4))) (f := fun i => |(z i : ℝ)|)
  rw [card_univ, Fintype.card_fin] at h
  refine h.trans_eq ?_
  rw [mul_pow, coef_siteNorm_sq]
  simp only [sq_abs]
  norm_num

private theorem coef_geom_bound {s : ℝ} (hs : 0 < s) : (1 - Real.exp (-s))⁻¹ ≤ 1 + s⁻¹ := by
  have hr₁ : Real.exp (-s) < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hs)
  have h := Real.add_one_le_exp s
  have hpos : 0 < 1 - Real.exp (-s) := sub_pos.mpr hr₁
  rw [inv_le_iff_one_le_mul₀ hpos, Real.exp_neg]
  have hE := Real.exp_pos s
  have h₃ : s / (1 + s) ≤ 1 - (Real.exp s)⁻¹ := by
    rw [div_le_iff₀ (by linarith only [hs])]
    have : (Real.exp s)⁻¹ * (1 + s) ≤ 1 := by
      rw [inv_mul_le_iff₀ hE]
      linarith only [h]
    nlinarith only [this]
  calc
    (1 : ℝ) = (1 + s⁻¹) * (s / (1 + s)) := by
      have : 1 + s ≠ 0 := by positivity
      field_simp
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h₃ (by positivity)

private theorem coef_exp_line {s : ℝ} (hs : 0 < s) :
    Summable (fun k : ℤ => Real.exp (-s * |(k : ℝ)|)) ∧
      ∑' k : ℤ, Real.exp (-s * |(k : ℝ)|) ≤ 2 * (1 + s⁻¹) := by
  have hr₁ : Real.exp (-s) < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hs)
  have hgeo := hasSum_geometric_of_lt_one (Real.exp_pos (-s)).le hr₁
  obtain ⟨f, hf⟩ : ∃ f : ℤ → ℝ, f = fun k : ℤ => Real.exp (-s * |(k : ℝ)|) := ⟨_, rfl⟩
  have hfk (k : ℤ) : f k = Real.exp (-s) ^ k.natAbs := by
    rw [hf, ← Real.exp_nat_mul, Nat.cast_natAbs, Int.cast_abs, mul_comm]
  have h₁ : HasSum (fun n : ℕ => f n) (1 - Real.exp (-s))⁻¹ := by
    refine hgeo.congr_fun fun n => ?_
    rw [hfk, Int.natAbs_natCast]
  have h₂ : HasSum (fun n : ℕ => f (-(n + 1 : ℤ))) (Real.exp (-s) * (1 - Real.exp (-s))⁻¹) := by
    refine (hgeo.mul_left (Real.exp (-s))).congr_fun fun n => ?_
    have : (-(n + 1 : ℤ)).natAbs = n + 1 := by omega
    rw [hfk, this, pow_succ, mul_comm]
  have h := h₁.of_nat_of_neg_add_one h₂
  rw [← hf]
  refine ⟨h.summable, ?_⟩
  rw [h.tsum_eq]
  have hb := coef_geom_bound hs
  have hp : 0 ≤ (1 - Real.exp (-s))⁻¹ := inv_nonneg.mpr (sub_nonneg.mpr hr₁.le)
  linarith only [hb, mul_le_of_le_one_left hp hr₁.le]

/-- An exponential sum on scale `L ≥ 1` is at most `C_c L⁴`. -/
public theorem coef_lattice_exp_sum {c : ℝ} (hc : 0 < c) : ∃ C : ℝ, 0 < C ∧ ∀ L : ℝ, 1 ≤ L →
    Summable (fun z : Site => L⁻¹ ^ 4 * Real.exp (-c * (siteNorm z / L))) ∧
      ∑' z : Site, L⁻¹ ^ 4 * Real.exp (-c * (siteNorm z / L)) ≤ C := by
  refine ⟨(2 * (1 + 2 / c)) ^ 4, by positivity, fun L hL => ?_⟩
  have hL₀ : 0 < L := one_pos.trans_le hL
  let s := c / (2 * L)
  have hs : 0 < s := by positivity
  obtain ⟨h₁, h₂⟩ := coef_exp_line hs
  obtain ⟨h₃, h₄⟩ := coef_product_summable (fun k => (Real.exp_pos _).le) h₁
  have hle (z : Site) : Real.exp (-c * (siteNorm z / L)) ≤
      ∏ i, Real.exp (-s * |(z i : ℝ)|) := by
    rw [← Real.exp_sum, ← mul_sum, Real.exp_le_exp]
    have h := mul_le_mul_of_nonneg_left (coef_l1_le z) hs.le
    have he : s * (2 * siteNorm z) = c * (siteNorm z / L) := by
      simp only [s]
      field_simp
    rw [he] at h
    linarith only [h]
  have hsum : Summable (fun z : Site => Real.exp (-c * (siteNorm z / L))) :=
    Summable.of_nonneg_of_le (fun _ => (Real.exp_pos _).le) hle h₃
  refine ⟨hsum.mul_left _, ?_⟩
  rw [tsum_mul_left]
  have hS : ∑' k : ℤ, Real.exp (-s * |(k : ℝ)|) ≤ L * (2 * (1 + 2 / c)) := by
    refine h₂.trans ?_
    have he : s⁻¹ = L * (2 / c) := by
      simp only [s]
      field_simp
    rw [he]
    linarith only [hL]
  calc
    _ ≤ L⁻¹ ^ 4 * (L * (2 * (1 + 2 / c))) ^ 4 := by
      refine mul_le_mul_of_nonneg_left ((hsum.tsum_le_tsum hle h₃).trans (h₄.trans ?_)) (by positivity)
      exact pow_le_pow_left₀ (tsum_nonneg fun _ => (Real.exp_pos _).le) hS 4
    _ = _ := by
      rw [mul_pow, ← mul_assoc, ← mul_pow, inv_mul_cancel₀ hL₀.ne', one_pow, one_mul]

/-- The sum of `|z|⁻⁶` over nonzero sites of `ℤ⁴` converges. The zero term
vanishes by the convention for inverses. -/
public theorem coef_lattice_inv_six_summable : Summable (fun z : Site => (siteNorm z ^ 6)⁻¹) := by
  have hg : Summable (fun k : ℤ => (1 + |(k : ℝ)|) ^ (-(3 / 2) : ℝ)) := by
    have hnat : Summable (fun n : ℕ => (1 + (n : ℝ)) ^ (-(3 / 2) : ℝ)) := by
      have h := (summable_nat_add_iff 1).mpr
        (Real.summable_nat_rpow.mpr (by norm_num : (-(3 / 2) : ℝ) < -1))
      refine h.congr fun n => ?_
      push_cast
      rw [add_comm]
    refine Summable.of_nat_of_neg (hnat.congr fun n => ?_) (hnat.congr fun n => ?_)
    · rw [Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg n)]
    · rw [Int.cast_neg, Int.cast_natCast, abs_neg, abs_of_nonneg (Nat.cast_nonneg n)]
  have hp := (coef_product_summable (fun k => Real.rpow_nonneg (by positivity) _) hg).1.mul_left 64
  refine Summable.of_nonneg_of_le (fun z => inv_nonneg.mpr (pow_nonneg (coef_siteNorm_nonneg z) 6))
    (fun z => ?_) hp
  by_cases hz : z = 0
  · subst z
    rw [show siteNorm (0 : Site) = 0 by simp [siteNorm]]
    simp
  · have hR := coef_one_le_siteNorm hz
    have hR₀ : 0 < siteNorm z := one_pos.trans_le hR
    have hi (i : Fin 4) : (2 * siteNorm z) ^ (-(3 / 2) : ℝ) ≤ (1 + |(z i : ℝ)|) ^ (-(3 / 2) : ℝ) := by
      refine Real.rpow_le_rpow_of_nonpos (by positivity) ?_ (by norm_num)
      linarith only [hR, coef_siteNorm_coord z i]
    have h := Finset.prod_le_prod₀ (s := univ) (fun i _ => Real.rpow_nonneg (by positivity) _)
      fun (i : Fin 4) _ => hi i
    rw [prod_const, card_univ, Fintype.card_fin] at h
    have he : ((2 * siteNorm z) ^ (-(3 / 2) : ℝ)) ^ 4 = (64 * siteNorm z ^ 6)⁻¹ := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
      norm_num
      rw [mul_pow, mul_inv, mul_comm]
      norm_num
    rw [he] at h
    calc
      _ = 64 * (64 * siteNorm z ^ 6)⁻¹ := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left h (by norm_num)

end Phi44.Proofs
