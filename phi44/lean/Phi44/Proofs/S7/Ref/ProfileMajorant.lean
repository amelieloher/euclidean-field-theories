module

public import Phi44.Proofs.S7.Ref.ClearedSymbol
import Mathlib.Analysis.PSeries
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Absolute estimates for the conditional-mean alias sums

Paper line 671. Even with the gradient factor, each noncentral alias term
has a summable envelope, uniformly in the block width. We work with a
fixed integer offset inside a block, so the coarse-periodic sums can be
estimated before taking Fourier coefficients.
-/

open Complex
open scoped BigOperators

namespace Phi44.Proofs

/-- The extra phase at integer offset `d` inside a block. -/
@[expose] public noncomputable def profileOffsetPhase (s : ℕ) (q : Fin 4 → ℂ) (k d : Site) : ℂ :=
  exp ((∑ j, complexAliasMomentum s q k j * (d j : ℂ)) * I)

/-- The factor for one fine difference multiplied by the block width.
Using no coordinate gives the undifferenced term. -/
@[expose] public noncomputable def profileOffsetDifference (s : ℕ) (q : Fin 4 → ℂ)
    (k : Site) (j : Option (Fin 4)) : ℂ :=
  match j with
  | none => 1
  | some i => (s : ℂ) * (exp (complexAliasMomentum s q k i * I) - 1)

private theorem aliasMomentum_im_le {s : ℕ} [NeZero s] {q : Fin 4 → ℂ} {x : Fin 4 → ℝ}
    (h : ∀ j, ‖q j - (x j : ℂ)‖ ≤ 1) (k : Site) (j : Fin 4) :
    |(complexAliasMomentum s q k j).im| ≤ (s : ℝ)⁻¹ := by
  let p := (x j + (k j : ℝ) * (2 * Real.pi)) / s
  have he : complexAliasMomentum s q k j - (p : ℂ) = (q j - (x j : ℂ)) / (s : ℂ) := by
    simp only [p, complexAliasMomentum, ofReal_add, ofReal_mul, ofReal_div, ofReal_ofNat,
      ofReal_intCast, ofReal_natCast, ← sub_div, add_sub_add_right_eq_sub]
  have hi := abs_im_le_norm (complexAliasMomentum s q k j - (p : ℂ))
  rw [sub_im, ofReal_im, sub_zero, he, norm_div, Complex.norm_natCast] at hi
  exact hi.trans (by rw [← one_div]; exact div_le_div_of_nonneg_right (h j) (Nat.cast_nonneg _))

/-- The phase of an integer offset of size at most the block width in each
direction has a uniformly bounded modulus. -/
public theorem profileOffsetPhase_norm_le {s : ℕ} [NeZero s] {q : Fin 4 → ℂ} {x : Fin 4 → ℝ}
    (hq : ∀ j, ‖q j - (x j : ℂ)‖ ≤ 1) (k d : Site) (hd : ∀ j, |(d j : ℝ)| ≤ s) :
    ‖profileOffsetPhase s q k d‖ ≤ Real.exp 4 := by
  have hs : (0 : ℝ) < s := Nat.cast_pos.mpr (NeZero.pos _)
  rw [profileOffsetPhase, norm_exp]
  apply Real.exp_le_exp.mpr
  simp only [mul_re, I_re, I_im, mul_zero, mul_one, zero_sub, im_sum, mul_im,
    intCast_re, intCast_im, zero_add, ← Finset.sum_neg_distrib]
  calc
    _ ≤ ∑ _ : Fin 4, (1 : ℝ) := Finset.sum_le_sum fun j _ => by
      calc
        _ ≤ |(complexAliasMomentum s q k j).im * (d j : ℝ)| := neg_le_abs _
        _ ≤ (s : ℝ)⁻¹ * s := by
          rw [abs_mul]
          exact mul_le_mul (aliasMomentum_im_le hq k j) (hd j) (abs_nonneg _) (inv_nonneg.mpr hs.le)
        _ = 1 := inv_mul_cancel₀ hs.ne'
    _ = _ := by norm_num

/-- The scaled gradient factor grows at most linearly in the selected
alias coordinate. -/
public theorem profileOffsetDifference_norm_le {s : ℕ} [NeZero s]
    {q : Fin 4 → ℂ} {x : Fin 4 → ℝ} (hx : ∀ j, |x j| ≤ Real.pi)
    (hq : ∀ j, ‖q j - (x j : ℂ)‖ ≤ 1) (k : Site) (j : Option (Fin 4)) :
    ‖profileOffsetDifference s q k j‖ ≤
      13 * (Real.exp 1 + 2) * (match j with | none => 1 | some i => max 1 |(k i : ℝ)|) := by
  cases j with
  | none =>
    simp only [profileOffsetDifference, norm_one, mul_one]
    linarith only [Real.exp_pos 1]
  | some i =>
    let p := complexAliasMomentum s q k i
    have hs : (0 : ℝ) < s := Nat.cast_pos.mpr (NeZero.pos _)
    have hs1 : (1 : ℝ) ≤ s := Nat.one_le_cast_iff_ne_zero.mpr (NeZero.ne s)
    have hn : ‖q i‖ ≤ 5 := (norm_le_norm_sub_add (q i) (x i : ℂ)).trans (by
      rw [norm_real, Real.norm_eq_abs]
      linarith only [hq i, hx i, Real.pi_le_four])
    have harg : (s : ℝ) * ‖p‖ ≤ 13 * max 1 |(k i : ℝ)| := by
      simp only [p, complexAliasMomentum, norm_div, Complex.norm_natCast, mul_div_cancel₀ _ hs.ne']
      refine (norm_add_le ..).trans ?_
      rw [norm_mul, norm_mul, Complex.norm_ofNat, norm_real, Real.norm_of_nonneg Real.pi_pos.le,
        norm_intCast]
      nlinarith only [hn, mul_le_mul_of_nonneg_left Real.pi_le_four (abs_nonneg (k i : ℝ)),
        le_max_left 1 |(k i : ℝ)|, le_max_right 1 |(k i : ℝ)|]
    have him := aliasMomentum_im_le (s := s) hq k i
    have hsmall : ‖exp (p * I) - 1‖ ≤ (Real.exp 1 + 2) * ‖p‖ := by
      by_cases hp : ‖p‖ ≤ 1
      · have hp' : ‖p * I‖ ≤ 1 := by simpa only [norm_mul, norm_I, mul_one] using hp
        refine (norm_exp_sub_one_le hp').trans ?_
        rw [norm_mul, norm_I, mul_one]
        exact mul_le_mul_of_nonneg_right (by linarith only [Real.exp_pos 1]) (norm_nonneg _)
      · have he : ‖exp (p * I)‖ ≤ Real.exp 1 := by
          rw [norm_exp, mul_re, I_re, I_im, mul_zero, mul_one, zero_sub]
          apply Real.exp_le_exp.mpr
          exact (neg_le_abs _).trans (him.trans ((inv_le_one₀ hs).mpr hs1))
        exact ((norm_sub_le ..).trans (by rw [norm_one]; linarith only [he])).trans
          (le_mul_of_one_le_right (by positivity) (le_of_not_ge hp))
    change ‖(s : ℂ) * (exp (p * I) - 1)‖ ≤ _
    rw [norm_mul, Complex.norm_natCast]
    exact (mul_le_mul_of_nonneg_left hsmall hs.le).trans (by
      nlinarith only [mul_le_mul_of_nonneg_left harg
        (show 0 ≤ Real.exp 1 + 2 by positivity)])

/-- A summable majorant for the alias terms including the scaled difference. -/
@[expose] public noncomputable def profileAliasMajorant (k : Site) : ℝ :=
  ∏ i, (max 1 |(k i : ℝ)|) ^ (-(5 / 4) : ℝ)

private theorem profileAliasMajorant_nonneg (k : Site) : 0 ≤ profileAliasMajorant k :=
  Finset.prod_nonneg fun _i _ => Real.rpow_nonneg (zero_le_one.trans (le_max_left _ _)) _

/-- All centered alias sums of the majorant are uniformly bounded. -/
public theorem profileAliasMajorant_sum_le :
    ∃ C > (0 : ℝ), ∀ s : ℕ, ∑ k ∈ (centredBlock s).erase 0, profileAliasMajorant k ≤ C := by
  classical
  let f (z : ℤ) := (max 1 |(z : ℝ)|) ^ (-(5 / 4) : ℝ)
  let g (z : ℤ) := if z = 0 then (1 : ℝ) else 0
  have hg : Summable g := (hasSum_ite_eq 0 (1 : ℝ)).summable
  have hf : Summable f := ((Real.summable_abs_int_rpow (by norm_num : (1 : ℝ) < 5 / 4)).add hg).congr
    fun k => by
      by_cases hk : k = 0
      · simp [f, g, hk, Real.zero_rpow (by norm_num : (-(5 / 4) : ℝ) ≠ 0)]
      · have h : (1 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast Int.one_le_abs hk
        simp only [f, g, hk, ite_false, add_zero, max_eq_right h]
  have hf₀ (k : ℤ) : 0 ≤ f k := by dsimp [f]; positivity
  let C := (∑' k, f k) ^ 4
  have hC : 0 < C := pow_pos (hf.tsum_pos hf₀ 0 (by simp [f])) _
  refine ⟨C, hC, fun s => ?_⟩
  calc
    _ ≤ ∑ k ∈ centredBlock s, profileAliasMajorant k :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _) (fun k _ _ =>
        profileAliasMajorant_nonneg k)
    _ = ∏ _j : Fin 4, ∑ n ∈ (Finset.Icc (-(s : ℤ)) s).filter fun z => 2 * |z| < (s : ℤ), f n := by
      unfold profileAliasMajorant centredBlock
      exact Finset.sum_prod_piFinset _ (fun _ n => f n)
    _ ≤ ∏ _ : Fin 4, ∑' k, f k :=
      Finset.prod_le_prod₀ (fun _ _ => Finset.sum_nonneg fun k _ => hf₀ k)
        (fun _ _ => hf.sum_le_tsum _ (fun k _ => hf₀ k))
    _ = C := by simp [C]

/-- The quadratic alias denominator compensates for the loss of one power
from the scaled gradient factor. -/
public theorem profileAliasMajorant_ge {k : Site} (hk : k ≠ 0) (j : Option (Fin 4)) :
    ((∏ i, (max 1 |(k i : ℝ)|)⁻¹) *
      (match j with | none => 1 | some i => max 1 |(k i : ℝ)|)) /
        (∑ i, (k i : ℝ) ^ 2) ≤ profileAliasMajorant k := by
  let D (i : Fin 4) := max 1 |(k i : ℝ)|
  let S := ∑ i, (k i : ℝ) ^ 2
  let u := Real.sqrt S
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hk
  have hSi : (k i : ℝ) ^ 2 ≤ S := Finset.single_le_sum (f := fun i => (k i : ℝ) ^ 2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ _)
  have hi1 : (1 : ℝ) ≤ |(k i : ℝ)| := by exact_mod_cast Int.one_le_abs hi
  have hS : 1 ≤ S := by
    have hh := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1) hi1 2
    rw [one_pow, sq_abs] at hh
    exact hh.trans hSi
  have hu : 1 ≤ u := Real.one_le_sqrt.mpr hS
  have hu0 : 0 < u := zero_lt_one.trans_le hu
  have hu2 : u ^ 2 = S := Real.sq_sqrt (zero_le_one.trans hS)
  have hDu (i : Fin 4) : D i ≤ u := by
    refine max_le hu ?_
    have hi' : (k i : ℝ) ^ 2 ≤ S := Finset.single_le_sum (f := fun i => (k i : ℝ) ^ 2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ _)
    exact (sq_le_sq₀ (abs_nonneg _) hu0.le).mp (by rwa [sq_abs, hu2])
  let W := match j with | none => (1 : ℝ) | some i => D i
  have hj : W ≤ u := by cases j with
    | none => exact hu
    | some i => exact hDu i
  have h1 : W / S ≤ u⁻¹ := by
    rw [← hu2]
    refine (div_le_div_of_nonneg_right hj (sq_nonneg u)).trans_eq ?_
    rw [sq, ← div_div, div_self hu0.ne', one_div]
  have h2 : u⁻¹ ≤ ∏ i, (D i) ^ (-(1 / 4) : ℝ) := by
    calc
      _ = ∏ _ : Fin 4, u ^ (-(1 / 4) : ℝ) := by
        simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        rw [← Real.rpow_mul_natCast hu0.le]
        norm_num [Real.rpow_neg_one]
      _ ≤ _ := Finset.prod_le_prod₀ (fun _ _ => Real.rpow_nonneg hu0.le _)
        (fun i _ => Real.rpow_le_rpow_of_nonpos (zero_lt_one.trans_le (le_max_left _ _))
          (hDu i) (by norm_num))
  change ((∏ i, (D i)⁻¹) * W) / S ≤ ∏ i, (D i) ^ (-(5 / 4) : ℝ)
  rw [mul_div_assoc]
  have hprod : 0 ≤ ∏ i, (D i)⁻¹ := Finset.prod_nonneg fun i _ =>
    inv_nonneg.mpr (zero_le_one.trans (le_max_left 1 |(k i : ℝ)|))
  refine (mul_le_mul_of_nonneg_left (h1.trans h2) hprod).trans_eq ?_
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [← Real.rpow_neg_one, ← Real.rpow_add (zero_lt_one.trans_le (le_max_left 1 |(k i : ℝ)|))]
  norm_num [D]

end Phi44.Proofs
