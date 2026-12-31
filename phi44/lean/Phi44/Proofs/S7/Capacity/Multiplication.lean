module

public import Phi44.Proofs.S7.Capacity.LocalizationForms
import Phi44.Proofs.S7.Convex.Laplacian
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Multiplication in the screened form and compensated form

Paper lines 1110–1115. A bounded multiplier varying on the block scale
costs a bounded factor in the screened energy. The compensated energy
has the additional weighted IMS error.
-/

open Matrix Finset
open scoped Matrix

namespace Phi44.Proofs

/-- Product rule estimate for a single real multiplier. -/
public theorem capacity_screened_mul {N : ℕ} [NeZero N] (b : ℕ)
    (u τ : TorusField N) {s : ℝ}
    (hval : ∀ x, |τ x| ≤ s)
    (hdiff : ∀ x k, |τ (x + unitSite k) - τ x| ≤ s / b) :
    coerciveEnergy b (fun x => τ x * u x) ≤ 9 * s ^ 2 * coerciveEnergy b u := by
  have he (f : TorusField N) :
      coerciveEnergy b f = (∑ k : Fin 4, ∑ x, (f (x + unitSite k) - f x) ^ 2) +
        ((b : ℝ) ^ 2)⁻¹ * ∑ x, f x ^ 2 := by
    rw [coercive_energy_eq, coerciveMass]
    unfold coerciveQ
    rw [convex_laplacian_energy]
  simp only [he]
  have hstep (x : TorusSite N) (k : Fin 4) :
      (τ (x + unitSite k) * u (x + unitSite k) - τ x * u x) ^ 2 ≤
        2 * s ^ 2 * (u (x + unitSite k) - u x) ^ 2 + 2 * (s / b) ^ 2 * u x ^ 2 := by
    let y := x + unitSite k
    have hu : τ y ^ 2 ≤ s ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hval y) 2
    have hd : (τ y - τ x) ^ 2 ≤ (s / b) ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hdiff x k) 2
    have hh := sq_nonneg (τ y * (u y - u x) - (τ y - τ x) * u x)
    change (τ y * u y - τ x * u x) ^ 2 ≤ 2 * s ^ 2 * (u y - u x) ^ 2 + 2 * (s / b) ^ 2 * u x ^ 2
    nlinarith only [hh, mul_le_mul_of_nonneg_right hu (sq_nonneg (u y - u x)),
      mul_le_mul_of_nonneg_right hd (sq_nonneg (u x))]
  have hgrad := sum_le_sum (s := (univ : Finset (Fin 4))) fun k _ => sum_le_sum (s := (univ : Finset (TorusSite N))) fun x _ => hstep x k
  simp only [sum_add_distrib, ← mul_sum, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat] at hgrad
  have hm : (∑ x, (τ x * u x) ^ 2) ≤ s ^ 2 * ∑ x, u x ^ 2 := by
    rw [mul_sum]
    exact sum_le_sum fun x _ => by
      rw [mul_pow, ← sq_abs (τ x)]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) (hval x) 2) (sq_nonneg _)
  have hg : 0 ≤ ∑ k : Fin 4, ∑ x, (u (x + unitSite k) - u x) ^ 2 := by positivity
  have hmass := mul_le_mul_of_nonneg_left hm (show 0 ≤ ((b : ℝ) ^ 2)⁻¹ by positivity)
  rw [div_pow, div_eq_mul_inv] at hgrad
  nlinarith only [hgrad, hmass, mul_nonneg (sq_nonneg s) hg]

private theorem capacity_qform_sub_le {X : Type*} [Fintype X] (P : Matrix X X ℝ)
    (hP : FormLE 0 P) (u v : X → ℝ) :
    (u - v) ⬝ᵥ (P *ᵥ (u - v)) ≤ 2 * (u ⬝ᵥ (P *ᵥ u)) + 2 * (v ⬝ᵥ (P *ᵥ v)) := by
  have h := hP (u + v)
  simp only [zero_mulVec, dotProduct_zero, mulVec_add, add_dotProduct, dotProduct_add] at h
  simp only [mulVec_sub, sub_dotProduct, dotProduct_sub]
  linarith only [h]

private theorem capacity_posPart_lip (x y : ℝ) :
    |max 0 x - max 0 y| ≤ |x - y| := by
  rcases le_total x 0 with hx | hx <;> rcases le_total y 0 with hy | hy
  · simp only [max_eq_left hx, max_eq_left hy, sub_self, abs_zero, abs_nonneg]
  · rw [max_eq_left hx, max_eq_right hy, zero_sub, abs_neg, abs_of_nonneg hy, abs_of_nonpos (by linarith only [hx, hy])]
    linarith only [hx]
  · rw [max_eq_right hx, max_eq_left hy, sub_zero, abs_of_nonneg hx, abs_of_nonneg (by linarith only [hx, hy])]
    linarith only [hy]
  · simp only [max_eq_right hx, max_eq_right hy, le_refl]

/-- A signed cutoff is the difference of two nonnegative cutoffs.
Each of those is bounded by the IMS estimate for one cutoff. -/
public theorem capacity_compensated_mul {r : ℝ} (hr : 0 < r) :
    ∃ B > (0 : ℝ), ∀ (N b : ℕ) [NeZero N] [NeZero b]
      (u w τ : TorusField N) (_hw : ∀ x, 0 ≤ w x),
      ∀ (A s : ℝ), 0 ≤ A → 0 ≤ s →
      (∀ x, |τ x| ≤ s) → (∀ x y, |τ x - τ y| ≤ (s / b) * torusDist x y) →
      ∀ M : Matrix (TorusSite N) (TorusSite N) ℝ, FormLE 0 M →
      (∀ x y, |M x y| ≤ A * env r w ![x, y]) →
      (fun x => τ x * u x) ⬝ᵥ (M *ᵥ fun x => τ x * u x) ≤
        s ^ 2 * (8 * (u ⬝ᵥ (M *ᵥ u)) + A * B * ((b : ℝ) ^ 2)⁻¹ * capacityR (r / 2) w u) := by
  obtain ⟨B, hB, hLoc⟩ := capacity_weighted_localization hr
  refine ⟨12 * B, by positivity, ?_⟩
  intro N b _ _ u w τ hw A s hA hs hval hlip M hM hentry
  have hu : 0 ≤ u ⬝ᵥ (M *ᵥ u) := by simpa only [zero_mulVec, dotProduct_zero] using hM u
  by_cases hs' : s = 0
  · have hτ : ∀ x, τ x = 0 := fun x => abs_eq_zero.mp
      (le_antisymm ((hval x).trans_eq hs') (abs_nonneg _))
    simp only [hs', zero_pow (by decide : 2 ≠ 0), zero_mul, hτ]
    change (0 : TorusField N) ⬝ᵥ (M *ᵥ 0) ≤ _
    rw [mulVec_zero, dotProduct_zero]
  have hs₀ : 0 < s := lt_of_le_of_ne hs (Ne.symm hs')
  let p (x : TorusSite N) := max 0 (τ x / s)
  let n (x : TorusSite N) := max 0 (-(τ x / s))
  have hlims (f : TorusField N) (hf : ∀ x, 0 ≤ f x ∧ f x ≤ 1)
      (hd : ∀ x y, |f x - f y| ≤ torusDist x y / b) :
      (fun x => f x * u x) ⬝ᵥ (M *ᵥ fun x => f x * u x) ≤
        2 * (u ⬝ᵥ (M *ᵥ u)) + 3 * A * B * ((b : ℝ) ^ 2)⁻¹ * capacityR (r / 2) w u := by
    have hh := hLoc N b u w hw (fun _ : Unit => f) 1 1 A (by norm_num) (by norm_num) hA
      (fun _ x => hf x) (fun x => by
        classical
        exact_mod_cast (card_filter_le (s := (univ : Finset Unit)) (fun _ => f x ≠ 0)))
      (fun _ x y => by simpa only [one_div, div_eq_inv_mul, mul_one] using hd x y) M hM hentry
    simpa only [Fintype.sum_unique, one_add_one_eq_two, one_pow, mul_one,
      one_mul, show (1 : ℝ) + 2 = 3 by norm_num] using hh
  have hnorm (x : TorusSite N) : |τ x / s| ≤ 1 := by
    rw [abs_div, abs_of_pos hs₀, div_le_one hs₀]
    exact hval x
  have hd (x y : TorusSite N) : |τ x / s - τ y / s| ≤ torusDist x y / b := by
    rw [← sub_div, abs_div, abs_of_pos hs₀]
    refine (div_le_div_of_nonneg_right (hlip x y) hs).trans_eq ?_
    field_simp [hs']
  have hp := hlims p (fun x => ⟨le_max_left _ _, max_le zero_le_one ((le_abs_self _).trans (hnorm x))⟩)
    (fun x y => (capacity_posPart_lip _ _).trans (hd x y))
  have hn := hlims n (fun x => ⟨le_max_left _ _, max_le zero_le_one ((neg_le_abs _).trans (hnorm x))⟩)
    (fun x y => (capacity_posPart_lip _ _).trans (by rw [neg_sub_neg, abs_sub_comm]; exact hd x y))
  have he : (fun x => τ x * u x) =
      s • ((fun x => p x * u x) - fun x => n x * u x) := by
    funext x
    simp only [p, n, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
    rcases le_total 0 (τ x / s) with hx | hx
    · rw [max_eq_right hx, max_eq_left (neg_nonpos.mpr hx), zero_mul, sub_zero, ← mul_assoc,
        mul_div_cancel₀ _ hs']
    · rw [max_eq_left hx, max_eq_right (neg_nonneg.mpr hx), zero_mul, neg_mul, sub_neg_eq_add, zero_add,
        ← mul_assoc, mul_div_cancel₀ _ hs']
  rw [he, mulVec_smul, smul_dotProduct, dotProduct_smul]
  simp only [smul_eq_mul, ← mul_assoc, ← pow_two]
  exact mul_le_mul_of_nonneg_left ((capacity_qform_sub_le M hM _ _).trans (by linarith only [hp, hn])) (sq_nonneg _)

end Phi44.Proofs
