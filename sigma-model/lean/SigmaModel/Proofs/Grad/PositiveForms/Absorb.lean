module

public import SigmaModel.Proofs.Grad.PositiveForms.LocalCost

/-!
# Local scalar remainders for GradVelocityPositiveForms
P2:L3441–3445. Reduce the products of local scales to the weighted
third chord moment, the squared projected edge average and the noise power.
-/

public section

namespace SigmaModel.GradVelocityPositiveForms

theorem edge_square_split {A C l t g B m τ T : ℝ}
    (ht : 0 ≤ t) (hg : 0 ≤ g)
    (hl : l = g + t) (hl1 : l ≤ 1) (hlτ : l ≤ T * τ) :
    (A + C * (l * (B + l * m) + t * Real.sqrt t * m)) ^ 2 ≤
      2 * A ^ 2 + 80 * C ^ 2 * (T ^ 2 * τ ^ 2 * B ^ 2 +
        (t ^ 3 + g ^ (5 / 2 : ℝ)) * m ^ 2) := by
  have hl0 : 0 ≤ l := by linarith
  have hτT : 0 ≤ T * τ := hl0.trans hlτ
  have hg1 : g ≤ 1 := by linarith
  have ht1 : t ≤ 1 := by linarith
  have hsplit {a b : ℝ} : (a + b) ^ 2 ≤ 2 * (a ^ 2 + b ^ 2) := by
    nlinarith only [sq_nonneg (a - b)]
  have hl4 : l ^ 4 ≤ 8 * (g ^ 4 + t ^ 4) := by
    have h₁ : l ^ 2 ≤ 2 * (g ^ 2 + t ^ 2) := hl ▸ hsplit
    have h₂ := pow_le_pow_left₀ (sq_nonneg l) h₁ 2
    have h₃ := hsplit (a := g ^ 2) (b := t ^ 2)
    nlinarith only [h₂, h₃]
  have hg4 : g ^ 4 ≤ g ^ (5 / 2 : ℝ) := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_ge' hg hg1 (by norm_num) (by norm_num)
  have ht4 : t ^ 4 ≤ t ^ 3 := by
    nlinarith only [mul_le_mul_of_nonneg_left ht1 (pow_nonneg ht 3)]
  have h₁ := hsplit (a := A) (b := C * (l * (B + l * m) + t * Real.sqrt t * m))
  have h₂ : (l * (B + l * m) + t * Real.sqrt t * m) ^ 2 ≤
      2 * (l * B) ^ 2 + 4 * ((l ^ 2 * m) ^ 2 + (t * Real.sqrt t * m) ^ 2) := by
    have ha := hsplit (a := l * B) (b := l ^ 2 * m + t * Real.sqrt t * m)
    have hb := hsplit (a := l ^ 2 * m) (b := t * Real.sqrt t * m)
    nlinarith only [ha, hb]
  have h₃ := mul_le_mul_of_nonneg_left h₂ (show 0 ≤ 2 * C ^ 2 by positivity)
  have h₄ := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hl0 hlτ 2) (sq_nonneg B)
  have h₅ := mul_le_mul_of_nonneg_right
    (hl4.trans (mul_le_mul_of_nonneg_left (add_le_add hg4 ht4) (by norm_num))) (sq_nonneg m)
  have h₆ := congrArg (fun s : ℝ => t ^ 2 * m ^ 2 * s) (Real.sq_sqrt ht)
  have h₇ : 2 * (l * B) ^ 2 + 4 * ((l ^ 2 * m) ^ 2 + (t * Real.sqrt t * m) ^ 2) ≤
      40 * (T ^ 2 * τ ^ 2 * B ^ 2 + (t ^ 3 + g ^ (5 / 2 : ℝ)) * m ^ 2) := by
    nlinarith only [h₄, h₅, h₆, mul_nonneg (sq_nonneg (T * τ)) (sq_nonneg B),
      mul_nonneg (pow_nonneg ht 3) (sq_nonneg m),
      mul_nonneg (Real.rpow_nonneg hg (5 / 2)) (sq_nonneg m)]
  have h₈ := mul_le_mul_of_nonneg_left h₇ (show 0 ≤ 2 * C ^ 2 by positivity)
  nlinarith only [h₁, h₃, h₈]

theorem chord_power_split {A C W H t g B m τ T : ℝ} (hA : 0 ≤ A) (hC : 0 ≤ C)
    (ht : 0 ≤ t) (hg : 0 ≤ g) (hW : 0 ≤ W) (hAt : A ≤ W * t)
    (hl1 : g + t ≤ 1) (hlτ : g + t ≤ T * τ) :
    let R := A + C * (t ^ 3 + g)
    R ^ (5 / 2 : ℝ) * (m ^ 2 + (H * (B + (g + t) * m)) ^ 2) ≤
      2 ^ (5 / 2 : ℝ) * A ^ (5 / 2 : ℝ) * m ^ 2 +
      (4 ^ (5 / 2 : ℝ) * C ^ (5 / 2 : ℝ) + 16 * H ^ 2 * (W + C) ^ (5 / 2 : ℝ)) *
        (T ^ 2 * τ ^ 2 * B ^ 2 + (t ^ 3 + g ^ (5 / 2 : ℝ)) * m ^ 2) := by
  dsimp only
  let l := g + t
  let R := A + C * (t ^ 3 + g)
  let p : ℝ := 5 / 2
  have hp : 0 ≤ p := by norm_num [p]
  have hl : 0 ≤ l := add_nonneg hg ht
  have ht1 : t ≤ 1 := by linarith
  have hg1 : g ≤ 1 := by linarith
  have hR : 0 ≤ R := by dsimp [R]; positivity
  have hRpow : R ^ p ≤ 2 ^ p * A ^ p + 4 ^ p * C ^ p * (t ^ 3 + g ^ p) := by
    have ht' : (t ^ 3) ^ p ≤ t ^ 3 := by
      calc
        _ = t ^ ((3 : ℝ) * p) := by rw [Real.rpow_mul ht]; norm_num
        _ ≤ t ^ (3 : ℝ) := Real.rpow_le_rpow_of_exponent_ge' ht ht1 (by norm_num)
          (by norm_num [p])
        _ = t ^ (3 : ℕ) := by norm_num
    have hsplit := add_rpow_bound hA (show 0 ≤ C * (t ^ 3 + g) by positivity) hp
    rw [Real.mul_rpow hC (by positivity)] at hsplit
    have hinner := (add_rpow_bound (pow_nonneg ht 3) hg hp).trans
      (mul_le_mul_of_nonneg_left (add_le_add ht' le_rfl) (Real.rpow_nonneg (by norm_num) p))
    calc
      _ ≤ _ := hsplit
      _ ≤ 2 ^ p * (A ^ p + C ^ p * (2 ^ p * (t ^ 3 + g ^ p))) :=
        mul_le_mul_of_nonneg_left (add_le_add le_rfl
          (mul_le_mul_of_nonneg_left hinner (Real.rpow_nonneg hC p)))
          (Real.rpow_nonneg (by norm_num) _)
      _ = _ := by rw [show (4 : ℝ) = 2 * 2 by norm_num, Real.mul_rpow (by norm_num) (by norm_num)]
                  ring
  have hRlin : R ≤ (W + C) * l := by
    have h₁ : t ^ 3 ≤ t := by
      have h₂ := pow_le_pow_left₀ ht ht1 2
      rw [one_pow] at h₂
      nlinarith only [mul_le_mul_of_nonneg_left h₂ ht]
    dsimp [R, l]
    nlinarith only [hAt, mul_nonneg hW hg, mul_le_mul_of_nonneg_left h₁ hC]
  have hR' := (Real.rpow_le_rpow hR hRlin hp)
  rw [Real.mul_rpow (add_nonneg hW hC) hl] at hR'
  have hl2 : l ^ p ≤ T ^ 2 * τ ^ 2 := by
    have hh := Real.rpow_le_rpow_of_exponent_ge' hl hl1 (by norm_num : 0 ≤ (2 : ℝ))
      (by norm_num [p] : 2 ≤ p)
    rw [Real.rpow_two] at hh
    exact hh.trans ((pow_le_pow_left₀ hl hlτ 2).trans_eq (by ring))
  have hlp : l ^ p * l ^ 2 ≤ 4 * (t ^ 3 + g ^ p) := by
    rw [← Real.rpow_two l, ← Real.rpow_add' hl (by norm_num [p])]
    have h₁ : l ^ (p + 2) ≤ l ^ (3 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_ge' hl hl1 (by norm_num) (by norm_num [p])
    rw [show (3 : ℝ) = (3 : ℕ) by norm_num, Real.rpow_natCast] at h₁
    have h₂ : l ^ 3 ≤ 4 * (t ^ 3 + g ^ 3) := by
      dsimp [l]
      nlinarith only [mul_nonneg (add_nonneg hg ht) (sq_nonneg (t - g))]
    have h₃ : g ^ 3 ≤ g ^ p := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_ge' hg hg1 hp (by norm_num [p])
    exact h₁.trans (h₂.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl h₃) (by norm_num)))
  have hV : (B + l * m) ^ 2 ≤ 2 * B ^ 2 + 2 * l ^ 2 * m ^ 2 := by
    nlinarith only [sq_nonneg (B - l * m)]
  have hshape : l ^ p * (B + l * m) ^ 2 ≤
      16 * (T ^ 2 * τ ^ 2 * B ^ 2 + (t ^ 3 + g ^ p) * m ^ 2) := by
    have ha := mul_le_mul_of_nonneg_left hV (Real.rpow_nonneg hl p)
    have hb := mul_le_mul_of_nonneg_right hl2 (sq_nonneg B)
    have hc := mul_le_mul_of_nonneg_right hlp (sq_nonneg m)
    nlinarith only [ha, hb, hc, mul_nonneg (sq_nonneg (T * τ)) (sq_nonneg B),
      mul_nonneg (add_nonneg (pow_nonneg ht 3) (Real.rpow_nonneg hg p)) (sq_nonneg m)]
  have h₁ := mul_le_mul_of_nonneg_right hRpow (sq_nonneg m)
  have h₂ := mul_le_mul_of_nonneg_right hR' (sq_nonneg (H * (B + l * m)))
  have h₃ := mul_le_mul_of_nonneg_left hshape
    (mul_nonneg (sq_nonneg H) (Real.rpow_nonneg (add_nonneg hW hC) p))
  change R ^ p * (m ^ 2 + (H * (B + l * m)) ^ 2) ≤ 2 ^ p * A ^ p * m ^ 2 +
    (4 ^ p * C ^ p + 16 * H ^ 2 * (W + C) ^ p) *
      (T ^ 2 * τ ^ 2 * B ^ 2 + (t ^ 3 + g ^ p) * m ^ 2)
  nlinarith only [h₁, h₂, h₃, mul_nonneg
    (mul_nonneg (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 4) p) (Real.rpow_nonneg hC p))
    (mul_nonneg (sq_nonneg (T * τ)) (sq_nonneg B))]

end SigmaModel.GradVelocityPositiveForms
