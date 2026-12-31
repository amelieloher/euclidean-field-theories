module

public import KPZ.Proofs.Sec10.Stationary.Gaussian
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! Endpoint comparison of the stationary representation, Steps 2 and 3 of the proof of Proposition
10.4. -/

noncomputable section

open MeasureTheory

namespace KPZ.StationaryProof

private theorem scale_weight (g : ℝ) (hg : 0 ≤ g) {d a : ℝ}
    (hd : 1 ≤ d) (ha : a ≤ 1) :
    (d * (1 + g)) ^ a ≤ d * (1 + g) ^ a := by
  rw [Real.mul_rpow (by positivity) (by positivity)]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hd ha

private theorem product_bound {L θ : ℝ} (hL : 1 ≤ L) (hθ : 0 ≤ θ) :
    θ * L ^ (1 / 10 : ℝ) ≤ L + θ ^ (10 / 9 : ℝ) := by
  by_cases h : θ ≤ L ^ (9 / 10 : ℝ)
  · calc
      _ ≤ L ^ (9 / 10 : ℝ) * L ^ (1 / 10 : ℝ) :=
        mul_le_mul_of_nonneg_right h (by positivity)
      _ = L := by
        rw [← Real.rpow_add (by positivity), show (9 / 10 : ℝ) + 1 / 10 = 1 by norm_num,
          Real.rpow_one]
      _ ≤ _ := le_add_of_nonneg_right (by positivity)
  · have hh := Real.rpow_le_rpow (show 0 ≤ L ^ (9 / 10 : ℝ) by positivity)
      (le_of_not_ge h) (by norm_num : (0 : ℝ) ≤ 1 / 9)
    rw [← Real.rpow_mul (by positivity), show (9 / 10 : ℝ) * (1 / 9) = 1 / 10 by norm_num] at hh
    calc
      _ ≤ θ * θ ^ (1 / 9 : ℝ) := mul_le_mul_of_nonneg_left hh hθ
      _ = θ ^ (10 / 9 : ℝ) := by
        nth_rw 1 [← Real.rpow_one θ]
        rw [← Real.rpow_add (lt_of_lt_of_le (by positivity) (le_of_not_ge h))]
        norm_num
      _ ≤ _ := le_add_of_nonneg_left (by positivity)

private theorem local_weight {r : ℝ} (hr : 0 < r) {x y : Plane} (hy : ‖y‖ ≤ 4 * r) :
    1 + ‖x‖ / r ≤ 5 * (1 + ‖y - x‖ / r) ∧
    1 + (‖x‖ + ‖y‖) / r ≤ 9 * (1 + ‖y - x‖ / r) := by
  have hxy : ‖x‖ ≤ ‖y‖ + ‖y - x‖ := by
    have h := norm_add_le y (x - y)
    rwa [add_sub_cancel, norm_sub_rev x] at h
  have h := (div_le_div_iff_of_pos_right hr).2 hxy
  rw [add_div] at h
  have hy' : ‖y‖ / r ≤ 4 := (div_le_iff₀ hr).2 hy
  have hnonneg : 0 ≤ ‖y - x‖ / r := by positivity
  rw [add_div]
  constructor <;> linarith only [h, hy', hnonneg]

/-- Deterministic estimates for the integral in the stationary representation.
Here the input and two-ended height have been divided by the common size (A)
in their respective weighted suprema. -/
public theorem stationary_heat_comparison {t r A X θ : ℝ} (ht : 0 < t) (hr : 0 < r)
    (hA : 1 ≤ A) (hrA : r ^ 2 = t * A) (hX : 0 ≤ X) (hθ : 0 ≤ θ)
    (G : Plane → ℝ) (F : Plane → Plane → ℝ) (hGm : Measurable G)
    (hFm : ∀ y, Measurable fun x => F x y)
    (hG : ∀ x, |G x| ≤ A * X * (1 + ‖x‖ / r) ^ (9 / 10 : ℝ))
    (hF : ∀ x y, |F x y| ≤ A * θ * (1 + (‖x‖ + ‖y‖) / r) ^ (1 / 10 : ℝ)) :
    let L := (1152 * (1 + X + θ)) ^ (10 / 11 : ℝ)
    let I := fun y : Plane => ∫ x, heatKernel t (y - x) * Real.exp (G x + F x y)
    |Real.log (I 0)| ≤ 8 * A * L ^ 2 ∧
      ∀ y : Plane, ‖y‖ ≤ 4 * r →
        |Real.log (I y) - Real.log (I 0)| ≤ 60 * A * (L + θ ^ (10 / 9 : ℝ)) := by
  dsimp only
  let Z := 9 * (1 + X + θ)
  let L := (128 * Z) ^ (10 / 11 : ℝ)
  have heL : L = (1152 * (1 + X + θ)) ^ (10 / 11 : ℝ) := by
    dsimp only [L, Z]
    congr 1
    ring
  rw [← heL]
  have hZ : 1 ≤ Z := by dsimp [Z]; linarith
  have hL : 1 ≤ L := Real.one_le_rpow (by linarith) (by norm_num)
  have hA₀ : 0 ≤ A := by linarith
  have he (y : Plane) (hy : ‖y‖ ≤ 4 * r) (x : Plane) :
      |G x + F x y| ≤ A * Z * (1 + ‖y - x‖ / r) ^ (9 / 10 : ℝ) := by
    let w := ‖y - x‖ / r
    have hw : 0 ≤ w := by dsimp [w]; positivity
    obtain ⟨hl, hm⟩ := local_weight hr hy (x := x)
    have h₁ := (Real.rpow_le_rpow (show 0 ≤ 1 + ‖x‖ / r by positivity) hl
      (by norm_num : (0 : ℝ) ≤ 9 / 10)).trans
      (scale_weight w hw (by norm_num : (1 : ℝ) ≤ 5) (by norm_num))
    have h₂ := (Real.rpow_le_rpow (show 0 ≤ 1 + (‖x‖ + ‖y‖) / r by positivity) hm
      (by norm_num : (0 : ℝ) ≤ 1 / 10)).trans
      ((scale_weight w hw (by norm_num : (1 : ℝ) ≤ 9) (by norm_num)).trans
        (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_exponent_le (show 1 ≤ 1 + w by linarith) (by norm_num : (1 / 10 : ℝ) ≤ 9 / 10)) (by norm_num)))
    have hh₁ := (hG x).trans (mul_le_mul_of_nonneg_left h₁ (mul_nonneg hA₀ hX))
    have hh₂ := (hF x y).trans (mul_le_mul_of_nonneg_left h₂ (mul_nonneg hA₀ hθ))
    have hn : 0 ≤ (1 + w) ^ (9 / 10 : ℝ) := by positivity
    have hz : 5 * X + 9 * θ ≤ Z := by dsimp [Z]; linarith
    calc
      _ ≤ |G x| + |F x y| := abs_add_le ..
      _ ≤ A * X * (5 * (1 + w) ^ (9 / 10 : ℝ)) +
          A * θ * (9 * (1 + w) ^ (9 / 10 : ℝ)) := add_le_add hh₁ hh₂
      _ = (A * (5 * X + 9 * θ)) * (1 + w) ^ (9 / 10 : ℝ) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hz hA₀) hn
  have h₀ := he 0 (by rw [norm_zero]; positivity)
  have hlog := (perturbed_heat_cutoff ht hr hA hZ hrA.ge 0 (fun x => G x + F x 0)
    (hGm.add (hFm 0)) h₀).2.2.2
  refine ⟨hlog, ?_⟩
  intro y hy
  let B := 20 * A * (L + θ ^ (10 / 9 : ℝ))
  have h₁ := he y hy
  have hd x (hx : ‖x‖ ≤ (4 + L) * r) : |(G x + F x y) - (G x + F x 0)| ≤ B := by
    have hxr := (div_le_iff₀ hr).2 hx
    have hyr := (div_le_iff₀ hr).2 hy
    have hb (z : Plane) (hz : ‖z‖ / r ≤ 4) :
        (1 + (‖x‖ + ‖z‖) / r) ^ (1 / 10 : ℝ) ≤ 10 * L ^ (1 / 10 : ℝ) := by
      calc
        _ ≤ (10 * L) ^ (1 / 10 : ℝ) := by
          apply Real.rpow_le_rpow (by positivity) _ (by norm_num)
          rw [add_div]
          linarith only [hL, hxr, hz]
        _ ≤ _ := by
          rw [Real.mul_rpow (by norm_num) (by positivity)]
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le
            (by norm_num : (1 : ℝ) ≤ 10) (show (1 / 10 : ℝ) ≤ 1 by norm_num)
    have hh z (hz : ‖z‖ / r ≤ 4) : |F x z| ≤ A * θ * (10 * L ^ (1 / 10 : ℝ)) :=
      (hF x z).trans (mul_le_mul_of_nonneg_left (hb z hz) (mul_nonneg hA₀ hθ))
    rw [add_sub_add_comm, sub_self, zero_add]
    calc
      _ ≤ |F x y| + |F x 0| := by simpa only [sub_zero, zero_sub, abs_neg] using abs_sub_le (F x y) 0 (F x 0)
      _ ≤ _ + _ := add_le_add (hh y hyr) (hh 0 (by simp))
      _ = (20 * A) * (θ * L ^ (1 / 10 : ℝ)) := by ring
      _ ≤ B := mul_le_mul_of_nonneg_left (product_bound hL hθ) (by positivity)
  have hcomp := perturbed_heat_compare ht hr hA hZ hrA (c := 4) (by norm_num) y hy
    (fun x => G x + F x 0) (fun x => G x + F x y) (hGm.add (hFm 0)) (hGm.add (hFm y))
    (by simpa only [zero_sub, norm_neg] using h₀) h₁ hd
  refine hcomp.trans ?_
  have hlogtwo : Real.log 2 ≤ 1 := by
    simpa only [show (2 : ℝ) - 1 = 1 by norm_num] using
      Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
  change 4 * (3 * 4 + 2 * L) * A / 2 + B + Real.log 2 ≤ _
  dsimp only [B]
  nlinarith only [hlogtwo, hA, mul_le_mul_of_nonneg_left hL hA₀,
    show 0 ≤ A * θ ^ (10 / 9 : ℝ) by positivity]

end KPZ.StationaryProof
