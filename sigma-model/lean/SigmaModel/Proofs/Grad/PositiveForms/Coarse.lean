module

public import SigmaModel.Proofs.Grad.PositiveForms.Geometry

/-!
# Coarse rotation bounds for GradVelocityPositiveForms
P2:L3333–3345,L3424–3427. Convert the squared path estimate into
bounds on generator increments and on their tangential components.
-/

public section

namespace SigmaModel.GradVelocityPositiveForms

open Bg

variable {n : ℕ}

private theorem normal_difference (e q : Sph n) {u w : Amb n}
    (hu : inner ℝ (e : Amb n) u = 0) (hw : inner ℝ (q : Amb n) w = 0) :
    |inner ℝ (e : Amb n) (w - u) + inner ℝ u ((q : Amb n) - e)| ≤
      ‖(q : Amb n) - e‖ * ‖w - u‖ := by
  have h : inner ℝ (e : Amb n) (w - u) + inner ℝ u ((q : Amb n) - (e : Amb n)) =
      inner ℝ ((e : Amb n) - (q : Amb n)) (w - u) := by
    have hu' : inner ℝ u (e : Amb n) = 0 := (real_inner_comm _ _).trans hu
    simp only [inner_sub_right, inner_sub_left, hu, hu', hw]
    rw [real_inner_comm u (q : Amb n)]
    ring
  rw [h, norm_sub_rev]
  exact abs_real_inner_le_norm _ _

theorem coarse_increments (e q : Sph n) {u w : Amb n} {C F B t : ℝ}
    (hu : inner ℝ (e : Amb n) u = 0) (hw : inner ℝ (q : Amb n) w = 0)
    (hC : 1 ≤ C) (hF : 1 ≤ F) (hB : 0 ≤ B) (ht : 0 ≤ t) (ht1 : t ≤ 1)
    (hs : ‖(q : Amb n) - e‖ ≤ F * t)
    (hd : ‖w - u‖ ^ 2 - (inner ℝ u ((q : Amb n) - e)) ^ 2 ≤
      C * F ^ 2 * (B ^ 2 + t ^ 3 * ‖u‖ ^ 2)) :
    ‖w - u‖ ≤ (C + 2) * F * (B + t * ‖u‖) ∧
    ‖spinGenerator q w - spinGenerator e u‖ ≤ (2 * C + 6) * F * (B + t * ‖u‖) ∧
    ‖projection e (spinGenerator q w e) - u‖ ≤
      (3 * C + 8) * F ^ 2 * (B + t * Real.sqrt t * ‖u‖) := by
  let U := B + t * ‖u‖
  let T := B + t * Real.sqrt t * ‖u‖
  let h := inner ℝ u ((q : Amb n) - e)
  let k := inner ℝ (e : Amb n) (w - u)
  let A := C + 2
  have hU : 0 ≤ U := by dsimp [U]; positivity
  have hT : 0 ≤ T := by dsimp [T]; positivity
  have hA : 0 ≤ A := by dsimp [A]; linarith
  have hF0 : 0 ≤ F := by linarith
  have hm := (abs_real_inner_le_norm u _).trans
    (mul_le_mul_of_nonneg_left hs (norm_nonneg u))
  have hmU : |h| ≤ F * U := by
    refine hm.trans ?_
    dsimp [U]
    nlinarith only [mul_nonneg hF0 hB]
  have ht2 : t ^ 2 ≤ Real.sqrt t * t := by
    have hrt : t ≤ Real.sqrt t := by
      refine Real.le_sqrt_of_sq_le ?_
      nlinarith only [mul_nonneg ht (sub_nonneg.mpr ht1)]
    nlinarith only [mul_le_mul_of_nonneg_right hrt ht]
  have hTU : t * U ≤ T := by
    dsimp [U, T]
    nlinarith only [mul_le_mul_of_nonneg_right ht1 hB,
      mul_le_mul_of_nonneg_right ht2 (norm_nonneg u)]
  have hbudget : B ^ 2 + t ^ 3 * ‖u‖ ^ 2 ≤ T ^ 2 := by
    dsimp [T]
    nlinarith only [Real.sq_sqrt ht,
      mul_nonneg hB (mul_nonneg (mul_nonneg ht (Real.sqrt_nonneg t)) (norm_nonneg u)),
      congrArg (fun x : ℝ => t ^ 2 * ‖u‖ ^ 2 * x) (Real.sq_sqrt ht)]
  have hTle : T ≤ U := by
    have hsqrt : Real.sqrt t ≤ 1 := by simpa using Real.sqrt_le_sqrt ht1
    dsimp [T, U]
    nlinarith only [mul_le_mul_of_nonneg_right hsqrt (mul_nonneg ht (norm_nonneg u))]
  have hrough : ‖w - u‖ ≤ A * F * U := by
    apply le_of_sq_le_sq _ (by positivity)
    have he := mul_le_mul_of_nonneg_left
      (hbudget.trans (pow_le_pow_left₀ hT hTle 2)) (show 0 ≤ C * F ^ 2 by positivity)
    have hh := pow_le_pow_left₀ (abs_nonneg _) hmU 2
    rw [sq_abs] at hh
    have hbig : C + 1 ≤ A ^ 2 := by dsimp [A]; nlinarith only [sq_nonneg C, hC]
    have hmain := mul_le_mul_of_nonneg_right hbig (sq_nonneg (F * U))
    change ‖w - u‖ ^ 2 - h ^ 2 ≤ _ at hd
    nlinarith only [he, hh, hmain, hd]
  refine ⟨hrough, (generator_sub_bound e q u w).trans ?_, ?_⟩
  · have hsu := mul_le_mul_of_nonneg_right hs (norm_nonneg u)
    have hcross : F * t * ‖u‖ ≤ F * U := by
      dsimp [U]
      nlinarith only [mul_nonneg hF0 hB]
    dsimp [A] at hrough
    linarith only [hrough, hsu, hcross, show (2 * C + 6) * F * U =
      2 * ((C + 2) * F * U + F * U) by ring]
  have hkt : |k| ≤ A * F * U := by
    refine (abs_real_inner_le_norm (e : Amb n) (w - u)).trans ?_
    rwa [Tools.spin_norm, one_mul]
  have hsq : h ^ 2 - k ^ 2 ≤ |k + h| * (|h| + |k|) := by
    calc
      _ ≤ |(h - k) * (k + h)| := by
        rw [show h ^ 2 - k ^ 2 = (h - k) * (k + h) by ring]
        exact le_abs_self _
      _ ≤ _ := by
        rw [abs_mul, mul_comm]
        exact mul_le_mul_of_nonneg_left (abs_sub _ _) (abs_nonneg _)
  have hn' : |k + h| ≤ A * F ^ 2 * t * U := by
    refine (normal_difference e q hu hw).trans ?_
    exact (mul_le_mul hs hrough (norm_nonneg _) (by positivity)).trans_eq (by ring)
  have he : h ^ 2 - k ^ 2 ≤ A * (A + 1) * F ^ 3 * (t * U ^ 2) := by
    refine hsq.trans ?_
    exact (mul_le_mul hn' (add_le_add hmU hkt)
      (add_nonneg (abs_nonneg _) (abs_nonneg _)) (by positivity)).trans_eq (by ring)
  have htu2 : t * U ^ 2 ≤ T ^ 2 := by
    have hsa : Real.sqrt t ≤ 1 := by simpa using Real.sqrt_le_sqrt ht1
    have hsb : Real.sqrt t * U ≤ T := by
      dsimp [U, T]
      nlinarith only [mul_le_mul_of_nonneg_right hsa hB]
    have hh := pow_le_pow_left₀ (mul_nonneg (Real.sqrt_nonneg _) hU) hsb 2
    rwa [mul_pow, Real.sq_sqrt ht] at hh
  have hproj : ‖projection e (w - u)‖ ≤ (2 * A + 1) * F ^ 2 * T := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [projection_sq]
    change ‖w - u‖ ^ 2 - k ^ 2 ≤ _
    have hd' := hd.trans (mul_le_mul_of_nonneg_left hbudget
      (show 0 ≤ C * F ^ 2 by positivity))
    have he' := he.trans (mul_le_mul_of_nonneg_left htu2
      (show 0 ≤ A * (A + 1) * F ^ 3 by positivity))
    have hFF : F ^ 2 ≤ F ^ 4 := by
      nlinarith only [mul_le_mul_of_nonneg_left hF (sq_nonneg F),
        mul_le_mul_of_nonneg_left hF (pow_nonneg hF0 3)]
    have hFFF : F ^ 3 ≤ F ^ 4 := by
      nlinarith only [mul_le_mul_of_nonneg_left hF (pow_nonneg hF0 3)]
    have hf₁ := mul_le_mul_of_nonneg_right hFF (show 0 ≤ C * T ^ 2 by positivity)
    have hf₂ := mul_le_mul_of_nonneg_right hFFF (show 0 ≤ A * (A + 1) * T ^ 2 by positivity)
    have hf₃ : C + A * (A + 1) ≤ (2 * A + 1) ^ 2 := by
      dsimp [A]
      nlinarith only [sq_nonneg C, hC]
    have hf₄ := mul_le_mul_of_nonneg_right hf₃ (show 0 ≤ F ^ 4 * T ^ 2 by positivity)
    change ‖w - u‖ ^ 2 - h ^ 2 ≤ _ at hd'
    nlinarith only [hd', he', hf₁, hf₂, hf₄]
  refine (projected_generator_sub e q hu).trans ?_
  have h₁ : ‖(q : Amb n) - e‖ ^ 2 / 2 * ‖u‖ ≤ F ^ 2 * T := by
    have hh := pow_le_pow_left₀ (norm_nonneg _) hs 2
    have hh' := mul_le_mul_of_nonneg_right hh (norm_nonneg u)
    have ht' := mul_le_mul_of_nonneg_right ht2
      (show 0 ≤ F ^ 2 * ‖u‖ by positivity)
    dsimp [T]
    nlinarith only [hh', ht', mul_nonneg (sq_nonneg F) hB,
      mul_nonneg (sq_nonneg ‖(q : Amb n) - e‖) (norm_nonneg u)]
  have h₂ : ‖w - u‖ * ‖(q : Amb n) - e‖ ≤ A * F ^ 2 * T := by
    have hh := mul_le_mul hrough hs (norm_nonneg _) (by positivity)
    have ht' := mul_le_mul_of_nonneg_left hTU (show 0 ≤ A * F ^ 2 by positivity)
    nlinarith only [hh, ht']
  change _ ≤ (3 * C + 8) * F ^ 2 * T
  simp only [projection_apply]
  dsimp [A] at hproj h₂
  linarith only [hproj, h₁, h₂,
    show (2 * (C + 2) + 1) * F ^ 2 * T + F ^ 2 * T + (C + 2) * F ^ 2 * T =
      (3 * C + 8) * F ^ 2 * T by ring]

end SigmaModel.GradVelocityPositiveForms
