module

public import KPZ.Proofs.Sec11.Kernels.Confinement
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! Comparing the two short pieces in cuts with a common long piece. -/

namespace KPZ.KernelEstimates

private theorem abs_sq_sub_bound {x y d : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hd : |x - y| ≤ d) (hd0 : 0 ≤ d) :
    |x ^ 2 - y ^ 2| ≤ d * (2 * x + d) := by
  rw [show x ^ 2 - y ^ 2 = (x - y) * (x + y) by ring, abs_mul, abs_of_nonneg (add_nonneg hx hy)]
  exact mul_le_mul hd (by linarith [(abs_le.1 hd).1]) (add_nonneg hx hy) hd0

private theorem parabolas {a b d σ R : ℝ} {x y z : Plane}
    (hd : 0 ≤ d) (hσ : 0 < σ) (ha : σ ≤ a) (hb : σ ≤ b)
    (hab : |a - b| ≤ d) (hxy : ‖x - y‖ ≤ d) (hR : ‖z - x‖ ≤ R) :
    |‖z - x‖ ^ 2 / (2 * a) - ‖z - y‖ ^ 2 / (2 * b)| ≤
      R ^ 2 * (d / (2 * σ ^ 2)) + d * (2 * R + d) / (2 * σ) := by
  have ha0 := hσ.trans_le ha
  have hb0 := hσ.trans_le hb
  have hR0 := (norm_nonneg _).trans hR
  have hdist : |‖z - x‖ - ‖z - y‖| ≤ d := by
    refine (abs_norm_sub_norm_le _ _).trans ?_
    rw [show z - x - (z - y) = y - x by abel, norm_sub_rev y x]
    exact hxy
  have he : ‖z - x‖ ^ 2 / (2 * a) - ‖z - y‖ ^ 2 / (2 * b) =
      ‖z - x‖ ^ 2 * ((b - a) / (2 * a * b)) +
        (‖z - x‖ ^ 2 - ‖z - y‖ ^ 2) / (2 * b) := by
    field_simp [ha0.ne', hb0.ne']
    ring
  rw [he]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_mul, abs_of_nonneg (sq_nonneg _), abs_div, abs_of_pos (by positivity : 0 < 2 * a * b),
      abs_sub_comm b a]
    apply mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hR _) _ (by positivity) (sq_nonneg _)
    refine (div_le_div_of_nonneg_right hab (by positivity)).trans ?_
    apply div_le_div_of_nonneg_left hd (by positivity)
    have h := mul_le_mul ha hb hσ.le ha0.le
    nlinarith
  · rw [abs_div, abs_of_pos (by positivity : 0 < 2 * b)]
    have hh := (abs_sq_sub_bound (norm_nonneg _) (norm_nonneg _) hdist hd).trans
      (mul_le_mul_of_nonneg_left (show 2 * ‖z - x‖ + d ≤ 2 * R + d by linarith) hd)
    refine (div_le_div_of_nonneg_right hh (by positivity)).trans ?_
    exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)

/-- For durations at least `τ^(1/3)`, both parabolic costs change by at most
a quadratic endpoint factor times `τ^(1/3)`. -/
public theorem short_parabola_bound {a b τ R : ℝ} {x y z : Plane}
    (hτ : 0 < τ) (hτ1 : τ ≤ 1) (ha : τ ^ (1 / 3 : ℝ) ≤ a) (hb : τ ^ (1 / 3 : ℝ) ≤ b)
    (hab : |a - b| ≤ τ) (hxy : ‖x - y‖ ≤ τ) (hR : ‖z - x‖ ≤ R) :
    |‖z - x‖ ^ 2 / (2 * a) - ‖z - y‖ ^ 2 / (2 * b)| ≤ (1 + R) ^ 2 * τ ^ (1 / 3 : ℝ) := by
  let σ := τ ^ (1 / 3 : ℝ)
  have hσ : 0 < σ := Real.rpow_pos_of_pos hτ _
  have hσ1 : σ ≤ 1 := Real.rpow_le_one hτ.le hτ1 (by norm_num)
  have hR0 := (norm_nonneg _).trans hR
  have hc : σ ^ 3 = τ := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hτ.le]
    norm_num
  refine (parabolas hτ.le hσ ha hb hab hxy hR).trans ?_
  change _ ≤ (1 + R) ^ 2 * σ
  conv_lhs => rw [← hc]
  have he : R ^ 2 * (σ ^ 3 / (2 * σ ^ 2)) + σ ^ 3 * (2 * R + σ ^ 3) / (2 * σ) =
      (R ^ 2 / 2) * σ + (R + σ ^ 3 / 2) * σ ^ 2 := by
    field_simp [hσ.ne']
  rw [he]
  have hσsq : σ ^ 2 ≤ σ := by nlinarith [mul_nonneg hσ.le (sub_nonneg.2 hσ1)]
  have hh : R + σ ^ 3 / 2 ≤ R + 1 / 2 := by
    rw [hc]
    linarith
  calc
    _ ≤ (R ^ 2 / 2) * σ + (R + 1 / 2) * σ :=
      add_le_add_right (mul_le_mul hh hσsq (by positivity) (by positivity)) _
    _ ≤ _ := by
      rw [← add_mul]
      exact mul_le_mul_of_nonneg_right (by nlinarith) hσ.le

/-- Two attained max-plus values with a shared long piece can be compared at their
two maximizers. -/
public theorem compare_attained {X : Type*} {f g h : X → ℝ} {a b A B L : ℝ}
    (ha : |A - a| ≤ L) (hb : |B - b| ≤ L)
    {x y : X} (hx : f x + h x = a) (hy : g y + h y = b)
    (hA : ∀ z, f z + h z ≤ a) (hB : ∀ z, g z + h z ≤ b)
    {D : ℝ} (hDx : |f x - g x| ≤ D) (hDy : |f y - g y| ≤ D) :
    |A - B| ≤ D + 2 * L := by
  have h₁ := hB x
  have h₂ := hA y
  obtain ⟨ha₁, ha₂⟩ := abs_le.1 ha
  obtain ⟨hb₁, hb₂⟩ := abs_le.1 hb
  obtain ⟨hx₁, hx₂⟩ := abs_le.1 hDx
  obtain ⟨hy₁, hy₂⟩ := abs_le.1 hDy
  exact abs_le.2 ⟨by linarith, by linarith⟩

end KPZ.KernelEstimates
