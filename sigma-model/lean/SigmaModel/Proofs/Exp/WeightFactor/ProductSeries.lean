module

public import Mathlib.Analysis.Normed.Ring.InfiniteSum

/-! # Absolute product series under perturbation (L7071–L7078) -/

public section

namespace SigmaModel.WeightFactor

/-- An absolute row budget controls the variation of a quadratic series with a bounded test. -/
theorem quadratic_series_difference {I : Type*} {f g : I → ℝ} {B t D : ℝ}
    (hf : Summable (fun x => |f x|)) (hg : Summable (fun x => |g x|))
    (hB : (∑' x, |f x|) ≤ B) (hB' : (∑' x, |g x|) ≤ B)
    (ht : (∑' x, |f x - g x|) ≤ t) (hD : 0 ≤ D)
    (test : I × I → ℝ) (htest : ∀ p, |test p| ≤ D) :
    |(∑' p, f p.1 * f p.2 * test p) -
      (∑' p, g p.1 * g p.2 * test p)| ≤ 2 * D * B * t := by
  have hd : Summable (fun x => |f x - g x|) :=
    (hf.add hg).of_nonneg_of_le (fun _ => abs_nonneg _) fun x => abs_sub _ _
  let F (p : I × I) := (f p.1 * f p.2) * test p
  let G (p : I × I) := (g p.1 * g p.2) * test p
  let W (p : I × I) := |f p.1 - g p.1| * |f p.2| + |g p.1| * |f p.2 - g p.2|
  have hf' : Summable fun p => |F p| := by
    have hs := (hf.mul_of_nonneg hf (fun _ => abs_nonneg _) (fun _ => abs_nonneg _)).mul_right D
    refine hs.of_nonneg_of_le (fun _ => abs_nonneg _) fun p => ?_
    simpa only [F, abs_mul] using
      mul_le_mul_of_nonneg_left (htest p) (mul_nonneg (abs_nonneg _) (abs_nonneg _))
  have hg' : Summable fun p => |G p| := by
    have hs := (hg.mul_of_nonneg hg (fun _ => abs_nonneg _) (fun _ => abs_nonneg _)).mul_right D
    refine hs.of_nonneg_of_le (fun _ => abs_nonneg _) fun p => ?_
    simpa only [G, abs_mul] using
      mul_le_mul_of_nonneg_left (htest p) (mul_nonneg (abs_nonneg _) (abs_nonneg _))
  have hw₁ := hd.mul_of_nonneg hf (fun _ => abs_nonneg _) (fun _ => abs_nonneg _)
  have hw₂ := hg.mul_of_nonneg hd (fun _ => abs_nonneg _) (fun _ => abs_nonneg _)
  have hw : Summable W := hw₁.add hw₂
  have hle (p : I × I) : |F p - G p| ≤ W p * D := by
    have he : F p - G p =
        ((f p.1 - g p.1) * f p.2 + g p.1 * (f p.2 - g p.2)) * test p := by
      dsimp [F, G]
      ring
    rw [he, abs_mul]
    refine mul_le_mul ?_ (htest p) (abs_nonneg _) (by dsimp [W]; positivity)
    exact (abs_add_le _ _).trans_eq (by simp [W, abs_mul])
  have hsum : Summable (fun p => |F p - G p|) :=
    (hw.mul_right D).of_nonneg_of_le (fun _ => abs_nonneg _) hle
  have hF : Summable F := hf'.of_norm_bounded fun p => (Real.norm_eq_abs _).le
  have hG : Summable G := hg'.of_norm_bounded fun p => (Real.norm_eq_abs _).le
  have hB₀ : 0 ≤ B := (tsum_nonneg fun _ => abs_nonneg _).trans hB
  have ht₀ : 0 ≤ t := (tsum_nonneg fun _ => abs_nonneg _).trans ht
  change |(∑' p, F p) - (∑' p, G p)| ≤ _
  rw [← hF.tsum_sub hG]
  calc
    _ ≤ ∑' p, |F p - G p| := by
      simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm
        (by simpa only [Real.norm_eq_abs] using hsum : Summable fun p => ‖F p - G p‖)
    _ ≤ ∑' p, W p * D := hsum.tsum_le_tsum hle (hw.mul_right D)
    _ = ((∑' x, |f x - g x|) * (∑' x, |f x|) +
        (∑' x, |g x|) * (∑' x, |f x - g x|)) * D := by
      rw [tsum_mul_right]
      congr 1
      exact (hw₁.tsum_add hw₂).trans (congrArg₂ (· + ·) (hd.tsum_mul_tsum hf hw₁).symm
        (hg.tsum_mul_tsum hd hw₂).symm)
    _ ≤ (t * B + B * t) * D := by gcongr
    _ = _ := by ring

end SigmaModel.WeightFactor
