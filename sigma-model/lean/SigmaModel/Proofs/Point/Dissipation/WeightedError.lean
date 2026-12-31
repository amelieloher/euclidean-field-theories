module

public import SigmaModel.Proofs.Point.Dissipation.LabelMultiplier
public import SigmaModel.Proofs.Bg.Forms.Localisation.Pair
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! The weighted one-form localisation estimate, L7470–L7476. -/

public section

open MeasureTheory
open scoped InnerProductSpace

namespace SigmaModel.RangeDissipationTools

open FormCalc Bg

variable {ι : Type} [Fintype ι] {n : ℕ} {ν : Measure (Config ι n)}

private theorem sitePair_integrable (V : FormSp ℂ ν 1) (x y : ι) :
    Integrable (fun q => ∑ i : Fin n, ∑ I : Idx ι n 0,
      star (V.val q (Fin.cons (x, i) I)) * V.val q (Fin.cons (y, i) I)) ν := by
  have hc (I : Idx ι n 1) : MemLp (fun q => V.val q I) 2 ν :=
    (PiLp.proj (𝕜 := ℂ) 2 (fun _ : Idx ι n 1 => ℂ) I).comp_memLp V.val
  exact integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun I _ =>
    (hc (Fin.cons (x, i) I)).star.integrable_mul (hc (Fin.cons (y, i) I))

private theorem cutoffError_one (β : ℝ) (c : ι → ι → ℝ) (w : ι → ℝ)
    (V : FormSp ℂ ν 1) :
    cutoffError β c (fun _ => 1) (fun l => w (l 0)) V =
      (∑ x, ∑ y, β * c x y * ((w x - w y) ^ 2 * (sitePair V x y).re)) / 2 := by
  have he (x y : ι) :
      (∫ q, ∑ i : Fin n, ∑ I : Idx ι n 0, (w x - w y) ^ 2 *
        (star (V.val q (Fin.cons (x, i) I)) * V.val q (Fin.cons (y, i) I)).re ∂ν) =
        (w x - w y) ^ 2 * (sitePair V x y).re := by
    simp only [← Finset.mul_sum, integral_const_mul]
    congr 1
    change _ = RCLike.re (∫ q, ∑ i : Fin n, ∑ I : Idx ι n 0,
      star (V.val q (Fin.cons (x, i) I)) * V.val q (Fin.cons (y, i) I) ∂ν)
    rw [← integral_re (sitePair_integrable V x y)]
    apply integral_congr_ae
    apply Filter.Eventually.of_forall
    intro q
    change ∑ i, ∑ I, Complex.reCLM _ = Complex.reCLM _
    simp only [map_sum]
  simp only [cutoffError, Nat.zero_add, Nat.cast_one, cutoffDiff, Fin.cons_zero,
    starRingEnd_apply, RCLike.re_to_complex, mul_one, he]
  ring

/-- Relative increments at both ends of each bond control the IMS error. -/
theorem weighted_cutoffError (β k : ℝ) (hβ : 0 ≤ β) (c : ι → ι → ℝ) (w : ι → ℝ)
    (hc : ∀ x y, c x y = c y x) (hc0 : ∀ x y, 0 ≤ c x y)
    (hrow : ∀ x, ∑ y, c x y ≤ 4)
    (hw : ∀ x y, c x y ≠ 0 → (w x - w y) ^ 2 ≤ k ^ 2 * w x ^ 2)
    (V : FormSp ℂ ν 1) :
    cutoffError β c (fun _ => 1) (fun l => w (l 0)) V ≤
      2 * β * k ^ 2 * ‖weightMap w V‖ ^ 2 := by
  have H := SitePairBounds.proof ℂ ι n 0 ν V V
  let m := weightMap w V
  have hterm (x y : ι) :
      β * c x y * ((w x - w y) ^ 2 * (sitePair V x y).re) ≤
        β * c x y * (k ^ 2 * (siteEnergy m x + siteEnergy m y) / 2) := by
    by_cases hz : c x y = 0
    · simp [hz]
    have hz' : c y x ≠ 0 := by rwa [hc]
    have hx := mul_le_mul_of_nonneg_right (hw x y hz) (H.2.1 x).1
    have hy := mul_le_mul_of_nonneg_right (hw y x hz') (H.2.1 y).1
    rw [show (w y - w x) ^ 2 = (w x - w y) ^ 2 by ring] at hy
    have hp := H.2.2.1 x y (w x - w y) (w x - w y)
    change 2 * ((w x - w y) * (w x - w y) * (sitePair V x y).re) ≤ _ at hp
    apply mul_le_mul_of_nonneg_left _ (mul_nonneg hβ (hc0 x y))
    simp only [m, weightMap_siteEnergy]
    nlinarith only [hp, hx, hy]
  have Hm := SitePairBounds.proof ℂ ι n 0 ν m m
  have hdiag : ∑ x, ∑ y, c x y * siteEnergy m x ≤ 4 * ‖m‖ ^ 2 := by
    rw [← Hm.1, Finset.mul_sum]
    simp only [← Finset.sum_mul]
    exact Finset.sum_le_sum fun x _ =>
      mul_le_mul_of_nonneg_right (hrow x) (Hm.2.1 x).1
  have hswap : (∑ x, ∑ y, c x y * siteEnergy m y) =
      ∑ x, ∑ y, c x y * siteEnergy m x := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by rw [hc y x]
  rw [cutoffError_one]
  calc
    _ ≤ (∑ x, ∑ y, β * c x y * (k ^ 2 * (siteEnergy m x + siteEnergy m y) / 2)) / 2 :=
      div_le_div_of_nonneg_right
        (Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => hterm x y) (by norm_num)
    _ = β * k ^ 2 * (∑ x, ∑ y, c x y * siteEnergy m x) / 2 := by
      simp_rw [show ∀ x y : ι, β * c x y * (k ^ 2 * (siteEnergy m x + siteEnergy m y) / 2) =
        β * k ^ 2 / 2 * (c x y * siteEnergy m x + c x y * siteEnergy m y)
        from fun _ _ => by ring, ← Finset.mul_sum, Finset.sum_add_distrib, hswap]
      ring
    _ ≤ _ := by
      change _ ≤ 2 * β * k ^ 2 * ‖m‖ ^ 2
      have h := mul_le_mul_of_nonneg_left hdiag (show 0 ≤ β * k ^ 2 from by positivity)
      linarith

end SigmaModel.RangeDissipationTools
