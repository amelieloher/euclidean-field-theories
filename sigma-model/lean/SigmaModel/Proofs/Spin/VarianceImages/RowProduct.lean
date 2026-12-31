module

public import SigmaModel.Proofs.Obs.Trace.Star
public import SigmaModel.Proofs.Obs.TorusStep.Distance

/-!
# Exponential row contraction for SpinVarianceImages (L3785–L3788)

A localized row contracted with an exponentially decaying test retains its rate.
-/

public section

namespace SigmaModel.ObsTrace

open ObsTorus

/-- A weighted row budget and a localized pointwise test bound control the absolute
contraction, with the same exponential rate between the two centres. -/
theorem star_contract_entry {a K B : ℝ} (ha : 0 ≤ a) (hB : 0 ≤ B)
    {x z : Lattice} {f g : Lattice → ℝ} (hf : StarLe a x f K)
    (hg : ∀ u, |g u| ≤ B * Real.exp (-a * euclNorm (z - u))) :
    |∑' u, f u * g u| ≤ K * B * Real.exp (-a * euclNorm (z - x)) := by
  let D := B * Real.exp (-a * euclNorm (z - x))
  let w (u : Lattice) := weight a (euclNorm (u - x)) * |f u|
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hw (u : Lattice) : 0 ≤ w u :=
    mul_nonneg (weight_nonneg _ (euclNorm_nonneg _)) (abs_nonneg _)
  have hs : Summable w := summable_of_sum_le hw hf
  have hle (u : Lattice) : |f u * g u| ≤ D * w u := by
    have ht : euclNorm (z - x) ≤ euclNorm (z - u) + euclNorm (u - x) := by
      convert euclNorm_add_le (z - u) (u - x) using 2
      abel
    have he : Real.exp (-a * euclNorm (z - u)) ≤
        Real.exp (-a * euclNorm (z - x)) * Real.exp (a * euclNorm (u - x)) := by
      rw [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      nlinarith only [mul_le_mul_of_nonneg_left ht ha]
    have hp : 1 ≤ (1 + euclNorm (u - x)) ^ 3 :=
      one_le_pow₀ (by linarith [euclNorm_nonneg (u - x)])
    rw [abs_mul]
    calc
      _ ≤ |f u| * (B * Real.exp (-a * euclNorm (z - u))) :=
        mul_le_mul_of_nonneg_left (hg u) (abs_nonneg _)
      _ ≤ |f u| * (B * (Real.exp (-a * euclNorm (z - x)) *
          Real.exp (a * euclNorm (u - x)))) := by gcongr
      _ = D * (Real.exp (a * euclNorm (u - x)) * |f u|) := by dsimp [D]; ring
      _ ≤ D * w u := by
        apply mul_le_mul_of_nonneg_left _ hD
        dsimp [w, weight]
        rw [mul_assoc]
        exact le_mul_of_one_le_left (by positivity) hp
  have hsum := (hs.mul_left D).of_nonneg_of_le (fun _ => abs_nonneg _) hle
  calc
    _ ≤ ∑' u, |f u * g u| := by
      simpa only [Real.norm_eq_abs] using
        norm_tsum_le_tsum_norm (f := fun u => f u * g u)
          (by simpa only [Real.norm_eq_abs] using hsum)
    _ ≤ ∑' u, D * w u := hsum.tsum_le_tsum hle (hs.mul_left D)
    _ = D * ∑' u, w u := tsum_mul_left
    _ ≤ D * K := mul_le_mul_of_nonneg_left (Real.tsum_le_of_sum_le hw hf) hD
    _ = _ := by dsimp [D]; ring

end SigmaModel.ObsTrace
