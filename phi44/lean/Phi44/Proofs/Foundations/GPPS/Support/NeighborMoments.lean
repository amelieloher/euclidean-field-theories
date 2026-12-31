module

public import Phi44.Statements.Foundations.Fnd.GPPS.Tanglings
import Phi44.Proofs.Foundations.GPPS.Support.Moments
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-! # Ratios at neighboring even source multiplicities

Deleting a bond changes the number of sources by zero or two. The scaled
ratios for a change of two have finite, strictly positive limits.
-/

open Filter
open scoped ENNReal NNReal Topology

namespace Phi44.Proofs.GPPSSupport

open GPPS

public theorem twoMoreMarksRatio (hMom : GPPSBlockMoments.Stmt)
    {g lam : ℝ} (hg : 0 < g) {k : ℕ} (hk : Even k) :
    Tendsto (fun N : ℕ => Real.sqrt N *
      (blockMass g lam N (blockMarks N 0 (k + 2)) /
        blockMass g lam N (blockMarks N 0 k)).toReal)
      atTop (𝓝 (singleMoment g lam (k + 2) /
        (((3 * g) ^ (-(1 / 4) : ℝ)) ^ 2 * singleMoment g lam k))) := by
  let c := (3 * g) ^ (-(1 / 4) : ℝ)
  let Z (N j : ℕ) := blockMass g lam N (blockMarks N 0 j)
  let v (N j : ℕ) := (spinScale g N * N) ^ j * (Z N j / blockMass g lam N ∅).toReal
  have hc : 0 < c := Real.rpow_pos_of_pos (by positivity) _
  have hm := evenMoment_pos (lam := lam) hMom hg hk
  have hu : Tendsto (fun N => v N (k + 2)) atTop (𝓝 (singleMoment g lam (k + 2))) :=
    (hMom g hg lam (k + 2)).2.2.2
  have hv : Tendsto (fun N => v N k) atTop (𝓝 (singleMoment g lam k)) :=
    (hMom g hg lam k).2.2.2
  have hd := hu.div (hv.const_mul (c ^ 2)) (mul_pos (pow_pos hc _) hm).ne'
  apply hd.congr'
  filter_upwards [(hMom g hg lam k).2.2.1, eventually_gt_atTop 0] with N hN hpos
  have hz : (blockMass g lam N ∅).toReal ≠ 0 :=
    (ENNReal.toReal_pos hN.2.2.1.ne' hN.2.2.2.1.ne).ne'
  have hp : (spinScale g N * N) ^ (2 : ℕ) = c ^ 2 * Real.sqrt N := by
    rw [spinScale_mul_eq N hpos, mul_pow, ← Real.rpow_mul_natCast (Nat.cast_nonneg N),
      Real.sqrt_eq_rpow]
    norm_num [c]
  have hscale : spinScale g N * N ≠ 0 := by
    rw [spinScale_mul_eq N hpos]
    exact (mul_pos hc (Real.rpow_pos_of_pos (by exact_mod_cast hpos) _)).ne'
  change v N (k + 2) / (c ^ 2 * v N k) =
    Real.sqrt N * (Z N (k + 2) / Z N k).toReal
  simp only [v, ENNReal.toReal_div, pow_add, hp]
  by_cases hk0 : (Z N k).toReal = 0
  · simp [hk0]
  field_simp [hc.ne', hz, hscale, hk0]

end Phi44.Proofs.GPPSSupport
