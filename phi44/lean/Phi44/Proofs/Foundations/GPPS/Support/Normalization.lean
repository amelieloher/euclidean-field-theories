module

public import Phi44.Proofs.Foundations.GPPS.Support.Switch
import Phi44.Proofs.Foundations.GPPS.Support.Moments
import Phi44.Proofs.Foundations.GPPS.Support.Relabel

/-! # The normalization factor in GPPS §4.4

The conversion from one marked source set to two colours involves
only block partition sums at the three fixed source multiplicities.
-/

open Filter
open scoped ENNReal NNReal Topology

namespace Phi44.Proofs.GPPSSupport

open GPPS

private noncomputable def scaled (g lam : ℝ) (N k : ℕ) : ℝ :=
  (spinScale g N * N) ^ k *
    (blockMass g lam N (blockMarks N 0 k) / blockMass g lam N ∅).toReal

/-- The factor from switching tends to the strictly positive moment ratio
displayed in GPPS §4.4, p. 45. -/
public theorem normalizationLimit (hMom : GPPSBlockMoments.Stmt)
    {g lam : ℝ} (hg : 0 < g) {s t : ℕ} (hs : Even s) (ht : Even t) :
    Tendsto (fun N => ((blockMass g lam N (blockMarks N 0 (s + t)) *
        blockMass g lam N ∅) /
      (blockMass g lam N (blockMarks N 0 s) * blockMass g lam N (blockMarks N s t))).toReal)
      atTop (𝓝 (singleMoment g lam (s + t) /
        (singleMoment g lam s * singleMoment g lam t))) := by
  have hrs : Tendsto (fun N => scaled g lam N s) atTop (𝓝 (singleMoment g lam s)) :=
    (hMom g hg lam s).2.2.2
  have hrt : Tendsto (fun N => scaled g lam N t) atTop (𝓝 (singleMoment g lam t)) :=
    (hMom g hg lam t).2.2.2
  have hrst : Tendsto (fun N => scaled g lam N (s + t)) atTop
      (𝓝 (singleMoment g lam (s + t))) := (hMom g hg lam (s + t)).2.2.2
  have hms : 0 < singleMoment g lam s := evenMoment_pos hMom hg hs
  have hmt : 0 < singleMoment g lam t := evenMoment_pos hMom hg ht
  apply (hrst.div (hrs.mul hrt) (mul_pos hms hmt).ne').congr'
  filter_upwards [(hMom g hg lam (s + t)).2.2.1, eventually_gt_atTop 0] with N hN hpos
  have hz : (blockMass g lam N ∅).toReal ≠ 0 :=
    (ENNReal.toReal_pos hN.2.2.1.ne' hN.2.2.2.1.ne).ne'
  have hc : blockMass g lam N (blockMarks N s t) =
      blockMass g lam N (blockMarks N 0 t) := by
    rw [blockMass_eq_marks_card (blockMarks N s t), blockMarks_card hN.1]
  have hscale : spinScale g N * N ≠ 0 := by
    rw [spinScale_mul_eq N hpos]
    exact (mul_pos (Real.rpow_pos_of_pos (by positivity) _) (Real.rpow_pos_of_pos
      (by exact_mod_cast hpos) _)).ne'
  rw [hc]
  simp only [Pi.div_apply, scaled, ENNReal.toReal_div, ENNReal.toReal_mul, pow_add]
  by_cases hs0 : (blockMass g lam N (blockMarks N 0 s)).toReal = 0
  · simp [hs0]
  by_cases ht0 : (blockMass g lam N (blockMarks N 0 t)).toReal = 0
  · simp [ht0]
  field_simp [hscale, hz, hs0, ht0]

end Phi44.Proofs.GPPSSupport
