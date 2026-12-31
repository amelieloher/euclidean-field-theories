module

public import Phi44Eps.Proofs.S1112.Rate.Tests
public import Phi44Eps.Proofs.S1112.Moments.TestFunction
import Phi44Eps.Proofs.S9.LatticeChain.Kernels
import Phi44Eps.Proofs.S5.GrowingSource.Main
import Phi44Eps.Proofs.S5.GrowingSource.LocalFunctions
import Phi44Eps.Proofs.S5.Sources.Decay
import Phi44Eps.Proofs.S9.LogZ.Jet

/-!
# The weights for changes of the observed source

Paper lines 3990, 3995 and 4064. In units of the length (R), the weights
of the source difference have uniformly bounded total mass.
-/

public section

open MeasureTheory Finset
open scoped ENNReal

namespace Phi44Eps.Proofs.AverageRates

open ScalingMoments GrowingSource

variable {ε R a M : ℝ} {g : ℝ≥0∞}

/-- The weights in the influence estimate, including the normalization of the source. -/
@[expose] noncomputable def influenceWeight (ε : ℝ) (g : ℝ≥0∞) (R a : ℝ) (f : Space → ℝ) (z : Site) : ℝ≥0∞ :=
  ∑ x ∈ testBox a R, ENNReal.ofReal (R ^ (-((3 + alphaExp ε) / 2)) * |unitSource ε R f x|) *
    ENNReal.ofReal (pairMoment (criticalCutLaw ε g R 0) x z)

theorem weight_mass_le (hε : ε ∈ Set.Icc (0 : ℝ) (1 / 5)) (hgb : IsFerroParam g (-criticalMass ε g))
    (hR : 1 ≤ R) {f : Space → ℝ} (hM : ∀ x, |f x| ≤ M) {C : ℝ} (hC : 0 ≤ C)
    (hχ : cutSusceptibility ε g (criticalMass ε g) R ≤ ENNReal.ofReal (C * R ^ alphaExp ε)) :
    ∑' z, influenceWeight ε g R a f z ≤ ENNReal.ofReal (27 * max a 1 ^ 3 * M * C) := by
  have hR0 := one_pos.trans_le hR
  have hJ := LatticeChain.isInteractionKernel_cut hε (criticalMass ε g) hR0
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0)
  have hrow (x : Site) : ∑' z, ENNReal.ofReal (pairMoment (criticalCutLaw ε g R 0) x z) =
      cutSusceptibility ε g (criticalMass ε g) R := by
    change ∑' z, ENNReal.ofReal (pairMoment (freeState g _ _ 0) x z) = _
    simp only [Sources.pairMoment_freeState_eq hgb hJ]
    exact (Equiv.subRight x).tsum_eq (fun z : Site => ENNReal.ofReal (twoPoint (criticalCutLaw ε g R 0) z))
  unfold influenceWeight
  rw [Summable.tsum_finsetSum fun _ _ => ENNReal.summable]
  simp only [ENNReal.tsum_mul_left, hrow]
  refine (sum_le_sum fun x _ => mul_le_mul_right hχ _).trans ?_
  rw [← sum_mul, ← ENNReal.ofReal_sum_of_nonneg (fun _ _ => mul_nonneg (by positivity) (abs_nonneg _)),
    ← mul_sum, ← ENNReal.ofReal_mul (by positivity)]
  have he : R ^ (-((3 + alphaExp ε) / 2)) * R ^ ((3 - alphaExp ε) / 2) * R ^ alphaExp ε = 1 := by
    rw [← Real.rpow_add hR0, ← Real.rpow_add hR0, ← Real.rpow_zero R]
    congr 1
    ring
  apply ENNReal.ofReal_le_ofReal
  calc _ ≤ (R ^ (-((3 + alphaExp ε) / 2)) * (27 * max a 1 ^ 3 * M * R ^ ((3 - alphaExp ε) / 2))) *
        (C * R ^ alphaExp ε) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (sum_abs_unitSource_le hM hR) (by positivity)) (by positivity)
    _ = _ := by
      calc _ = (27 * max a 1 ^ 3 * M * C) *
          (R ^ (-((3 + alphaExp ε) / 2)) * R ^ ((3 - alphaExp ε) / 2) * R ^ alphaExp ε) := by ring
           _ = _ := by rw [he, mul_one]

/-- Difference of conditional means for two lattice sources. -/
theorem mean_influence (hε : ε ∈ Set.Icc (0 : ℝ) (1 / 5))
    (hgb : IsFerroParam g (-criticalMass ε g)) (hR : 1 ≤ R)
    (hw : CriticalObjectsWellDefined ε g)
    {f : Space → ℝ} (hf : SupportedInCube a f) {k k' : Field} (hk : IsSource k) (hk' : IsSource k') :
    ENNReal.ofReal |(∫ φ, rescaledField ε R f φ ∂criticalCutLaw ε g R k) -
                    ∫ φ, rescaledField ε R f φ ∂criticalCutLaw ε g R k'| ≤
      ∑' z, influenceWeight ε g R a f z *
        ENNReal.ofReal |R ^ ((3 + alphaExp ε) / 2) * (k z - k' z)| := by
  have hR0 := one_pos.trans_le hR
  have hχ := hw.cutSusceptibility_lt_top R hR0
  have hi := (sourceInfluence.2 ε hε g (criticalMass ε g) (ENNReal.ofReal R) k k' hgb
    (ENNReal.ofReal_pos.2 hR0) (LogZ.admissible_of_isSource hk hχ hR0)
    (LogZ.admissible_of_isSource hk' hχ hR0) (testBox a R) (linearSum (testBox a R) (unitSource ε R f))
    (fun x => |unitSource ε R f x|) (lipschitz_linearSum _ _)).2.2
  simp only [cutLawTop_ofReal ε g (criticalMass ε g) hR0] at hi
  simp only [rescaledField_eq hf hR]
  refine hi.trans_eq ?_
  unfold influenceWeight
  simp only [sum_mul]
  rw [Summable.tsum_finsetSum fun _ _ => ENNReal.summable]
  refine sum_congr rfl fun x _ => tsum_congr fun z => ?_
  have hν : R ^ (-((3 + alphaExp ε) / 2)) * R ^ ((3 + alphaExp ε) / 2) = 1 := by
    rw [← Real.rpow_add hR0, neg_add_cancel, Real.rpow_zero]
  have hpos : 0 ≤ R ^ ((3 + alphaExp ε) / 2) := by positivity
  rw [abs_mul, abs_of_nonneg hpos, ENNReal.ofReal_mul (by positivity : 0 ≤ R ^ (-((3 + alphaExp ε) / 2))),
    ENNReal.ofReal_mul hpos]
  generalize ENNReal.ofReal |unitSource ε R f x| = p
  generalize ENNReal.ofReal (pairMoment (criticalCutLaw ε g R 0) x z) = q
  generalize ENNReal.ofReal |k z - k' z| = r
  calc p * q * r = p * q * r * 1 := by rw [mul_one]
    _ = p * q * r * (ENNReal.ofReal (R ^ (-((3 + alphaExp ε) / 2))) * ENNReal.ofReal (R ^ ((3 + alphaExp ε) / 2))) := by
      rw [← ENNReal.ofReal_mul (by positivity), hν, ENNReal.ofReal_one]
    _ = _ := by ring

end Phi44Eps.Proofs.AverageRates
