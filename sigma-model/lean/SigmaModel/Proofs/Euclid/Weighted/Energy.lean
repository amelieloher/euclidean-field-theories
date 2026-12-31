module

public import SigmaModel.Proofs.Euclid.Weighted.Tensor
public import SigmaModel.Proofs.Euclid.Weighted.WeakTest
public import SigmaModel.Proofs.Euclid.Weighted.PowerBound
public import SigmaModel.Proofs.Euclid.Weighted.ConjugateForm
public import SigmaModel.Proofs.Euclid.Weighted.ScalarForm
public import SigmaModel.Proofs.Euclid.Gibbs.Normalize
public import SigmaModel.Proofs.Euclid.Core.SobolevCore
public import SigmaModel.Proofs.Euclid.Inverse.Conjugation

/-! EuclidWeightedEnergy, P2:L2566. The coercivity of the conjugated mass and
the nonnegative diffusion pairing give the p-energy inequality. -/

public section

namespace SigmaModel

open MeasureTheory Finset EuclidWeighted
open scoped ENNReal NNReal
noncomputable section

theorem EuclidWeightedEnergy.proof : EuclidWeightedEnergy.Stmt := by
  intro ι _ _ _ d j γ a M b W B hj hb hW hB f u du hs μ p w hp hw mul hfp
  let k := tensorWeight (d := d) w
  let U : EuclidCoords ι d → EuclidTensor ι d j := fun z A => k A * u z A
  let F : EuclidCoords ι d → EuclidTensor ι d j := fun z A => k A * f z A
  let D : EuclidCoords ι d → EuclidIndex ι d j → EuclidCoord ι d → ℝ :=
    fun z A c => k A * du z A c
  let Q : EuclidCoords ι d → EuclidTensor ι d j :=
    fun z A => k A * (euclidMass W z (u z) A - f z A)
  let m := j * γ / 2
  have hm : 0 < m := by dsimp [m]; exact div_pos (mul_pos (by exact_mod_cast hj) hW.1) (by norm_num)
  have hn : EuclidNormalize.Stmt := EuclidNormalize.proof
  have : IsProbabilityMeasure μ := (hn d γ b W hb hW).2.2.1
  have hjet : EuclidWeakJet b W U D := weakJet_mul hs.1 k
  obtain ⟨S⟩ := coreSequence EuclidSobolevCore.proof hn hb hW hjet
  have hQ (A : EuclidIndex ι d j) : MemLp (fun z => Q z A) 2 μ :=
    ((mass_memLp hW hs.1.1 A).sub (hs.2.1 A)).const_mul _
  have hF (A : EuclidIndex ι d j) : MemLp (fun z => F z A) 2 μ := (hs.2.1 A).const_mul _
  have hU := hjet.1
  have hD := hjet.2.1
  have hweak := conjugate_weak hn hb hW hs k
  have hcoer (z : EuclidCoords ι d) :
      m * sqNorm (U z) - (∑ A, F z A * U z A) ≤ ∑ A, Q z A * U z A := by
    have h := tensor_coercive EuclidConjugation.proof γ a M W B hW hB w hw z (u z)
    change m * sqNorm (U z) ≤ _ at h
    rw [show (∑ A, Q z A * U z A) =
        (∑ A, k A ^ 2 * u z A * euclidMass W z (u z) A) -
          ∑ A, F z A * U z A by
      rw [← sum_sub_distrib]
      exact sum_congr rfl fun A _ => by dsimp [Q, F, U]; ring]
    exact sub_le_sub_right h _
  have hUp : MemLp (fun z => (WithLp.toLp 2 (U z) : EuclideanSpace ℝ (EuclidIndex ι d j)))
      2 μ := memLp_toLp.mpr hU
  have hF2 : MemLp (fun z => (WithLp.toLp 2 (F z) : EuclideanSpace ℝ (EuclidIndex ι d j)))
      2 μ := memLp_toLp.mpr hF
  have hp' : (2 : ℝ) ≤ p := by exact_mod_cast hp
  have hfp' : MemLp (fun z => (WithLp.toLp 2 (F z) : EuclideanSpace ℝ (EuclidIndex ι d j)))
      (p : ℝ≥0∞) μ := hfp
  have htest (R δ : ℝ) (hR : 0 < R) (hδ : 0 < δ) (hδR : δ ≤ R) :
      (∫ z, truncatedPower ((p:ℝ)/2-1) R δ (hilbertNorm (U z)^2) *
        (hilbertNorm (U z)^2 - (m⁻¹*hilbertNorm (F z))*hilbertNorm (U z)) ∂μ) ≤ 0 := by
    let q := (p:ℝ)/2-1
    have hq : 0 ≤ q := by dsimp [q]; linarith
    have h1 (s : ℝ) (hs' : 0 ≤ s) := truncated_bounds hq hR hδ hδR s hs'
    have h2 (s : ℝ) (hs' : 0 ≤ s) := truncated_deriv_bounds hq hR hδ hδR s hs'
    have hE := weak_radial_test b hb hD hQ S hweak
      (truncatedPower q R δ) (max (R^q) (q*R^q))
      (fun s hs' => ⟨(h1 s hs').1, (h1 s hs').2.trans (le_max_left _ _)⟩)
      (fun s hs' => ⟨(h2 s hs').1, (h2 s hs').2.trans (le_max_right _ _)⟩)
      (truncated_smooth hR hδ)
    exact scalar_test m hm hU hF hQ hcoer q R δ hq hR hδ hδR hE
  have hnorm := lp_of_power_tests hp hUp.norm (hF2.norm.const_mul m⁻¹)
    (hfp'.norm.const_mul m⁻¹) (fun _ => norm_nonneg _)
    (fun _ => mul_nonneg (inv_nonneg.mpr hm.le) (norm_nonneg _)) htest
  have huLp : MemLp (fun z => mul (u z)) (p : ℝ≥0∞) μ :=
    hnorm.1.mono hUp.aestronglyMeasurable (Filter.Eventually.of_forall fun z => by
      rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
      exact le_rfl)
  refine ⟨huLp, ?_⟩
  have hL := (ENNReal.toReal_le_toReal hnorm.1.eLpNorm_ne_top
    (hfp'.norm.const_mul m⁻¹).eLpNorm_ne_top).2 hnorm.2
  change (eLpNorm (fun z => ‖mul (u z)‖) (p : ℝ≥0∞) μ).toReal ≤
    (eLpNorm (m⁻¹ • fun z => ‖mul (f z)‖) (p : ℝ≥0∞) μ).toReal at hL
  rw [eLpNorm_const_smul, ENNReal.toReal_mul, toReal_enorm, Real.norm_eq_abs,
    abs_of_nonneg (inv_nonneg.mpr hm.le),
    eLpNorm_norm _ huLp.aestronglyMeasurable, eLpNorm_norm _ hfp.aestronglyMeasurable] at hL
  have hm' : m⁻¹ = 2 / (j * γ) := by dsimp [m]; rw [inv_div]
  simpa only [euclidLp, hm'] using hL

end
end SigmaModel
