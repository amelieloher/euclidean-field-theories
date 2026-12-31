module

public import Phi44Eps.Proofs.S1112.Rate.Tests
import Phi44Eps.Proofs.S1112.Moments.TestFunction
import Phi44Eps.Proofs.S9.Transfer.Values
import Phi44Eps.Proofs.S9.LogZ.Jet
import Phi44Eps.Proofs.S9.LinearLoss.Amplitude
import Phi44Eps.Proofs.S9.BackwardPath.Extension
import Phi44Eps.Proofs.S5.Sources.Main
import Phi44Eps.Proofs.S5.GrowingSource.Main
import Mathlib.Probability.Moments.MGFAnalytic
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Comparing the logarithms in a smooth source

Proposition 11.5, lines 4060–4065. At two lengths we compare the derivatives
against the same fixed-point derivative and apply the mean-value theorem.
-/

public section

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology

namespace Phi44Eps.Proofs.AverageRates

open GrowingSource ScalingMoments

theorem shift_source {a t : ℝ} {h f : Space → ℝ} (hh : IsC2Source h)
    (hf : IsC2Test a f) (ha : 0 ≤ a) (ht : |t| ≤ 1) :
    IsC2Source (h + t • f) ∧ c2Amplitude (h + t • f) 0 ≤ c2Amplitude h 0 + a := by
  have h0 := BackPath.c2Amplitude_nonneg h (0 : Space)
  have hc : ContDiff ℝ 2 (h + t • f) := hh.1.add (show ContDiff ℝ 2 (t • f) from hf.1.const_smul t)
  have hbound (k : ℕ) (hk : k ≤ 2) (i : Fin k → Fin 3) (z : Space) :
      |coordDeriv i (h + t • f) z| ≤ (c2Amplitude h 0 + a) * (1 + ‖z‖) := by
    have hh' : ContDiff ℝ k h := hh.1.of_le (by exact_mod_cast hk)
    have hf' : ContDiff ℝ k f := hf.1.of_le (by exact_mod_cast hk)
    have hsplit : coordDeriv i (h + t • f) z = coordDeriv i h z + t * coordDeriv i f z := by
      unfold coordDeriv
      change (iteratedFDeriv ℝ k (h + fun y => t • f y) z) _ = _
      rw [iteratedFDeriv_add_apply hh'.contDiffAt (hf'.const_smul t).contDiffAt]
      change (iteratedFDeriv ℝ k h z + iteratedFDeriv ℝ k (t • f) z) _ = _
      rw [iteratedFDeriv_const_smul_apply (a := t) hf'.contDiffAt]
      simp only [add_apply, smul_apply, smul_eq_mul]
    have h1 := LinearLoss.abs_coordDeriv_le_amplitude hh 0 hk i z
    rw [sub_zero] at h1
    have h2 := (coord_le_opNorm i f z).trans (hf.2.2 k hk z)
    calc
      _ ≤ |coordDeriv i h z| + |t| * |coordDeriv i f z| := by rw [hsplit, ← abs_mul]; exact abs_add_le _ _
      _ ≤ c2Amplitude h 0 * (1 + ‖z‖) + a := by
        exact add_le_add h1 ((mul_le_mul_of_nonneg_left h2 (abs_nonneg _)).trans (mul_le_of_le_one_left ha ht))
      _ ≤ _ := by nlinarith [mul_nonneg ha (norm_nonneg z)]
  exact ⟨⟨hc, _, hbound⟩, LinearLoss.c2Amplitude_le_of (add_nonneg h0 ha) fun k hk i z => by simpa only [sub_zero] using hbound k hk i z⟩

/-- Derivative of the conditional logarithm along a compactly supported test. -/
theorem hasDerivAt_condLog {ε R a : ℝ} {g : ℝ≥0∞}
    (hε : ε ∈ Set.Icc (0 : ℝ) (1 / 5)) (hgb : IsFerroParam g (-criticalMass ε g))
    (hR : 1 ≤ R) (hw : CriticalObjectsWellDefined ε g)
    {k : Field} (hk : IsSource k) {f : Space → ℝ} (hf : IsC2Test a f) (t : ℝ) :
    HasDerivAt
      (fun t : ℝ => Real.log (∫ φ, Real.exp (t * rescaledField ε R f φ)
        ∂criticalCutLaw ε g R k))
      (∫ φ, rescaledField ε R f φ ∂criticalCutLaw ε g R (k + t • unitSource ε R f)) t := by
  let lam := criticalMass ε g
  let μ := criticalCutLaw ε g R k
  let X := rescaledField ε R f
  have hR0 := one_pos.trans_le hR
  have hfin : (unitSource ε R f).support.Finite := Transfer.finite_unitSource hR0 hf.isC2c.2
  have hμ : HasExpMoments μ := (LogZ.cutLaw_exists hε hgb hR0 (hw.cutSusceptibility_lt_top R hR0) hk).2
  have hP := hμ.1
  have hI : ∀ s : ℝ, Integrable (fun φ => Real.exp (s * X φ)) μ := by
    intro s
    have key := isLocal_exp_linearSum (testBox a R) (s • unitSource ε R f)
    refine (key.integrable hμ).congr (.of_forall fun φ => ?_)
    change Real.exp (linearSum (testBox a R) (s • unitSource ε R f) φ) = Real.exp (s * rescaledField ε R f φ)
    rw [rescaledField_eq (cube_of_test hf) hR]
    congr 1
    simp only [linearSum, Pi.smul_apply, smul_eq_mul, mul_assoc, Finset.mul_sum]
  have hdom : integrableExpSet X μ = Set.univ := by
    ext s
    exact ⟨fun _ => Set.mem_univ _, fun _ => hI s⟩
  have ht : t ∈ interior (integrableExpSet X μ) := by simp [hdom]
  have hder := (analyticAt_cgf ht).differentiableAt.hasDerivAt
  rw [deriv_cgf ht] at hder
  have hwgt := (sourceWeight.2 ε hε g lam (ENNReal.ofReal R) k (t • unitSource ε R f)
    hgb (ENNReal.ofReal_pos.2 hR0) (LogZ.admissible_of_isSource hk (hw.cutSusceptibility_lt_top R hR0) hR0)
    (hfin.subset (Function.support_const_smul_subset t _))).2.2
  rw [cutLawTop_ofReal ε g lam hR0, cutLawTop_ofReal ε g lam hR0] at hwgt
  have hshift : criticalCutLaw ε g R (k + t • unitSource ε R f) = μ.tilted (fun φ => t * X φ) := by
    change cutLaw ε g lam R (k + t • unitSource ε R f) = _
    rw [hwgt]
    congr 1
    funext φ
    simp only [fieldPairing, Pi.smul_apply, smul_eq_mul, mul_assoc, tsum_mul_left, X, rescaledField]
  rw [hshift, integral_tilted]
  unfold mgf at hder
  simp only [smul_eq_mul]
  rw [← integral_div] at hder
  refine hder.congr_deriv ?_
  exact integral_congr_ae (.of_forall fun φ => by ring)

end Phi44Eps.Proofs.AverageRates
