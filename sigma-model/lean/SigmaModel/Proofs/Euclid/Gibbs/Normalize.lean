module

public import SigmaModel.Proofs.Euclid.Gibbs.Convexity
public import SigmaModel.Proofs.Drift.TorusIntegrals.Laplace
public import Mathlib.MeasureTheory.Function.L1Space.Integrable
public import Mathlib.MeasureTheory.Measure.WithDensityFinite

/-!
# EuclidNormalize
P2:L2491, L2564. Gaussian domination of all polynomial tests.
-/

public section

open MeasureTheory Finset
open scoped ENNReal NNReal

namespace SigmaModel.EuclidGibbs

variable {ι : Type} [Fintype ι] [DecidableEq ι] {d : ℕ}

/-- A polynomially bounded continuous test is integrable against the unnormalized density. -/
theorem weighted_integrable {W : EuclidCoords ι d → ℝ} {γ b : ℝ}
    (hb : 0 < b) (hW : EuclidPotential W γ)
    {f : EuclidCoords ι d → ℝ} (hf : Continuous f)
    {A : ℝ} {k : ℕ} (_hA : 0 ≤ A)
    (hbound : ∀ z, ‖f z‖ ≤ A * (1 + ‖z‖) ^ k) :
    Integrable (fun z => Real.exp (-b * W z) * f z) := by
  obtain ⟨C, hC⟩ := quadratic_lower hW
  have hγ := hW.1
  have h := DriftTorus.gaussian_moment (volume : Measure (EuclidCoords ι d))
    (c := b * γ / 4) (by positivity) k
  refine (h.const_mul (Real.exp (b * C) * A)).mono' ?_ ?_
  · exact (Continuous.mul (Real.continuous_exp.comp
      (continuous_const.mul hW.2.1.1.continuous)) hf).aestronglyMeasurable
  · filter_upwards with z
    have he : Real.exp (-b * W z) ≤
        Real.exp (b * C) * Real.exp (-(b * γ / 4 * ‖z‖ ^ 2)) := by
      rw [← Real.exp_add, Real.exp_le_exp]
      nlinarith [mul_le_mul_of_nonneg_left (hC z) hb.le]
    rw [norm_mul, Real.norm_of_nonneg (Real.exp_nonneg _)]
    calc
      _ ≤ (Real.exp (b * C) * Real.exp (-(b * γ / 4 * ‖z‖ ^ 2))) *
          (A * (1 + ‖z‖) ^ k) :=
        mul_le_mul he (hbound z) (norm_nonneg _) (by positivity)
      _ = _ := by ring

theorem density_integrable {W : EuclidCoords ι d → ℝ} {γ b : ℝ}
    (hb : 0 < b) (hW : EuclidPotential W γ) :
    Integrable (fun z => Real.exp (-b * W z)) := by
  simpa using weighted_integrable hb hW (f := fun _ => 1) continuous_const
    (k := 0) (A := 1) zero_le_one (fun _ => by simp)

omit [DecidableEq ι] in
theorem partition_pos {W : EuclidCoords ι d → ℝ} {b : ℝ}
    (h : Integrable (fun z => Real.exp (-b * W z))) :
    0 < euclidPartition b W := by
  unfold euclidPartition
  rw [integral_pos_iff_support_of_nonneg_ae
    (ae_of_all _ fun _ => Real.exp_nonneg _) h]
  have hs : Function.support (fun z => Real.exp (-b * W z)) = Set.univ := by
    ext z
    simp [Function.mem_support, Real.exp_ne_zero]
  rw [hs]
  exact pos_iff_ne_zero.mpr (isOpen_univ.measure_ne_zero volume Set.univ_nonempty)

omit [DecidableEq ι] in
theorem law_probability {W : EuclidCoords ι d → ℝ} {b : ℝ}
    (h : Integrable (fun z => Real.exp (-b * W z))) :
    IsProbabilityMeasure (euclidLaw b W) := by
  have hp := partition_pos h
  constructor
  rw [euclidLaw, Measure.smul_apply, smul_eq_mul, withDensity_apply _ MeasurableSet.univ,
    Measure.restrict_univ, ← ofReal_integral_eq_lintegral_ofReal h
      (ae_of_all _ fun _ => Real.exp_nonneg _), ← euclidPartition,
    ENNReal.ofReal_inv_of_pos hp, ENNReal.inv_mul_cancel]
  · exact (ENNReal.ofReal_pos.mpr hp).ne'
  · exact ENNReal.ofReal_ne_top

/-- Convert a weighted Lebesgue integral into integrability under the normalized law. -/
theorem integrable_law {W : EuclidCoords ι d → ℝ} {γ b : ℝ}
    (hb : 0 < b) (hW : EuclidPotential W γ)
    {f : EuclidCoords ι d → ℝ} (hf : Continuous f)
    {A : ℝ} {k : ℕ} (hA : 0 ≤ A)
    (hbound : ∀ z, ‖f z‖ ≤ A * (1 + ‖z‖) ^ k) :
    Integrable f (euclidLaw b W) := by
  have hm : Measurable (fun z => ENNReal.ofReal (Real.exp (-b * W z))) :=
    (Real.continuous_exp.comp
      (continuous_const.mul hW.2.1.1.continuous)).measurable.ennreal_ofReal
  have ht : ∀ᵐ z ∂volume, ENNReal.ofReal (Real.exp (-b * W z)) < ⊤ :=
    ae_of_all _ fun _ => ENNReal.ofReal_lt_top
  have hi := weighted_integrable hb hW hf hA hbound
  have h := (integrable_withDensity_iff_integrable_smul' hm ht (g := f)).2
    (by simpa only [ENNReal.toReal_ofReal (Real.exp_nonneg _), smul_eq_mul] using hi)
  exact h.smul_measure ENNReal.ofReal_ne_top

theorem polynomial_memLp {W : EuclidCoords ι d → ℝ} {γ b : ℝ}
    (hb : 0 < b) (hW : EuclidPotential W γ)
    {f : EuclidCoords ι d → ℝ} (hf : Bg.HasPolynomialJets f) (p : ℝ≥0) :
    MemLp f (p : ℝ≥0∞) (euclidLaw b W) := by
  let := law_probability (density_integrable hb hW)
  obtain ⟨A, k, hA, hbound⟩ := hf.2 0
  simp only [norm_iteratedFDeriv_zero] at hbound
  obtain ⟨n, hn⟩ := exists_nat_gt (p : ℝ)
  have hn0 : n ≠ 0 := by
    intro h
    subst n
    simp at hn
  have hi : Integrable (fun z => ‖f z‖ ^ n) (euclidLaw b W) := by
    refine integrable_law hb hW (hf.1.continuous.norm.pow n) (A := A ^ n)
      (k := k * n) (by positivity) fun z => ?_
    rw [Real.norm_of_nonneg (by positivity), pow_mul, ← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (hbound z) n
  have hm : MemLp f (n : ℝ≥0∞) (euclidLaw b W) := by
    apply (integrable_norm_rpow_iff hf.1.continuous.aestronglyMeasurable
      (by exact_mod_cast hn0) (ENNReal.natCast_ne_top n)).1
    simpa [Real.rpow_natCast] using hi
  exact hm.mono_exponent (by exact_mod_cast hn.le)

end SigmaModel.EuclidGibbs

namespace SigmaModel

theorem EuclidNormalize.proof : EuclidNormalize.Stmt := by
  intro ι _ _ d γ b W hb hW
  have hi := EuclidGibbs.density_integrable hb hW
  exact ⟨hi, EuclidGibbs.partition_pos hi, EuclidGibbs.law_probability hi,
    fun _ hf p => EuclidGibbs.polynomial_memLp hb hW hf p⟩

end SigmaModel
