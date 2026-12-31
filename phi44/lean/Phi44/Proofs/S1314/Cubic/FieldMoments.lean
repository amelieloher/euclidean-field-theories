module

public import Phi44.Defs.S8b.Waves
public import Mathlib.MeasureTheory.SpecificCodomains.Pi
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.Probability.Distributions.Gaussian.Fernique

/-!
# Polynomial moments in finite field spaces

Polynomial bounds are read in true Gibbs and Gaussian `L²` spaces.
This supplies the domain checks for the weak generator calculation.
-/

open Filter MeasureTheory ProbabilityTheory Finset
open scoped ENNReal

namespace Phi44.Proofs

variable {X : Type} [Fintype X]

/-- Every square-integrable polynomial bound can be justified from
finite coordinate moments of all integer orders. -/
public theorem cubic_memLp_of_field_growth {μ : Measure (X → ℝ)} [IsFiniteMeasure μ]
    (hμ : ∀ i : X, ∀ n : ℕ, MemLp (fun φ => φ i) n μ)
    (F : (X → ℝ) → ℂ) (hF : Continuous F)
    (n : ℕ) {B : ℝ} (_hB : 0 ≤ B)
    (hbound : ∀ φ, ‖F φ‖ ≤ B * (1 + ‖φ‖) ^ n) : MemLp F 2 μ := by
  let c (φ : X → ℝ) := 1 + ‖φ‖
  have hp : MemLp (fun φ : X → ℝ => φ) ((2 * n : ℕ) : ℝ≥0∞) μ :=
    MemLp.of_eval (fun i => hμ i (2 * n))
  have hc : MemLp c ((2 * n : ℕ) : ℝ≥0∞) μ := (memLp_const (1 : ℝ)).add hp.norm
  have hi := hc.integrable_norm_pow'
  have he (φ : X → ℝ) : ‖c φ‖ ^ (2 * n) = (c φ ^ n) ^ 2 := by
    rw [Real.norm_of_nonneg (by dsimp [c]; positivity), Nat.mul_comm 2 n, pow_mul]
  have hI : Integrable (fun φ => B ^ 2 * (c φ ^ n) ^ 2) μ := by
    simp_rw [he] at hi
    exact hi.const_mul (B ^ 2)
  apply (memLp_two_iff_integrable_sq_norm hF.aestronglyMeasurable).mpr
  refine hI.mono' ((hF.norm.pow 2).aestronglyMeasurable) (ae_of_all _ fun φ => ?_)
  have hh := pow_le_pow_left₀ (norm_nonneg _) (hbound φ) 2
  rw [mul_pow] at hh
  simpa only [Real.norm_of_nonneg (sq_nonneg _), c] using hh

/-- The sub-Gaussian moment bound in (S3) gives all integer coordinate
moments in the level law. -/
public theorem cubic_levelLaw_all_moments {b Q M : ℕ} [NeZero b] [NeZero Q]
    {C mass g : ℝ} {n : ℕ} (h : SubGaussianMoments b Q M C mass g n) (j : ℕ) (hj : j ≤ n)
    [IsProbabilityMeasure (levelLaw b Q M mass g j)] (i : TorusSite (levelSide Q b M j)) (k : ℕ) :
    MemLp (fun φ => φ i) k (levelLaw b Q M mass g j) := by
  let l := max k 2
  have hl : 2 ≤ l := le_max_right _ _
  have hl' : (2 : ℝ) ≤ l := Nat.ofNat_le_cast.mpr hl
  have hL : (0 : ℝ) < l := lt_of_lt_of_le (by norm_num) hl'
  have he : (↑l : ℝ≥0∞) ≠ 0 := by exact_mod_cast (show l ≠ 0 by omega)
  have ht : (↑l : ℝ≥0∞) ≠ ∞ := ENNReal.natCast_ne_top _
  have hm := (continuous_apply i).aestronglyMeasurable (μ := levelLaw b Q M mass g j)
  have hb : (∫⁻ φ, ‖φ i‖ₑ ^ (l : ℝ) ∂levelLaw b Q M mass g j) ^ (1 / (l : ℝ)) <
      ∞ := ((h l hl').1 j hj i).trans_lt ENNReal.ofReal_lt_top
  have hp : MemLp (fun φ => φ i) (↑l : ℝ≥0∞) (levelLaw b Q M mass g j) := by
    rw [memLp_iff]
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal he ht hm, ENNReal.toReal_natCast]
    exact hb
  exact hp.mono_exponent (by exact_mod_cast le_max_left k 2)

/-- The reference Gaussian law has moments of every integer order. -/
public theorem cubic_refLaw_all_moments {b m N : ℕ} [NeZero b] [NeZero N] (ν t : ℝ)
    (i : TorusSite N) (k : ℕ) : MemLp (fun φ => φ i) k (refLaw b m N ν t) := by
  unfold refLaw
  rw [memLp_map_measure_iff (continuous_apply i).aestronglyMeasurable (by fun_prop)]
  exact IsGaussian.memLp_dual _ (EuclideanSpace.proj i) _ (ENNReal.natCast_ne_top _)

end Phi44.Proofs
