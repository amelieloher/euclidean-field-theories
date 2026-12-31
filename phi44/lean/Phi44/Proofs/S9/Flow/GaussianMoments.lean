module

public import Phi44.Defs.S7.ReferenceLaw
public import Phi44.Proofs.S9.Flow.PeriodicScore
import Phi44.Proofs.S9.Flow.ReferenceMarginals
import Phi44.Proofs.S9.Flow.WeightedMoments
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.Tactic.FunProp

/-!
# Weighted moments of the Gaussian reference

A common upper bound on the site variances gives a common moment
bound in the weighted norm at every finite exponent (paper line 2952).
-/

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace Phi44.Proofs

private theorem gaussian_scale (s : ℝ) :
    (gaussianReal 0 1).map (fun x => Real.sqrt s * x) = gaussianReal 0 s.toNNReal := by
  rw [gaussianReal_map_const_mul, mul_zero, mul_one]
  congr 1
  ext
  change Real.sqrt s ^ 2 = (s.toNNReal : ℝ)
  rw [Real.sq_sqrt']
  rfl

variable [MeasurableSpace (lp (fun _ : Site => ℝ) 1)] [BorelSpace (lp (fun _ : Site => ℝ) 1)]

private theorem gaussian_coordinate_norm {b m N : ℕ} [NeZero b] [NeZero N]
    {ν t : ℝ} (hC : (refCov b m N ν t).PosSemidef) {w : Site → ℝ}
    (hw : Summable (fun i => |w i|)) (p : ℝ≥0∞) (i : Site) :
    eLpNorm (fun x : (lp (fun _ : Site => ℝ) 1) => x i) p
      ((refLaw b m N ν t).map (criticalFlow_periodicField w hw)) =
    ENNReal.ofReal (|w i| * Real.sqrt (refCov b m N ν t
      (fun k => (i k : ZMod N)) (fun k => (i k : ZMod N)))) *
      eLpNorm (id : ℝ → ℝ) p (gaussianReal 0 1) := by
  let j : TorusSite N := fun k => (i k : ZMod N)
  have hc : Continuous (fun x : (lp (fun _ : Site => ℝ) 1) => x i) := (lp.evalCLM ℝ (fun _ : Site => ℝ) 1 i).continuous
  have hm := criticalFlow_periodicField_continuous (N := N) hw
  rw [eLpNorm_map_measure hc.aestronglyMeasurable hm.measurable.aemeasurable]
  change eLpNorm (fun z : TorusField N => w i * z j) p (refLaw b m N ν t) = _
  have he := eLpNorm_map_measure (μ := refLaw b m N ν t) (p := p)
    (g := fun r : ℝ => w i * r) (continuous_const.mul continuous_id).aestronglyMeasurable
    (measurable_pi_apply j).aemeasurable
  simp only [Function.comp_def] at he
  have hg : Continuous (fun r : ℝ => w i * r) := continuous_const.mul continuous_id
  have hs : Continuous (fun r : ℝ => Real.sqrt (refCov b m N ν t j j) * r) :=
    continuous_const.mul continuous_id
  rw [← he, criticalFlow_refLaw_eval hC, ← gaussian_scale,
    eLpNorm_map_measure hg.aestronglyMeasurable hs.measurable.aemeasurable]
  have hmul :
      ((fun r : ℝ => w i * r) ∘ fun r => Real.sqrt (refCov b m N ν t j j) * r) =
        (w i * Real.sqrt (refCov b m N ν t j j)) • (id : ℝ → ℝ) := by
    funext r
    simp only [Function.comp_apply, Pi.smul_apply, id_eq, smul_eq_mul, mul_assoc]
  rw [hmul, eLpNorm_const_smul, ← ofReal_norm, Real.norm_eq_abs, abs_mul,
    abs_of_nonneg (Real.sqrt_nonneg _)]

/-- A common variance bound controls every finite coordinate norm of
the weighted Gaussian fields, and its envelope is summable. -/
public theorem criticalFlow_referenceCoordinateMoments {b : ℕ} [NeZero b] (m : ℕ)
    {N : ℕ → ℕ} [∀ n, NeZero (N n)] {ν t : ℕ → ℝ}
    (hC : ∀ n, (refCov b m (N n) (ν n) (t n)).PosSemidef)
    {C : ℝ} (hVar : ∀ n j, refCov b m (N n) (ν n) (t n) j j ≤ C)
    {w : Site → ℝ} (hw : Summable (fun i => |w i|)) {p : ℝ≥0∞} (hp : p ≠ ∞) :
    ∃ B ≥ (0 : ℝ), ∀ n i, eLpNorm (fun x : (lp (fun _ : Site => ℝ) 1) => x i) p
      ((refLaw b m (N n) (ν n) (t n)).map (criticalFlow_periodicField w hw)) ≤
      ENNReal.ofReal (|w i| * B) := by
  let L := eLpNorm (id : ℝ → ℝ) p (gaussianReal 0 1)
  have hL : L ≠ ∞ := (memLp_id_gaussianReal' p hp).eLpNorm_ne_top
  refine ⟨Real.sqrt C * L.toReal, by positivity, fun n i => ?_⟩
  rw [gaussian_coordinate_norm (hC n) hw]
  change _ * L ≤ _
  nth_rw 1 [← ENNReal.ofReal_toReal hL]
  rw [← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (hVar n _)) (abs_nonneg _))
    ENNReal.toReal_nonneg

/-- All finite moments of the weighted Gaussian field norm are
bounded uniformly in the torus. -/
public theorem criticalFlow_referenceWeightedMoments {b : ℕ} [NeZero b] (m : ℕ)
    {N : ℕ → ℕ} [∀ n, NeZero (N n)] {ν t : ℕ → ℝ}
    (hC : ∀ n, (refCov b m (N n) (ν n) (t n)).PosSemidef)
    {C : ℝ} (hVar : ∀ n j, refCov b m (N n) (ν n) (t n) j j ≤ C)
    {w : Site → ℝ} (hw : Summable (fun i => |w i|)) {p : ℝ≥0∞} (hp : p ≠ ∞)
    (hp' : 1 ≤ p) :
    ∃ M : ℝ, ∀ n, eLpNorm (id : (lp (fun _ : Site => ℝ) 1) → (lp (fun _ : Site => ℝ) 1)) p
      ((refLaw b m (N n) (ν n) (t n)).map (criticalFlow_periodicField w hw)) ≤ ENNReal.ofReal M := by
  obtain ⟨B, hB, hbound⟩ := criticalFlow_referenceCoordinateMoments m hC hVar hw hp
  exact ⟨_, fun n => (criticalFlow_weightedMoments hp' (hw.mul_right B)
    (fun i => mul_nonneg (abs_nonneg (w i)) hB) (hbound n)).2⟩

end Phi44.Proofs
