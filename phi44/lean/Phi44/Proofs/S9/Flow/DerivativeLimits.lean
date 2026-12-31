module

public import Phi44.Defs.S8a.Coords
public import Phi44.Proofs.S9.Flow.PeriodicScore
public import Phi44.Proofs.S7.RefZ4Limit.Geometry
public import Mathlib.Topology.UniformSpace.UniformConvergence
import all Phi44.Proofs.S7.RefZ4Limit.Geometry
public import Phi44.Proofs.S9.Flow.GaussianLimit
import Phi44.Proofs.S9.Flow.GaussianWick
import Phi44.Proofs.S9.Flow.WeightedRows
import Phi44.Proofs.S9.Flow.WeightedField
import Phi44.Proofs.S9.Flow.WickTests
import Mathlib.Analysis.Normed.Group.Bounded

/-!
# Entrywise limits of the averaged energy derivatives

Gaussian integration by parts replaces the derivatives by products
of the score and precision rows. Uniform convergence on compact sets
and the Gaussian moment bounds give the limits in paper line 2952.
-/

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal Matrix NNReal Topology

namespace Phi44.Proofs

private theorem weighted_score_apply {N : ℕ} [NeZero N] {w : Site → ℝ}
    (hw : Summable (fun i => |w i|)) (hw₀ : ∀ i, w i ≠ 0) (z : TorusField N) :
    (fun j => criticalFlow_periodicField w hw z (torusLift j) / w (torusLift j)) = z := by
  funext j
  change w (torusLift j) * z (refZ4Reduce N (torusLift j)) / w (torusLift j) = z j
  have he : refZ4Reduce N (torusLift j) = j := funext fun _ => ZMod.coe_valMinAbs _
  rw [he, mul_div_cancel_left₀ _ (hw₀ _)]

variable [MeasurableSpace (lp (fun _ : Site => ℝ) 1)] [BorelSpace (lp (fun _ : Site => ℝ) 1)]

/-- At fixed level, once the score converges compact-uniformly, the
averaged Hessian and fourth derivative entries converge along every
Gaussian trial sequence satisfying the reference limits. -/
public theorem criticalFlow_derivativeEntries_limit {b : ℕ} [NeZero b] (m : ℕ) {N : ℕ → ℕ}
    [∀ n, NeZero (N n)] (hN : Tendsto N atTop atTop) {ν t : ℕ → ℝ}
    (hPD : ∀ n, (refCov b m (N n) (ν n) (t n)).PosDef)
    {α a C : ℝ} (ha : 0 < a) (haα : a < α) (hC : 0 ≤ C)
    (hDecay : ∀ n x y, |(refCov b m (N n) (ν n) (t n))⁻¹ x y| ≤ C * Real.exp (-α * torusDist x y))
    (hPrec : ∀ x y : Site, ∃ l : ℝ, Tendsto (fun n =>
      (refCov b m (N n) (ν n) (t n))⁻¹ (refZ4Reduce (N n) x) (refZ4Reduce (N n) y)) atTop (𝓝 l))
    {μ : ℕ → ProbabilityMeasure (lp (fun _ : Site => ℝ) 1)} {ξ : ProbabilityMeasure (lp (fun _ : Site => ℝ) 1)} (hμ : Tendsto μ atTop (𝓝 ξ))
    (hμmap : ∀ n, (μ n : Measure (lp (fun _ : Site => ℝ) 1)) = (refLaw b m (N n) (ν n) (t n)).map
      (criticalFlow_periodicField (fun z => Real.exp (-a * siteNorm z))
        (criticalFlow_exponentialWeight_summable ha)))
    {B : ℝ} (hμM : ∀ n, Integrable (fun x : (lp (fun _ : Site => ℝ) 1) => ‖x‖ ^ 8) (μ n) ∧
      (∫ x : (lp (fun _ : Site => ℝ) 1), ‖x‖ ^ 8 ∂(μ n : Measure (lp (fun _ : Site => ℝ) 1))) ≤ B)
    (H : ∀ n, TorusField (N n) → ℝ) (hH : ∀ n, ContDiff ℝ 4 (H n))
    (h₂ : ∀ n i, ∃ C, ∀ z, |hessian (H n) z i 0| ≤ C)
    (h₃ : ∀ n i j, ∃ C, ∀ z, |derivEntry 3 (H n) z ![i, j, 0]| ≤ C)
    (h₄ : ∀ n i j k, ∃ C, ∀ z, |derivEntry 4 (H n) z ![i, j, k, 0]| ≤ C)
    {K : ℝ≥0}
    (hS : ∀ n, LipschitzWith K (fun x : (lp (fun _ : Site => ℝ) 1) => sitePartial 0 (H n)
      (fun j => x (torusLift j) / Real.exp (-a * siteNorm (torusLift j)))))
    (hS₀ : ∀ n, sitePartial 0 (H n) 0 = 0)
    {s : (lp (fun _ : Site => ℝ) 1) → ℝ} (hs : Continuous s)
    (hSlim : ∀ T : Set (lp (fun _ : Site => ℝ) 1), IsCompact T → TendstoUniformlyOn
      (fun n (x : (lp (fun _ : Site => ℝ) 1)) => sitePartial 0 (H n)
        (fun j => x (torusLift j) / Real.exp (-a * siteNorm (torusLift j)))) s atTop T)
    (i j k : Site) :
    (∃ l : ℝ, Tendsto (fun n =>
      refAvgHessian b m (N n) (ν n) (t n) (H n) (refZ4Reduce (N n) i) 0) atTop (𝓝 l)) ∧
    ∃ l : ℝ, Tendsto (fun n => refAvgDeriv b m (N n) (ν n) (t n) 4 (H n)
      ![refZ4Reduce (N n) i, refZ4Reduce (N n) j, refZ4Reduce (N n) k, 0]) atTop (𝓝 l) := by
  classical
  let : SeparableSpace (lp (fun _ : Site => ℝ) 1) := criticalFlow_separableField
  let : SecondCountableTopology (lp (fun _ : Site => ℝ) 1) := UniformSpace.secondCountable_of_separable _
  let w (z : Site) := Real.exp (-a * siteNorm z)
  let hw := criticalFlow_exponentialWeight_summable ha
  have hw₀ (z : Site) : w z ≠ 0 := (Real.exp_pos _).ne'
  let R (n : ℕ) := refZ4Reduce (N n)
  let P (n : ℕ) := (refCov b m (N n) (ν n) (t n))⁻¹
  let S (n : ℕ) (x : (lp (fun _ : Site => ℝ) 1)) := sitePartial 0 (H n) (fun j => x (torusLift j) / w (torusLift j))
  have hS0 (n : ℕ) : S n 0 = 0 := by
    simpa only [S, lp.coeFn_zero, Pi.zero_apply, zero_div, Pi.zero_def] using hS₀ n
  have hApply (n : ℕ) (z : TorusField (N n)) :
      S n (criticalFlow_periodicField w hw z) = sitePartial 0 (H n) z :=
    congrArg (sitePartial 0 (H n)) (weighted_score_apply hw hw₀ z)
  have hS₂ (n : ℕ) : MemLp (sitePartial 0 (H n)) 2 (refLaw b m (N n) (ν n) (t n)) := by
    have hh : MemLp (id : (lp (fun _ : Site => ℝ) 1) → (lp (fun _ : Site => ℝ) 1)) 8 (μ n) :=
      (integrable_norm_rpow_iff (p := 8) continuous_id.aestronglyMeasurable
        (by norm_num) (by norm_num)).mp (by
        simpa only [id_eq, ENNReal.toReal_ofNat, show (8 : ℝ) = (8 : ℕ) from rfl, Real.rpow_natCast]
          using (hμM n).1)
    have hId : MemLp (id : (lp (fun _ : Site => ℝ) 1) → (lp (fun _ : Site => ℝ) 1)) 2 (μ n) := hh.mono_exponent (by norm_num)
    have hS' := (hS n).comp_memLp (hS0 n) hId
    change MemLp (S n) 2 (μ n : Measure (lp (fun _ : Site => ℝ) 1)) at hS'
    rw [hμmap n] at hS'
    have hh' : MemLp (fun z => S n (criticalFlow_periodicField w hw z)) 2
        (refLaw b m (N n) (ν n) (t n)) :=
      hS'.comp_of_map (criticalFlow_periodicField_continuous hw).measurable.aemeasurable
    exact (memLp_congr_ae (ae_of_all _ (hApply n))).mp hh' 
  obtain ⟨L, l, hL, hLi⟩ := criticalFlow_weightedRows_limit hN ha haα hC P hDecay i (hPrec i)
  obtain ⟨M, m', hM, hMj⟩ := criticalFlow_weightedRows_limit hN ha haα hC P hDecay j (hPrec j)
  obtain ⟨Q, q, hQ, hQk⟩ := criticalFlow_weightedRows_limit hN ha haα hC P hDecay k (hPrec k)
  obtain ⟨u, hu⟩ := hPrec i j
  obtain ⟨v, hv⟩ := hPrec i k
  obtain ⟨w', hw'⟩ := hPrec j k
  obtain ⟨K₁, hK₁, h₁⟩ := (Metric.isBounded_range_of_tendsto L hL).exists_pos_norm_le
  obtain ⟨K₂, hK₂, h₂'⟩ := (Metric.isBounded_range_of_tendsto M hM).exists_pos_norm_le
  obtain ⟨K₃, hK₃, h₃'⟩ := (Metric.isBounded_range_of_tendsto Q hQ).exists_pos_norm_le
  let D := 1 + (K : ℝ) + K₁ + K₂ + K₃ + C
  have hD₁ : 1 ≤ D := by dsimp only [D]; linarith [K.coe_nonneg]
  have hDC : C ≤ D := by dsimp only [D]; linarith [K.coe_nonneg]
  have hP (n : ℕ) (x y : TorusSite (N n)) : |P n x y| ≤ D :=
    (hDecay n x y).trans ((mul_le_of_le_one_right hC
      (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
        (neg_nonpos.mpr (ha.le.trans haα.le)) (Real.sqrt_nonneg _)))).trans hDC)
  have hK' (n : ℕ) (x : (lp (fun _ : Site => ℝ) 1)) : |S n x| ≤ D * ‖x‖ := by
    have hh := (hS n).dist_le_mul x 0
    change dist (S n x) (S n 0) ≤ _ at hh
    rw [hS0, Real.dist_eq, sub_zero, dist_zero_right] at hh
    exact hh.trans (mul_le_mul_of_nonneg_right (by dsimp only [D]; linarith) (norm_nonneg _))
  have hsize (n : ℕ) : ‖L n‖ ≤ D ∧ ‖M n‖ ≤ D ∧ ‖Q n‖ ≤ D ∧
      |P n (R n i) (R n j)| ≤ D ∧ |P n (R n i) (R n k)| ≤ D ∧ |P n (R n j) (R n k)| ≤ D := by
    refine ⟨(h₁ _ (mem_range_self n)).trans ?_, (h₂' _ (mem_range_self n)).trans ?_,
      (h₃' _ (mem_range_self n)).trans ?_, hP _ _ _, hP _ _ _, hP _ _ _⟩ <;>
      dsimp only [D] <;> linarith [K.coe_nonneg]
  have h := criticalFlow_wickAverages_limit hμ (fun n => (hS n).continuous) hs hSlim
    hL hM hQ hu hv hw' hD₁ hsize hK' (fun n => (hμM n).1) (fun n => (hμM n).2)
  constructor
  · refine ⟨_, h.1.congr fun n => ?_⟩
    have hF : Continuous (fun x : (lp (fun _ : Site => ℝ) 1) => S n x * L n x) :=
      (hS n).continuous.mul (L n).continuous
    change (∫ x, S n x * L n x ∂(μ n : Measure (lp (fun _ : Site => ℝ) 1))) = _
    rw [hμmap n, integral_map (criticalFlow_periodicField_continuous hw).measurable.aemeasurable
      hF.aestronglyMeasurable]
    rw [refAvgHessian, Matrix.of_apply, criticalFlow_refHessian_score (hPD n)
      ((hH n).of_le (by norm_num)) _ _ (hS₂ n) (h₂ n _)]
    apply integral_congr_ae (ae_of_all _ fun z => ?_)
    change S n (criticalFlow_periodicField w hw z) * L n (criticalFlow_periodicField w hw z) =
      sitePartial 0 (H n) z * (P n *ᵥ z) (R n i)
    rw [hApply, hLi]
  · refine ⟨_, h.2.congr fun n => ?_⟩
    let F (x : (lp (fun _ : Site => ℝ) 1)) := S n x * (L n x * M n x * Q n x -
      P n (R n i) (R n j) * Q n x - P n (R n i) (R n k) * M n x - P n (R n j) (R n k) * L n x)
    have hF : Continuous F := by
      exact (hS n).continuous.mul
        ((((L n).continuous.mul (M n).continuous).mul (Q n).continuous).sub
          (continuous_const.mul (Q n).continuous) |>.sub
          (continuous_const.mul (M n).continuous) |>.sub
          (continuous_const.mul (L n).continuous))
    change (∫ x, F x ∂(μ n : Measure (lp (fun _ : Site => ℝ) 1))) = _
    rw [hμmap n, integral_map (criticalFlow_periodicField_continuous hw).measurable.aemeasurable
      hF.aestronglyMeasurable, refAvgDeriv, criticalFlow_refFourth_score (hPD n)
        (hH n) _ _ _ _ (hS₂ n) (h₂ n _) (h₃ n _ _) (h₄ n _ _ _)]
    apply integral_congr_ae (ae_of_all _ fun z => ?_)
    dsimp only [F]
    rw [hApply, hLi, hMj, hQk]

end Phi44.Proofs
