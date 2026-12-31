module

public import KPZ.Proofs.Sec08.RemovalRatio.Tilted
public import KPZ.Proofs.Sec08.RemovalRatio.Interaction
public import KPZ.Statements.Sec08.Moments
import KPZ.Proofs.Sec08.RemovalRatio.Products
import KPZ.Proofs.Sec08.RemovalRatio.Trim
import KPZ.Proofs.Sec08.RemovalRatio.PairDoubling
import KPZ.Proofs.Sec08.RemovalRatio.PairMiddle
import KPZ.Proofs.Common.Bridge

/-!
# Endpoint tests for the two-path law

Lift the estimates of Steps 2 and 4 of Lemma 8.5 from fixed endpoints to a
law whose interior segment disintegrates into the tilted bridges.
-/

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace KPZ.Removal

/-- The nonnegative test of the two differences at the ends. -/
@[expose] public noncomputable def profilePair (d : ℝ) (l : ℝ≥0∞) (r : ℝ)
    (u v : Plane × Plane) : ℝ≥0∞ :=
  ENNReal.ofReal ((logProfile d l r (u.1 - v.1)) ^ 2 + (logProfile d l r (u.2 - v.2)) ^ 2)

public theorem ratio_logProfile_ge_one (d : ℝ) (l : ℝ≥0∞) (r : ℝ) (z : Plane) :
    1 ≤ logProfile d l r z := le_add_of_nonneg_right (le_max_left _ _)

public theorem measurable_ratio_logProfile (d : ℝ) (l : ℝ≥0∞) (r : ℝ) :
    Measurable (logProfile d l r) := by
  unfold logProfile torusNorm
  have hi := (Metric.continuous_infDist_pt (lattice l)).measurable
  exact measurable_const.add (measurable_const.max
    (Real.measurable_log.comp (measurable_const.div (measurable_const.add hi))))

private theorem measurable_profilePair (d : ℝ) (l : ℝ≥0∞) (r : ℝ) :
    Measurable (fun p : (Plane × Plane) × (Plane × Plane) => profilePair d l r p.1 p.2) := by
  have hm := measurable_ratio_logProfile d l r
  exact ENNReal.measurable_ofReal.comp
    (((hm.comp (measurable_fst.fst.sub measurable_snd.fst)).pow_const (2 : ℕ)).add
      ((hm.comp (measurable_fst.snd.sub measurable_snd.snd)).pow_const (2 : ℕ)))

/-- The endpoint test, now applied to the two paths. -/
@[expose] public noncomputable def pathProfilePair (d : ℝ) (l : ℝ≥0∞)
    (r a b : ℝ) (p : Path × Path) : ℝ≥0∞ :=
  profilePair d l r (p.1 a, p.1 b) (p.2 a, p.2 b)

public theorem measurable_pathProfilePair (d : ℝ) (l : ℝ≥0∞) (r a b : ℝ) :
    Measurable (pathProfilePair d l r a b) := by
  let e (X : Path) := (X a, X b)
  have he : Measurable e := (ContinuousMap.measurable_eval a).prodMk (ContinuousMap.measurable_eval b)
  have h := (measurable_profilePair d l r).comp (he.prodMap he)
  change Measurable (fun p : Path × Path => pathProfilePair d l r a b p)
  exact h

public theorem pathProfilePair_ge_two (d : ℝ) (l : ℝ≥0∞) (r a b : ℝ) (p : Path × Path) :
    2 ≤ pathProfilePair d l r a b p := by
  rw [← ENNReal.ofReal_ofNat]
  apply ENNReal.ofReal_le_ofReal
  dsimp only [pathProfilePair, profilePair]
  have hsum (A B : ℝ) (hA : 1 ≤ A) (hB : 1 ≤ B) : 2 ≤ A ^ 2 + B ^ 2 := by
    nlinarith only [hA, hB, sq_nonneg (A - 1), sq_nonneg (B - 1)]
  exact hsum _ _ (ratio_logProfile_ge_one _ _ _ _) (ratio_logProfile_ge_one _ _ _ _)

/-- Transfer a bound from the product of two tilted bridges to a path law
with the same conditional interior segments. -/
public theorem ratio_trimmed_pair_bound {s h : ℝ} (hh : 0 < h) (q : Option Plane)
    (μ : Measure Path) [IsProbabilityMeasure μ]
    (hμ : μ.map (Path.clamp s (s + 2 * h)) =
      tiltedBridgeKernel s h q ∘ₘ μ.map (fun X => (X s, X (s + 2 * h))))
    {F : Path × Path → ℝ≥0∞} (hF : Measurable F)
    (G : (Plane × Plane) × (Plane × Plane) → ℝ≥0∞)
    (hG : ∀ u v, (∫⁻ p, F p ∂((tiltedBridgeKernel s h q u).prod (tiltedBridgeKernel s h q v))) ≤
      G (u, v)) :
    (∫⁻ p : Path × Path, F (Path.clamp s (s + 2 * h) p.1, Path.clamp s (s + 2 * h) p.2)
      ∂(μ.prod μ)) ≤ ∫⁻ p : Path × Path, G ((p.1 s, p.1 (s + 2 * h)), (p.2 s, p.2 (s + 2 * h)))
        ∂(μ.prod μ) := by
  let K := tiltedBridgeKernel s h q
  let e (X : Path) := (X s, X (s + 2 * h))
  let C := Path.clamp s (s + 2 * h)
  have he : Measurable e := (ContinuousMap.measurable_eval s).prodMk (ContinuousMap.measurable_eval _)
  have hC : Measurable C := KPZ.measurable_clamp _ _
  let ν := μ.map e
  let _ : IsProbabilityMeasure ν := (Measure.isProbabilityMeasure_map_iff he.aemeasurable).2 inferInstance
  let _ : IsMarkovKernel K := tiltedBridgeKernel_markov hh q
  change (∫⁻ p, F (Prod.map C C p) ∂(μ.prod μ)) ≤ ∫⁻ p, G (Prod.map e e p) ∂(μ.prod μ)
  rw [← lintegral_map hF (hC.prodMap hC), ← Measure.map_prod_map _ _ hC hC, hμ]
  change (∫⁻ p, F p ∂((K ∘ₘ ν).prod (K ∘ₘ ν))) ≤ _
  rw [ratio_prod_comp, Measure.lintegral_bind (K ∥ₖ K).aemeasurable hF.aemeasurable]
  have hM : Measurable (fun p => ∫⁻ X, F X ∂(K ∥ₖ K) p) :=
    hF.lintegral_kernel
  rw [show ν.prod ν = (μ.prod μ).map (Prod.map e e) from Measure.map_prod_map _ _ he he,
    lintegral_map hM (he.prodMap he)]
  refine lintegral_mono fun p => ?_
  change (∫⁻ X, F X ∂(K ∥ₖ K) (e p.1, e p.2)) ≤ G (e p.1, e p.2)
  rw [Kernel.parallelComp_apply]
  exact hG (e p.1) (e p.2)

/-- Cancel the two midpoint normalizers in a bound for unnormalised tilted bridges. -/
public theorem ratio_tilted_pair_bound {s h : ℝ} (hh : 0 < h) (q : Option Plane)
    (x x' y y' : Plane) {F : Path × Path → ℝ≥0∞} (hF : Measurable F) (A : ℝ≥0∞)
    (hbound : (∫⁻ p : Path × Path, (midpointInsertion q (s + h) p.1 *
        midpointInsertion q (s + h) p.2) * F p
        ∂((bridge s (s + 2 * h) x y).prod (bridge s (s + 2 * h) x' y'))) ≤
      (midpointNormalizer h q x y * midpointNormalizer h q x' y') * A) :
    (∫⁻ p, F p ∂((tiltedBridgeKernel s h q (x, y)).prod
      (tiltedBridgeKernel s h q (x', y')))) ≤ A := by
  rw [tiltedBridgeKernel_apply, tiltedBridgeKernel_apply, Measure.prod_smul_left,
    Measure.prod_smul_right, ← smul_assoc, smul_eq_mul, lintegral_smul_measure, smul_eq_mul,
    prod_withDensity (measurable_midpointInsertion q _) (measurable_midpointInsertion q _)]
  have hW : Measurable (fun p : Path × Path => midpointInsertion q (s + h) p.1 *
      midpointInsertion q (s + h) p.2) :=
    ((measurable_midpointInsertion q _).comp measurable_fst).mul
      ((measurable_midpointInsertion q _).comp measurable_snd)
  rw [lintegral_withDensity_eq_lintegral_mul _ hW hF]
  simp only [Pi.mul_apply]
  refine (mul_le_mul_right hbound _).trans_eq ?_
  rw [← mul_assoc, mul_mul_mul_comm,
    ENNReal.inv_mul_cancel (midpointNormalizer_pos hh q x y).ne' (midpointNormalizer_ne_top h q x y),
    ENNReal.inv_mul_cancel (midpointNormalizer_pos hh q x' y').ne' (midpointNormalizer_ne_top h q x' y'),
    one_mul, one_mul]

end KPZ.Removal
