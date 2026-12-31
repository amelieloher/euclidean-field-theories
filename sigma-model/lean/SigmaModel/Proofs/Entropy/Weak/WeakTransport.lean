module

public import SigmaModel.Proofs.Entropy.Weak.Partition
public import SigmaModel.Proofs.Entropy.Weak.Cost

/-!
# EntropyWeakTransport
Common weak limits and uniform higher moments imply vanishing transport cost, P2:L5424.
-/

public section

open MeasureTheory Filter
open scoped ENNReal Topology

namespace SigmaModel

open EntropyWeak in
theorem EntropyWeakTransport.proof : EntropyWeakTransport.Stmt := by
  intro D _ μ ν ξ hμ hν hM p hp ε hε
  let δ := min ε 1
  have hδ : 0 < δ := lt_min hε zero_lt_one
  have hδfin : δ ≠ ∞ := ne_top_of_le_ne_top (by simp) (min_le_right _ _)
  have hp0 : 0 < p := by linarith
  obtain ⟨k, hk⟩ := exists_nat_ge (2 * p)
  obtain ⟨C, hC⟩ := hM k
  let B : ℝ≥0∞ := 1 + 2 ^ k * ENNReal.ofReal C
  have hBfin : B ≠ ∞ := ENNReal.add_ne_top.mpr
    ⟨by simp, ENNReal.mul_ne_top (ENNReal.pow_ne_top (by norm_num)) ENNReal.ofReal_ne_top⟩
  let R := (δ / 2) ^ p⁻¹
  have hhalf : 0 < δ / 2 := ENNReal.div_pos hδ.ne' (by norm_num)
  have hR : 0 < R := ENNReal.rpow_pos hhalf (ENNReal.div_ne_top hδfin (by norm_num))
  have hRfin : R ≠ ∞ := ENNReal.rpow_ne_top_of_nonneg (by positivity)
    (ENNReal.div_ne_top hδfin (by norm_num))
  have hr : 0 < R.toReal := ENNReal.toReal_pos hR.ne' hRfin
  have hRcost : ENNReal.ofReal R.toReal ^ p = δ / 2 := by
    rw [ENNReal.ofReal_toReal hRfin, ENNReal.rpow_inv_rpow hp0.ne']
  obtain ⟨c, hc, hcb⟩ := ENNReal.exists_pos_mul_lt
    (ENNReal.rpow_ne_top_of_nonneg (show 0 ≤ (1 / 2 : ℝ) by norm_num) hBfin) hhalf.ne'
  let t := min c 1
  have ht : 0 < t := lt_min hc zero_lt_one
  have htfin : t ≠ ∞ := ne_top_of_le_ne_top (by simp) (min_le_right _ _)
  let η := t ^ (2 : ℝ)
  have hη : 0 < η := ENNReal.rpow_pos ht htfin
  have hηfin : η ≠ ∞ := ENNReal.rpow_ne_top_of_nonneg (by norm_num) htfin
  have hηcost : B ^ (1 / 2 : ℝ) * η ^ (1 / 2 : ℝ) ≤ δ / 2 := by
    change B ^ (1 / 2 : ℝ) * (t ^ (2 : ℝ)) ^ (1 / 2 : ℝ) ≤ δ / 2
    rw [← ENNReal.rpow_mul, show (2 : ℝ) * (1 / 2) = 1 by norm_num,
      ENNReal.rpow_one, mul_comm]
    exact (mul_le_mul' (min_le_left _ _) le_rfl).trans hcb.le
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    (weak_coupling_in_probability μ ν ξ hμ hν hr hη hηfin)
  refine ⟨N, fun j hj => ?_⟩
  obtain ⟨π, hπ, hπbad⟩ := hN j hj
  have : IsProbabilityMeasure π := (Measure.isProbabilityMeasure_map_iff
    (μ := π) measurable_fst.aemeasurable).1
      (hπ.1 ▸ inferInstanceAs (IsProbabilityMeasure (μ j).toMeasure))
  have hcost : (∫⁻ z, edist z.1 z.2 ^ (2 * p) ∂π) ≤ B :=
    coupling_cost_le _ _ π hπ (by positivity) hk
      (enorm_moments_le _ _ k C (hC j).1 (hC j).2.1 (hC j).2.2)
  refine ⟨π, hπ, ?_⟩
  calc
    _ ≤ ENNReal.ofReal R.toReal ^ p + B ^ (1 / 2 : ℝ) * η ^ (1 / 2 : ℝ) :=
      cost_le_of_small_exception π hp0.le hcost hπbad
    _ ≤ δ / 2 + δ / 2 := add_le_add hRcost.le hηcost
    _ = δ := ENNReal.add_halves _
    _ ≤ ε := min_le_left _ _

end SigmaModel
