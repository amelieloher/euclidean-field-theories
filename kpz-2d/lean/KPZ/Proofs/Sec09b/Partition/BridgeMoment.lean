module

public import KPZ.Proofs.Sec09b.Partition.Maxima
import KPZ.Proofs.Sec09b.Partition.LayerCake
import KPZ.Proofs.Foundations.BridgeTail
import KPZ.Proofs.Foundations.Measurability.Bridge
import KPZ.Proofs.Foundations.Split.Gluing

/-!
# Exponential moment on one short free bridge

For the free-path estimate in Step 3 of the proof of Lemma 9.19, we use the
Gaussian maximum tail of a unit bridge and keep the Gaussian cost of its endpoints
in the heat-kernel density.
-/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace KPZ.Partition

private theorem lintegral_stdBridge_exp_norm_sq :
    ∃ a K : ℝ, 0 < a ∧ 1 ≤ K ∧
      (∫⁻ X, ENNReal.ofReal (Real.exp (a * ‖X‖ ^ 2)) ∂stdBridge) ≤ ENNReal.ofReal K := by
  obtain ⟨C, c, hc, h⟩ := Foundations.stdBridgeTail
  let C₁ := max C 1
  have hC : 0 ≤ C₁ := zero_le_one.trans (le_max_right _ _)
  let a := c / 2
  have ha : 0 < a := by positivity
  have hac : a < c := by dsimp [a]; linarith
  refine ⟨a, 1 + C₁ * a / (c - a), ha,
    le_add_of_nonneg_right (div_nonneg (mul_nonneg hC ha.le) (sub_nonneg.2 hac.le)), ?_⟩
  apply lintegral_exp_of_exp_tail (f := fun b : C(unitInterval, Plane) => ‖b‖ ^ 2)
    (continuous_norm.measurable.pow_const 2) (fun _ => sq_nonneg _) hC ha hac
  intro t ht
  have hsub : {b : C(unitInterval, Plane) | t < ‖b‖ ^ 2} ⊆
      {b | ∃ θ, Real.sqrt t ≤ ‖b θ‖} := by
    intro b hb
    change ∃ θ, Real.sqrt t ≤ ‖b θ‖
    by_contra! hh
    have hm : ‖b‖ ≤ Real.sqrt t :=
      (ContinuousMap.norm_le _ (Real.sqrt_nonneg _)).2 fun u => (hh u).le
    have he := pow_le_pow_left₀ (norm_nonneg _) hm 2
    rw [Real.sq_sqrt ht] at he
    exact (not_lt_of_ge he) hb
  refine (measure_mono hsub).trans ((h (Real.sqrt t) (Real.sqrt_nonneg _)).trans ?_)
  rw [Real.sq_sqrt ht, neg_mul]
  exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le)

private theorem maxDisplacement_bridgePath_le {a b : ℝ} (hab : a < b) (x y : Plane)
    (β : C(unitInterval, Plane)) (hβ : β 0 = 0) :
    maxDisplacement a b (bridgePath a b x y β) ≤
      ‖y - x‖ + Real.sqrt (b - a) * ‖β‖ := by
  let X := bridgePath a b x y β
  have ha : X a = x := by
    have hp : Set.projIcc 0 1 zero_le_one (0 : ℝ) = (0 : unitInterval) := by ext; simp [Set.projIcc]
    simp only [X, bridgePath, ContinuousMap.coe_mk, sub_self, zero_div, hp, hβ, smul_zero, add_zero]
    change x + (0 : ℝ) • (y - x) = x
    rw [zero_smul, add_zero]
  refine maxDisplacement_le X (by positivity) fun u _ => ?_
  rw [ha]
  let θ := Set.projIcc 0 1 zero_le_one ((u - a) / (b - a))
  change ‖x + (θ : ℝ) • (y - x) + Real.sqrt (b - a) • β θ - x‖ ≤ _
  rw [add_assoc, add_sub_cancel_left]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, Real.norm_of_nonneg θ.property.1,
    Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  refine add_le_add ?_ (mul_le_mul_of_nonneg_left (ContinuousMap.norm_coe_le_norm β θ)
    (Real.sqrt_nonneg _))
  exact mul_le_of_le_one_left (norm_nonneg _) θ.property.2

public theorem short_bridge_exp_moment :
    ∃ lam K : ℝ, 0 < lam ∧ lam ≤ 1 / 64 ∧ 1 ≤ K ∧
      ∀ a b : ℝ, a < b → b - a ≤ 8 → ∀ x y : Plane,
      (∫⁻ X, ENNReal.ofReal (Real.exp (lam * maxDisplacement a b X ^ 2)) ∂bridge a b x y) ≤
        ENNReal.ofReal (K * Real.exp (2 * lam * ‖y - x‖ ^ 2)) := by
  obtain ⟨δ, K, hδ, hK, hmoment⟩ := lintegral_stdBridge_exp_norm_sq
  let lam : ℝ := min (δ / 16) (1 / 64)
  have hlam : 0 < lam := lt_min (by positivity) (by norm_num)
  refine ⟨lam, K, hlam, min_le_right _ _, hK, ?_⟩
  intro a b hab hb x y
  have hlamδ : 2 * lam * (b - a) ≤ δ := by
    have H := min_le_left (δ / 16) (1 / 64 : ℝ)
    dsimp only [lam] at *
    nlinarith only [H, mul_le_mul_of_nonneg_left hb hlam.le]
  have hme : Measurable (bridgePath a b x y) :=
    (Foundations.Measurability.measurable_bridgePath a b).comp
      ((measurable_const (a := (x, y))).prodMk measurable_id)
  have hm : Measurable (fun X : Path => ENNReal.ofReal (Real.exp (lam * maxDisplacement a b X ^ 2))) :=
    (measurable_const.mul ((continuous_maxDisplacement a b).measurable.pow_const 2)).exp.ennreal_ofReal
  rw [bridge, lintegral_map hm hme]
  have hpoint : ∀ᵐ X ∂stdBridge,
      lam * maxDisplacement a b (bridgePath a b x y X) ^ 2 ≤
        2 * lam * ‖y - x‖ ^ 2 + δ * ‖X‖ ^ 2 := by
    filter_upwards [Foundations.split_bridge_endpoints] with X hX
    have H := maxDisplacement_bridgePath_le hab x y X hX.1
    have H' := pow_le_pow_left₀ (maxDisplacement_nonneg _ _ _) H 2
    have hs := Real.sq_sqrt (sub_nonneg.mpr hab.le)
    have hquad : (‖y - x‖ + Real.sqrt (b - a) * ‖X‖) ^ 2 ≤
        2 * ‖y - x‖ ^ 2 + 2 * (b - a) * ‖X‖ ^ 2 := by
      nlinarith only [sq_nonneg (‖y - x‖ - Real.sqrt (b - a) * ‖X‖),
        congrArg (fun u : ℝ => u * ‖X‖ ^ 2) hs]
    have hn := mul_le_mul_of_nonneg_right hlamδ (sq_nonneg ‖X‖)
    nlinarith only [mul_le_mul_of_nonneg_left (H'.trans hquad) hlam.le, hn]
  refine (lintegral_mono_ae (hpoint.mono fun _ h => ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr h))).trans ?_
  simp_rw [Real.exp_add, ENNReal.ofReal_mul (Real.exp_pos _).le]
  have hg : Measurable (fun b : C(unitInterval, Plane) => ENNReal.ofReal (Real.exp (δ * ‖b‖ ^ 2))) :=
    (measurable_const.mul (continuous_norm.measurable.pow_const 2)).exp.ennreal_ofReal
  rw [lintegral_const_mul _ hg, mul_comm K, ENNReal.ofReal_mul (Real.exp_pos _).le]
  exact mul_le_mul_of_nonneg_left hmoment zero_le

end KPZ.Partition
