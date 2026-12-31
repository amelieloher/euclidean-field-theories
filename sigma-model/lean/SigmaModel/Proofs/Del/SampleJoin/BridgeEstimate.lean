module

public import SigmaModel.Proofs.Del.SampleJoin.BridgeGradient
public import SigmaModel.Proofs.Del.SampleJoin.GradientEnergy

/-!
# Squared gradient bound for the sampled interpolation in DelSampleJoin

This is the bridge estimate to which DelLocalIncrement is applied, P2:L4476–4479
and P2:L4495–4507.
-/

public section

namespace SigmaModel.DelSampleJoin

open Del Compact MeasureTheory DelSampleMollification

variable {R : ℕ} [NeZero R]

theorem affineField_fderiv_norm_le {h : ℝ} (hh : 0 < h) (o : Site R R) (q : Spins R 3)
    (z : E2) : ‖fderiv ℝ (Del.affineField h o q) z‖ ≤ 12 / h := by
  have hg := norm_fderiv_le_of_lipschitz ℝ (x₀ := z) (lipschitzWith_affineField hh o q)
  have hp : 0 ≤ (12 : ℝ) / h := by positivity
  exact hg.trans_eq (Real.coe_toNNReal _ hp)

theorem gradDistanceSq_blend {h ρ rad B η lip : ℝ} (hh : 0 < h) (hh₁ : h ≤ 1)
    (hR : 10 * (ρ + 1) / h < R) (hrad : ρ + 3 * h < rad + 2)
    (o : Site R R) (b : Blend (Site R R) 3) {v : JoinContField}
    (hv : JoinContRegular rad v) (hv' : DerivativeBound rad B v)
    (hB : 0 ≤ B) (hη : η ≤ 1 / 2) (hlip : 0 ≤ lip)
    (hread : ∀ x, b.template x = v (nodePoint h o x))
    (hclose : ∀ x, ‖nodePoint h o x‖ ≤ ρ + 3 * h → ‖b.template x - b.start x‖ ≤ η)
    (hweight : ∀ x y, |b.weight y - b.weight x| ≤
      lip * ‖nodePoint h o y - nodePoint h o x‖)
    {t : ℝ} (ht : t ∈ Set.Icc 0 1) :
    gradDistanceSq ρ (Del.affineField h o (b.path t)) (Del.affineField h o b.start) ≤
      1200 * (gradDistanceSq ρ v (Del.affineField h o b.start) +
        2 * (3 * B * h + lip * η) ^ 2 * (volume (joinContDisk ρ)).toReal +
        2 * η ^ 2 * joinContEnergy (Del.affineField h o b.start) (joinContDisk ρ)) := by
  have hm : MeasurableSet (joinContDisk ρ) := Metric.isClosed_closedBall.measurableSet
  apply gradDistanceSq_of_interpolation
    (Filter.Eventually.of_forall (affineField_fderiv_norm_le hh o b.start))
    (Filter.Eventually.of_forall (affineField_fderiv_norm_le hh o (b.path t)))
  · filter_upwards [ae_restrict_mem hm] with z hz
    exact hv'.1 z (Metric.closedBall_subset_ball (by linarith) hz)
  · filter_upwards [ae_restrict_of_ae (ae_generic h),
      ae_restrict_mem hm] with z hz hzr
    have hnz : ‖z‖ ≤ ρ := by simpa [joinContDisk, Metric.mem_closedBall] using hzr
    intro a
    obtain ⟨e⟩ := exists_gradientEdge hh hh₁ hR o hz hnz a
    have hsub : Metric.closedBall z (3 * h) ⊆ joinContRegion rad := by
      apply Metric.closedBall_subset_ball'
      rw [dist_zero_right]
      linarith
    have hnx : ‖nodePoint h o e.x‖ ≤ ρ + 3 * h := by
      have he := norm_sub_le (nodePoint h o e.x - z) (-z)
      rw [sub_neg_eq_add, sub_add_cancel, norm_neg] at he
      linarith [e.near_left]
    have hny : ‖nodePoint h o e.y‖ ≤ ρ + 3 * h := by
      have he := norm_sub_le (nodePoint h o e.y - z) (-z)
      rw [sub_neg_eq_add, sub_add_cancel, norm_neg] at he
      linarith [e.near_right]
    have hw := hweight e.x e.y
    rw [e.displacement, norm_smul, Real.norm_of_nonneg hh.le,
      show ‖EuclideanSpace.single a (1 : ℝ)‖ = 1 by simp, mul_one] at hw
    simpa only [add_assoc] using
      e.blend_error hh hB hη hlip b ht hv hv' hsub
        (hread _) (hread _) (hclose _ hnx) (hclose _ hny) hw

end SigmaModel.DelSampleJoin
