module

public import SigmaModel.Proofs.Cal.CancelContraction.SmoothApproximation
public import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Extend a transport identity to `C¹` tests, for P2:L4944
A signed density on one side and integrable velocities on the other permit passage
from smooth compactly supported tests to compactly supported tests with one derivative.
-/

public section

open MeasureTheory

namespace SigmaModel.CalCancelContraction

/-- A transport identity stable in the uniform first derivative norm extends to `C¹`. -/
theorem transport_identity_of_smooth {X E Ω S : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [MeasurableSpace Ω] [MeasurableSpace S]
    {μ : Measure Ω} {ν : Measure S} {p : Ω → X} {v : Ω → X} {q : S → X} {ρ : S → ℝ}
    (hp : AEStronglyMeasurable p μ) (hv : Integrable v μ)
    (hq : AEStronglyMeasurable q ν) (hρ : Integrable ρ ν)
    (h : ∀ G : X → E, ContDiff ℝ (⊤ : ℕ∞) G →
      (∫ y, ρ y • G (q y) ∂ν) = ∫ z, fderiv ℝ G (p z) (v z) ∂μ)
    {F : X → E} (hF : ContDiff ℝ 1 F) (hFc : HasCompactSupport F) :
    (∫ y, ρ y • F (q y) ∂ν) = ∫ z, fderiv ℝ F (p z) (v z) ∂μ := by
  have hDF := hF.continuous_fderiv one_ne_zero
  obtain ⟨K, hK⟩ := hFc.exists_bound_of_continuous hF.continuous
  obtain ⟨D, hD⟩ := (hFc.fderiv ℝ).exists_bound_of_continuous hDF
  let lhs := fun G : X → E => ∫ y, ρ y • G (q y) ∂ν
  let rhs := fun G : X → E => ∫ z, fderiv ℝ G (p z) (v z) ∂μ
  have hlInt {G : X → E} (hG : Continuous G) {B : ℝ} (hB : ∀ x, ‖G x‖ ≤ B) :
      Integrable (fun y => ρ y • G (q y)) ν := by
    refine (hρ.norm.mul_const B).mono' (hρ.aestronglyMeasurable.smul
      (hG.comp_aestronglyMeasurable hq)) (ae_of_all _ fun y => ?_)
    change ‖ρ y • G (q y)‖ ≤ ‖ρ y‖ * B
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_left (hB _) (norm_nonneg _)
  have hrInt {G : X → E} (hG : Continuous (fderiv ℝ G)) {B : ℝ}
      (hB : ∀ x, ‖fderiv ℝ G x‖ ≤ B) : Integrable (fun z => fderiv ℝ G (p z) (v z)) μ := by
    refine (hv.norm.const_mul B).mono'
      (isBoundedBilinearMap_apply.continuous.comp_aestronglyMeasurable
        ((hG.comp_aestronglyMeasurable hp).prodMk hv.aestronglyMeasurable))
      (ae_of_all _ fun z => ?_)
    exact (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul_of_nonneg_right (hB _) (norm_nonneg _))
  suffices ∀ η : ℝ, 0 < η → ‖lhs F - rhs F‖ ≤ η by
    have hz : ‖lhs F - rhs F‖ ≤ 0 := le_of_forall_pos_le_add fun ε hε =>
      by simpa only [zero_add] using this ε hε
    exact sub_eq_zero.mp (norm_le_zero_iff.mp hz)
  intro η hη
  let M := 1 + (∫ z, ‖v z‖ ∂μ) + (∫ y, ‖ρ y‖ ∂ν)
  have hM : 0 < M := by
    have h1 : 0 ≤ ∫ z, ‖v z‖ ∂μ := integral_nonneg fun _ => norm_nonneg _
    have h2 : 0 ≤ ∫ y, ‖ρ y‖ ∂ν := integral_nonneg fun _ => norm_nonneg _
    exact add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg one_pos h1) h2
  let ε := η / M
  have hε : 0 < ε := div_pos hη hM
  obtain ⟨G, hG, hclose, hDclose⟩ := exists_smooth_firstDerivative_approximation hF hFc hε
  have hG1 : ContDiff ℝ 1 G := hG.of_le (by simp)
  have hDG := hG1.continuous_fderiv one_ne_zero
  have hK' (x : X) : ‖G x‖ ≤ ε + K :=
    (norm_le_norm_sub_add _ _).trans (add_le_add (hclose x) (hK x))
  have hD' (x : X) : ‖fderiv ℝ G x‖ ≤ ε + D :=
    (norm_le_norm_sub_add _ _).trans (add_le_add (hDclose x) (hD x))
  have hleft : ‖lhs F - lhs G‖ ≤ ε * ∫ y, ‖ρ y‖ ∂ν := by
    unfold lhs
    rw [← integral_sub (hlInt hF.continuous hK) (hlInt hG.continuous hK'),
      ← integral_const_mul]
    refine (norm_integral_le_integral_norm _).trans ?_
    refine integral_mono ((hlInt hF.continuous hK).sub (hlInt hG.continuous hK')).norm
      (hρ.norm.const_mul ε) fun y => ?_
    rw [← smul_sub, norm_smul, mul_comm ε, norm_sub_rev]
    exact mul_le_mul_of_nonneg_left (hclose _) (norm_nonneg _)
  have hright : ‖rhs F - rhs G‖ ≤ ε * ∫ z, ‖v z‖ ∂μ := by
    unfold rhs
    rw [← integral_sub (hrInt hDF hD) (hrInt hDG hD'), ← integral_const_mul]
    refine (norm_integral_le_integral_norm _).trans ?_
    refine integral_mono ((hrInt hDF hD).sub (hrInt hDG hD')).norm
      (hv.norm.const_mul ε) fun z => ?_
    change ‖(fderiv ℝ F (p z) - fderiv ℝ G (p z)) (v z)‖ ≤ _
    exact (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul_of_nonneg_right (by rw [norm_sub_rev]; exact hDclose _) (norm_nonneg _))
  have he : lhs G = rhs G := h G hG
  calc
    _ ≤ ‖lhs F - lhs G‖ + ‖lhs G - rhs F‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ ε * (∫ y, ‖ρ y‖ ∂ν) + ε * (∫ z, ‖v z‖ ∂μ) := by
      have hright' : ‖lhs G - rhs F‖ ≤ ε * ∫ z, ‖v z‖ ∂μ := by
        rw [he, norm_sub_rev]
        exact hright
      exact add_le_add hleft hright'
    _ ≤ ε * M := by
      rw [← mul_add]
      exact mul_le_mul_of_nonneg_left (by
        change (∫ y, ‖ρ y‖ ∂ν) + (∫ z, ‖v z‖ ∂μ) ≤
          1 + (∫ z, ‖v z‖ ∂μ) + (∫ y, ‖ρ y‖ ∂ν)
        rw [add_assoc, add_comm (∫ z, ‖v z‖ ∂μ)]
        exact le_add_of_nonneg_left zero_le_one) hε.le
    _ = η := div_mul_cancel₀ _ hM.ne'

end SigmaModel.CalCancelContraction
