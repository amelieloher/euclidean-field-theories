module

public import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.Normed.Group.Tannery

/-!
# Testing local convergence against summable lattice weights

At fixed scale the torus reduction at line 4948 uses infinitely many
sampled sites. A uniform first-moment bound and summable coefficients
allow sitewise convergence in `L¹` to be summed.
-/

open Filter MeasureTheory Topology
open scoped ENNReal

namespace Phi44.Proofs

variable {Ω ι : Type*} [MeasurableSpace Ω] [Countable ι] {P : Measure Ω}

private theorem ou_ae_summable_norm {f : ι → Ω → ℝ} (hf : ∀ i, Integrable (f i) P)
    (hs : Summable (fun i => ∫ ω, ‖f i ω‖ ∂P)) :
    ∀ᵐ ω ∂P, Summable (fun i => ‖f i ω‖) := by
  have he (i : ι) : (∫⁻ ω, ‖f i ω‖ₑ ∂P) = ENNReal.ofReal (∫ ω, ‖f i ω‖ ∂P) := by
    simpa only [ofReal_norm] using
      (ofReal_integral_eq_lintegral_ofReal (hf i).norm (Eventually.of_forall fun _ => norm_nonneg _)).symm
  have hm : AEMeasurable (fun ω => ∑' i, ‖f i ω‖ₑ) P := AEMeasurable.tsum fun i => (hf i).aemeasurable.enorm
  have hFin : (∫⁻ ω, ∑' i, ‖f i ω‖ₑ ∂P) ≠ ⊤ := by
    rw [lintegral_tsum (fun i => (hf i).aemeasurable.enorm)]
    simp_rw [he]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => integral_nonneg fun _ => norm_nonneg _) hs]
    exact ENNReal.ofReal_ne_top
  filter_upwards [ae_lt_top' hm hFin] with ω hω
  exact ENNReal.tsum_coe_ne_top_iff_summable_coe.mp hω.ne

private theorem ou_integral_norm_tsum_le {f : ι → Ω → ℝ} (hf : ∀ i, Integrable (f i) P)
    (hs : Summable (fun i => ∫ ω, ‖f i ω‖ ∂P)) :
    Integrable (fun ω => ∑' i, f i ω) P ∧
      (∫ ω, ‖∑' i, f i ω‖ ∂P) ≤ ∑' i, ∫ ω, ‖f i ω‖ ∂P := by
  have he : (∑' i, ∫ ω, ‖f i ω‖ ∂P) = ∫ ω, ∑' i, ‖f i ω‖ ∂P := by
    apply integral_tsum_of_summable_integral_norm (fun i => (hf i).norm)
    simpa only [Real.norm_of_nonneg (norm_nonneg _), norm_norm] using hs
  have hD : Integrable (fun ω => ∑' i, ‖f i ω‖) P := by
    refine ⟨AEStronglyMeasurable.tsum (fun i => (hf i).aestronglyMeasurable.norm), ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun ω =>
      tsum_nonneg fun i => norm_nonneg (f i ω))]
    have hAE : (fun ω => ENNReal.ofReal (∑' i, ‖f i ω‖)) =ᵐ[P]
        fun ω => ∑' i, ‖f i ω‖ₑ := by
      filter_upwards [ou_ae_summable_norm hf hs] with ω hω
      rw [ENNReal.ofReal_tsum_of_nonneg (fun i => norm_nonneg (f i ω)) hω]
      simp only [ofReal_norm]
    rw [lintegral_congr_ae hAE, lintegral_tsum (fun i => (hf i).aemeasurable.enorm)]
    have hi (i : ι) : (∫⁻ ω, ‖f i ω‖ₑ ∂P) = ENNReal.ofReal (∫ ω, ‖f i ω‖ ∂P) := by
      simpa only [ofReal_norm] using
        (ofReal_integral_eq_lintegral_ofReal (hf i).norm (Eventually.of_forall fun _ => norm_nonneg _)).symm
    simp_rw [hi]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => integral_nonneg fun _ => norm_nonneg _) hs]
    exact ENNReal.ofReal_lt_top
  rw [he]
  have hDom : ∀ᵐ ω ∂P, ‖∑' i, f i ω‖ ≤ ∑' i, ‖f i ω‖ :=
    (ou_ae_summable_norm hf hs).mono fun _ h => norm_tsum_le_tsum_norm h
  have hM : AEStronglyMeasurable (fun ω => ∑' i, f i ω) P :=
    AEStronglyMeasurable.tsum (fun i => (hf i).aestronglyMeasurable)
  exact ⟨hD.mono' hM hDom, integral_mono_ae (hD.mono' hM hDom).norm hD hDom⟩

/-- Summable weights and a uniform first moment give an integrable test. -/
public theorem ou_summable_test_integrable (a : ι → ℝ) (ha : Summable (fun i => |a i|))
    (X : ι → Ω → ℝ) (hX : ∀ i, Integrable (X i) P)
    (C : ℝ) (hB : ∀ i, (∫ ω, |X i ω| ∂P) ≤ C) :
    Integrable (fun ω => ∑' i, a i * X i ω) P := by
  refine (ou_integral_norm_tsum_le (fun i => (hX i).const_mul (a i)) ?_).1
  refine (ha.mul_right C).of_nonneg_of_le (fun i => integral_nonneg fun _ => norm_nonneg _) (fun i => ?_)
  simp only [norm_mul, Real.norm_eq_abs, integral_const_mul]
  exact mul_le_mul_of_nonneg_left (hB i) (abs_nonneg _)


/-- Sitewise `L¹` convergence with uniformly bounded first moments
passes to every summable weighted sum, with absolute convergence of the
tested sums almost surely. -/
public theorem ou_summable_test_L1_limit (a : ι → ℝ) (ha : Summable (fun i => |a i|))
    (X : ℕ → ι → Ω → ℝ) (Y : ι → Ω → ℝ)
    (hX : ∀ M i, Integrable (X M i) P) (hY : ∀ i, Integrable (Y i) P)
    (C : ℝ) (hXB : ∀ M i, (∫ ω, |X M i ω| ∂P) ≤ C)
    (hYB : ∀ i, (∫ ω, |Y i ω| ∂P) ≤ C)
    (hLim : ∀ i, Tendsto (fun M => ∫ ω, |X M i ω - Y i ω| ∂P) atTop (𝓝 0)) :
    Tendsto (fun M => ∫ ω, |(∑' i, a i * X M i ω) - ∑' i, a i * Y i ω| ∂P) atTop (𝓝 0) := by
  let f := fun M i ω => a i * X M i ω
  let h := fun i ω => a i * Y i ω
  have hF (M : ℕ) (i : ι) : Integrable (f M i) P := (hX M i).const_mul _
  have hH (i : ι) : Integrable (h i) P := (hY i).const_mul _
  have hAbs (M : ℕ) (i : ι) :
      ∫ ω, ‖f M i ω - h i ω‖ ∂P = |a i| * ∫ ω, |X M i ω - Y i ω| ∂P := by
    simp only [f, h, ← mul_sub, Real.norm_eq_abs, abs_mul, integral_const_mul]
  have hG (M : ℕ) (i : ι) : (∫ ω, |X M i ω - Y i ω| ∂P) ≤ C + C := by
    refine (integral_mono (hX M i |>.sub (hY i)).abs
      ((hX M i).abs.add (hY i).abs) (fun ω => abs_sub _ _)).trans ?_
    change (∫ ω, |X M i ω| + |Y i ω| ∂P) ≤ C + C
    rw [integral_add (hX M i).abs (hY i).abs]
    exact add_le_add (hXB M i) (hYB i)
  have hBound (M : ℕ) (i : ι) : (∫ ω, ‖f M i ω - h i ω‖ ∂P) ≤ |a i| * (C + C) := by
    rw [hAbs]
    exact mul_le_mul_of_nonneg_left (hG M i) (abs_nonneg _)
  have hFa (M : ℕ) : ∀ᵐ ω ∂P, Summable (fun i => ‖f M i ω‖) := by
    apply ou_ae_summable_norm (hF M)
    refine (ha.mul_right C).of_nonneg_of_le (fun i => integral_nonneg fun _ => norm_nonneg _) ?_
    intro i
    simp only [f, norm_mul, Real.norm_eq_abs, integral_const_mul]
    exact mul_le_mul_of_nonneg_left (hXB M i) (abs_nonneg _)
  have hHa : ∀ᵐ ω ∂P, Summable (fun i => ‖h i ω‖) := by
    apply ou_ae_summable_norm hH
    refine (ha.mul_right C).of_nonneg_of_le (fun i => integral_nonneg fun _ => norm_nonneg _) ?_
    intro i
    simp only [h, norm_mul, Real.norm_eq_abs, integral_const_mul]
    exact mul_le_mul_of_nonneg_left (hYB i) (abs_nonneg _)
  have hDom : Tendsto (fun M => ∑' i, ∫ ω, ‖f M i ω - h i ω‖ ∂P) atTop (𝓝 0) := by
    have hc (i : ι) : Tendsto (fun M => ∫ ω, ‖f M i ω - h i ω‖ ∂P) atTop (𝓝 0) := by
      simp only [hAbs]
      simpa only [mul_zero] using (hLim i).const_mul |a i|
    simpa only [tsum_zero] using tendsto_tsum_of_dominated_convergence (ha.mul_right (C + C)) hc
      (Eventually.of_forall fun M i => by
        rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
        exact hBound M i)
  refine squeeze_zero (fun M => integral_nonneg fun _ => abs_nonneg _) (fun M => ?_) hDom
  have hsub : (fun ω => |(∑' i, f M i ω) - ∑' i, h i ω|) =ᵐ[P]
      fun ω => ‖∑' i, (f M i ω - h i ω)‖ := by
    filter_upwards [hFa M, hHa] with ω h₁ h₂
    rw [h₁.of_norm.tsum_sub h₂.of_norm, Real.norm_eq_abs]
  rw [integral_congr_ae hsub]
  exact (ou_integral_norm_tsum_le (fun i => (hF M i).sub (hH i))
    ((ha.mul_right (C + C)).of_nonneg_of_le (fun _ => integral_nonneg fun _ => norm_nonneg _) (hBound M))).2

end Phi44.Proofs
