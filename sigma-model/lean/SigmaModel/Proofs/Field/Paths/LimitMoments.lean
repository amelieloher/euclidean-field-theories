module

public import SigmaModel.Statements.Field.LimitPaths
public import SigmaModel.Proofs.Field.Paths.NoiseMoments
public import SigmaModel.Proofs.Field.Paths.KernelMoments

/-! `FieldLimitMoments` (L8266, L8280–L8287), Gaussian moments uniform in the realisation. -/

public section

open MeasureTheory
open scoped ENNReal NNReal

namespace SigmaModel

theorem FieldLimitMoments.proof : FieldLimitMoments.Stmt := by
  intro n _ h hh T ρ hT hρ m hm
  let p : ℝ≥0 := 2 * m
  have hp : 1 ≤ p := by
    dsimp [p]
    have hm' : (1 : ℝ≥0) ≤ m := by exact_mod_cast hm
    calc
      1 ≤ 2 * (1 : ℝ≥0) := by norm_num
      _ ≤ _ := by gcongr
  obtain ⟨K, hK, hnoise⟩ := FieldPaths.projectedNoise_moments n p hp
  obtain ⟨D, hD, hvalue⟩ := FieldPaths.kernel_value_bound h hh hT.le hρ
  obtain ⟨_, _, hpast⟩ := FieldPast.proof h hh T ρ hT.le hρ
  refine ⟨K * (√2 + D), by positivity, ?_⟩
  intro Ω _ P _ E W hd f hf hfs t ht
  obtain ⟨ht0, _, hinc⟩ := hpast f hf hfs t ht
  have he : (p : ℝ≥0∞) = 2 * m := by simp [p]
  refine ⟨?_, ?_⟩
  · intro d hd0 hdT
    have ht1 := (hpast f hf hfs (t + d) ⟨add_nonneg ht.1 hd0, hdT⟩).1
    rw [← he]
    change eLpNorm (fun o => FieldPaths.projectedNoise E W (limitKernel h (t + d) f) o -
      FieldPaths.projectedNoise E W (limitKernel h t f) o) p P ≤ _
    rw [← eLpNorm_congr_ae (FieldPaths.projectedNoise_sub hd ht1 ht0)]
    refine (hnoise Ω P E W hd _ (ht1.sub ht0)).trans ?_
    refine (mul_le_mul' le_rfl (hinc d hd0 hdT)).trans ?_
    rw [← mul_assoc, ← ENNReal.ofReal_mul hK.le, Real.sqrt_mul (by norm_num : 0 ≤ (2 : ℝ))]
    refine mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl
    rw [← mul_assoc]
    gcongr
    linarith
  · intro s hs hs₁ h1 h2
    rw [← he]
    change eLpNorm (FieldPaths.projectedNoise E W (limitKernel h t f)) p P ≤ _
    refine (hnoise Ω P E W hd _ ht0).trans ?_
    refine (mul_le_mul' le_rfl (hvalue f hf hfs t ht s hs hs₁ h1 h2)).trans ?_
    rw [← ENNReal.ofReal_mul hK.le, ← mul_assoc]
    apply ENNReal.ofReal_le_ofReal
    have hlog : 0 ≤ Real.log s⁻¹ := Real.log_nonneg ((one_le_inv₀ hs).2 hs₁)
    gcongr
    linarith [Real.sqrt_nonneg (2 : ℝ)]

end SigmaModel
