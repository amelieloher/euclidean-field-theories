module

public import Mathlib.MeasureTheory.Function.LpSpace.ContinuousFunctions
public import SigmaModel.Proofs.Spin.SameAncestor.TiltMoments

/-! # Centred quadratic observables and their derivatives (P2:L6416–6425). -/

public section

open MeasureTheory
open scoped ENNReal InnerProductSpace

namespace SigmaModel.BondDrift

noncomputable section

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- Centring in complex L² of a probability measure. -/
def centerL2 (μ : Measure Ω) [IsProbabilityMeasure μ] : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ :=
  1 - (innerSL ℂ (Lp.const 2 μ (1 : ℂ))).smulRight (Lp.const 2 μ (1 : ℂ))

theorem centerL2_ae (u : Lp ℂ 2 μ) :
    centerL2 μ u =ᵐ[μ] fun q => u q - ∫ η, u η ∂μ := by
  let o := Lp.const 2 μ (1 : ℂ)
  have he : ⟪o, u⟫_ℂ = ∫ η, u η ∂μ := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_const 2 μ (1 : ℂ)] with q hq
    change o q = 1 at hq
    rw [hq]
    simp [RCLike.inner_apply]
  change u - ⟪o, u⟫_ℂ • o =ᵐ[μ] _
  rw [he]
  filter_upwards [Lp.coeFn_sub u ((∫ η, u η ∂μ) • o),
    Lp.coeFn_smul (∫ η, u η ∂μ) o, Lp.coeFn_const 2 μ (1 : ℂ)] with q hq h₁ h₂
  rw [hq, Pi.sub_apply, h₁, Pi.smul_apply]
  change u q - (∫ η, u η ∂μ) * o q = _
  rw [show o q = 1 from h₂, mul_one]

variable [TopologicalSpace Ω] [CompactSpace Ω] [BorelSpace Ω]
  [SecondCountableTopology Ω]

/-- Centred continuous complex tests as L² classes. -/
def centerContinuous (μ : Measure Ω) [IsProbabilityMeasure μ] :
    C(Ω, ℂ) →L[ℂ] Lp ℂ 2 μ :=
  (centerL2 μ).comp (ContinuousMap.toLp 2 μ ℂ)

omit [SecondCountableTopology Ω] in
theorem centerContinuous_ae (F : C(Ω, ℂ)) :
    centerContinuous μ F =ᵐ[μ] fun q => F q - ∫ η, F η ∂μ := by
  let u := ContinuousMap.toLp 2 μ ℂ F
  have hu : u =ᵐ[μ] F := ContinuousMap.coeFn_toLp μ F
  have he := integral_congr_ae hu
  filter_upwards [centerL2_ae u, hu] with q hq h₁
  change centerL2 μ u q = _
  rw [hq, h₁, he]

/-- A centred L² class of an inner product is bounded by the two L⁴ moments. -/
theorem centered_inner_bound {Ω E : Type} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {v w : Ω → E} (hv : MemLp v 4 μ) (hw : MemLp w 4 μ)
    {M N : ℝ} (hM : 0 ≤ M) (hN : 0 ≤ N)
    (hvm : eLpNorm v 4 μ ≤ ENNReal.ofReal M)
    (hwm : eLpNorm w 4 μ ≤ ENNReal.ofReal N)
    (z : Lp ℂ 2 μ)
    (hz : z =ᵐ[μ] fun q => ((⟪v q, w q⟫_ℝ - ∫ η, ⟪v η, w η⟫_ℝ ∂μ : ℝ) : ℂ)) :
    ‖z‖ ≤ 2 * M * N := by
  obtain ⟨hm, hb⟩ := SpinSameAncestor.inner_memLp_four μ hv hw
  obtain ⟨hc, hcb⟩ := SpinSameAncestor.center_bound μ (by norm_num : (1 : ℝ≥0∞) ≤ 2) hm
  rw [Lp.norm_def, eLpNorm_congr_ae hz]
  have he : eLpNorm (fun q => ((⟪v q, w q⟫_ℝ - ∫ η, ⟪v η, w η⟫_ℝ ∂μ : ℝ) : ℂ)) 2 μ =
      eLpNorm (fun q => ⟪v q, w q⟫_ℝ - ∫ η, ⟪v η, w η⟫_ℝ ∂μ) 2 μ := by
    apply eLpNorm_congr_norm_ae
    · exact Complex.continuous_ofReal.comp_aestronglyMeasurable hc.aestronglyMeasurable
    · exact hc.aestronglyMeasurable
    · exact .of_forall fun q => Complex.norm_real _
  rw [he]
  have hh := hcb.trans (show 2 * eLpNorm (fun z => ⟪v z, w z⟫_ℝ) 2 μ ≤
      2 * (ENNReal.ofReal M * ENNReal.ofReal N) by
    gcongr
    exact hb.trans (mul_le_mul' hvm hwm))
  have hh' : (2 : ℝ≥0∞) * (ENNReal.ofReal M * ENNReal.ofReal N) =
      ENNReal.ofReal (2 * M * N) := by
    rw [← ENNReal.ofReal_mul hM, ← ENNReal.ofReal_ofNat (n := 2),
      ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
    ring_nf
  rw [hh'] at hh
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hh).trans_eq
    (ENNReal.toReal_ofReal (by positivity))

end

end SigmaModel.BondDrift
