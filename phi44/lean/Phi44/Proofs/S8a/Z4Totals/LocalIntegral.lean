module

public import Phi44.Defs.S8a.Symbols
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Parameter differentiation of a compact-box integral

A common compact neighborhood of the contour supplies a bound for the
parameter derivative. The contour may be real or shifted.
-/

open Filter MeasureTheory
open scoped Topology ContDiff

namespace Phi44.Proofs.Z4Totals

public theorem compact_parameter_integral {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : ℝ × E → ℂ} {U : Set (ℝ × E)} (hU : IsOpen U) (hF : ContDiffOn ℝ 1 F U)
    {Q : Set E} (hQ : IsCompact Q) {l r : ℝ} (hbox : Set.Icc l r ×ˢ Q ⊆ U) :
    ∃ B > (0 : ℝ), ∀ (γ : (Fin 4 → ℝ) → E) (w : (Fin 4 → ℝ) → ℂ)
      (a : ℝ), a ∈ Set.Ioo l r →
      ContinuousOn γ momentumBox → Set.MapsTo γ momentumBox Q →
      ContinuousOn w momentumBox → ∀ M : ℝ, (∀ q ∈ momentumBox, ‖w q‖ ≤ M) →
      let D := ∫ q in momentumBox, w q * fderiv ℝ F (a, γ q) (1, 0)
      IntegrableOn (fun q => w q * fderiv ℝ F (a, γ q) (1, 0)) momentumBox ∧
        HasDerivAt (fun v => ∫ q in momentumBox, w q * F (v, γ q)) D a ∧ ‖D‖ ≤ B * M := by
  let d (p : ℝ × E) := fderiv ℝ F p (1, 0)
  have hc : ContinuousOn d U :=
    (hF.continuousOn_fderiv_of_isOpen hU (by decide)).clm_apply continuousOn_const
  obtain ⟨B, hB⟩ := (isCompact_Icc.prod hQ).exists_bound_of_continuousOn (hc.mono hbox)
  let μ := (volume : Measure (Fin 4 → ℝ)).restrict momentumBox
  have hboxC : IsCompact momentumBox := isCompact_univ_pi fun _ => isCompact_Icc
  have hmeas : MeasurableSet momentumBox := hboxC.measurableSet
  let : IsFiniteMeasure μ := ⟨(Measure.restrict_apply_univ _).trans_lt hboxC.measure_lt_top⟩
  let L := (max B 0 + 1) * (volume.real momentumBox + 1)
  have hB₀ : 0 ≤ max B 0 + 1 := by positivity
  have hvol : 0 ≤ volume.real momentumBox := ENNReal.toReal_nonneg
  refine ⟨L, by dsimp [L]; positivity, fun γ w a ha hγ hγQ hw M hM => ?_⟩
  have hM₀ : 0 ≤ M := (norm_nonneg _).trans (hM 0 (fun _ _ => ⟨neg_nonpos.mpr Real.pi_pos.le, Real.pi_pos.le⟩))
  have hγv (v : ℝ) (hv : v ∈ Set.Icc l r) : Set.MapsTo (fun q => (v, γ q)) momentumBox U :=
    fun q hq => hbox ⟨hv, hγQ hq⟩
  have hcont (v : ℝ) (hv : v ∈ Set.Icc l r) :
      ContinuousOn (fun q => w q * F (v, γ q)) momentumBox :=
    hw.mul (hF.continuousOn.comp (continuousOn_const.prodMk hγ) (hγv v hv))
  have hdcont : ContinuousOn (fun q => w q * d (a, γ q)) momentumBox :=
    hw.mul (hc.comp (continuousOn_const.prodMk hγ) (hγv a ⟨ha.1.le, ha.2.le⟩))
  have hdiff : ∀ᵐ q ∂μ, ∀ v ∈ Set.Icc l r,
      HasDerivAt (fun u => w q * F (u, γ q)) (w q * d (v, γ q)) v := by
    filter_upwards [self_mem_ae_restrict hmeas] with q hq v hv
    have H := (hF.contDiffAt (hU.mem_nhds (hγv v hv hq))).differentiableAt (by decide)
    have hline : HasDerivAt (fun u : ℝ => (u, γ q)) ((1 : ℝ), (0 : E)) v :=
      (hasDerivAt_id v).prodMk (hasDerivAt_const _ _)
    exact (H.hasFDerivAt.comp_hasDerivAt v hline).const_mul (w q)
  have hbound : ∀ᵐ q ∂μ, ∀ v ∈ Set.Icc l r, ‖w q * d (v, γ q)‖ ≤ (max B 0 + 1) * M := by
    filter_upwards [self_mem_ae_restrict hmeas] with q hq v hv
    rw [norm_mul, mul_comm]
    exact mul_le_mul ((hB (v, γ q) ⟨hv, hγQ hq⟩).trans (by linarith [le_max_left B 0]))
      (hM q hq) (norm_nonneg _) hB₀
  have hnh : Set.Icc l r ∈ 𝓝 a := Icc_mem_nhds ha.1 ha.2
  obtain ⟨hInt, H⟩ := hasDerivAt_integral_of_dominated_loc_of_deriv_le hnh
    (Filter.Eventually.mono hnh fun v hv => ((hcont v hv).integrableOn_compact hboxC).aestronglyMeasurable)
    ((hcont a ⟨ha.1.le, ha.2.le⟩).integrableOn_compact hboxC)
    (hdcont.integrableOn_compact hboxC).aestronglyMeasurable hbound (integrable_const _) hdiff
  refine ⟨hInt, H, ?_⟩
  have hle := norm_integral_le_of_norm_le (integrable_const ((max B 0 + 1) * M))
    (hbound.mono fun q h => h a ⟨ha.1.le, ha.2.le⟩)
  simp only [integral_const, smul_eq_mul, measureReal_def, μ, Measure.restrict_apply_univ] at hle
  rw [← measureReal_def] at hle
  exact hle.trans (by dsimp [L]; nlinarith only [mul_nonneg hB₀ hM₀])

end Phi44.Proofs.Z4Totals
