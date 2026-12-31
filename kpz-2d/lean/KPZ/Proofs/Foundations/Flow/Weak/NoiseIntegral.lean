module

public import KPZ.Defs.Noise
import KPZ.Proofs.Foundations.Flow.Weak.TimeLimit
import KPZ.Proofs.Foundations.Noise.WhiteNoiseL2
import Mathlib.MeasureTheory.Function.AEEqOfIntegral
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Deterministic averages of Wiener integrals

The white-noise isometry commutes with Bochner integration. Test against the
indicators of finite-measure sets to pass from the Bochner integral in `L²`
to its scalar representative.
-/

open Filter MeasureTheory ProbabilityTheory InnerProductSpace Set
open scoped ENNReal InnerProductSpace

namespace KPZ.Foundations

/-- Identify the representative of an average of `L²) functions using Fubini. -/
public theorem flowWeak_integral_L2_rep
    {A X : Type*} [MeasurableSpace A] [MeasurableSpace X] {Q : Measure A} [SFinite Q]
    {μ : Measure X} [SigmaFinite μ] {k : A → Lp ℝ 2 μ} (hk : Integrable k Q)
    {f : A × X → ℝ} (hf : Integrable f (Q.prod μ))
    (hrep : ∀ᵐ a ∂Q, ⇑(k a) =ᵐ[μ] fun x => f (a, x)) :
    ⇑(∫ a, k a ∂Q) =ᵐ[μ] fun x => ∫ a, f (a, x) ∂Q := by
  apply ae_eq_of_forall_setIntegral_eq_of_sigmaFinite
  · intro s _ hs
    exact integrableOn_Lp_of_measure_ne_top _ (by norm_num) hs.ne
  · intro s _ _
    exact hf.integral_prod_right.integrableOn
  · intro s hs hul
    let L : Lp ℝ 2 μ →L[ℝ] ℝ := innerSL ℝ (indicatorConstLp 2 hs hul.ne (1 : ℝ))
    have hL (u : Lp ℝ 2 μ) : L u = ∫ x in s, u x ∂μ :=
      L2.inner_indicatorConstLp_one hs hul.ne u
    have hres : Integrable f (Q.prod (μ.restrict s)) := by
      rw [← Measure.restrict_univ (μ := Q), Measure.prod_restrict]
      exact hf.restrict
    calc
      _ = L (∫ a, k a ∂Q) := (hL _).symm
      _ = ∫ a, L (k a) ∂Q := (L.integral_comp_comm hk).symm
      _ = ∫ a, ∫ x in s, f (a, x) ∂μ ∂Q := by
        apply integral_congr_ae
        filter_upwards [hrep] with a ha
        rw [hL]
        exact integral_congr_ae (ae_mono Measure.restrict_le_self ha)
      _ = _ := integral_integral_swap hres

/-- The white-noise map on a deterministic integral agrees with the pathwise average of
its evaluations. The jointly measurable version suffices. -/
public theorem flowWeak_noise_integral
    {A Ω : Type*} [MeasurableSpace A] [MeasurableSpace Ω] {Q : Measure A} [SFinite Q]
    {P : Measure Ω} [IsProbabilityMeasure P] {l : ℝ≥0∞}
    {ξ : NoiseSpace l → Ω → ℝ} (hξ : IsWhiteNoise l ξ P)
    {k : A → NoiseSpace l} (hm : Measurable k) (hi : Integrable k Q) :
    ξ (∫ a, k a ∂Q) =ᵐ[P] fun ω => ∫ a, ξ (k a) ω ∂Q := by
  let L := Noise.whiteNoiseToL2 hξ
  let f (p : A × Ω) := ξ (k p.1) p.2
  have hf : Measurable f := hξ.measurable_uncurry.comp ((hm.comp measurable_fst).prodMk measurable_snd)
  have hnorm (a : A) : (∫ ω, ‖f (a, ω)‖ ∂P) ≤ ‖k a‖ := by
    have he := flowWeak_integral_abs_le_sqrt (Noise.memLp_eval hξ (k a))
    have hs : (∫ ω, ξ (k a) ω ^ 2 ∂P) = ‖k a‖ ^ 2 := by
      simpa only [pow_two, real_inner_self_eq_norm_mul_norm] using hξ.integral_mul (k a) (k a)
    rw [hs, Real.sqrt_sq (norm_nonneg _)] at he
    simpa only [f, Real.norm_eq_abs] using he
  have hfi : Integrable f (Q.prod P) := by
    refine (integrable_prod_iff hf.aestronglyMeasurable).2 ⟨?_, ?_⟩
    · exact Eventually.of_forall fun a => (Noise.memLp_eval hξ (k a)).integrable (by norm_num)
    · refine hi.norm.mono' (hf.norm.stronglyMeasurable.integral_prod_right'
        (ν := P)).aestronglyMeasurable (Eventually.of_forall fun a => ?_)
      rw [Real.norm_of_nonneg (integral_nonneg (fun _ => norm_nonneg _))]
      exact hnorm a
  have hrep := flowWeak_integral_L2_rep (L.toContinuousLinearMap.integrable_comp hi) hfi
    (Eventually.of_forall fun a => Noise.whiteNoiseToL2_ae_eval hξ (k a))
  have hcomm : (∫ a, L (k a) ∂Q) = L (∫ a, k a ∂Q) := L.integral_comp_comm _
  change ⇑(∫ a, L (k a) ∂Q) =ᵐ[P] _ at hrep
  rw [hcomm] at hrep
  exact (Noise.whiteNoiseToL2_ae_eval hξ _).symm.trans hrep

end KPZ.Foundations
