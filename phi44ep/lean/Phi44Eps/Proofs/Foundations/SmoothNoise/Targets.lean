module

public import Phi44Eps.Statements.Foundations.FndA.Stochastic
import Phi44Eps.Proofs.Foundations.SmoothNoise.Isonormal
import Phi44Eps.Proofs.Foundations.SmoothNoise.Jets
import Phi44Eps.Proofs.Foundations.SmoothNoise.Maxima
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic

/-!
# The isonormal process and smooth Gaussian noise

The three targets: `IsonormalProcess`, `SmoothNoiseVersion`, and `SmoothNoise`, which follows from the first two with the
kernels `κ_∅(r,z) ∈ L²(du ν(dp); ℂ)`.
-/

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal InnerProductSpace

namespace Phi44Eps.Proofs

open _root_.Phi44Eps.Proofs.SmoothNoise

/-- **The isonormal Gaussian process.** -/
public theorem isonormalProcess : Phi44Eps.IsonormalProcess.Stmt := by
  intro H _ _ _ _
  obtain ⟨Ω, _, P, U, hP, hG, h0, hcov⟩ := exists_isonormal H
  refine ⟨Ω, _, P, fun h ω => U h ω, hP, fun h => (Lp.stronglyMeasurable (U h)).measurable, hG, h0, hcov, ?_⟩
  intro a b h h'
  have e : U (a • h + b • h') = a • U h + b • U h' := by rw [map_add, map_smul, map_smul]
  change (U (a • h + b • h') : Ω → ℝ) =ᵐ[P] _
  rw [e]
  filter_upwards [Lp.coeFn_add (a • U h) (b • U h'), Lp.coeFn_smul a (U h), Lp.coeFn_smul b (U h')] with ω h1 h2 h3
  rw [h1, Pi.add_apply, h2, h3]
  rfl

private theorem pow_le_one_add_pow {x : ℝ≥0∞} {m n : ℕ} (h : m ≤ n) : x ^ m ≤ 1 + x ^ n := by
  rcases le_total x 1 with hx | hx
  · exact (pow_le_one₀ zero_le hx).trans le_self_add
  · exact (pow_le_pow_right₀ hx h).trans le_add_self

/-- **A smooth version of a given Gaussian process.** -/
public theorem smoothNoiseVersion : Phi44Eps.SmoothNoiseVersion.Stmt := by
  classical
  intro K L
  choose J hJ word T hT using exists_jet_formula
  choose C₀ hC₀ hmax using fun n p : ℕ => exists_maximum_moment K L n (p + 5) (by omega)
  let c (k : ℕ) : ℝ≥0∞ := ∑ j, ‖T k j‖ₑ
  have hc (k : ℕ) : c k ≠ ⊤ := ENNReal.sum_ne_top.2 fun j _ => enorm_ne_top
  let C (k p : ℕ) : ℝ≥0∞ := 1 + c k ^ (4 * (p + 5)) * ∑ j, C₀ (word k j).length p
  have hC (k p : ℕ) : C k p ≠ ⊤ :=
    ENNReal.add_ne_top.2 ⟨ENNReal.one_ne_top, ENNReal.mul_ne_top (ENNReal.pow_ne_top (hc k))
      (ENNReal.sum_ne_top.2 fun j _ => hC₀ _ _)⟩
  refine ⟨fun k p => (C k p).toReal, ?_⟩
  intro a b hab hL ν _ w hwm hw0 hwK Ω _ P _ M₀ hG h0 hcov
  obtain ⟨G, hGf, hG0⟩ := exists_noiseField (⟨hwm, hw0, hwK⟩ : IsDensity K a b ν w) hab hL hG h0 hcov
  have hz (r : ℝ) : Continuous fun z : Space => glue r z := continuous_glue.comp (continuous_const.prodMk continuous_id)
  have hjet (k : ℕ) (ω : Ω) (r : ℝ) (hr : r ∈ Icc a b) :
      ContDiff ℝ k (fun z => G [] (glue r z) ω) ∧ ∀ z, iteratedFDeriv ℝ k (fun z => G [] (glue r z) ω) z =
        ∑ j, G (word k j) (glue r z) ω • T k j := by
    simpa only [List.append_nil] using hT k (fun α z => G α (glue r z) ω)
      (fun α => (hGf.continuous α ω).comp (hz r)) (fun α i z h => hGf.increment ω r hr α i z h) []
  refine ⟨fun ω r z => G [] (glue r z) ω, fun r z => hGf.measurable _ _, hG0, fun ω r hr k => (hjet k ω r hr).1, ?_, ?_, ?_⟩
  · intro ω k
    refine ContinuousOn.congr (f := fun i : ℝ × Space => ∑ j, G (word k j) (glue i.1 i.2) ω • T k j) ?_
      fun i hi => (hjet k ω i.1 hi.1).2 i.2
    exact (continuous_finsetSum _ fun j _ =>
      ((hGf.continuous _ ω).comp continuous_glue).smul continuous_const).continuousOn
  · intro k p z₀
    rw [ENNReal.ofReal_toReal (hC k p)]
    choose B hBm hB hBG using fun j => hmax (word k j).length p Ω P a b G hL hGf (word k j) rfl z₀
    let l := 4 * (p + 5)
    have hl : l ≠ 0 := by omega
    have hpoint (ω : Ω) : (⨆ r ∈ Icc a b, ⨆ z ∈ Metric.closedBall z₀ 1,
        ENNReal.ofReal ‖iteratedFDeriv ℝ k (fun z => G [] (glue r z) ω) z‖) ^ p ≤ 1 + c k ^ l * ∑ j, B j ω := by
      refine (pow_le_one_add_pow (show p ≤ l by omega)).trans ?_
      gcongr
      have hsup : (⨆ r ∈ Icc a b, ⨆ z ∈ Metric.closedBall z₀ 1,
          ENNReal.ofReal ‖iteratedFDeriv ℝ k (fun z => G [] (glue r z) ω) z‖) ≤ c k * (∑ j, B j ω) ^ ((l : ℝ))⁻¹ := by
        refine iSup₂_le fun r hr => iSup₂_le fun z hz => ?_
        rw [(hjet k ω r hr).2 z, ofReal_norm, Finset.sum_mul]
        refine (enorm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
        rw [enorm_smul, mul_comm]
        gcongr
        rw [← ENNReal.pow_le_pow_left_iff hl, ENNReal.rpow_inv_natCast_pow hl]
        exact (hBG j ω r hr z hz).trans (Finset.single_le_sum (f := fun j => B j ω) (fun _ _ => zero_le) (Finset.mem_univ j))
      refine (pow_le_pow_left₀ zero_le hsup l).trans_eq ?_
      rw [mul_pow, ENNReal.rpow_inv_natCast_pow hl]
    refine (lintegral_mono hpoint).trans ?_
    have hsm : Measurable fun ω => ∑ j, B j ω := Finset.measurable_fun_sum _ fun j _ => hBm j
    rw [lintegral_add_left measurable_const, lintegral_const_mul _ hsm, lintegral_const, measure_univ, one_mul,
      lintegral_finsetSum _ fun j _ => hBm j]
    dsimp only [C]
    gcongr with j _
    exact hB j
  · have hgrow := ae_all_iff.2 fun α => ae_linear_growth hL hGf α
    filter_upwards [hgrow] with ω hω k
    choose d hd0 hd using hω
    refine ⟨∑ j, d (word k j) * ‖T k j‖, fun r hr z => ?_⟩
    rw [(hjet k ω r hr).2 z, Finset.sum_mul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    rw [norm_smul, Real.norm_eq_abs, mul_right_comm]
    gcongr
    exact hd _ r hr z

/-- **Smooth Gaussian noise.** -/
public theorem smoothNoise : Phi44Eps.SmoothNoise.Stmt := by
  intro K L
  obtain ⟨C, hC⟩ := smoothNoiseVersion K L
  refine ⟨C, fun a b hab hL ν _ w hwm hw0 hwK => ?_⟩
  have hw : IsDensity K a b ν w := ⟨hwm, hw0, hwK⟩
  obtain ⟨Ω, _, P, U, hP, hG, h0, hcov⟩ := exists_isonormal (Lp ℂ 2 (slab a b ν))
  have hG' : IsGaussianProcess (fun (i : Icc a b × Space) ω => U (kernel hw [] i.1 i.2) ω) P :=
    hG.comp_right fun i : Icc a b × Space => kernel hw [] i.1 i.2
  have hcov' (i j : ℝ × Space) (hi : i.1 ∈ Icc a b) (hj : j.1 ∈ Icc a b) :
      ∫ ω, U (kernel hw [] i.1 i.2) ω * U (kernel hw [] j.1 j.2) ω ∂P = spectralNoiseCov ν w b i j :=
    (hcov _ _).trans (inner_kernel hw hi hj i.2 j.2)
  obtain ⟨M, hM, hae, hsmooth, hcont, hmom, hgrow⟩ := hC a b hab hL ν w hwm hw0 hwK Ω P
    (fun ω r z => U (kernel hw [] r z) ω) hG' (fun r _ z => h0 _) hcov'
  refine ⟨Ω, _, P, M, hP, hM, hG'.congr fun i => ?_, fun r hr z => ?_, fun i j hi hj => ?_, hsmooth, hcont, hmom, hgrow⟩
  · filter_upwards [hae i.1 i.1.2 i.2] with ω h using h.symm
  · exact (integral_congr_ae (hae r hr z)).trans (h0 _)
  · refine Eq.trans (integral_congr_ae ?_) (hcov' i j hi hj)
    filter_upwards [hae i.1 hi i.2, hae j.1 hj j.2] with ω h1 h2
    rw [h1, h2]

end Phi44Eps.Proofs
