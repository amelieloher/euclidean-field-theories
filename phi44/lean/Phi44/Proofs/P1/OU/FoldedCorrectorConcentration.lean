module

public import Phi44.Proofs.P1.OU.FoldedBracketLimit
public import Phi44.Proofs.P1.OU.CorrectorFullLimit
public import Phi44.Proofs.P1.OU.SampledTorus
import Phi44.Proofs.P1.OU.BracketReplacement
import Phi44.Proofs.P1.OU.BracketTail
import Phi44.Proofs.P1.DynExist.Moments
import Phi44.Proofs.S1314.Analytic.TorusForm

/-!
# Concentration with the actual periodized sampling weights

The folded spatial test in line 4971 is squared after periodization.
At fixed observation scale the folding discrepancy vanishes in the
volume limit, so the concentration of Θ_R passes to that test.
-/

open Filter MeasureTheory ProbabilityTheory Topology
open scoped ENNReal

namespace Phi44.Proofs

private theorem ou_corrector_shift_integrable {L : ℕ} [NeZero L] (mass g : ℝ)
    (v : TorusField L → ℂ) (hv : MemLp v 2 (torusGibbs L mass g)) (y : TorusSite L) :
    Integrable (fun φ => ‖torusShift L y v φ‖ ^ 2) (torusGibbs L mass g) := by
  let f := torusShift L y v
  have hp : MemLp f 2 (torusGibbs L mass g) :=
    hv.comp_measurePreserving (measurePreserving_torusGibbs_shift mass g y)
  change Integrable (fun φ => ‖f φ‖ ^ 2) _
  simp only [pow_two]
  change Integrable ((fun φ => ‖f φ‖) * fun φ => ‖f φ‖) _
  exact hp.norm.integrable_mul hp.norm

private theorem ou_corrector_shift_mean {L : ℕ} [NeZero L] (mass g : ℝ)
    (v : TorusField L → ℂ) (hv : MemLp v 2 (torusGibbs L mass g)) (y : TorusSite L)
    (hV : lpNorm v 2 (torusGibbs L mass g) ≤ 1) :
    (∫ φ, |‖torusShift L y v φ‖ ^ 2| ∂torusGibbs L mass g) ≤ 1 := by
  let f := torusShift L y v
  have hp : MemLp f 2 (torusGibbs L mass g) :=
    hv.comp_measurePreserving (measurePreserving_torusGibbs_shift mass g y)
  have he : lpNorm f 2 (torusGibbs L mass g) = lpNorm v 2 (torusGibbs L mass g) := by
    rw [← toReal_eLpNorm, ← toReal_eLpNorm]
    exact congrArg ENNReal.toReal (eLpNorm_comp_measurePreserving hv.aestronglyMeasurable
      (measurePreserving_torusGibbs_shift mass g y))
  have hh := lpNorm_eq_integral_norm_rpow_toReal (by norm_num : (2 : ℝ≥0∞) ≠ 0)
    ENNReal.ofNat_ne_top hp.aestronglyMeasurable
  simp only [ENNReal.toReal_ofNat, Real.rpow_two, ← one_div (2 : ℝ), ← Real.sqrt_eq_rpow] at hh
  have hB := pow_le_pow_left₀ (Real.sqrt_nonneg _) (hh ▸ he ▸ hV) 2
  rw [Real.sq_sqrt (integral_nonneg (fun _ => sq_nonneg _)), one_pow] at hB
  simp_rw [abs_of_nonneg (sq_nonneg ‖torusShift L y v _‖)]
  exact hB

/-- At fixed corrector radius, the corrector energy weighted by squared
periodized samples concentrates in the volume-then-scale limit. -/
public theorem ou_folded_corrector_concentration {D : TunedSetup} {g : ℝ} (hg : 0 < g)
    (T : TunedFlow D g) (hSize : Tendsto D.side atTop atTop)
    (hLocal : ConvergesLocallyWithMoments (fun M => torusLaw (D.side M) (T.gibbs M)) (criticalLaw g))
    [IsProbabilityMeasure (criticalLaw g)]
    (hShift : IsTranslationInvariant (criticalLaw g)) (hMix : IsMixing (criticalLaw g))
    (v : ∀ M, TorusField (D.side M) → ℂ)
    (hv : ∀ M, MemLp (v M) 2 (T.gibbs M))
    (hV : ∀ᶠ M in atTop, lpNorm (v M) 2 (T.gibbs M) ≤ 1)
    (hApprox : ∀ δ > (0 : ℝ), ∃ (ρ : ℕ) (f : (box ρ → ℝ) → ℝ), Continuous f ∧
      (∃ B : ℝ, ∀ z, |f z| ≤ B) ∧ ∀ᶠ M in atTop,
        lpNorm (fun ψ => v M ψ - (f (fun x => ψ (toTorusSite (D.side M) x.1)) : ℂ)) 2 (T.gibbs M) ≤ δ)
    (h : SchwartzTestFn) {ε : ℝ} (hε : 0 < ε) :
    let a := fun R (x : Site) => ((R⁻¹ ^ 2 * h (R⁻¹ • WithLp.toLp 2 (fun k => (x k : ℝ))) : ℝ) : ℂ)
    let Θ := fun (R : ℝ) M φ => ∑ y,
      ‖ouFold (toTorusSite (D.side M)) (a R) y‖ ^ 2 * ‖torusShift (D.side M) y (v M) φ‖ ^ 2
    ∀ᶠ R in atTop, ∀ᶠ M in atTop,
      (∫ φ, |Θ R M φ - ∫ ψ, Θ R M ψ ∂T.gibbs M| ∂T.gibbs M) < ε := by
  intro a Θ
  let μ := T.gibbs
  let F := fun M y φ => ‖torusShift (D.side M) y (v M) φ‖ ^ 2
  have hF (M : ℕ) (y : TorusSite (D.side M)) : Integrable (F M y) (μ M) :=
    ou_corrector_shift_integrable (T.lam M) g (v M) (hv M) y
  have hOne : ∀ᶠ M in atTop, ∀ y, (∫ ω, |F M y ω| ∂μ M) ≤ 1 :=
    hV.mono fun M hM y => ou_corrector_shift_mean (T.lam M) g (v M) (hv M) y hM
  have hFull := ou_corrector_centered_two_limits hg T v hv hV h
    (fun p hp e he => ou_corrector_box_centered_two_limits hg T hLocal hShift hMix v hv hV hApprox h hp he)
    (ε / 2) (half_pos hε)
  obtain ⟨_, _, hW⟩ := ou_sampled_bracket_weight_tail h
  filter_upwards [hFull, eventually_ge_atTop (1 : ℝ)] with R hRsmall hR
  have hRpos : 0 < R := zero_lt_one.trans_le hR
  have hA (z : Site) : a R z = (R : ℂ) * (ouSampleWeight h R z : ℂ) := by
    dsimp only [a, ouSampleWeight]
    norm_cast
    field_simp [hRpos.ne']
  have ha : Summable (fun z => ‖a R z‖) := by
    simp_rw [hA, norm_mul, Complex.norm_real, Real.norm_of_nonneg hRpos.le, Real.norm_eq_abs]
    exact (ou_sample_weight_summable h hRpos).mul_left R
  let Ξ := fun M φ => ∑' x : Site, ‖a R x‖ ^ 2 * F M (toTorusSite (D.side M) x) φ
  have hSq (x : Site) : ‖a R x‖ ^ 2 =
      (R⁻¹) ^ 4 * (h (R⁻¹ • WithLp.toLp 2 (fun k : Fin 4 => (x k : ℝ)))) ^ 2 := by
    simp only [a, Complex.norm_real, Real.norm_eq_abs, sq_abs, mul_pow, ← pow_mul]
  have hΞ (M : ℕ) : Integrable (Ξ M) (μ M) := by
    have hSqSum : Summable (fun x => |‖a R x‖ ^ 2|) := by
      refine (hW R hR).1.congr fun x => ?_
      rw [abs_of_nonneg (sq_nonneg _), hSq]
    have he (φ : TorusField (D.side M)) := ou_fold_test_real (toTorusSite (D.side M))
      (fun x => ‖a R x‖ ^ 2) hSqSum (fun y => F M y φ)
    exact (integrable_finsetSum _ (fun y _ => (hF M y).const_mul _)).congr (Eventually.of_forall he)
  have hFold := ou_torus_folded_bracket_L1_limit D.side hSize μ (a R) ha F hF hOne
    (ε / 4) (div_pos hε (by norm_num))
  filter_upwards [hRsmall, hFold] with M hM hErr
  let _ : IsProbabilityMeasure (μ M) := DynExist.isProbabilityMeasure_torusGibbs _ _ _ hg
  have hΘ : Integrable (Θ R M) (μ M) :=
    integrable_finsetSum _ (fun y _ => (hF M y).const_mul _)
  have hΞsmall : (∫ φ, |Ξ M φ - ∫ ψ, Ξ M ψ ∂μ M| ∂μ M) < ε / 2 := by
    simpa only [Ξ, F, hSq] using hM
  have hΔ : (∫ φ, |Θ R M φ - Ξ M φ| ∂μ M) < ε / 4 := hErr
  exact (ou_centered_L1_le hΘ (hΞ M)).trans_lt (by linarith only [hΞsmall, hΔ])

end Phi44.Proofs
