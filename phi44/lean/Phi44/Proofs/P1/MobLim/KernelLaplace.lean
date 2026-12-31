module

public import Phi44.Statements.S1314.Kernel
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Fourier series of the Laplace-transformed kernel

The summability bound in Lemma 13.3 permits integrating the Fourier series in
(e.AR) term by term, as used in Theorem E at paper lines 5036–5039.
-/

open Filter MeasureTheory Set

namespace Phi44.Proofs.MobLim

private theorem norm_phase (p : Fin 4 → ℝ) (x : Site) :
    ‖Complex.exp (-(Complex.I * (momentumDot p x : ℂ)))‖ = 1 := by
  rw [Complex.norm_exp]
  simp [Complex.mul_re]

private theorem weighted_kernel_summable {s : ℝ} (hs : 0 < s) {K : ℝ → Site → ℝ}
    (hm : ∀ x : Site, AEStronglyMeasurable (fun t => K t x) (volume.restrict (Ioi 0)))
    (hK : ∀ t > 0, (∀ x, 0 ≤ K t x) ∧ Summable (K t) ∧ ∑' x, K t x ≤ 1) :
    (∀ x : Site, IntegrableOn (fun t => Real.exp (-s * t) * K t x) (Ioi 0)) ∧
      Summable (fun x : Site => ∫ t in Ioi (0 : ℝ), Real.exp (-s * t) * K t x) := by
  let w (t : ℝ) := Real.exp (-s * t)
  have hw : IntegrableOn w (Ioi 0) := integrableOn_exp_mul_Ioi (neg_neg_of_pos hs) 0
  have hw_nonneg (t : ℝ) : 0 ≤ w t := (Real.exp_pos _).le
  have hae := ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := (0 : ℝ)))
  have hint (x : Site) : IntegrableOn (fun t => w t * K t x) (Ioi 0) := by
    refine hw.mono' (hw.1.mul (hm x)) ?_
    filter_upwards [hae] with t ht
    obtain ⟨hn, hs, hu⟩ := hK t ht
    rw [norm_mul, Real.norm_of_nonneg (hw_nonneg t), Real.norm_of_nonneg (hn x)]
    exact mul_le_of_le_one_right (hw_nonneg t)
      ((hs.le_tsum x fun y _ => hn y).trans hu)
  refine ⟨hint, summable_of_sum_le (c := ∫ t in Ioi (0 : ℝ), w t) (fun x => ?_) (fun S => ?_)⟩
  · apply integral_nonneg_of_ae
    filter_upwards [hae] with t ht
    exact mul_nonneg (hw_nonneg t) ((hK t ht).1 x)
  · rw [← integral_finsetSum S (fun x _ => hint x)]
    apply integral_mono_ae (integrable_finsetSum _ fun x _ => hint x) hw
    filter_upwards [hae] with t ht
    obtain ⟨hn, hs, hu⟩ := hK t ht
    simp only [← Finset.mul_sum]
    exact mul_le_of_le_one_right (hw_nonneg t) ((hs.sum_le_tsum S (fun x _ => hn x)).trans hu)

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {φ : ℝ → Ω → Field}

private theorem kernel_aestronglyMeasurable
    (hd : ∀ (t : ℝ), 0 ≤ t → ∀ x : Site,
      HasDerivWithinAt (fun r => dynCorrelation φ P r x) (-dynKernel φ P t x) (Ici 0) t)
    (x : Site) :
    AEStronglyMeasurable (fun t => dynKernel φ P t x) (volume.restrict (Ioi 0)) := by
  refine (measurable_deriv (fun t => dynCorrelation φ P t x)).neg.aestronglyMeasurable.congr ?_
  filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := (0 : ℝ)))] with t ht
  change -deriv (fun r => dynCorrelation φ P r x) t = _
  rw [((hd t (show 0 < t from ht).le x).hasDerivAt (Ici_mem_nhds ht)).deriv, neg_neg]

/-- At every momentum, the inverse symbol is the absolutely convergent Fourier
series of the Laplace integrals of the individual kernel coefficients. -/
public theorem dynSymbolInv_eq_tsum_laplaceKernel {R : ℝ} (hR : 0 < R)
    (hd : ∀ (t : ℝ), 0 ≤ t → ∀ x : Site,
      HasDerivWithinAt (fun r => dynCorrelation φ P r x) (-dynKernel φ P t x) (Ici 0) t)
    (hk : ∀ t > 0, (∀ x, 0 ≤ dynKernel φ P t x) ∧ Summable (dynKernel φ P t) ∧
      ∑' x, dynKernel φ P t x ≤ 1) (p : Fin 4 → ℝ) :
    let k (x : Site) := ∫ t in Ioi (0 : ℝ), Real.exp (-t / R ^ 2) * dynKernel φ P t x
    (∀ x : Site, IntegrableOn (fun t => Real.exp (-t / R ^ 2) * dynKernel φ P t x) (Ioi 0)) ∧
      Summable k ∧ dynSymbolInv φ P R p =
        ∑' x, Complex.exp (-(Complex.I * (momentumDot p x : ℂ))) * (k x : ℂ) := by
  intro k
  let s := (R ^ 2)⁻¹
  have hs : 0 < s := inv_pos.mpr (sq_pos_of_pos hR)
  have hscale (t : ℝ) : -s * t = -t / R ^ 2 := by
    dsimp only [s]
    rw [div_eq_mul_inv]
    ring
  let w (t : ℝ) := Real.exp (-t / R ^ 2)
  obtain ⟨hint, hsum⟩ := weighted_kernel_summable hs (kernel_aestronglyMeasurable hd) hk
  simp only [hscale] at hint hsum
  refine ⟨hint, hsum, ?_⟩
  let wave (x : Site) := Complex.exp (-(Complex.I * (momentumDot p x : ℂ)))
  let F (x : Site) (t : ℝ) := wave x * ((w t * dynKernel φ P t x : ℝ) : ℂ)
  have hF (x : Site) : IntegrableOn (F x) (Ioi 0) :=
    (Integrable.iff_ofReal.mp (hint x)).const_mul _
  have he (x : Site) : ∫ t in Ioi (0 : ℝ), ‖F x t‖ = k x := by
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := (0 : ℝ)))] with t ht
    change ‖wave x * ((w t * dynKernel φ P t x : ℝ) : ℂ)‖ = _
    rw [norm_mul, norm_phase, one_mul, Complex.norm_real, Real.norm_of_nonneg]
    exact mul_nonneg (Real.exp_pos _).le ((hk t ht).1 x)
  have hnorm : Summable (fun x => ∫ t in Ioi (0 : ℝ), ‖F x t‖) := by
    simpa only [he] using hsum
  have hterm (x : Site) :
      ∫ t in Ioi (0 : ℝ), F x t = wave x * (k x : ℂ) := by
    change (∫ t in Ioi (0 : ℝ), wave x * ((w t * dynKernel φ P t x : ℝ) : ℂ)) = _
    rw [integral_const_mul]
    exact congrArg (wave x * ·) (Complex.ofRealCLM.integral_comp_comm (hint x))
  change dynSymbolInv φ P R p = ∑' x, wave x * (k x : ℂ)
  simp_rw [← hterm]
  rw [integral_tsum_of_summable_integral_norm hF hnorm, dynSymbolInv, ← integral_neg]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := (0 : ℝ)))] with t ht
  change -((w t : ℂ) * ∑' x, wave x *
    derivWithin (fun r => (dynCorrelation φ P r x : ℂ)) (Ici 0) t) = ∑' x, F x t
  rw [← tsum_mul_left, ← tsum_neg]
  congr 1
  funext x
  have hh := ((hd t (show 0 < t from ht).le x).ofReal_comp).derivWithin
    (uniqueDiffWithinAt_of_mem_nhds (Ici_mem_nhds ht))
  rw [hh]
  simp only [F, Complex.ofReal_mul, Complex.ofReal_neg]
  ring

end Phi44.Proofs.MobLim
