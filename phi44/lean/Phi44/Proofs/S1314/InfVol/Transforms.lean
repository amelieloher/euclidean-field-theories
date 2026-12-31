module

public import Phi44.Proofs.S1314.InfVol.Laplace
public import Phi44.Proofs.S1314.InfVol.Spatial
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Analysis.Normed.Group.Tannery

/-!
# The dynamical symbols as reciprocal Laplace transforms

This identifies the transforms of the spatial sums and their radius
derivatives in Lemma 13.7, Step 1.
-/

@[expose] public noncomputable section

open MeasureTheory Filter Set
open scoped ENNReal Topology

namespace Phi44.Proofs.InfVol

variable {Ω : Type} [MeasurableSpace Ω]

/-- The infinite-volume spatial sum in the Laplace representation. -/
def latticeTime (φ : ℝ → Ω → Field) (P : Measure Ω) (p : Fin 4 → ℝ) (t : ℝ) : ℂ :=
  latticeFourier (dynKernel φ P t) p

/-- The torus spatial sum in the Laplace representation. -/
def torusTime {L : ℕ} [NeZero L] (φ : ℝ → Ω → TorusField L) (P : Measure Ω)
    (j : TorusSite L) (t : ℝ) : ℂ :=
  torusFourier (torusDynKernel φ P t) j

private theorem ae_time_positive : ∀ᵐ t ∂timeMeasure, 0 < t :=
  ae_restrict_mem measurableSet_Ioi

theorem aestronglyMeasurable_latticeTime (φ : ℝ → Ω → Field) (P : Measure Ω)
    (p : Fin 4 → ℝ) : AEStronglyMeasurable (latticeTime φ P p) timeMeasure := by
  let f (t : ℝ) := ∑' x : Site, phase p x * (↑(-deriv (fun s => dynCorrelation φ P s x) t) : ℂ)
  have hm : Measurable f := Measurable.tsum fun x => measurable_const.mul
    (Complex.continuous_ofReal.measurable.comp ((measurable_deriv _).neg))
  apply hm.aestronglyMeasurable.congr
  exact ae_time_positive.mono fun t ht => by simp only [f, latticeTime, latticeFourier, dynKernel_eq_neg_deriv φ P ht]

theorem aestronglyMeasurable_torusTime {L : ℕ} [NeZero L]
    (φ : ℝ → Ω → TorusField L) (P : Measure Ω) (j : TorusSite L) :
    AEStronglyMeasurable (torusTime φ P j) timeMeasure := by
  let f (t : ℝ) := ∑ x : TorusSite L, Complex.exp (-(Complex.I * (wavePhase j x : ℂ))) *
    (↑(-deriv (fun s => torusDynCorrelation φ P s x) t) : ℂ)
  have hm : Measurable f := Finset.measurable_sum _ fun x _ => measurable_const.mul
    (Complex.continuous_ofReal.measurable.comp ((measurable_deriv _).neg))
  apply hm.aestronglyMeasurable.congr
  exact ae_time_positive.mono fun t ht => by
    simp only [f, torusTime, torusFourier, torusDynKernel, derivWithin_of_mem_nhds (Ici_mem_nhds ht)]

theorem dynSymbolInv_eq_laplace (φ : ℝ → Ω → Field) (P : Measure Ω)
    (h : ∀ t, 0 < t → ∀ x, HasDerivWithinAt (fun s => dynCorrelation φ P s x)
      (-dynKernel φ P t x) (Ici 0) t)
    (R : ℝ) (p : Fin 4 → ℝ) :
    dynSymbolInv φ P R p = laplace (latticeTime φ P p) (R ^ 2)⁻¹ := by
  rw [dynSymbolInv, ← integral_neg]
  apply integral_congr_ae
  filter_upwards [ae_time_positive] with t ht
  have he (x : Site) : derivWithin (fun s => (dynCorrelation φ P s x : ℂ)) (Ici 0) t =
      -(dynKernel φ P t x : ℂ) := by
    rw [← Complex.ofReal_neg]
    exact ((h t ht x).hasDerivAt (Ici_mem_nhds ht)).ofReal_comp.hasDerivWithinAt.derivWithin
      (uniqueDiffWithinAt_of_mem_nhds (Ici_mem_nhds ht))
  simp only [dynLaplaceIntegrand, latticeTime, latticeFourier, phase, he, mul_neg,
    tsum_neg, neg_mul, neg_neg, div_eq_mul_inv, mul_comm t]

theorem torusDynSymbolInv_eq_laplace {L : ℕ} [NeZero L] (φ : ℝ → Ω → TorusField L)
    (P : Measure Ω) (R : ℝ) (j : TorusSite L) :
    torusDynSymbolInv φ P R j = laplace (torusTime φ P j) (R ^ 2)⁻¹ := by
  apply integral_congr_ae
  refine Eventually.of_forall fun t => ?_
  simp only [torusLaplaceIntegrand, torusTime, torusFourier, div_eq_mul_inv, neg_mul, mul_comm t]

/-- The derivative in R of the real part of the reciprocal Laplace transform. -/
def radiusDerivative (f : ℝ → ℂ) (R : ℝ) : ℝ :=
  (-laplaceDerivative f (R ^ 2)⁻¹ / laplace f (R ^ 2)⁻¹ ^ 2 *
    ((-(2 * R) / (R ^ 2) ^ 2 : ℝ) : ℂ)).re

theorem hasDerivAt_laplaceInv_re {f : ℝ → ℂ} (hm : AEStronglyMeasurable f timeMeasure)
    (hb : ∀ᵐ t ∂timeMeasure, ‖f t‖ ≤ 1) {R : ℝ} (hR : 0 < R)
    (hn : laplace f (R ^ 2)⁻¹ ≠ 0) :
    HasDerivAt (fun r : ℝ => ((laplace f (r ^ 2)⁻¹)⁻¹).re) (radiusDerivative f R) R := by
  have h := (hasDerivAt_laplace hm hb (show 0 < (R ^ 2)⁻¹ by positivity)).inv hn
  have hr : HasDerivAt (fun r : ℝ => (r ^ 2)⁻¹) (-(2 * R) / (R ^ 2) ^ 2) R := by
    have hp : HasDerivAt (fun r : ℝ => r ^ 2) (2 * R) R := by
      simpa only [Nat.cast_ofNat, Nat.reduceSub, pow_one] using hasDerivAt_pow 2 R
    exact hp.inv (pow_ne_zero _ hR.ne')
  have hc := h.scomp R hr
  simpa only [Function.comp_def, Pi.inv_apply, Complex.reCLM_apply, radiusDerivative, Complex.real_smul, mul_comm]
    using Complex.reCLM.hasFDerivAt.comp_hasDerivAt R hc

theorem tendsto_laplace_pair {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
    {f : ι → ℝ → ℂ} {F : ℝ → ℂ} {s : ℝ} (hs : 0 < s)
    (hm : ∀ᶠ i in l, AEStronglyMeasurable (f i) timeMeasure)
    (hb : ∀ᶠ i in l, ∀ᵐ t ∂timeMeasure, ‖f i t‖ ≤ 1)
    (hl : ∀ᵐ t ∂timeMeasure, Tendsto (fun i => f i t) l (𝓝 (F t))) :
    Tendsto (fun i => laplace (f i) s) l (𝓝 (laplace F s)) ∧
      Tendsto (fun i => laplaceDerivative (f i) s) l (𝓝 (laplaceDerivative F s)) := by
  constructor
  · simpa only [laplace, pow_zero, one_mul] using tendsto_laplace_moment hs hm hb hl 0
  · simpa only [laplaceDerivative, pow_one, neg_mul, Complex.ofReal_neg, neg_mul, integral_neg] using
      (tendsto_laplace_moment hs hm hb hl 1).neg

theorem tendsto_radiusDerivative {ι : Type*} {l : Filter ι}
    {f : ι → ℝ → ℂ} {F : ℝ → ℂ} {R : ℝ}
    (h : Tendsto (fun i => laplace (f i) (R ^ 2)⁻¹) l (𝓝 (laplace F (R ^ 2)⁻¹)))
    (hd : Tendsto (fun i => laplaceDerivative (f i) (R ^ 2)⁻¹) l (𝓝 (laplaceDerivative F (R ^ 2)⁻¹)))
    (hn : laplace F (R ^ 2)⁻¹ ≠ 0) :
    Tendsto (fun i => radiusDerivative (f i) R) l (𝓝 (radiusDerivative F R)) :=
  Complex.continuous_re.continuousAt.tendsto.comp
    ((hd.neg.div (h.pow 2) (pow_ne_zero _ hn)).mul_const _)

theorem latticeTime_tendsto {φ : ℝ → Ω → Field} {P : Measure Ω}
    (hK : ∀ t, 0 ≤ t → (∀ x, 0 ≤ dynKernel φ P t x) ∧ Summable (dynKernel φ P t))
    (p : Fin 4 → ℝ) :
    ∀ᵐ t ∂timeMeasure, Tendsto (fun q => latticeTime φ P q t) (𝓝 p) (𝓝 (latticeTime φ P p t)) := by
  filter_upwards [ae_restrict_mem measurableSet_Ioi (μ := volume) (s := Ioi (0 : ℝ))] with t ht
  obtain ⟨hk, hS⟩ := hK t (show 0 < t from ht).le
  apply tendsto_tsum_of_dominated_convergence hS
  · exact fun x => (continuous_phase x).continuousAt.tendsto.mul_const _
  · refine Eventually.of_forall fun q x => ?_
    rw [norm_mul, norm_phase, one_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hk x)]

theorem tendsto_kernel_of_tunedLimit {φ : ℝ → Ω → Field} {P : Measure Ω}
    {L : ℕ → ℕ} [∀ M, NeZero (L M)]
    {Ωs : ℕ → Type} [∀ M, MeasurableSpace (Ωs M)] {Ps : ∀ M, Measure (Ωs M)}
    {φs : ∀ M, ℝ → Ωs M → TorusField (L M)} {t : ℝ} (ht : 0 ≤ t) (x : Site)
    (h : Tendsto (fun M => ⨆ u ∈ Icc 0 t, ENNReal.ofReal
      |torusDynKernel (φs M) (Ps M) u (toTorusSite (L M) x) - dynKernel φ P u x|) atTop (𝓝 0)) :
    Tendsto (fun M => torusDynKernel (φs M) (Ps M) t (toTorusSite (L M) x)) atTop
      (𝓝 (dynKernel φ P t x)) := by
  apply tendsto_iff_dist_tendsto_zero.mpr
  simp only [Real.dist_eq]
  let d (M : ℕ) := |torusDynKernel (φs M) (Ps M) t (toTorusSite (L M) x) - dynKernel φ P t x|
  have hd : Tendsto (fun M => ENNReal.ofReal (d M)) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun _ => bot_le)
      (fun _ => le_iSup_of_le t (le_iSup_of_le (show t ∈ Icc 0 t from ⟨ht, le_rfl⟩) le_rfl))
  simpa only [ENNReal.toReal_ofReal (abs_nonneg _), d] using
    (ENNReal.tendsto_toReal_zero_iff (f := fun M => ENNReal.ofReal (d M))
      (fun _ => ENNReal.ofReal_ne_top)).mpr hd

end Phi44.Proofs.InfVol
