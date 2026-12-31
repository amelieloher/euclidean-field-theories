module

public import KPZ.Statements.PathMass
import KPZ.Proofs.Foundations.Measurability.Weight
import KPZ.Proofs.Foundations.Measurability.Mean
import KPZ.Proofs.Foundations.Profile.Moments

/-!
# Masses of arbitrary path laws: measurability, mean one, positivity

For a probability law `μ` on paths and a regular white noise, `M = ∫ 𝒲_J(X) μ(dX)` with
`J = I ∩ [s,t]` is measurable in the sample point, has mean one (Tonelli and `E[𝒲_J(X)] = 1`,
`Foundations.Moments` with `n = 1`) and is everywhere positive. If `|J| = 0`, then `M = 1` almost
surely (`E[𝒲_J(X)²] = e^0 = 1` by `Foundations.Moments` with `n = 2`).
Used in Step 1 of the proof of Lemma 8.4.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace KPZ.InverseMoments

open Foundations Foundations.Measurability

variable {η : Mollifier} {d v : ℝ} {l : ℝ≥0∞} {Ω : Type} [MeasurableSpace Ω]
  {P : Measure Ω} {ξ : NoiseSpace l → Ω → ℝ}

private theorem hl_pos (hd : 0 < d) (hdl : ENNReal.ofReal d ≤ l) : 0 < l :=
  (ENNReal.ofReal_pos.2 hd).trans_le hdl

private theorem bounded_inter (I : Set ℝ) (s t : ℝ) : Bornology.IsBounded (I ∩ Set.Icc s t) :=
  (Metric.isBounded_Icc s t).subset Set.inter_subset_right

/-- The mass of a path law is measurable in the sample point. -/
theorem measurable_lawMass (hd : 0 < d) (hv : 0 ≤ v) (hdl : ENNReal.ofReal d ≤ l)
    (hξ : IsRegularWhiteNoise l ξ P) {I : Set ℝ} (hI : MeasurableSet I) (s t : ℝ)
    (μ : Measure Path) [IsProbabilityMeasure μ] :
    Measurable (lawMass η d v ξ I s t μ) := by
  have hw := measurable_weight η hd hv (hl_pos hd hdl) hξ.measurable_uncurry
    (hI.inter measurableSet_Icc) (bounded_inter I s t)
  exact (ENNReal.measurable_ofReal.comp hw).comp measurable_swap |>.lintegral_prod_right'

/-- The mass of a path law has mean one. -/
theorem lintegral_lawMass [IsProbabilityMeasure P] (hd : 0 < d) (hv : 0 ≤ v) (hdl : ENNReal.ofReal d ≤ l)
    (hξ : IsRegularWhiteNoise l ξ P) {I : Set ℝ} (hI : MeasurableSet I) (s t : ℝ)
    (μ : Measure Path) [IsProbabilityMeasure μ] :
    ∫⁻ ω, lawMass η d v ξ I s t μ ω ∂P = 1 := by
  have hJm : MeasurableSet (I ∩ Set.Icc s t) := hI.inter measurableSet_Icc
  have hw := measurable_weight η hd hv (hl_pos hd hdl) hξ.measurable_uncurry hJm
    (bounded_inter I s t)
  simp only [lawMass]
  rw [lintegral_lintegral_swap]
  · simp_rw [lintegral_weight η hd hv hdl hξ.toIsWhiteNoise hJm
      (bounded_inter I s t).measure_lt_top]
    simp
  · exact ((ENNReal.measurable_ofReal.comp hw).comp measurable_swap).aemeasurable

/-- The mass of a path law is positive. -/
theorem lawMass_pos (hd : 0 < d) (hv : 0 ≤ v) (hdl : ENNReal.ofReal d ≤ l)
    (hξ : IsRegularWhiteNoise l ξ P) {I : Set ℝ} (hI : MeasurableSet I) (s t : ℝ)
    (μ : Measure Path) [IsProbabilityMeasure μ] (ω : Ω) :
    0 < lawMass η d v ξ I s t μ ω := by
  have hm := measurable_weight_path η hd hv (hl_pos hd hdl) hξ.measurable_uncurry
    (hI.inter measurableSet_Icc) (bounded_inter I s t) ω
  simp only [lawMass]
  have hm' : Measurable fun X : Path =>
      ENNReal.ofReal (weight η d v ξ (I ∩ Set.Icc s t) X ω) := ENNReal.measurable_ofReal.comp hm
  rw [lintegral_pos_iff_support hm']
  have : Function.support (fun X : Path => ENNReal.ofReal (weight η d v ξ (I ∩ Set.Icc s t) X ω))
      = Set.univ :=
    Set.eq_univ_of_forall fun X => (ENNReal.ofReal_pos.2 (Real.exp_pos _)).ne'
  rw [this, measure_univ]
  exact one_pos

/-- If `|J| = 0`, the weight of a fixed path is almost surely `1`: its second moment is
`e^0 = 1` and its mean is `1`. -/
private theorem weight_ae_one [IsProbabilityMeasure P] (hd : 0 < d) (hv : 0 ≤ v)
    (hdl : ENNReal.ofReal d ≤ l) (hξ : IsRegularWhiteNoise l ξ P) {J : Set ℝ}
    (hJ : MeasurableSet J) (hJf : volume J = 0) (X : Path) :
    ∀ᵐ ω ∂P, weight η d v ξ J X ω = 1 := by
  have hf : volume J < ⊤ := hJf ▸ ENNReal.zero_lt_top
  have h1 := moments η d v l hd hv hdl Ω P ξ hξ.toIsWhiteNoise 1 (fun _ => J) (fun _ => hJ)
    (fun _ => hf) (fun _ => X)
  have h2 := moments η d v l hd hv hdl Ω P ξ hξ.toIsWhiteNoise 2 (fun _ => J) (fun _ => hJ)
    (fun _ => hf) (fun _ => X)
  have hz : ∀ f : ℝ → ℝ, ∫ r in J ∩ J, f r = 0 := fun f => by
    rw [Set.inter_self]; exact setIntegral_measure_zero f hJf
  simp only [hz, Finset.sum_const_zero, Real.exp_zero, Fin.prod_univ_two] at h1 h2
  simp only [Finset.univ_unique, Finset.prod_singleton] at h1
  have hi := h1.1
  have h1' : ∫ ω, weight η d v ξ J X ω ∂P = 1 := h1.2
  have hi2 : Integrable (fun ω => weight η d v ξ J X ω ^ 2) P := by
    simpa [pow_two] using h2.1
  have hsq : ∫ ω, weight η d v ξ J X ω ^ 2 ∂P = 1 := by simpa [pow_two] using h2.2
  have hexp : (fun ω => (weight η d v ξ J X ω - 1) ^ 2) = fun ω =>
      (weight η d v ξ J X ω ^ 2 - 2 * weight η d v ξ J X ω) + 1 := by
    funext ω; ring
  have hint1 : Integrable (fun ω => weight η d v ξ J X ω ^ 2 - 2 * weight η d v ξ J X ω) P :=
    hi2.sub (hi.const_mul 2)
  have hint : Integrable (fun ω => (weight η d v ξ J X ω - 1) ^ 2) P := by
    rw [hexp]; exact hint1.add (integrable_const _)
  have hzero : ∫ ω, (weight η d v ξ J X ω - 1) ^ 2 ∂P = 0 := by
    rw [hexp, integral_add hint1 (integrable_const _), integral_sub hi2 (hi.const_mul 2),
      integral_const_mul, hsq, h1']
    norm_num
  have := (integral_eq_zero_iff_of_nonneg (fun ω => sq_nonneg _) hint).1 hzero
  filter_upwards [this] with ω hω
  have : (weight η d v ξ J X ω - 1) ^ 2 = 0 := hω
  nlinarith [sq_nonneg (weight η d v ξ J X ω - 1)]

/-- If `|I ∩ [s,t]| = 0`, then the mass of a path law is almost surely `1`. -/
theorem lawMass_ae_one [IsProbabilityMeasure P] (hd : 0 < d) (hv : 0 ≤ v)
    (hdl : ENNReal.ofReal d ≤ l) (hξ : IsRegularWhiteNoise l ξ P) {I : Set ℝ}
    (hI : MeasurableSet I) (s t : ℝ) (hvol : volume (I ∩ Set.Icc s t) = 0)
    (μ : Measure Path) [IsProbabilityMeasure μ] :
    ∀ᵐ ω ∂P, lawMass η d v ξ I s t μ ω = 1 := by
  have hJm : MeasurableSet (I ∩ Set.Icc s t) := hI.inter measurableSet_Icc
  have hw := measurable_weight η hd hv (hl_pos hd hdl) hξ.measurable_uncurry hJm
    (bounded_inter I s t)
  have hms : MeasurableSet {z : Path × Ω | weight η d v ξ (I ∩ Set.Icc s t) z.1 z.2 = 1} :=
    measurableSet_eq_fun hw measurable_const
  have h1 : ∀ᵐ z ∂μ.prod P, weight η d v ξ (I ∩ Set.Icc s t) z.1 z.2 = 1 := by
    rw [Measure.ae_prod_iff_ae_ae hms]
    exact Filter.Eventually.of_forall fun X => weight_ae_one hd hv hdl hξ hJm hvol X
  have h2 := (Measure.measurePreserving_swap (μ := P) (ν := μ)).quasiMeasurePreserving.ae h1
  filter_upwards [Measure.ae_ae_of_ae_prod h2] with ω hω
  simp only [lawMass]
  rw [lintegral_congr_ae (g := fun _ => 1)]
  · simp
  · filter_upwards [hω] with X hX
    simp only [Prod.swap_prod_mk] at hX
    rw [hX, ENNReal.ofReal_one]

end KPZ.InverseMoments
