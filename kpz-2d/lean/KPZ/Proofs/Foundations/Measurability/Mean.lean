module

public import KPZ.Statements.PathMass
import KPZ.Proofs.Foundations.Measurability.Bridge
import KPZ.Proofs.Foundations.Measurability.Mass
import KPZ.Proofs.Foundations.Measurability.Weight
import KPZ.Proofs.Foundations.Profile.Moments

/-!
# The mean of a mass of a deterministic law

Section 8.2: "For deterministic laws the mass is positive with mean one". By Tonelli and
`E[𝒲_J(X)] = 1` (`Foundations.Moments` with `n = 1`), `E[M^I_{ν₀,G}] = ∫ E^{x,y}_{s,t}[G] ν₀`.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace KPZ.Foundations.Measurability

variable (η : Mollifier) {d v : ℝ} {l : ℝ≥0∞} {Ω : Type} [MeasurableSpace Ω]
  {ξ : NoiseSpace l → Ω → ℝ}

/-- `E[𝒲_J(X)] = 1` in `[0, ∞]`. -/
theorem lintegral_weight (hd : 0 < d) (hv : 0 ≤ v) (hdl : ENNReal.ofReal d ≤ l)
    {P : Measure Ω} [IsProbabilityMeasure P] (hξ : IsWhiteNoise l ξ P) {J : Set ℝ}
    (hJ : MeasurableSet J) (hJf : volume J < ⊤) (X : Path) :
    ∫⁻ ω, ENNReal.ofReal (weight η d v ξ J X ω) ∂P = 1 := by
  have h := moments η d v l hd hv hdl Ω P ξ hξ 1 (fun _ => J) (fun _ => hJ) (fun _ => hJf)
    (fun _ => X)
  simp at h
  have hnn : 0 ≤ᵐ[P] fun ω => weight η d v ξ J X ω :=
    Filter.Eventually.of_forall fun ω => (Real.exp_pos _).le
  rw [← ofReal_integral_eq_lintegral_ofReal h.1 hnn, h.2, ENNReal.ofReal_one]

/-- The mean of the mass with a path factor of a deterministic endpoint law. -/
theorem lintegral_pathMass_const (hd : 0 < d) (hv : 0 ≤ v) (hdl : ENNReal.ofReal d ≤ l)
    {P : Measure Ω} [IsProbabilityMeasure P] (hξ : IsWhiteNoise l ξ P) {I : Set ℝ}
    (hI : MeasurableSet I) (s t : ℝ) (ν₀ : Measure (Plane × Plane))
    [IsProbabilityMeasure ν₀] {G : Path → ℝ≥0∞} (hG : Measurable G) :
    ∫⁻ ω, pathMass η d v ξ I s t (Kernel.const Ω ν₀) G ω ∂P =
      ∫⁻ z, ∫⁻ X, G X ∂bridge s t z.1 z.2 ∂ν₀ := by
  have hl : 0 < l := (ENNReal.ofReal_pos.2 hd).trans_le hdl
  have hbd : Bornology.IsBounded (I ∩ Set.Icc s t) :=
    (Metric.isBounded_Icc s t).subset Set.inter_subset_right
  have hJm : MeasurableSet (I ∩ Set.Icc s t) := hI.inter measurableSet_Icc
  have hfac := measurable_factor η hd hv hl hξ.measurable_uncurry hI s t hG
  simp only [pathMass, Kernel.const_apply]
  rw [lintegral_lintegral_swap]
  · refine lintegral_congr fun z => ?_
    rw [lintegral_lintegral_swap]
    · refine lintegral_congr fun X => ?_
      rw [lintegral_const_mul, lintegral_weight η hd hv hdl hξ hJm hbd.measure_lt_top, mul_one]
      exact ENNReal.measurable_ofReal.comp
        (Measurable.of_uncurry_left (f := fun (X : Path) (ω : Ω) =>
          weight η d v ξ (I ∩ Set.Icc s t) X ω)
          (measurable_weight η hd hv hl hξ.measurable_uncurry hJm hbd))
    · exact (hfac.comp measurable_swap).aemeasurable
  · have h := measurable_inner η hd hv hl hξ.measurable_uncurry hI s t hG
    exact (h.comp (measurable_snd.prodMk measurable_fst)).aemeasurable

end KPZ.Foundations.Measurability
