module

public import KPZ.Statements.Foundations.Products
public import KPZ.Statements.PathMass
import KPZ.Proofs.Foundations.Measurability.Bridge
import KPZ.Proofs.Foundations.Measurability.Mass
import KPZ.Proofs.Foundations.Measurability.Mean
import KPZ.Proofs.Foundations.Measurability.Weight
import KPZ.Proofs.Sanity

/-!
# `Foundations.Measurability` and `MassMeanOne`

Section 8.2 ("measurably in `x, y`" and "For deterministic
laws the mass is positive with mean one"). Everything follows from the continuity of
`X ↦ f_X` (`Foundations.PathProfile`), the joint measurability of the noise and Tonelli
(`Measurable.lintegral_kernel_prod_right`); the mean is `E[𝒲_J(X)] = 1` (`Foundations.Moments`,
`n = 1`) and Tonelli.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace KPZ.Foundations

open Measurability

/-- The mass restricted to a tube is the mass with the indicator of the tube as path factor. -/
private theorem tubeMass_eq_pathMass {l : ℝ≥0∞} {Ω : Type*} [MeasurableSpace Ω]
    (η : Mollifier) (d v : ℝ) (ξ : NoiseSpace l → Ω → ℝ) (I : Set ℝ) (s t : ℝ)
    (ν : Kernel Ω (Plane × Plane)) (B : ℝ → Set Plane) :
    tubeMass η d v ξ I s t ν B =
      pathMass η d v ξ I s t ν ({X : Path | ∀ r ∈ I ∩ Set.Icc s t, X r ∈ B r}.indicator 1) := by
  funext ω
  simp only [tubeMass, pathMass]
  congr 1
  funext z
  congr 1
  funext X
  classical
  rw [Set.indicator_apply, Set.indicator_apply]
  split_ifs <;> simp

/-- A positive measurable function has positive integral against a probability measure. -/
public theorem pos_lintegral {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsProbabilityMeasure μ] {f : α → ℝ≥0∞} (hf : Measurable f) (h : ∀ a, 0 < f a) :
    0 < ∫⁻ a, f a ∂μ := by
  rw [lintegral_pos_iff_support hf]
  have : Function.support f = Set.univ :=
    Set.eq_univ_of_forall fun a => (h a).ne'
  rw [this, measure_univ]
  exact one_pos

/-- **Measurability.** -/
public theorem measurability : Measurability.Stmt := by
  intro η d v l hd hv hdl Ω _ P _ ξ hξ s t hst
  have hl : 0 < l := (ENNReal.ofReal_pos.2 hd).trans_le hdl
  have hm := hξ.measurable_uncurry
  refine ⟨fun x y => bridgeKernel_apply s t (x, y), fun I hI => ⟨fun hb =>
    measurable_weight η hd hv hl hm hI hb, ?_, fun ν₀ hν₀ => ⟨?_, fun B hB => ?_⟩⟩⟩
  · have h := measurable_inner η hd hv hl hm hI s t (G := 1) measurable_const
    have hh : Measurable fun q : (Plane × Plane) × Ω => ENNReal.ofReal
        (heatKernel (t - s) (q.1.2 - q.1.1)) := by
      refine ENNReal.measurable_ofReal.comp ?_
      unfold heatKernel
      fun_prop
    refine hh.mul ?_
    simpa only [Pi.one_apply, one_mul] using h
  · rw [mass_eq_pathMass]
    exact measurable_pathMass η hd hv hl hm hI s t _ measurable_const
  · rw [tubeMass_eq_pathMass]
    exact measurable_pathMass η hd hv hl hm hI s t _
      (measurable_one.indicator (isClosed_setOf_mem_tube _ B hB).measurableSet)

/-- **Masses of deterministic laws.** -/
public theorem massMeanOne : MassMeanOne.Stmt := by
  intro η d v l hd hv hdl Ω _ P _ ξ hξ I hI s t hst ν₀ hν₀
  have hl : 0 < l := (ENNReal.ofReal_pos.2 hd).trans_le hdl
  have hm := hξ.measurable_uncurry
  have hbd : Bornology.IsBounded (I ∩ Set.Icc s t) :=
    (Metric.isBounded_Icc s t).subset Set.inter_subset_right
  have hJm : MeasurableSet (I ∩ Set.Icc s t) := hI.inter measurableSet_Icc
  refine ⟨fun ω => ?_, ?_⟩
  · have hin := measurable_inner η hd hv hl hm hI s t (G := 1) measurable_const
    simp only [mass, Kernel.const_apply]
    refine pos_lintegral ν₀ ?_ fun z => ?_
    · have h := hin.comp (measurable_id.prodMk (measurable_const (a := ω)))
      simpa only [Function.comp_def, id_eq, Pi.one_apply, one_mul] using h
    · refine (pos_lintegral _ ?_ fun X => ?_)
      · exact ENNReal.measurable_ofReal.comp
          (measurable_weight_path η hd hv hl hm hJm hbd ω)
      · exact ENNReal.ofReal_pos.2 (Real.exp_pos _)
  · rw [mass_eq_pathMass, lintegral_pathMass_const η hd hv hdl hξ hI s t ν₀ (G := 1) measurable_const]
    simp

end KPZ.Foundations
