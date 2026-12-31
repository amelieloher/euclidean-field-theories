module

public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Probability.CDF

/-!
# The quantile transform of a decreasing family of distribution functions

Used for `OrderedCoupling.Stmt` (paper `paper/phi44eps.tex`, line 6119). For laws `κ h` on the line whose distribution functions decrease in `h`, the quantiles
`q h u = inf {x : u ≤ κ h (-∞, x]}`, `0 < u < 1`, increase in `h`, they are measurable in `(h, u)`, and `q h` has the law `κ h` if `u` is uniform.
-/

public section

open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace Phi44Eps.Proofs

/-- The uniform law on `(0, 1)`, as a measure on the line. -/
@[expose] noncomputable def unifLaw : Measure ℝ := volume.restrict (Ioo 0 1)

instance instIsProbabilityMeasureUnifLaw : IsProbabilityMeasure unifLaw :=
  ⟨by rw [unifLaw, Measure.restrict_apply_univ, Real.volume_Ioo]; simp⟩

private noncomputable def quantileOf (F : ℝ → ℝ) (u : ℝ) : ℝ := if u ∈ Ioo (0 : ℝ) 1 then sInf {x | u ≤ F x} else 0

private theorem quantile_set (μ : Measure ℝ) [IsProbabilityMeasure μ] {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) :
    {x | u ≤ μ.real (Iic x)}.Nonempty ∧ BddBelow {x | u ≤ μ.real (Iic x)} := by
  have e (x : ℝ) : ProbabilityTheory.cdf μ x = μ.real (Iic x) := ProbabilityTheory.cdf_eq_real μ x
  constructor
  · obtain ⟨x, hx⟩ := ((ProbabilityTheory.tendsto_cdf_atTop μ).eventually_const_lt hu.2).exists
    exact ⟨x, by rw [mem_ofPred_eq, ← e]; exact hx.le⟩
  · obtain ⟨y, hy⟩ := ((ProbabilityTheory.tendsto_cdf_atBot μ).eventually_lt_const hu.1).exists
    refine ⟨y, fun x hx => le_of_not_gt fun hxy => ?_⟩
    rw [mem_ofPred_eq, ← e] at hx
    exact absurd (hx.trans (ProbabilityTheory.monotone_cdf μ hxy.le)) (not_le.mpr hy)

private theorem quantileOf_le_iff (μ : Measure ℝ) [IsProbabilityMeasure μ] {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) (x : ℝ) :
    quantileOf (fun x => μ.real (Iic x)) u ≤ x ↔ u ≤ μ.real (Iic x) := by
  obtain ⟨hne, hbd⟩ := quantile_set μ hu
  rw [quantileOf, ite_eq_left hu]
  refine ⟨fun h => ?_, fun h => csInf_le hbd h⟩
  have key (y : ℝ) (hy : x < y) : u ≤ ProbabilityTheory.cdf μ y := by
    obtain ⟨z, hz, hzy⟩ := (csInf_lt_iff hbd hne).mp (h.trans_lt hy)
    rw [ProbabilityTheory.cdf_eq_real]
    exact le_trans hz (measureReal_mono (Iic_subset_Iic.mpr hzy.le))
  rw [← ProbabilityTheory.cdf_eq_real]
  have ht : Tendsto (ProbabilityTheory.cdf μ) (𝓝[>] x) (𝓝 (ProbabilityTheory.cdf μ x)) :=
    ((ProbabilityTheory.cdf μ).right_continuous x).mono_left (nhdsWithin_mono _ Ioi_subset_Ici_self)
  exact ge_of_tendsto ht (by filter_upwards [self_mem_nhdsWithin] with y hy using key y hy)

/-- **Quantiles** of a family of laws on the line whose distribution functions decrease in the parameter. -/
theorem exists_monotone_quantile {H : Type*} [Preorder H] [MeasurableSpace H] (κ : H → Measure ℝ) [∀ h, IsProbabilityMeasure (κ h)]
    (hm : ∀ x, Measurable fun h => κ h (Iic x)) (ha : ∀ h h', h ≤ h' → ∀ x, κ h' (Iic x) ≤ κ h (Iic x)) :
    ∃ q : H → ℝ → ℝ, Measurable (fun p : H × ℝ => q p.1 p.2) ∧ (∀ h, unifLaw.map (q h) = κ h) ∧ ∀ u h h', h ≤ h' → q h u ≤ q h' u := by
  have hq : Measurable fun p : H × ℝ => quantileOf (fun x => (κ p.1).real (Iic x)) p.2 := by
    refine measurable_of_Iic fun x => ?_
    have e : (fun p : H × ℝ => quantileOf (fun x => (κ p.1).real (Iic x)) p.2) ⁻¹' Iic x =
        (Prod.snd ⁻¹' Ioo (0 : ℝ) 1 ∩ {p | p.2 ≤ (κ p.1).real (Iic x)}) ∪ ((Prod.snd ⁻¹' Ioo (0 : ℝ) 1)ᶜ ∩ {_p | (0 : ℝ) ≤ x}) := by
      ext p
      by_cases hp : p.2 ∈ Ioo (0 : ℝ) 1
      · simp [hp, -mem_Ioo, quantileOf_le_iff (κ p.1) hp]
      · simp [hp, -mem_Ioo, quantileOf]
    rw [e]
    have h1 : MeasurableSet (Prod.snd ⁻¹' Ioo (0 : ℝ) 1 : Set (H × ℝ)) := measurable_snd measurableSet_Ioo
    exact (h1.inter (measurableSet_le measurable_snd ((hm x).comp measurable_fst).ennreal_toReal)).union (h1.compl.inter (MeasurableSet.const _))
  refine ⟨fun h => quantileOf fun x => (κ h).real (Iic x), hq, fun h => ?_, fun u h h' hh => ?_⟩
  · have hqh : Measurable (quantileOf fun x => (κ h).real (Iic x)) := hq.comp measurable_prodMk_left
    have := (Measure.isProbabilityMeasure_map_iff (μ := unifLaw) hqh.aemeasurable).mpr inferInstance
    refine Measure.ext_of_Iic _ _ fun x => ?_
    rw [Measure.map_apply hqh measurableSet_Iic, unifLaw, Measure.restrict_apply (hqh measurableSet_Iic)]
    have h0 : 0 ≤ (κ h).real (Iic x) := measureReal_nonneg
    have h1 : (κ h).real (Iic x) ≤ 1 := measureReal_le_one
    have e : (quantileOf fun x => (κ h).real (Iic x)) ⁻¹' Iic x ∩ Ioo 0 1 = Iic ((κ h).real (Iic x)) ∩ Ioo 0 1 := by
      ext u
      exact and_congr_left fun hu => quantileOf_le_iff (κ h) hu x
    rw [e, measure_congr (Filter.EventuallyEqSet.inter (ae_eq_refl _) Ioo_ae_eq_Ioc), inter_comm, Ioc_inter_Iic, min_eq_right h1, Real.volume_Ioc, sub_zero,
      ofReal_measureReal]
  · by_cases hu : u ∈ Ioo (0 : ℝ) 1
    · exact (quantileOf_le_iff (κ h) hu _).mpr
        (((quantileOf_le_iff (κ h') hu _).mp le_rfl).trans (ENNReal.toReal_mono (measure_ne_top _ _) (ha h h' hh _)))
    · simp only [quantileOf, ite_eq_right hu, le_refl]

end Phi44Eps.Proofs
