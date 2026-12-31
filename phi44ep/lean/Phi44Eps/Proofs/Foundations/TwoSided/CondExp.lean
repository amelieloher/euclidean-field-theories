module

public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.Probability.Independence.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Independence.Integration

/-!
# The conditional mean of a function of a known and an independent variable

If `Y` is measurable for `m` and `A` is independent of `m`, then `E[F(Y, A) | m] = ∫ F(Y, A(ω')) dP(ω')`. Background for paper `paper/phi44eps.tex`, line 8398.
-/

open MeasureTheory ProbabilityTheory

namespace Phi44Eps.Proofs.TwoSided

public theorem condExp_of_indep {Ω E V : Type*} {m mΩ : MeasurableSpace Ω} [MeasurableSpace E] [MeasurableSpace V] {P : Measure Ω} [IsProbabilityMeasure P] (hm : m ≤ mΩ)
    {Y : Ω → E} (hY : Measurable[m] Y) {A : Ω → V} (hA : Measurable A) (hind : Indep m (MeasurableSpace.comap A inferInstance) P) {F : E × V → ℝ} (hF : StronglyMeasurable F)
    (hi : Integrable (fun ω => F (Y ω, A ω)) P) : P[fun ω => F (Y ω, A ω) | m] =ᵐ[P] fun ω => ∫ ω', F (Y ω, A ω') ∂P := by
  have hYm : Measurable Y := hY.mono hm le_rfl
  have hprobA : IsProbabilityMeasure (P.map A) := (Measure.isProbabilityMeasure_map_iff hA.aemeasurable).2 inferInstance
  let h : E → ℝ := fun y => ∫ v, F (y, v) ∂P.map A
  have hh : StronglyMeasurable h := hF.integral_prod_right'
  have he (ω : Ω) : ∫ ω', F (Y ω, A ω') ∂P = h (Y ω) :=
    (integral_map hA.aemeasurable (hF.comp_measurable measurable_prodMk_left).aestronglyMeasurable).symm
  simp_rw [he]
  -- the law of `(Y, A)` is a product
  have hYA : IndepFun Y A P := (IndepFun_iff_Indep _ _ _).2 (indep_of_indep_of_le_left hind hY.comap_le)
  have hlaw := (indepFun_iff_map_prod_eq_prod_map_map hYm.aemeasurable hA.aemeasurable).1 hYA
  have hprobY : IsProbabilityMeasure (P.map Y) := (Measure.isProbabilityMeasure_map_iff hYm.aemeasurable).2 inferInstance
  have hi2 : Integrable F ((P.map Y).prod (P.map A)) := by
    rw [← hlaw]
    exact (integrable_map_measure hF.aestronglyMeasurable (hYm.prodMk hA).aemeasurable).2 hi
  have hhi : Integrable (fun ω => h (Y ω)) P := (integrable_map_measure hh.aestronglyMeasurable hYm.aemeasurable).1 hi2.integral_prod_left
  refine (ae_eq_condExp_of_forall_setIntegral_eq hm hi (fun _ _ _ => hhi.integrableOn) (fun B hB _ => ?_) (hh.comp_measurable hY).aestronglyMeasurable).symm
  -- the set `B` enters through its indicator function
  let b : Ω → ℝ := B.indicator fun _ => 1
  have hb : Measurable[m] b := measurable_const.indicator hB
  have hbm : Measurable b := hb.mono hm le_rfl
  have hZm : Measurable fun ω => (Y ω, b ω) := hYm.prodMk hbm
  have hZA : IndepFun (fun ω => (Y ω, b ω)) A P := (IndepFun_iff_Indep _ _ _).2 (indep_of_indep_of_le_left hind (hY.prodMk hb).comap_le)
  have hlawZ := (indepFun_iff_map_prod_eq_prod_map_map hZm.aemeasurable hA.aemeasurable).1 hZA
  have hprobZ : IsProbabilityMeasure (P.map fun ω => (Y ω, b ω)) := (Measure.isProbabilityMeasure_map_iff hZm.aemeasurable).2 inferInstance
  let F' : (E × ℝ) × V → ℝ := fun p => p.1.2 * F (p.1.1, p.2)
  have hF' : StronglyMeasurable F' :=
    (measurable_snd.comp measurable_fst).stronglyMeasurable.mul (hF.comp_measurable ((measurable_fst.comp measurable_fst).prodMk measurable_snd))
  have hset (f : Ω → ℝ) : ∫ ω in B, f ω ∂P = ∫ ω, b ω * f ω ∂P := by
    rw [← integral_indicator (hm B hB)]
    refine integral_congr_ae (ae_of_all _ fun ω => ?_)
    by_cases hω : ω ∈ B <;> simp [b, hω]
  have hbi : Integrable (fun ω => b ω * F (Y ω, A ω)) P := by
    refine (hi.indicator (hm B hB)).congr (ae_of_all _ fun ω => ?_)
    by_cases hω : ω ∈ B <;> simp [b, hω]
  have hi3 : Integrable F' ((P.map fun ω => (Y ω, b ω)).prod (P.map A)) := by
    rw [← hlawZ]
    exact (integrable_map_measure hF'.aestronglyMeasurable (hZm.prodMk hA).aemeasurable).2 hbi
  have e1 : ∫ ω, b ω * F (Y ω, A ω) ∂P = ∫ p, F' p ∂(P.map fun ω => (Y ω, b ω)).prod (P.map A) := by
    rw [← hlawZ, integral_map (hZm.prodMk hA).aemeasurable hF'.aestronglyMeasurable]
  have e2 : ∫ p, F' p ∂(P.map fun ω => (Y ω, b ω)).prod (P.map A) = ∫ ω, b ω * h (Y ω) ∂P := by
    have hs : StronglyMeasurable fun q : E × ℝ => q.2 * h q.1 := measurable_snd.stronglyMeasurable.mul (hh.comp_measurable measurable_fst)
    rw [integral_prod _ hi3]
    simp only [F', integral_const_mul]
    exact integral_map hZm.aemeasurable hs.aestronglyMeasurable
  rw [hset, hset, e1, e2]

end Phi44Eps.Proofs.TwoSided
