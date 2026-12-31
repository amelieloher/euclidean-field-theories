module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs

/-! Finite sums and iterated integral transport for WeightTranslation (L1481–L1486, L1752). -/

public section

open MeasureTheory

namespace SigmaModel.ExpTranslation

/-- Reindex a finite sum of iterated integrals using measure-transporting equivalences. -/
theorem sumIntegral_reindex {E I I' H H' J J' : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E]
    [Fintype I] [Fintype I'] [MeasurableSpace H] [MeasurableSpace H']
    [MeasurableSpace J] [MeasurableSpace J'] (e : I ≃ I')
    (u : H ≃ᵐ H') (v : J ≃ᵐ J') (μ : Measure H) (μ' : Measure H')
    (ν : Measure J) (ν' : Measure J') (hu : μ.map u = μ') (hv : ν.map v = ν')
    (f : I → H → J → E) (g : I' → H' → J' → E)
    (hg : ∀ i x y, g (e i) (u x) (v y) = f i x y) :
    (∑ i, ∫ x, ∫ y, g i x y ∂ν' ∂μ') = ∑ i, ∫ x, ∫ y, f i x y ∂ν ∂μ := by
  symm
  apply Fintype.sum_equiv e
  intro i
  rw [← hu, integral_map_equiv]
  apply integral_congr_ae
  filter_upwards [] with x
  rw [← hv, integral_map_equiv]
  apply integral_congr_ae
  filter_upwards [] with y
  exact (hg i x y).symm


/-- The universal finite set is independent of the enumeration instance. -/
theorem univ_reindex {I : Type*} {i j : Fintype I} :
    @Finset.univ I i = @Finset.univ I j := by
  ext x
  exact iff_of_true (@Finset.mem_univ I i x) (@Finset.mem_univ I j x)

end SigmaModel.ExpTranslation
