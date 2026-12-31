module

public import KPZ.Statements.SHF.Fluctuations
import KPZ.Proofs.SHF.Fluctuations.Removal.Ends

/-!
# Lemma 6.1 of the SHF paper: a removal changes the gain by at most a constant in `L^p`

Source: `paper-shf/sections/06-fluctuations.tex:11-23` (Lemma 6.1 `l.rem` and its proof).

The constant is `C(p) = 2 C₁(p) + C₋(p)`, where `C₋(p)` is the constant of the inverse moments
`E[Ξ^{-p}] ≤ C₋(p)` of the junction estimate (`KPZ.SHF.junction`) and
`C₁(p) = max(p, 1) (1 + C₋(1))` bounds one removal in `L^p` (`RemovalChain.one_step`). The removals
at the ends are chains of single removals (`RemovalChain.left_small`, `right_small`, `left_large`,
`right_large`), with Minkowski's inequality.
-/

public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace KPZ.SHF

open RemovalChain

/-- **Lemma 6.1 (`l.rem`)**: a removal changes the gain by at most a constant in `L^p`, and the
removals at the ends by `C(p)(1 + log(1/b))` (`b < 1`) and `C(p) b` (`b > 1`). -/
theorem removalBound : RemovalBound.Stmt := by
  intro η V' hV'
  refine ⟨fun p => 2 * oneConst η V' p + invConst η V' p,
    fun p => by linarith [oneConst_pos η V' p, invConst_pos η V' p], ?_⟩
  intro d v hW Ω _ P _ ξ hξ μ hμ I s t hI hst p hp
  have hμ' : IsProbabilityMeasure μ := hμ
  obtain ⟨hIm, hIb⟩ : MeasurableSet I ∧ Bornology.IsBounded I := by
    obtain ⟨J, hJ, rfl⟩ := hI
    exact ⟨MeasurableSet.sUnion J.finite_toSet.countable (fun K hK => (hJ K hK).1.measurableSet),
      (Bornology.isBounded_sUnion J.finite_toSet).2 (fun K hK => (hJ K hK).2)⟩
  have h1 := oneConst_pos η V' p
  have h2 := invConst_pos η V' p
  have hC1 : oneConst η V' p ≤ 2 * oneConst η V' p + invConst η V' p := by linarith
  have hC2 : invConst η V' p ≤ 2 * oneConst η V' p + invConst η V' p := by linarith
  dsimp only
  refine ⟨fun a b hsa hab hbt h4 => ?_, fun b hb0 hb1 hst2 => ?_, fun b hb hst2 => ?_⟩
  · obtain ⟨hA, hB⟩ := one_step (μ := μ) (η := η) hV' hW hξ hIm hIb hst hsa hab hbt h4 hp
    exact ⟨hA.trans (ENNReal.ofReal_le_ofReal hC1), hB.trans (ENNReal.ofReal_le_ofReal hC2)⟩
  · have hlog : 0 ≤ 1 + Real.log (1 / b) := by
      have : 0 ≤ Real.log (1 / b) := Real.log_nonneg (by rw [le_div_iff₀ hb0]; linarith)
      linarith
    have hmono : oneConst η V' p * (1 + Real.log (1 / b)) ≤
        (2 * oneConst η V' p + invConst η V' p) * (1 + Real.log (1 / b)) :=
      mul_le_mul_of_nonneg_right hC1 hlog
    exact ⟨(left_small (μ := μ) hV' hW hξ hIm hIb hst2 hb0 hb1 hp).trans
        (ENNReal.ofReal_le_ofReal hmono),
      (right_small (μ := μ) hV' hW hξ hIm hIb hst2 hb0 hb1 hp).trans
        (ENNReal.ofReal_le_ofReal hmono)⟩
  · have hmono : oneConst η V' p * (2 * b) ≤ (2 * oneConst η V' p + invConst η V' p) * b := by
      nlinarith
    exact ⟨(left_large (μ := μ) hV' hW hξ hIm hIb hb hst2 hp).trans
        (ENNReal.ofReal_le_ofReal hmono),
      (right_large (μ := μ) hV' hW hξ hIm hIb hb hst2 hp).trans
        (ENNReal.ofReal_le_ofReal hmono)⟩

end KPZ.SHF
