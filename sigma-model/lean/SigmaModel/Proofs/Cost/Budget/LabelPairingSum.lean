module

public import SigmaModel.Statements.Cost.Lifted
public import SigmaModel.Proofs.Cost.Budget.BoxPairingTools

/-! The finite sum of conditional pairings of copied lift differences, L4915. -/

public section

open MeasureTheory
open scoped InnerProductSpace ENNReal

namespace SigmaModel

open FormCalc CostBudget

theorem CostLabelPairingSum.proof : CostLabelPairingSum.Stmt := by
  intro n R d N _ _ β _ Q
  dsimp only
  intro v hv hvn hb V U hV hU a ha
  classical
  by_cases hn : 0 < n
  · obtain ⟨C, hC⟩ := hb
    let ν := torusLaw β R R n
    let f (i : Fin N) (η : Config (Site R R) n) :=
      Real.sqrt (v η) * ⟪boxCls β Q V η, boxCls β Q (U i) η⟫_ℝ
    have hf (i : Fin N) : Integrable (f i) ν := by
      apply (boxCls_pair_integrable (Q := Q) hn (U i) V (hU i) hV).bdd_mul
        (c := Real.sqrt C)
        (Real.continuous_sqrt.measurable.comp hv).aestronglyMeasurable
      exact Filter.Eventually.of_forall fun η => by
        change ‖Real.sqrt (v η)‖ ≤ Real.sqrt C
        rw [Real.norm_of_nonneg (Real.sqrt_nonneg _)]
        exact Real.sqrt_le_sqrt (hC η)
    have he : (fun η => Real.sqrt (v η) *
        ⟪boxCls β Q V η, boxCls β Q (fun η I => ∑ i, U i η I) η⟫_ℝ) =ᵐ[ν]
        fun η => ∑ i, f i η := by
      filter_upwards [ae_all_iff.2 (fun i => boxArr_memLp_ae (Q := Q) hn (U i) (hU i))]
        with η hη
      have hcls : boxCls β Q (fun η I => ∑ i, U i η I) η =
          ∑ i, boxCls β Q (U i) η := by
        unfold boxCls
        exact cls_finsetSum Finset.univ (fun i => boxArr Q (U i) η) (fun i _ => hη i)
      rw [hcls, inner_sum, Finset.mul_sum]
    unfold costBoxPairing
    rw [integral_congr_ae he, integral_finsetSum _ (fun i _ => hf i)]
    exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ha i)
  · have hn0 : n = 0 := by omega
    subst n
    have : IsEmpty (Config (Site R R) 0) := ⟨fun q => by
      have hq := (q 0).property
      have hz : ((q 0 : Sph 0) : Amb 0) = 0 := Subsingleton.elim _ _
      rw [hz] at hq
      simp at hq⟩
    have hν : torusLaw β R R 0 = 0 := Measure.eq_zero_of_isEmpty _
    have ha' (i : Fin N) : 0 ≤ a i := (abs_nonneg _).trans (ha i)
    simp only [costBoxPairing, hν, integral_zero_measure, abs_zero]
    exact Finset.sum_nonneg fun i _ => ha' i

end SigmaModel
