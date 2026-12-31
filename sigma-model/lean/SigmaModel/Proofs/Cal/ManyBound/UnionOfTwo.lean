module

public import Mathlib.MeasureTheory.Measure.Real

/-!
# Sets covered by two random sets
A general bound, used for `CalManyBound`, P2:L4780–4793: if each of two random finite sets
contains a given set V with probability at most q to the power 2|V|, then their union contains U
with probability at most (2q) to the power |U|. Nothing is assumed on their joint law.
-/

public section

open MeasureTheory

namespace SigmaModel.CalManyBound

/-- A set of labels each of which lies in one of two random sets, each of which contains a given
set V with probability at most q to the power 2|V|. -/
theorem union_of_two {Z J : Type*} [MeasurableSpace Z] [DecidableEq J] (μ : Measure Z)
    [IsFiniteMeasure μ] (F G : Z → Finset J) {q : ℝ} (hq : 0 ≤ q) (hq1 : q ≤ 1)
    (hF : ∀ V : Finset J, μ.real {z | V ⊆ F z} ≤ q ^ (2 * V.card))
    (hG : ∀ V : Finset J, μ.real {z | V ⊆ G z} ≤ q ^ (2 * V.card)) (U : Finset J) :
    μ.real {z | U ⊆ F z ∪ G z} ≤ (2 * q) ^ U.card := by
  have hsub : {z | U ⊆ F z ∪ G z} ⊆
      ⋃ V ∈ U.powerset, {z | V ⊆ F z ∧ U \ V ⊆ G z} := by
    intro z hz
    refine Set.mem_iUnion₂.mpr ⟨U ∩ F z,
      Finset.mem_powerset.mpr Finset.inter_subset_left, Finset.inter_subset_right, fun j hj => ?_⟩
    rw [Finset.mem_sdiff, Finset.mem_inter] at hj
    exact (Finset.mem_union.mp (hz hj.1)).resolve_left fun h => hj.2 ⟨hj.1, h⟩
  have hterm : ∀ V ∈ U.powerset, μ.real {z | V ⊆ F z ∧ U \ V ⊆ G z} ≤ q ^ U.card := by
    intro V hV
    have hcard := Finset.card_sdiff_add_card_eq_card (Finset.mem_powerset.mp hV)
    rcases le_or_gt U.card (2 * V.card) with h | h
    · have h1 : {z | V ⊆ F z ∧ U \ V ⊆ G z} ⊆ {z | V ⊆ F z} := fun z hz => hz.1
      exact (measureReal_mono h1 (measure_ne_top _ _)).trans
        ((hF V).trans (pow_le_pow_of_le_one hq hq1 h))
    · have h1 : {z | V ⊆ F z ∧ U \ V ⊆ G z} ⊆ {z | U \ V ⊆ G z} := fun z hz => hz.2
      exact (measureReal_mono h1 (measure_ne_top _ _)).trans
        ((hG (U \ V)).trans (pow_le_pow_of_le_one hq hq1 (by omega)))
  refine (measureReal_mono hsub (measure_ne_top _ _)).trans
    ((measureReal_biUnion_finset_le _ _).trans ?_)
  refine (Finset.sum_le_sum hterm).trans (le_of_eq ?_)
  rw [Finset.sum_const, Finset.card_powerset, nsmul_eq_mul, mul_pow, Nat.cast_pow,
    Nat.cast_ofNat]

end SigmaModel.CalManyBound
