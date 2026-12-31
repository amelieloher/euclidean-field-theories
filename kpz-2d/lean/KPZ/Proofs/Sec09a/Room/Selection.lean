module

public import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import KPZ.Proofs.Foundations.Probability.MeasurableArgmax
import Mathlib.Data.Fintype.EquivFin

/-!
# Many good offsets and measurable selection

Use the average positive shortfall to select the best half of the offsets
(Step 3 of the proof of Lemma 9.15).
-/

open Filter MeasureTheory Set

namespace KPZ.Room

/-- At least half the values have shortfall no greater than twice the
mean positive shortfall. -/
public theorem best_half {n : ℕ} (hn : 0 < n) (v : Fin (2 * n) → ℝ) (a : ℝ) :
    ∃ e : Fin n ↪ Fin (2 * n), ∀ j,
      a - (∑ i, max (a - v i) 0) / (n : ℝ) ≤ v (e j) := by
  classical
  let δ := (∑ i, max (a - v i) 0) / (n : ℝ)
  let good := Finset.univ.filter fun i => a - δ ≤ v i
  let bad := Finset.univ.filter fun i => v i < a - δ
  have hc : good.card + bad.card = 2 * n := by
    have hu : good ∪ bad = Finset.univ := by
      ext i
      simp only [good, bad, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
        iff_true]
      exact le_or_gt _ _
    have hd : Disjoint good bad := Finset.disjoint_left.mpr fun i hi hi' =>
      (not_le_of_gt (Finset.mem_filter.mp hi').2) (Finset.mem_filter.mp hi).2
    rw [← Finset.card_union_of_disjoint hd, hu, Finset.card_univ, Fintype.card_fin]
  have hcard : n ≤ good.card := by
    by_contra! h
    have hbad : n ≤ bad.card := by omega
    have hne : bad.Nonempty := Finset.card_pos.mp (hn.trans_le hbad)
    have hδ : 0 ≤ δ := div_nonneg (Finset.sum_nonneg fun _ _ => le_max_right _ _) (Nat.cast_nonneg _)
    have hsum : (∑ i ∈ bad, δ) < ∑ i ∈ bad, max (a - v i) 0 := by
      apply Finset.sum_lt_sum_of_nonempty hne
      intro i hi
      have hh := (Finset.mem_filter.mp hi).2
      exact lt_max_of_lt_left (by linarith)
    have hsub : (∑ i ∈ bad, max (a - v i) 0) ≤ ∑ i, max (a - v i) 0 :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => le_max_right _ _)
    have hd : (n : ℝ) * δ = ∑ i, max (a - v i) 0 := by
      dsimp only [δ]
      rw [mul_div_cancel₀ _ (by positivity : (n : ℝ) ≠ 0)]
    rw [Finset.sum_const, nsmul_eq_mul] at hsum
    have hmono := mul_le_mul_of_nonneg_right (by exact_mod_cast hbad : (n : ℝ) ≤ bad.card) hδ
    exact (not_lt_of_ge (hd ▸ hmono)) (hsum.trans_le hsub)
  obtain ⟨e⟩ : Nonempty (Fin n ↪ good) := Function.Embedding.nonempty_of_card_le (by simpa using hcard)
  exact ⟨e.trans ⟨Subtype.val, Subtype.val_injective⟩, fun j => (Finset.mem_filter.mp (e j).2).2⟩

/-- A countable bounded score family has a measurable near-maximizer.
On outcomes with no upper bound, the selector still takes values in the
candidate type. -/
public theorem measurable_near_max {Ω ι : Type} [MeasurableSpace Ω] [MeasurableSpace ι]
    [Nonempty ι] [Countable ι] [MeasurableSingletonClass ι]
    (F : Ω → ι → ℝ) (hF : ∀ i, Measurable fun ω => F ω i)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ I : Ω → ι, Measurable I ∧
      ∀ ω, BddAbove (range (F ω)) → (⨆ i, F ω i) - δ < F ω (I ω) := by
  classical
  obtain ⟨e⟩ := Countable.exists_injective_nat ι
  let E : Ω → Set ι := fun ω => {i | (⨆ j, F ω j) - δ < F ω i}
  let G (ω : Ω) (i : ι) : ℝ := if i ∈ E ω then 1 else 0
  have hm (i : ι) : Measurable fun ω => G ω i :=
    measurable_const.ite (measurableSet_lt ((Measurable.iSup hF).sub_const δ) (hF i)) measurable_const
  have hG (ω : Ω) : ∃ i, ∀ j, G ω j ≤ G ω i := by
    by_cases h : (E ω).Nonempty
    · obtain ⟨i, hi⟩ := h
      refine ⟨i, fun j => ?_⟩
      simp only [G, ite_eq_left hi]
      split_ifs <;> norm_num
    · refine ⟨Classical.arbitrary ι, fun j => ?_⟩
      have he (i : ι) : i ∉ E ω := fun hi => h ⟨i, hi⟩
      simp only [G, ite_eq_right (he _), le_rfl]
  obtain ⟨I, hI, hmax, _⟩ := Foundations.measurableArgmax.2 Ω ι ⟨e, ‹Function.Injective e›⟩ G hm hG
  refine ⟨I, hI, fun ω _ => ?_⟩
  obtain ⟨j, hj⟩ := exists_lt_of_lt_ciSup
    (show (⨆ i, F ω i) - δ < ⨆ i, F ω i from sub_lt_self _ hδ)
  have hh := hmax ω j
  change j ∈ E ω at hj
  change I ω ∈ E ω
  by_contra! h
  norm_num [G, hj, h] at hh

end KPZ.Room
