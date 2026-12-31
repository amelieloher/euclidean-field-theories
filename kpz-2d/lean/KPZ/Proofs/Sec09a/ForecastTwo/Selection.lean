module

public import KPZ.Defs.Sec09a.Setting
import KPZ.Proofs.Sec09a.Box.Select
import Mathlib.Topology.Order.Compact

/-!
# Choosing a listed square and exterior endpoints

For Step 2 of the proof of Lemma 9.11, use measurable versions of the random lists.
An exterior choice within one unit of the maximum suffices. Countable dense
subsets of the compact endpoint domains give a measurable choice with this
error and with only countably many possible endpoints.
-/

open Filter MeasureTheory Set
open scoped ENNReal

namespace KPZ

private abbrev Lattice := Fin 2 → ℤ

private theorem measurable_first {Ω : Type*} [MeasurableSpace Ω]
    (good : ℕ → Ω → Prop) (hg : ∀ j, MeasurableSet {ω | good j ω}) :
    ∃ j : Ω → ℕ, Measurable j ∧ ∀ ω, (∃ i, good i ω) → good (j ω) ω := by
  classical
  let j (ω : Ω) : ℕ := if h : ∃ i, good i ω then Nat.find h else 0
  have hc : ∀ ω, (∃ i, good i ω) → good (j ω) ω := by
    intro ω h
    simpa only [j, dite_eq_left h] using Nat.find_spec h
  have hm : Measurable j := by
    apply measurable_to_countable'
    intro n
    have hpre : j ⁻¹' {n} =
        ({ω | good n ω} ∩ ⋂ l < n, {ω | ¬ good l ω}) ∪
          (if n = 0 then (⋃ l, {ω | good l ω})ᶜ else ∅) := by
      ext ω
      by_cases h : ∃ i, good i ω
      · have hall : ω ∈ ⋃ l, {ω | good l ω} := by simpa only [mem_iUnion, mem_ofPred_eq] using h
        have hnone : ω ∉ (if n = 0 then (⋃ l, {ω | good l ω})ᶜ else ∅) := by
          split
          · exact not_not_intro hall
          · exact notMem_empty _
        simp only [mem_preimage, mem_singleton_iff, j, dite_eq_left h, mem_union, hnone, or_false,
          mem_inter_iff, mem_iInter, mem_ofPred_eq]
        exact ⟨fun h' => h' ▸ ⟨Nat.find_spec h, fun l hl => Nat.find_min h hl⟩,
          fun ⟨hh, hmin⟩ => le_antisymm (Nat.find_min' h hh)
            (le_of_not_gt fun hlt => hmin _ hlt (Nat.find_spec h))⟩
      · have hng : ¬good n ω := fun hh => h ⟨n, hh⟩
        have hall : ω ∉ ⋃ l, {ω | good l ω} := by simpa only [mem_iUnion, mem_ofPred_eq] using h
        by_cases hn : n = 0
        · simp only [mem_preimage, mem_singleton_iff, j, dite_eq_right h, hn, mem_union, ite_true,
            mem_compl_iff, hall, not_false_eq_true, or_true]
        · simp only [mem_preimage, mem_singleton_iff, j, dite_eq_right h, hn, mem_union, ite_false,
            mem_empty_iff_false, or_false, mem_inter_iff, mem_ofPred_eq, hng, false_and,
            Ne.symm hn]
    rw [hpre]
    exact ((hg n).inter (MeasurableSet.iInter fun l => MeasurableSet.iInter fun _ => (hg l).compl)).union
      (by split; exacts [(MeasurableSet.iUnion hg).compl, MeasurableSet.empty])
  exact ⟨j, hm, hc⟩

/-- A list given by its events up to null sets admits a measurable version of the
same size bound, with empty lists replaced by one fixed square when allowed. -/
public theorem forecastTwo_fill_list {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {m : MeasurableSpace Ω} {K : Ω → Finset (Fin 2 → ℤ)} {b : ℝ} (hb : 1 ≤ b)
    (hK : IsRandomFinsetIn P m K) (hcard : ∀ ω, ((K ω).card : ℝ) ≤ b) :
    ∃ K' : Ω → Finset (Fin 2 → ℤ), Measurable[m] K' ∧
      (∀ ω, (K' ω).Nonempty ∧ ((K' ω).card : ℝ) ≤ b) ∧
      ∀ᵐ ω ∂P, K ω ⊆ K' ω := by
  classical
  obtain ⟨F, hF⟩ := exists_surjective_nat (Finset Lattice)
  choose A hA hAe using hK
  obtain ⟨j, hj, hj'⟩ := @measurable_first Ω m
    (fun n ω => ω ∈ A (F n)) (fun n => hA (F n))
  let fallback : Finset Lattice := {0}
  let fill (S : Finset Lattice) :=
    if S.Nonempty ∧ (S.card : ℝ) ≤ b then S else fallback
  refine ⟨fill ∘ F ∘ j, (measurable_of_countable fill).comp
    ((measurable_of_countable F).comp hj), ?_, ?_⟩
  · intro ω
    dsimp only [Function.comp_apply, fill]
    split
    · assumption
    · exact ⟨Finset.singleton_nonempty _, by simpa only [fallback, Finset.card_singleton,
        Nat.cast_one] using hb⟩
  · filter_upwards [ae_all_iff.mpr hAe] with ω hω
    obtain ⟨n, hn⟩ := hF (K ω)
    have hmem : ω ∈ A (F n) := (show (K ω = F n) = (ω ∈ A (F n)) from hω (F n)) ▸ hn.symm
    have hEq : K ω = F (j ω) :=
      (show (K ω = F (j ω)) = (ω ∈ A (F (j ω))) from hω _).symm ▸ hj' ω ⟨n, hmem⟩
    change K ω ⊆ fill (F (j ω))
    rw [← hEq]
    by_cases hne : (K ω).Nonempty
    · simp [fill, hne, hcard]
    · simp [Finset.not_nonempty_iff_eq_empty.mp hne]

private theorem continuous_square_isCompact (c : Plane) (r : ℝ) (hr : 0 ≤ r) :
    IsCompact (closedSquare c r) := by
  apply (isCompact_closedBall c r).of_isClosed_subset
  · have H : closedSquare c r = ⋂ j : Fin 2, {x : Plane | |x j - c j| ≤ r / 2} := by
      ext x
      simp only [closedSquare, mem_ofPred_eq, mem_iInter]
    rw [H]
    exact isClosed_iInter fun j =>
      isClosed_le (((PiLp.continuous_apply 2 _ j).sub continuous_const).abs) continuous_const
  · intro x hx
    have hsq (j : Fin 2) : (x j - c j) ^ 2 ≤ (r / 2) ^ 2 := by
      rw [← sq_abs (x j - c j)]
      exact pow_le_pow_left₀ (abs_nonneg _) (hx j) _
    apply Metric.mem_closedBall.mpr
    rw [dist_eq_norm]
    have hn : ‖x - c‖ ^ 2 ≤ r ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, PiLp.sub_apply, PiLp.sub_apply]
      nlinarith only [hsq 0, hsq 1, sq_nonneg r]
    exact le_of_sq_le_sq hn hr

/-- A listed square and a pair within the exterior domains can be selected
within one unit of all the competing exterior values. -/
public theorem forecastTwo_select {Ω : Type} {mΩ m : MeasurableSpace Ω} {P : @Measure Ω mΩ}
    {K : Ω → Finset (Fin 2 → ℤ)} (hK : Measurable[m] K) (hk : ∀ ω, (K ω).Nonempty)
    {r D : ℝ} (hr : 0 ≤ r) (hD : 0 ≤ D) (c : (Fin 2 → ℤ) → Plane)
    (G : Plane × Plane → Ω → ℝ) (hcG : ∀ ω, Continuous fun p => G p ω)
    (hmG : ∀ p : Plane × Plane, ∃ f : Ω → ℝ, Measurable[m] f ∧ G p =ᵐ[P] f) :
    ∃ j : Ω → (Fin 2 → ℤ) × ℕ, Measurable[m] j ∧
      ∃ pts : (Fin 2 → ℤ) × ℕ → Plane × Plane,
        (∀ l, (pts l).1 ∈ closedSquare (c l.1) r ∧ (pts l).2 ∈ Metric.closedBall (c l.1) (D * r)) ∧
        ∀ᵐ ω ∂P, (j ω).1 ∈ K ω ∧
          ∀ l ∈ K ω, ∀ x ∈ closedSquare (c l) r, ∀ y ∈ Metric.closedBall (c l) (D * r),
            G (x, y) ω ≤ G (pts (j ω)) ω + 1 := by
  classical
  let U (l : Lattice) := closedSquare (c l) r ×ˢ Metric.closedBall (c l) (D * r)
  have hc (l : Lattice) : c l ∈ closedSquare (c l) r := fun j => by
    simp only [sub_self, abs_zero]; positivity
  have hne (l : Lattice) : (U l).Nonempty :=
    ⟨(c l, c l), hc l, Metric.mem_closedBall_self (mul_nonneg hD hr)⟩
  have hcompact (l : Lattice) : IsCompact (U l) :=
    (continuous_square_isCompact _ _ hr).prod (isCompact_closedBall _ _)
  choose seq hseq hdense using fun l => Box.exists_dense_seq_exceed (U l) (hne l)
  let pts (p : Lattice × ℕ) := seq p.1 p.2
  obtain ⟨E, hE⟩ := exists_surjective_nat (Lattice × ℕ)
  choose f hfm hfae using fun l => hmG (pts l)
  let good (n : ℕ) (ω : Ω) := (E n).1 ∈ K ω ∧
    ∀ q : Lattice × ℕ, q.1 ∈ K ω → f q ω ≤ f (E n) ω + 1
  have hmem (l : Lattice) : MeasurableSet[m] {ω | l ∈ K ω} :=
    hK (t := {F | l ∈ F}) MeasurableSet.of_discrete
  have hg (n : ℕ) : MeasurableSet[m] {ω | good n ω} := by
    change MeasurableSet[m] ({ω | (E n).1 ∈ K ω} ∩
      {ω | ∀ q : Lattice × ℕ, q.1 ∈ K ω → f q ω ≤ f (E n) ω + 1})
    refine (hmem _).inter ?_
    rw [Set.ofPred_forall]
    apply MeasurableSet.iInter
    intro q
    have hh := (hmem q.1).compl.union (measurableSet_le (hfm q) ((hfm (E n)).add_const 1))
    simp only [imp_iff_not_or, Set.ofPred_or]
    change MeasurableSet[m] ({ω | q.1 ∈ K ω}ᶜ ∪ {ω | f q ω ≤ f (E n) ω + 1})
    exact hh
  obtain ⟨n, hnm, hng⟩ := @measurable_first Ω m good hg
  refine ⟨E ∘ n, (measurable_of_countable E).comp hnm, pts, fun l => hseq _ _, ?_⟩
  filter_upwards [ae_all_iff.mpr hfae] with ω hfω
  have hbound : BddAbove {v : ℝ | ∃ l ∈ K ω, ∃ p ∈ U l, v = G p ω} := by
    have himage : {v : ℝ | ∃ l ∈ K ω, ∃ p ∈ U l, v = G p ω} =
        (fun p => G p ω) '' (⋃ l ∈ K ω, U l) := by
      ext v
      simp only [mem_ofPred_eq, mem_image, mem_iUnion]
      exact ⟨fun ⟨l, hl, p, hp, heq⟩ => ⟨p, ⟨l, hl, hp⟩, heq.symm⟩,
        fun ⟨p, ⟨l, hl, hp⟩, heq⟩ => ⟨l, hl, p, hp, heq.symm⟩⟩
    rw [himage]
    exact ((K ω).isCompact_biUnion fun l _ => hcompact l).bddAbove_image (hcG ω).continuousOn
  let T := {v : ℝ | ∃ q : Lattice × ℕ, q.1 ∈ K ω ∧ v = f q ω}
  have hT : BddAbove T := hbound.mono (by
    rintro v ⟨q, hq, rfl⟩
    exact ⟨q.1, hq, pts q, hseq _ _, (hfω q).symm⟩)
  obtain ⟨l, hl⟩ := hk ω
  have hneT : T.Nonempty := ⟨f (l, 0) ω, (l, 0), hl, rfl⟩
  obtain ⟨w, hw, hw'⟩ := exists_lt_of_lt_csSup hneT (show sSup T - 1 < sSup T by linarith)
  obtain ⟨q, hq, heq⟩ := hw
  obtain ⟨j, hj⟩ := hE q
  have hjgood : good j ω := by
    refine ⟨hj.symm ▸ hq, fun q' hq' => ?_⟩
    have hle := le_csSup hT (show f q' ω ∈ T from ⟨q', hq', rfl⟩)
    rw [hj, ← heq]
    linarith
  obtain ⟨hlisted, hmax⟩ := hng ω ⟨j, hjgood⟩
  refine ⟨hlisted, fun l hl' x hx y hy => le_of_not_gt fun hv => ?_⟩
  obtain ⟨m, hm⟩ := hdense l (fun p => G p ω) (hcG ω) _ ⟨(x, y), ⟨hx, hy⟩, hv⟩
  have hcand := hmax (l, m) hl'
  rw [← hfω (l, m), ← hfω (E (n ω))] at hcand
  exact (not_lt_of_ge hcand) hm

end KPZ
