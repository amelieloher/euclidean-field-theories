module

public import SigmaModel.Statements.Tilt.Shared
public import SigmaModel.Proofs.Hist.RunLaw.Recovery

/-!
# Combinatorial and numerical steps for the assembly of `TiltWordCoupling`
-/

@[expose] public section

open MeasureTheory ProbabilityTheory SigmaModel.Compact SigmaModel.Tilt SigmaModel.Hist
open scoped ENNReal

namespace SigmaModel.Tilt.WordAsm

section comb
variable {X Y B J : Type} [Fintype X] [Fintype Y] [Fintype B] [DecidableEq B]
  [Fintype J] [LinearOrder J] {n : ℕ}

omit [Fintype X] [Fintype Y] [Fintype B] in
/-- The component of a label in a finite set of labels, for the squared patch graph. -/
theorem exists_component {block : X → B} {obs : Y → B}
    (rules : J → MoveRule X Y B block obs n) (F : Finset J) {j : J} (hj : j ∈ F) :
    ∃ A ⊆ F, j ∈ A ∧ Hist.connected rules A ∧
      ∀ a ∈ F, ∀ x ∈ Hist.neighbours rules a, x ∈ Hist.neighbourhood rules A → a ∈ A := by
  classical
  let E : J → J → Prop := fun a b => a ∈ F ∧ b ∈ F ∧ squareAdjacent rules a b
  let A := F.filter fun k => Relation.ReflTransGen E j k
  have hA : ∀ k, k ∈ A ↔ k ∈ F ∧ Relation.ReflTransGen E j k := fun k => Finset.mem_filter
  have hjj : j ∈ A := (hA j).mpr ⟨hj, .refl⟩
  have key : ∀ a, Relation.ReflTransGen E j a → Relation.ReflTransGen
      (fun a b => a ∈ A ∧ b ∈ A ∧ squareAdjacent rules a b) j a ∧ a ∈ A := by
    intro a h
    induction h with
    | refl => exact ⟨.refl, hjj⟩
    | tail h hab ih =>
      have hb := (hA _).mpr ⟨hab.2.1, h.tail hab⟩
      exact ⟨ih.1.tail ⟨ih.2, hb, hab.2.2⟩, hb⟩
  refine ⟨A, Finset.filter_subset _ _, hjj, ⟨⟨j, hjj⟩, fun a ha b hb => ?_⟩, fun a ha x hxa hxA => ?_⟩
  · exact (HistoryRunLaw.reach_symm (key a ((hA a).mp ha).2).1).trans (key b ((hA b).mp hb).2).1
  · obtain ⟨k, hk, hxk⟩ := Finset.mem_biUnion.mp hxA
    obtain ⟨hkF, hjk⟩ := (hA k).mp hk
    exact (hA a).mpr ⟨ha, hjk.tail ⟨hkF, ha, x, Finset.mem_inter.mpr ⟨hxk, hxa⟩⟩⟩

variable (d : StepData X Y B J n)

omit [Fintype X] [Fintype Y] [Fintype B] [Fintype J] in
theorem mem_failuresOf (l : List (Attempt d.rules)) (j : J) :
    j ∈ failuresOf d l ↔ ∃ a ∈ l, a.2.isSome = true ∧ a.1 = j := by
  unfold failuresOf
  simp only [List.mem_toFinset, List.mem_map, List.mem_filter]
  constructor
  · rintro ⟨a, ⟨h1, h2⟩, h3⟩; exact ⟨a, h1, h2, h3⟩
  · rintro ⟨a, h1, h2, h3⟩; exact ⟨a, ⟨h1, h2⟩, h3⟩

omit [Fintype X] [Fintype Y] [Fintype B] in
/-- The failed labels of a valid word are those of its attempts. -/
theorem failures_eq (g : d.Word) (hg : g.Valid) : g.1.failures = failuresOf d g.attempts := by
  ext j
  rw [mem_failuresOf]
  unfold Hist.Shape.failures Hist.Word.attempts
  simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, List.mem_ofFn]
  constructor
  · rintro ⟨i, h1, h2⟩
    exact ⟨g.attempt i, ⟨i, rfl⟩, ((hg.2.1 i).2.1).trans h1, h2⟩
  · rintro ⟨a, ⟨i, rfl⟩, h1, h2⟩
    exact ⟨i, ((hg.2.1 i).2.1).symm.trans h1, h2⟩

omit [Fintype X] [Fintype Y] [Fintype B] [Fintype J] in
/-- An observation in no patch of a failed label keeps its value. -/
theorem run_untouched (hl : ∀ j, (d.rules j).Local) (l : List (Attempt d.rules)) (y : Y)
    (h : ∀ a ∈ failuresOf d l, d.obsBlock y ∉ (d.rules a).patch) (r : State X Y n) :
    (runState r l).2 y = r.2 y := by
  induction l generalizing r with
  | nil => rfl
  | cons a l ih =>
    have h1 : ∀ j ∈ failuresOf d l, d.obsBlock y ∉ (d.rules j).patch := by
      intro j hj
      obtain ⟨c, hc, h2⟩ := (mem_failuresOf d l j).mp hj
      exact h j ((mem_failuresOf d _ j).mpr ⟨c, List.mem_cons_of_mem _ hc, h2⟩)
    have h2 := ih h1 (attemptMap a r)
    refine Eq.trans h2 ?_
    obtain ⟨j, _ | mark⟩ := a
    · rfl
    · have h3 := h j ((mem_failuresOf d _ j).mpr ⟨⟨j, some mark⟩, List.mem_cons_self, rfl, rfl⟩)
      exact (hl j).2.2.1 r mark y fun hm => h3 ((hl j).1 hm)

end comb

/-- The margin: at most the inverse of the scaled discrepancy, on the event of a split. -/
theorem margin_moment {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {S : Set Ω} (hS : MeasurableSet S) {L x k : ℝ≥0∞} (hk : k ≤ x) (hx : x ≠ ∞)
    (h : μ S ≤ L * min 1 k) {a : ℝ} (ha1 : a < 1) (M : Ω → ℝ≥0∞)
    (hM : ∀ ω ∈ S, M ω = max 1 (2/x)) (hM' : ∀ ω ∉ S, M ω = 1) :
    ∫⁻ ω, (M ω)^a ∂μ ≤ 1 + 2 * L := by
  classical
  have h1 : ∀ ω, (M ω)^a ≤ 1 + S.indicator (fun _ => max 1 (2/x)) ω := by
    intro ω
    by_cases hω : ω ∈ S
    · rw [hM ω hω, Set.indicator_of_mem hω]
      refine le_trans ?_ le_add_self
      calc (max 1 (2/x))^a ≤ (max 1 (2/x))^(1:ℝ) :=
            ENNReal.rpow_le_rpow_of_exponent_le (le_max_left _ _) ha1.le
        _ = _ := ENNReal.rpow_one _
    · rw [hM' ω hω, Set.indicator_of_notMem hω, ENNReal.one_rpow, add_zero]
  refine (lintegral_mono h1).trans ?_
  rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
    lintegral_indicator hS, lintegral_const, Measure.restrict_apply_univ]
  refine add_le_add le_rfl ?_
  calc max 1 (2/x) * μ S ≤ max 1 (2/x) * (L * min 1 x) := by
        gcongr
        exact h.trans (by gcongr)
    _ = L * (max 1 (2/x) * min 1 x) := by ring
    _ ≤ L * 2 := by
        gcongr
        by_cases h0 : x = 0
        · subst h0; simp
        rcases le_total x 1 with hx1 | hx1
        · rw [min_eq_right hx1, max_mul_of_nonneg _ _ zero_le, ENNReal.div_mul_cancel h0 hx]
          simp only [one_mul]
          exact max_le (hx1.trans (by norm_num)) le_rfl
        · rw [min_eq_left hx1, mul_one]
          refine max_le (by norm_num) ?_
          rw [ENNReal.div_le_iff h0 hx]
          calc (2:ℝ≥0∞) = 2*1 := (mul_one _).symm
            _ ≤ 2*x := by gcongr
    _ = 2 * L := mul_comm _ _

end SigmaModel.Tilt.WordAsm
