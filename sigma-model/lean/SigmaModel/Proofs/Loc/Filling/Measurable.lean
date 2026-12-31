module

public import SigmaModel.Statements.Loc.Filling
public import Mathlib.MeasureTheory.MeasurableSpace.Constructions

/-!
# Measurable short filling

`LocFill` (L2819-L2825, L2852) follows from strict feasibility. A countable dense
family of interior configurations suffices for the strict chord tests.
-/

public section

open Set

namespace SigmaModel

namespace LocFill

private theorem continuous_glue {X : Type*} [TopologicalSpace X] {v w n : ℕ}
    (A : Finset (Site v w)) {a : X → Config A n} {q : X → Config (Site v w) n}
    (ha : Continuous a) (hq : Continuous q) : Continuous (fun x => glue A (a x) (q x)) := by
  refine continuous_pi fun z => ?_
  by_cases hz : z ∈ A
  · simpa only [glue_of_mem _ _ hz, Function.comp_def] using (continuous_apply ⟨z, hz⟩).comp ha
  · simpa only [glue_of_notMem _ _ hz, Function.comp_def] using (continuous_apply z).comp hq

private theorem isOpen_short {X : Type*} [TopologicalSpace X] {v w n : ℕ}
    [NeZero v] [NeZero w] (A : Finset (Site v w)) (u : ℝ)
    {g : X → Config (Site v w) n} (hg : Continuous g) :
    IsOpen {x | ∀ e : EdgeOf (Site v w), e.1 ∈ A ∨ (Periods.square v w).tip e ∈ A →
      ‖(Periods.square v w).diff (g x) e‖ < u / 2} := by
  classical
  let T := Periods.square v w
  let E := {e : EdgeOf (Site v w) // e.1 ∈ A ∨ T.tip e ∈ A}
  have heq : {x | ∀ e : EdgeOf (Site v w), e.1 ∈ A ∨ T.tip e ∈ A →
      ‖T.diff (g x) e‖ < u / 2} = ⋂ e : E, {x | ‖T.diff (g x) e‖ < u / 2} := by
    ext x
    simp only [mem_ofPred_eq, mem_iInter]
    exact ⟨fun h e => h e e.property, fun h e he => h ⟨e, he⟩⟩
  change IsOpen {x | ∀ e : EdgeOf (Site v w), e.1 ∈ A ∨ T.tip e ∈ A →
    ‖T.diff (g x) e‖ < u / 2}
  rw [heq]
  refine isOpen_iInter_of_finite fun e => isOpen_lt ?_ continuous_const
  exact ((continuous_subtype_val.comp ((continuous_apply (T.tip e)).comp hg)).sub
    (continuous_subtype_val.comp ((continuous_apply e.val.1).comp hg))).norm

private theorem glue_diff_eq {v w n : ℕ} (T : Periods (Site v w))
    {A : Finset (Site v w)} (a : Config A n) {q q' : Config (Site v w) n}
    (h : EqOn q q' (T.locBoundary A)) (e : EdgeOf (Site v w))
    (he : e.1 ∈ A ∨ T.tip e ∈ A) :
    T.diff (glue A a q) e = T.diff (glue A a q') e := by
  have base : glue A a q e.1 = glue A a q' e.1 := by
    by_cases hx : e.1 ∈ A
    · rw [glue_of_mem _ _ hx, glue_of_mem _ _ hx]
    · rw [glue_of_notMem _ _ hx, glue_of_notMem _ _ hx]
      exact h ⟨hx, T.tip e, he.resolve_left hx, e.2, Or.inl rfl⟩
  have tip : glue A a q (T.tip e) = glue A a q' (T.tip e) := by
    by_cases hx : T.tip e ∈ A
    · rw [glue_of_mem _ _ hx, glue_of_mem _ _ hx]
    · rw [glue_of_notMem _ _ hx, glue_of_notMem _ _ hx]
      exact h ⟨hx, e.1, he.resolve_right hx, e.2, Or.inr rfl⟩
  simp only [Periods.diff, base, tip]

private theorem glue_agrees {v w n : ℕ} {A : Finset (Site v w)}
    {q q' : Config (Site v w) n} (h : EqOn q' q (A : Set (Site v w))ᶜ) :
    glue A (fun x => q' x) q = q' := by
  funext x
  by_cases hx : x ∈ A
  · exact glue_of_mem _ _ hx
  · rw [glue_of_notMem _ _ hx]
    exact (h hx).symm

end LocFill

open LocFill in
theorem LocFill.proof_of (h : LocFillFeasible.Stmt) : LocFill.Stmt := by
  classical
  intro n hn
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have : Nonempty (Sph n) :=
    (NormedSpace.sphere_nonempty.mpr (show (0 : ℝ) ≤ 1 by norm_num)).to_subtype
  obtain ⟨ε₀, hε₀, hh⟩ := h n hn
  refine ⟨ε₀, hε₀, ?_⟩
  intro v w _ _ hv hw ε u hε hε₁ hu hside A
  let T := Periods.square v w
  obtain ⟨d, hd⟩ := TopologicalSpace.exists_dense_seq (Config A n)
  let good (k : ℕ) (q : Config (Site v w) n) : Prop :=
    ∀ e : EdgeOf (Site v w), e.1 ∈ A ∨ T.tip e ∈ A →
      ‖T.diff (glue A (d k) q) e‖ < u / 2
  have hopen (k : ℕ) : IsOpen {q | good k q} :=
    isOpen_short A u (continuous_glue A continuous_const continuous_id)
  let p (k : ℕ) (q : Config (Site v w) n) : Prop := good k q ∨ ¬ ∃ j, good j q
  have hex (q : Config (Site v w) n) : ∃ k, p k q := by
    by_cases hq : ∃ k, good k q
    · obtain ⟨k, hk⟩ := hq
      exact ⟨k, Or.inl hk⟩
    · exact ⟨0, Or.inr hq⟩
  let fill (q : Config (Site v w) n) := glue A (d (Nat.find (hex q))) q
  refine ⟨fill, ?_, ?_, ?_⟩
  · refine Measurable.find (f := fun k q => glue A (d k) q) (p := p) ?_ ?_ hex
    · exact fun _ => (continuous_glue A continuous_const continuous_id).measurable
    · intro k
      have heq : {q | ∃ j, good j q} = ⋃ j, {q | good j q} := by
        ext q
        simp only [mem_ofPred_eq, mem_iUnion]
      apply (hopen k).measurableSet.union
      change MeasurableSet ({q | ∃ j, good j q}ᶜ)
      rw [heq]
      exact (MeasurableSet.iUnion fun j => (hopen j).measurableSet).compl
  · intro x hx q q' hqq'
    have hgood (k : ℕ) : good k q ↔ good k q' := by
      refine ⟨fun h e he => ?_, fun h e he => ?_⟩
      · rw [← glue_diff_eq T (d k) hqq' e he]
        exact h e he
      · rw [glue_diff_eq T (d k) hqq' e he]
        exact h e he
    have hfind : Nat.find (hex q) = Nat.find (hex q') :=
      Nat.find_congr' (fun {k} => (hgood k).or (exists_congr hgood).not)
    simp only [fill, glue_of_mem _ _ hx, hfind]
  · intro q hq
    obtain ⟨q', hq', hshort⟩ := hh v w hv hw ε u hε hε₁ hu hside A q hq
    have hgood : ∃ k, good k q := by
      apply hd.exists_mem_open (isOpen_short A u (continuous_glue A continuous_id continuous_const))
      refine ⟨fun x => q' x, ?_⟩
      intro e he
      change ‖T.diff (glue A (fun x => q' x) q) e‖ < u / 2
      rw [glue_agrees hq']
      exact hshort e he
    refine ⟨fun x hx => glue_of_notMem _ _ hx, ?_⟩
    exact (Nat.find_spec (hex q)).resolve_right (not_not_intro hgood)

end SigmaModel
