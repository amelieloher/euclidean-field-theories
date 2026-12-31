module

public import SigmaModel.Statements.Loc.Differences
public import SigmaModel.Proofs.Loc.Near.ShortBonds

/-! The good set of `LocDerivativeNear` (L2990–L3000). It is the intersection of
the local chord bounds, the absence of nearby marks, and the rooted sparsity events. -/

public section

open MeasureTheory

namespace SigmaModel.LocNear

variable {G : Type} [AddCommGroup G] [Fintype G] {n : ℕ} (T : Periods G)

theorem measurable_mark_pattern (ε u : ℝ) (I : Finset (EdgeOf G)) :
    MeasurableSet {q : Config G n | locMarks T q ε u = I} := by
  classical
  let E := fun e : EdgeOf G => {q : Config G n | ε * u / 2 < ‖T.diff q e‖}
  have hE (e : EdgeOf G) : MeasurableSet (E e) :=
    measurableSet_lt measurable_const (continuous_chord T e).measurable
  have heq : {q : Config G n | locMarks T q ε u = I} =
      ⋂ e : EdgeOf G, if e ∈ I then E e else (E e)ᶜ := by
    ext q
    simp only [Set.mem_ofPred_eq, Set.mem_iInter]
    constructor
    · intro h e
      by_cases he : e ∈ I
      · simpa [he, E, locMarks] using (h.symm ▸ he : e ∈ locMarks T q ε u)
      · have h' : e ∉ locMarks T q ε u := h.symm ▸ he
        simpa [he, E, locMarks] using h'
    · intro h
      ext e
      by_cases he : e ∈ I
      · have h' := h e
        simpa [E, locMarks, he] using h'
      · have h' := h e
        simpa [E, locMarks, he] using h'
  rw [heq]
  exact MeasurableSet.iInter fun e => by split <;> first | exact hE e | exact (hE e).compl

theorem measurable_sparse_failure (ε u b P : ℝ) (l : ℕ) (x : G) :
    MeasurableSet {q : Config G n | ¬ locSparseAt T (locMarks T q ε u) b P l x} := by
  classical
  have heq : {q : Config G n | ¬ locSparseAt T (locMarks T q ε u) b P l x} =
      ⋃ I : Finset (EdgeOf G), if locSparseAt T I b P l x then ∅
        else {q : Config G n | locMarks T q ε u = I} := by
    ext q
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion]
    constructor
    · intro h
      exact ⟨locMarks T q ε u, by simp [h]⟩
    · rintro ⟨I, h⟩
      split at h
      · exact h.elim
      · change locMarks T q ε u = I at h
        rwa [h]
  rw [heq]
  apply MeasurableSet.iUnion
  intro I
  split
  · exact MeasurableSet.empty
  · exact measurable_mark_pattern T ε u I

theorem sparse_event (μ : Measure (Config G n)) (ε u b P : ℝ) (l : ℕ)
    (S : Finset G) (m : ℝ)
    (h : ∀ x ∈ S, μ {q | ¬ locSparseAt T (locMarks T q ε u) b P l x} ≤ ENNReal.ofReal m) :
    ∃ good : Set (Config G n), MeasurableSet good ∧
      μ goodᶜ ≤ ENNReal.ofReal ((S.card : ℝ) * max m 0) ∧
      ∀ q ∈ good, ∀ x ∈ S, locSparseAt T (locMarks T q ε u) b P l x := by
  classical
  let bad := fun x : G => {q : Config G n | ¬ locSparseAt T (locMarks T q ε u) b P l x}
  refine ⟨(⋃ x ∈ S, bad x)ᶜ,
    (S.measurableSet_biUnion fun x _ => measurable_sparse_failure T ε u b P l x).compl, ?_, ?_⟩
  · rw [compl_compl]
    refine (measure_biUnion_finset_le _ _).trans ((Finset.sum_le_sum h).trans ?_)
    calc
      _ ≤ ∑ _x ∈ S, ENNReal.ofReal (max m 0) :=
        Finset.sum_le_sum fun _ _ => ENNReal.ofReal_le_ofReal (le_max_left _ _)
      _ = _ := by
        rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => le_max_right _ _)]
        simp
  · intro q hq x hx
    exact not_not.mp fun hfail => hq (Set.mem_iUnion₂.mpr ⟨x, hx, hfail⟩)

end SigmaModel.LocNear
