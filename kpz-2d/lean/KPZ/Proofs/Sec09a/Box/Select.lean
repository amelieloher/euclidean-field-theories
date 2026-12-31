module

public import KPZ.Defs.Plane
import Mathlib.Topology.Separation.CompletelyRegular
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real

/-!
# Lemma 9.4: measurable choice of a point of a square

Source: Section 9.2 ("attained at `(x,y)` chosen from the middle noise
alone"). The paper's measurable choice of a maximiser is replaced by the first point of a dense
sequence of the product of the squares at which a continuous field exceeds a level
(`exists_dense_seq_exceed`): it takes countably many values, and the event "the first index is `m`"
(`firstExceed`) is measurable for the σ-algebra of any family of measurable functions.
-/

public section

open MeasureTheory

namespace KPZ.Box

/-- The event that the first index at which the sequence `g` exceeds `L` is `m`. -/
@[expose] def firstExceed {Ω : Type*} (g : ℕ → Ω → ℝ) (L : ℝ) (m : ℕ) : Set Ω :=
  {ω | L < g m ω ∧ ∀ j < m, g j ω ≤ L}

theorem measurableSet_firstExceed {Ω : Type*} {mΩ : MeasurableSpace Ω} {g : ℕ → Ω → ℝ}
    (hg : ∀ j, Measurable (g j)) (L : ℝ) (m : ℕ) : MeasurableSet (firstExceed g L m) := by
  have h1 : MeasurableSet {ω | L < g m ω} := measurableSet_lt measurable_const (hg m)
  have h2 : MeasurableSet {ω | ∀ j < m, g j ω ≤ L} := by
    simp only [Set.ofPred_forall]
    exact MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ =>
      measurableSet_le (hg j) measurable_const
  exact h1.inter h2

theorem pairwise_disjoint_firstExceed {Ω : Type*} (g : ℕ → Ω → ℝ) (L : ℝ) :
    Pairwise (Function.onFun Disjoint (firstExceed g L)) := by
  intro m m' hmm'
  rw [Function.onFun, Set.disjoint_left]
  intro ω h1 h2
  rcases lt_or_gt_of_ne hmm' with h | h
  · exact absurd h1.1 (not_lt.2 (h2.2 m h))
  · exact absurd h2.1 (not_lt.2 (h1.2 m' h))

theorem iUnion_firstExceed {Ω : Type*} (g : ℕ → Ω → ℝ) (L : ℝ) :
    (⋃ m, firstExceed g L m) = {ω | ∃ m, L < g m ω} := by
  classical
  ext ω
  simp only [Set.mem_iUnion, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨m, hm, -⟩
    exact ⟨m, hm⟩
  · intro h
    refine ⟨Nat.find h, Nat.find_spec h, fun j hj => ?_⟩
    exact not_lt.1 (Nat.find_min h hj)

theorem firstExceed_ae_eq {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {g g' : ℕ → Ω → ℝ} (h : ∀ᵐ ω ∂P, ∀ j, g j ω = g' j ω) (L : ℝ) (m : ℕ) :
    firstExceed g L m =ᵐ[P] firstExceed g' L m := by
  filter_upwards [h] with ω hω
  show (ω ∈ firstExceed g L m) = (ω ∈ firstExceed g' L m)
  simp only [firstExceed, Set.mem_ofPred_eq, hω]

/-- A dense sequence of a nonempty subset of the plane squared: a continuous field exceeding a
level somewhere on the set exceeds it at a term of the sequence. -/
theorem exists_dense_seq_exceed (U : Set (Plane × Plane)) (hU : U.Nonempty) :
    ∃ e : ℕ → Plane × Plane, (∀ m, e m ∈ U) ∧ ∀ (F : Plane × Plane → ℝ), Continuous F →
      ∀ L : ℝ, (∃ z ∈ U, L < F z) → ∃ m, L < F (e m) := by
  have : Nonempty U := hU.to_subtype
  obtain ⟨u, hu⟩ := TopologicalSpace.exists_dense_seq U
  refine ⟨fun m => (u m).1, fun m => (u m).2, fun F hF L ⟨z, hz, hLz⟩ => ?_⟩
  have hopen : IsOpen {w : U | L < F w.1} :=
    isOpen_lt continuous_const (hF.comp continuous_subtype_val)
  obtain ⟨m, hm⟩ := hu.exists_mem_open hopen ⟨⟨z, hz⟩, hLz⟩
  exact ⟨m, hm⟩

end KPZ.Box
