module

public import KPZ.Proofs.Sec09a.Room.Neighbour
import KPZ.Proofs.Sec09a.Room.Geometry
import KPZ.Proofs.Sec09a.Room.Regional
import Mathlib.MeasureTheory.Function.Floor

/-!
# Placement of the attempted squares

The pairs of discrete observations are exactly those in
Step 2 of the proof of Lemma 9.15.
-/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace KPZ.Room

/-- A two-dimensional square index. -/
public abbrev SquareIndex := Fin 2 → ℤ

/-- The left neighbour and its outer interval, viewed forwards. -/
@[expose] public def leftNeighbour (k t : ℕ) : NeighbourCut :=
  ⟨0, (k - t : ℕ), (k - t : ℕ), k, false⟩

/-- The right neighbour and its outer interval, viewed backwards. -/
@[expose] public def rightNeighbour (N k s t : ℕ) : NeighbourCut :=
  ⟨(k + s + t : ℕ), N, (k + s : ℕ), (k + s + t : ℕ), true⟩

/-- The incoming, coarse terminal, and fine terminal indices on the left. -/
@[expose] public noncomputable def leftIndices {Ω : Type} (k t : ℕ) (i₁ i₂ : ℤ)
    (p : Ω × Path) : (SquareIndex × SquareIndex) × SquareIndex :=
  ((squareIndex i₂ (p.2 ((k - t : ℕ) : ℝ)), squareIndex i₂ (p.2 k)), squareIndex i₁ (p.2 k))

/-- The right observation keeps the difference of the two fine indices. -/
@[expose] public noncomputable def rightIndices {Ω : Type} (k s t : ℕ) (i₁ i₂ : ℤ)
    (p : Ω × Path) : ((SquareIndex × SquareIndex) × SquareIndex) × SquareIndex :=
  (((squareIndex i₂ (p.2 ((k + s : ℕ) : ℝ)), squareIndex i₂ (p.2 ((k + s + t : ℕ) : ℝ))),
    squareIndex i₁ (p.2 ((k + s : ℕ) : ℝ))), squareIndex i₁ (p.2 k) - squareIndex i₁ (p.2 ((k + s : ℕ) : ℝ)))

private theorem measurable_squareIndex_int (i : ℤ) : Measurable (squareIndex i) := by
  apply Measurable.of_eval
  intro j
  change Measurable fun x : Plane => ⌊(2 : ℝ) ^ (-i) * x j⌋
  exact Int.measurable_floor.comp ((PiLp.continuous_apply 2 _ j).measurable.const_mul _)

private theorem measurable_sampleIndex {Ω : Type} [MeasurableSpace Ω] (i : ℤ) (t : ℝ) :
    Measurable (fun p : Ω × Path => squareIndex i (p.2 t)) :=
  (measurable_squareIndex_int i).comp ((ContinuousMap.measurable_eval t).comp measurable_snd)

/-- The left indices are measurable on the sampled space. -/
public theorem measurable_leftIndices {Ω : Type} [MeasurableSpace Ω] (k t : ℕ) (i₁ i₂ : ℤ) :
    Measurable (leftIndices (Ω := Ω) k t i₁ i₂) :=
  ((measurable_sampleIndex i₂ (k - t : ℕ)).prodMk (measurable_sampleIndex i₂ k)).prodMk
    (measurable_sampleIndex i₁ k)

/-- The right indices are measurable on the sampled space. -/
public theorem measurable_rightIndices {Ω : Type} [MeasurableSpace Ω] (k s t : ℕ) (i₁ i₂ : ℤ) :
    Measurable (rightIndices (Ω := Ω) k s t i₁ i₂) :=
  (((measurable_sampleIndex i₂ (k + s : ℕ)).prodMk (measurable_sampleIndex i₂ (k + s + t : ℕ))).prodMk
    (measurable_sampleIndex i₁ (k + s : ℕ))).prodMk
    ((measurable_sampleIndex i₁ k).sub (measurable_sampleIndex i₁ (k + s : ℕ)))

/-- The original middle square can be recovered from the terminal square
and the stored difference on the right. -/
public theorem rightIndices_middle {Ω : Type} (k s t : ℕ) (i₁ i₂ : ℤ) (p : Ω × Path) :
    (rightIndices k s t i₁ i₂ p).1.2 + (rightIndices k s t i₁ i₂ p).2 =
      squareIndex i₁ (p.2 k) := by
  dsimp only [rightIndices]
  abel

/-- The requirements for redrawing the left neighbour. -/
public theorem leftNeighbour_geometry {N k s t : ℕ} (hk : k ∈ levelRun N)
    (hs : 4 ≤ s) (hst : s ≤ t) (ht : 16 * t ≤ N) :
    let cut := leftNeighbour k t
    cut.outerStart + 2 ≤ cut.outerEnd ∧ cut.start + 2 ≤ cut.stop ∧
    cut.stop = cut.start + t ∧
    spaceTimeMeasure ⊤ (timeSlab cut.outerStart cut.outerEnd ∩ timeSlab cut.start cut.stop) = 0 := by
  intro cut
  obtain ⟨hl, he, _⟩ := levelCut_lengths hk hs hst ht
  change 0 + 2 ≤ ((k - t : ℕ) : ℝ) ∧ ((k - t : ℕ) : ℝ) + 2 ≤ k ∧
    (k : ℝ) = ((k - t : ℕ) : ℝ) + t ∧
    spaceTimeMeasure ⊤ (timeSlab 0 (k - t : ℕ) ∩ timeSlab (k - t : ℕ) k) = 0
  refine ⟨?_, ?_, ?_, timeSlab_inter_measure_zero _ _ _ _⟩
  · exact_mod_cast hl
  · exact_mod_cast (show k - t + 2 ≤ k by omega)
  · exact_mod_cast he.symm

/-- The requirements for redrawing the right neighbour. -/
public theorem rightNeighbour_geometry {N k s t : ℕ} (hk : k ∈ levelRun N)
    (hs : 4 ≤ s) (hst : s ≤ t) (ht : 16 * t ≤ N) :
    let cut := rightNeighbour N k s t
    cut.outerStart + 2 ≤ cut.outerEnd ∧ cut.start + 2 ≤ cut.stop ∧
    cut.stop = cut.start + t ∧
    spaceTimeMeasure ⊤ (timeSlab cut.outerStart cut.outerEnd ∩ timeSlab cut.start cut.stop) = 0 := by
  intro cut
  obtain ⟨_, _, hu⟩ := levelCut_lengths hk hs hst ht
  change ((k + s + t : ℕ) : ℝ) + 2 ≤ N ∧ ((k + s : ℕ) : ℝ) + 2 ≤ (k + s + t : ℕ) ∧
    ((k + s + t : ℕ) : ℝ) = ((k + s : ℕ) : ℝ) + t ∧
    spaceTimeMeasure ⊤ (timeSlab (k + s + t : ℕ) N ∩ timeSlab (k + s : ℕ) (k + s + t : ℕ)) = 0
  refine ⟨?_, ?_, by push_cast; rfl, ?_⟩
  · exact_mod_cast (show k + s + t + 2 ≤ N by omega)
  · exact_mod_cast (show k + s + 2 ≤ k + s + t by omega)
  · rw [inter_comm, timeSlab_inter_measure_zero]

end KPZ.Room
