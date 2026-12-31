module

public import KPZ.Proofs.Sec05.Designated.Profile
public import KPZ.Proofs.Sec05.Designated.Product

/-!
# Endpoint weights on configurations of designated pairs

The outgoing weight in Step 3 of the proof of Proposition 5.10 has one factor for
each edge. The factors internal to a designated pair enter that
pair's law, and the remaining factors join distinct pair blocks.
-/

open MeasureTheory
open scoped ENNReal

namespace KPZ.Designated

/-- Identify the block containing a position. -/
@[expose] public def block {q : ℕ} (i : Fin (q * 2)) : Fin q :=
  (finProdFinEquiv.symm i).1

/-- Read the indicated coordinate of one pair. -/
@[expose] public def pick {q : ℕ} {E : Type*} (i : Fin (q * 2)) (p : E × E) : E :=
  if (finProdFinEquiv.symm i).2 = 0 then p.1 else p.2

public theorem assemble_eq_pick {q : ℕ} {E : Type*} (x : Fin q → E × E) (i : Fin (q * 2)) :
    assemble x i = pick i (x (block i)) := rfl

public theorem measurable_pick {q : ℕ} {E : Type*} [MeasurableSpace E] (i : Fin (q * 2)) :
    Measurable (pick i : E × E → E) := by
  by_cases h : (finProdFinEquiv.symm i).2 = 0
  · change Measurable (fun p : E × E => pick i p)
    simpa only [pick, ite_eq_left h] using (measurable_fst : Measurable (@Prod.fst E E))
  · change Measurable (fun p : E × E => pick i p)
    simpa only [pick, ite_eq_right h] using (measurable_snd : Measurable (@Prod.snd E E))

/-- The factor on an edge in a configuration. -/
@[expose] public noncomputable def edgeWeight (η : Mollifier) (l : ℝ≥0∞) (d v r : ℝ)
    {n : ℕ} (ij : Fin n × Fin n) (X : Fin n → Plane) : ℝ≥0∞ :=
  weight η l d v r (X ij.1 - X ij.2)

public theorem measurable_edgeWeight (η : Mollifier) (l : ℝ≥0∞) (d v r : ℝ)
    {n : ℕ} (ij : Fin n × Fin n) : Measurable (edgeWeight η l d v r ij) :=
  (measurable_weight η l d v r).comp ((measurable_pi_apply ij.1).sub (measurable_pi_apply ij.2))

/-- Product of the factors over all endpoints. -/
@[expose] public noncomputable def endpointWeight (η : Mollifier) (l : ℝ≥0∞) (d v r : ℝ)
    {n : ℕ} (X : Fin n → Plane) : ℝ≥0∞ :=
  ∏ ij ∈ edges n, edgeWeight η l d v r ij X

public theorem measurable_endpointWeight (η : Mollifier) (l : ℝ≥0∞) (d v r : ℝ) (n : ℕ) :
    Measurable (endpointWeight (n := n) η l d v r) :=
  Finset.measurable_prod _ fun i _ => measurable_edgeWeight η l d v r i

/-- Edges between distinct pair blocks. -/
@[expose] public def crossEdges (q : ℕ) : Finset (Fin (q * 2) × Fin (q * 2)) :=
  (edges (q * 2)).filter fun ij => block ij.1 ≠ block ij.2

public theorem cross_ne {q : ℕ} {ij : Fin (q * 2) × Fin (q * 2)} (hi : ij ∈ crossEdges q) :
    block ij.1 ≠ block ij.2 := (Finset.mem_filter.mp hi).2

private def pairEdge {q : ℕ} (a : Fin q) : Fin (q * 2) × Fin (q * 2) :=
  (finProdFinEquiv (a, 0), finProdFinEquiv (a, 1))

private theorem pairEdge_injective {q : ℕ} : Function.Injective (pairEdge (q := q)) := by
  intro a b h
  exact congrArg Prod.fst (finProdFinEquiv.injective (congrArg Prod.fst h))

private theorem filter_inside (q : ℕ) :
    (edges (q * 2)).filter (fun ij => block ij.1 = block ij.2) =
      Finset.univ.image pairEdge := by
  ext ⟨i, j⟩
  simp only [Finset.mem_filter, mem_edges, Finset.mem_image, Finset.mem_univ, true_and]
  obtain ⟨⟨a, k⟩, rfl⟩ := finProdFinEquiv.surjective i
  obtain ⟨⟨b, e⟩, rfl⟩ := finProdFinEquiv.surjective j
  simp only [block, Equiv.symm_apply_apply]
  constructor
  · rintro ⟨hlt, rfl⟩
    refine ⟨a, ?_⟩
    fin_cases k <;> fin_cases e
    · exact (lt_irrefl _ hlt).elim
    · rfl
    · change 1 + 2 * a.val < 0 + 2 * a.val at hlt
      omega
    · exact (lt_irrefl _ hlt).elim
  · rintro ⟨c, hc⟩
    have ha := finProdFinEquiv.injective (congrArg Prod.fst hc)
    have hb := finProdFinEquiv.injective (congrArg Prod.snd hc)
    cases ha
    cases hb
    refine ⟨?_, rfl⟩
    change 0 + 2 * a.val < 1 + 2 * a.val
    omega

public theorem endpointWeight_split (η : Mollifier) (l : ℝ≥0∞) (d v r : ℝ)
    {q : ℕ} (X : Fin (q * 2) → Plane) :
    endpointWeight η l d v r X =
      (∏ a : Fin q, weight η l d v r (X (finProdFinEquiv (a, 0)) - X (finProdFinEquiv (a, 1)))) *
      (∏ ij ∈ crossEdges q, edgeWeight η l d v r ij X) := by
  unfold endpointWeight crossEdges
  rw [← Finset.prod_filter_mul_prod_filter_not (p := fun ij => block ij.1 = block ij.2),
    filter_inside, Finset.prod_image (fun _ _ _ _ h => pairEdge_injective h)]
  rfl

end KPZ.Designated
