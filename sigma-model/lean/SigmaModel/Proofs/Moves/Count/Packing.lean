module

public import Mathlib.Topology.MetricSpace.Pseudo.Basic
public import Mathlib.Topology.Compactness.Compact
public import Mathlib.Data.Fintype.Card

/-! Finite packing on a totally bounded set, for P2:L1253. -/

public section

namespace SigmaModel.MoveCount

/-- A fixed positive separation gives a uniform bound on the size of an indexed family. -/
theorem finite_separated_card_bound {X : Type*} [PseudoMetricSpace X] {S : Set X}
    (hS : TotallyBounded S) {δ : ℝ} (hδ : 0 < δ) :
    ∃ N : ℕ, ∀ h : ℕ, ∀ f : Fin h → X, (∀ i, f i ∈ S) →
      (∀ i j, i ≠ j → δ ≤ dist (f i) (f j)) → h ≤ N := by
  classical
  obtain ⟨T, _, hTf, hcover⟩ :=
    Metric.finite_approx_of_totallyBounded hS (δ / 2) (by positivity)
  let : Fintype T := hTf.fintype
  refine ⟨Fintype.card T, ?_⟩
  intro h f hf hsep
  have hhit (i : Fin h) : ∃ t : T, dist (f i) t.val < δ / 2 := by
    have hh := hcover (hf i)
    simp only [Set.mem_iUnion, Metric.mem_ball] at hh
    obtain ⟨t, ht, hdist⟩ := hh
    exact ⟨⟨t, ht⟩, hdist⟩
  choose code hcode using hhit
  have hinj : Function.Injective code := by
    intro i j hij
    by_contra hne
    have hi := hcode i
    have hj := hcode j
    rw [hij] at hi
    have htri := dist_triangle (f i) (code j).val (f j)
    rw [dist_comm (code j).val (f j)] at htri
    linarith [hsep i j hne]
  simpa using Fintype.card_le_of_injective code hinj

end SigmaModel.MoveCount
