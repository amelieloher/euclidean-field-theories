module

public import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
public import Mathlib.Data.Set.Function
import KPZ.Proofs.Sec09a.Room.Selection
import Mathlib.Data.Fintype.Order

/-!
# Selecting attempts from countably many exterior candidates

The candidate record retains the base square, the selected offsets and the
test endpoints for each attempt (Step 3 of the proof of Lemma 9.15).
-/

open Filter MeasureTheory Set

namespace KPZ.Room

/-- A base square, distinct offsets, and auxiliary endpoints for each
selected attempt. -/
public abbrev AttemptPattern (B T : Type) (n : ℕ) :=
  B × (Fin n ↪ Fin (2 * n)) × (Fin n → T)

/-- The score of a pattern is the least score of its selected attempts. -/
@[expose] public noncomputable def attemptScore {B T : Type} {n : ℕ}
    (score : B → Fin (2 * n) → T → ℝ) (p : AttemptPattern B T n) : ℝ :=
  ⨅ j, score p.1 (p.2.1 j) (p.2.2 j)

/-- An upper envelope on individual scores bounds the best pattern. -/
public theorem attemptScore_bddAbove {B T : Type} {n : ℕ} (hn : 0 < n)
    (score : B → Fin (2 * n) → T → ℝ) {V : ℝ} (h : ∀ a i p, score a i p ≤ V) :
    BddAbove (range (attemptScore score)) := by
  let j : Fin n := ⟨0, hn⟩
  refine ⟨V, forall_mem_range.mpr fun p => ?_⟩
  exact (ciInf_le (Finite.bddBelow_range (fun j => score p.1 (p.2.1 j) (p.2.2 j))) j).trans (h _ _ _)

/-- The best pattern achieves the best-half bound when each ideal offset
score is bounded by the supremum of its auxiliary scores. -/
public theorem attemptScore_ge_of_ideal {B T : Type} [Nonempty T] {n : ℕ} (hn : 0 < n)
    (score : B → Fin (2 * n) → T → ℝ) (a : B) (v : Fin (2 * n) → ℝ) (L : ℝ)
    (h : ∀ i, v i ≤ ⨆ p, score a i p)
    (hb : BddAbove (range (attemptScore score))) :
    L - (∑ i, max (L - v i) 0) / (n : ℝ) ≤ ⨆ p, attemptScore score p := by
  classical
  let ℓ := L - (∑ i, max (L - v i) 0) / (n : ℝ)
  obtain ⟨e, he⟩ := best_half hn v L
  by_contra! hlt
  change (⨆ p, attemptScore score p) < ℓ at hlt
  let q := ((⨆ p, attemptScore score p) + ℓ) / 2
  have hq : q < ℓ := by dsimp only [q]; linarith
  have hq' : (⨆ p, attemptScore score p) < q := by dsimp only [q]; linarith
  have hT (j : Fin n) : ∃ t, q < score a (e j) t :=
    exists_lt_of_lt_ciSup ((hq.trans_le (he j)).trans_le (h (e j)))
  choose t ht using hT
  let p : AttemptPattern B T n := (a, e, t)
  let : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  have hp : q ≤ attemptScore score p := le_ciInf fun j => (ht j).le
  exact (not_le_of_gt hq') (hp.trans (le_ciSup hb p))

/-- Select a near-optimal pattern using a measurable score for each
deterministic candidate. -/
public theorem measurable_attempt_pattern {Ω B T : Type}
    [MeasurableSpace Ω] [Nonempty B] [Nonempty T] [Countable B] [Countable T]
    {n : ℕ} (hn : 0 < n) (score : B → Fin (2 * n) → T → Ω → ℝ)
    (hm : ∀ a i p, Measurable (score a i p)) {δ : ℝ} (hδ : 0 < δ) :
    ∃ p : Ω → AttemptPattern B T n, @Measurable _ _ inferInstance ⊤ p ∧
      ∀ ω, BddAbove (range (attemptScore (fun a i t => score a i t ω))) →
        (⨆ q, attemptScore (fun a i t => score a i t ω) q) - δ <
          attemptScore (fun a i t => score a i t ω) (p ω) := by
  let K := AttemptPattern B T n
  let : MeasurableSpace K := ⊤
  let : MeasurableSingletonClass K := ⟨fun _ => trivial⟩
  have hi : Nonempty (Fin n ↪ Fin (2 * n)) := ⟨Fin.castLEEmb (by omega)⟩
  let : Nonempty K := inferInstanceAs (Nonempty (B × (Fin n ↪ Fin (2 * n)) × (Fin n → T)))
  have hc : Countable (Fin n ↪ Fin (2 * n)) :=
    Function.Embedding.coe_injective.countable
  let : Countable K := inferInstanceAs (Countable (B × (Fin n ↪ Fin (2 * n)) × (Fin n → T)))
  exact measurable_near_max (fun ω (p : K) => attemptScore (fun a i t => score a i t ω) p)
    (fun p => Measurable.iInf fun j => hm p.1 (p.2.1 j) (p.2.2 j)) hδ

end KPZ.Room
