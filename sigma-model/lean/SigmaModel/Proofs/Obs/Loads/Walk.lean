module

public import SigmaModel.Proofs.Obs.Loads.Distance
import SigmaModel.Proofs.Bg.Lattice.Paths.TorusPaths

/-!
# Walks on a quotient lattice (L1047, L1053–L1057)

Shortest coordinate paths join any two sites. Concatenation and finite tours keep
track of lengths and allow pauses.
-/

public section

namespace SigmaModel.ObsLoads

variable {G : Type} [AddCommGroup G] {T : Periods G}

/-- A unit-step walk of a specified length, kept fixed after its endpoint. -/
structure Route (T : Periods G) (a b : G) (n : ℕ) where
  atStep : ℕ → G
  first : atStep 0 = a
  finish : ∀ i, n ≤ i → atStep i = b
  step : ∀ i, T.graphDist (atStep i) (atStep (i + 1)) ≤ 1

namespace Route

def constant (T : Periods G) (a : G) (n : ℕ) : Route T a a n :=
  ⟨fun _ => a, rfl, fun _ _ => rfl, fun _ => by simp [graphDist_self]⟩

open Classical in
def append {a b c : G} {m n : ℕ} (p : Route T a b m) (q : Route T b c n) :
    Route T a c (m + n) where
  atStep i := if i ≤ m then p.atStep i else q.atStep (i - m)
  first := by simp [p.first]
  finish i hi := by
    by_cases him : i ≤ m
    · have hn : n = 0 := by omega
      have hbc : b = c := q.first.symm.trans (q.finish 0 (by omega))
      simp [him, p.finish i (by omega), hbc]
    · simp [him, q.finish (i - m) (by omega)]
  step i := by
    rcases lt_trichotomy i m with h | h | h
    · simpa [h.le, Nat.succ_le_of_lt h] using p.step i
    · subst i
      simpa [p.finish m le_rfl, q.first] using q.step 0
    · simpa [show ¬ i ≤ m by omega, show ¬ i + 1 ≤ m by omega,
        show i + 1 - m = (i - m) + 1 by omega] using q.step (i - m)

theorem append_left {a b c : G} {m n : ℕ} (p : Route T a b m) (q : Route T b c n)
    {i : ℕ} (hi : i ≤ m) : (p.append q).atStep i = p.atStep i := by
  simp [append, hi]

theorem append_right {a b c : G} {m n : ℕ} (p : Route T a b m) (q : Route T b c n) (i : ℕ) :
    (p.append q).atStep (m + i) = q.atStep i := by
  cases i with
  | zero => simp [append, p.finish m le_rfl, q.first]
  | succ i => simp [append, show ¬ m + (i + 1) ≤ m by omega]

end Route

open Bg Bg.PathGeometry

private theorem stepNorm_signedStep (s : Fin 2 × Bool) : stepNorm (signedStep s) = 1 := by
  rcases s with ⟨i, b⟩
  fin_cases i <;> cases b <;> simp [stepNorm, signedStep, latticeStep]

theorem route_between {a b : G} {n : ℕ} (h : T.graphDist a b ≤ n) :
    Nonempty (Route T a b n) := by
  classical
  obtain ⟨z, hz, hl⟩ := graphDist_witness T a b
  let len := (coordinatePath z).length
  have hlen : len ≤ n := by
    rwa [show len = stepNorm z from length_coordinatePath z, hl]
  refine ⟨⟨fun i => a + T.proj (pathOffset z (min i len)), ?_, ?_, ?_⟩⟩
  · simp [offset_zero]
  · intro i hi
    simp [min_eq_right (hlen.trans hi), len, offset_end, hz]
  · intro i
    by_cases hi : i < len
    · simp only [min_eq_left hi.le, min_eq_left (Nat.succ_le_of_lt hi)]
      rw [offset_succ z ⟨i, hi⟩, map_add, ← add_assoc]
      refine (graphDist_le T (z := signedStep ((coordinatePath z).get ⟨i, hi⟩)) ?_).trans ?_
      · simp
      · rw [stepNorm_signedStep]
    · simp [min_eq_right (by omega : len ≤ i),
        min_eq_right (by omega : len ≤ i + 1), graphDist_self]

theorem route_visit_finset (S : Finset G) (a : G) (r : ℕ)
    (hr : ∀ x ∈ S, T.graphDist a x ≤ r) :
    ∃ p : Route T a a (2 * r * S.card), ∀ x ∈ S, ∃ i ≤ 2 * r * S.card, p.atStep i = x := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    exact ⟨Route.constant T a _, by simp⟩
  | insert x S hx ih =>
    obtain ⟨p, hp⟩ := ih (fun y hy => hr y (Finset.mem_insert_of_mem hy))
    have hd := hr x (Finset.mem_insert_self x S)
    obtain ⟨q⟩ := route_between hd
    obtain ⟨s⟩ := route_between (by rwa [graphDist_symm T x a] : T.graphDist x a ≤ r)
    rw [Finset.card_insert_of_notMem hx, Nat.mul_succ,
      show 2 * r * S.card + 2 * r = 2 * r * S.card + r + r by omega]
    refine ⟨(p.append q).append s, fun y hy => ?_⟩
    rcases Finset.mem_insert.mp hy with rfl | hy
    · exact ⟨2 * r * S.card + r, by omega, ((p.append q).append_left s le_rfl).trans
        ((p.append_right q r).trans (q.finish r le_rfl))⟩
    · obtain ⟨i, hi, he⟩ := hp y hy
      exact ⟨i, by omega, ((p.append q).append_left s (by omega)).trans
        ((p.append_left q hi).trans he)⟩

theorem load_min {M : ℕ} {P : Finset G} {h : ℕ} (hh : 1 ≤ h) (hp : T.HasLoad M P h) :
    T.load M P ≤ h :=
  Nat.sInf_le ⟨hh, hp⟩

theorem load_eligible {M : ℕ} (hM : 1 ≤ M) (P : Finset G) :
    1 ≤ T.load M P ∧ T.HasLoad M P (T.load M P) := by
  classical
  let r := ∑ y ∈ P, T.graphDist 0 y
  have hr (x : G) (hx : x ∈ P) : T.graphDist 0 x ≤ r :=
    Finset.single_le_sum (fun _ _ => Nat.zero_le _) hx
  let n := 2 * r * P.card
  obtain ⟨p, hp⟩ := route_visit_finset P 0 r hr
  apply Nat.sInf_mem (s := {h | 1 ≤ h ∧ T.HasLoad M P h})
  refine ⟨n + 1, by omega, p.atStep, p.step, fun x hx => ?_⟩
  obtain ⟨i, hi, he⟩ := hp x hx
  refine ⟨i, hi.trans ?_, by simp [he, graphDist_self]⟩
  exact (Nat.le_succ n).trans (by simpa only [one_mul] using Nat.mul_le_mul_right (n + 1) hM)

end SigmaModel.ObsLoads
