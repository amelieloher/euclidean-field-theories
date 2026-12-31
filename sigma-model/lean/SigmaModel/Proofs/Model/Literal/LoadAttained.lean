module

public import SigmaModel.Statements.Model.Literal
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-! LoadAttained. A finite support is covered by a lattice walk, and eligible loads have a
least element (L1047). -/

public section

namespace SigmaModel

private theorem natAbs_one_le (l : ℕ) : ((1 : ZMod l).valMinAbs).natAbs ≤ 1 := by
  match l with
  | 0 => decide
  | 1 => simp [Subsingleton.elim (1 : ZMod 1) 0]
  | l + 2 =>
    have : Fact (1 < l + 2) := ⟨by omega⟩
    rw [ZMod.valMinAbs_natAbs_eq_min]
    exact (min_le_left _ _).trans (by rw [ZMod.val_one])

private theorem siteDist_step {l : ℕ} (x : Site l l) (i : Fin 2) :
    siteDist x (x + step l l i) ≤ 1 ∧ siteDist (x + step l l i) x ≤ 1 := by
  have h := natAbs_one_le l
  fin_cases i <;> simp [siteDist, step, ZMod.natAbs_valMinAbs_neg, h]

private theorem reach {l : ℕ} (x y : Site l l) :
    Relation.ReflTransGen (fun a b : Site l l => siteDist a b ≤ 1) x y := by
  have key : ∀ (i : Fin 2) (a : ℤ) (x : Site l l),
      Relation.ReflTransGen (fun a b : Site l l => siteDist a b ≤ 1) x (x + a • step l l i) := by
    intro i a
    induction a using Int.induction_on with
    | zero =>
      intro x
      simpa using Relation.ReflTransGen.refl
    | succ k ih =>
      intro x
      refine (ih x).tail ?_
      rw [add_smul, one_smul, ← add_assoc]
      exact (siteDist_step _ i).1
    | pred k ih =>
      intro x
      refine (ih x).tail ?_
      have : x + -(k : ℤ) • step l l i = (x + (-(k : ℤ) - 1) • step l l i) + step l l i := by
        rw [sub_smul, one_smul]; abel
      rw [this]
      exact (siteDist_step _ i).2
  have h := (key 0 (y.1 - x.1).valMinAbs x).trans (key 1 (y.2 - x.2).valMinAbs _)
  convert h using 1
  ext <;> simp [step]

private theorem walk_of_reach {l : ℕ} {x y : Site l l}
    (h : Relation.ReflTransGen (fun a b : Site l l => siteDist a b ≤ 1) x y) :
    ∃ (c : ℕ → Site l l) (T : ℕ), (∀ i, siteDist (c i) (c (i + 1)) ≤ 1) ∧ c 0 = x ∧
      ∀ i, T ≤ i → c i = y := by
  induction h with
  | refl => exact ⟨fun _ => x, 0, by simp [siteDist], rfl, fun _ _ => rfl⟩
  | @tail b d _ hbd ih =>
    obtain ⟨c, T, h1, h2, h3⟩ := ih
    refine ⟨fun i => if i ≤ T then c i else d, T + 1, fun i => ?_, by simpa using h2,
      fun i hi => by simp [show ¬ i ≤ T by omega]⟩
    rcases lt_trichotomy i T with h | h | h
    · simpa [h.le, Nat.succ_le_of_lt h] using h1 i
    · subst h; simpa [h3 i le_rfl] using hbd
    · simp [show ¬ i ≤ T by omega, show ¬ i + 1 ≤ T by omega, siteDist]

private theorem cover_walk {l : ℕ} (P : Finset (Site l l)) :
    ∃ (c : ℕ → Site l l) (T : ℕ), (∀ i, siteDist (c i) (c (i + 1)) ≤ 1) ∧
      ∀ x ∈ P, ∃ i ≤ T, c i = x := by
  classical
  induction P using Finset.induction_on with
  | empty => exact ⟨fun _ => 0, 0, by simp [siteDist], by simp⟩
  | insert y P _ ih =>
    obtain ⟨c, T, h1, h2⟩ := ih
    obtain ⟨c', T', h1', h2', h3'⟩ := walk_of_reach (reach (c T) y)
    refine ⟨fun i => if i ≤ T then c i else c' (i - T), T + T' + 1, fun i => ?_, ?_⟩
    · rcases lt_trichotomy i T with h | h | h
      · simpa [h.le, Nat.succ_le_of_lt h] using h1 i
      · subst h; simpa [h2'] using h1' 0
      · simpa [show ¬ i ≤ T by omega, show ¬ i + 1 ≤ T by omega,
          show i + 1 - T = (i - T) + 1 by omega] using h1' (i - T)
    · intro x hx
      rcases Finset.mem_insert.1 hx with rfl | hx
      · exact ⟨T + T' + 1, le_rfl, by
          simpa [show ¬ T + T' + 1 ≤ T by omega] using h3' (T + T' + 1 - T) (by omega)⟩
      · obtain ⟨i, hi, hix⟩ := h2 x hx
        exact ⟨i, by omega, by simpa [hi] using hix⟩

theorem LoadAttained.proof : LoadAttained.Stmt := by
  intro l M P hM
  obtain ⟨c, T, h1, h2⟩ := cover_walk P
  have hne : {h | 1 ≤ h ∧ HasLoad M P h}.Nonempty := by
    refine ⟨T + 1, by omega, c, h1, fun x hx => ?_⟩
    obtain ⟨i, hi, rfl⟩ := h2 x hx
    exact ⟨i, by nlinarith, by simp [siteDist]⟩
  exact Nat.sInf_mem hne

end SigmaModel
