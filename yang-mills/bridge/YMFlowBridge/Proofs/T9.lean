/-
Padding adapted from OpenAI's YM/Shoot/Reach.lean (Apache License 2.0).
-/
import YMFlowBridge.Statements.Flow

/-!
# Proof of T9

Extend the run downward one native level at a time, stepping when the finer
coefficients are in their bands.
-/

namespace Bridge.T9

open YM YM.RG YM.RG.Supply YM.Wilson

private noncomputable def padding {Gg : Gauge} {a : Levels Gg} (R : Shoot.Recipe a)
    (nn i v : ℕ) : Rep Gg (a.S.side i v) where
  path := R.path nn i
  clip := (a.params i).clip
  activities :=
    { reg := fun _ => ⟨0, {0}, by simp⟩
      forced := fun _ => ⟨{0}, {0}, by simp, le_rfl, fun _ => True⟩
      E := 0
      K := 0 }
  p := a.budget i
  beta := 1
  v := 0

theorem proof (n : ℕ) (h9a : T9a.Stmt n) (h9b : T9b.Stmt n) : T9.Stmt n := by
  classical
  intro p b F nn _ v β hβ
  obtain ⟨top, htopBeta, htopEval, htopLive⟩ := h9a p b F nn v β hβ
  have build (k : ℕ) (hk : k ≤ nn) :
      ∃ us : (i : ℕ) → Rep (G n) ((F.levels nn).S.side i v),
        us nn = top ∧
        ∀ i, k ≤ i → i < nn →
          (∀ j, i < j → j ≤ nn → (us j).beta ∈ Shoot.band (F.levels nn) j) →
          Shoot.Lives (F.R nn) nn i v (us i) ∧ (F.R nn).Relays nn i v (us i) (us (i + 1)) := by
    induction hk using Nat.decreasingInduction with
    | self =>
      refine ⟨Function.update (fun i => padding (F.R nn) nn i v) nn top,
        Function.update_self .., ?_⟩
      intro i hi hin _
      exact (Nat.not_lt_of_ge hi hin).elim
    | of_succ i hi ih =>
      obtain ⟨us, htop, hrun⟩ := ih
      by_cases hband : ∀ j, i < j → j ≤ nn → (us j).beta ∈ Shoot.band (F.levels nn) j
      · have hnext : Shoot.Lives (F.R nn) nn (i + 1) v (us (i + 1)) := by
          by_cases hlast : i + 1 = nn
          · rw [hlast, htop]
            exact htopLive
          · exact (hrun (i + 1) le_rfl (by omega)
              (fun j hj hjn => hband j (by omega) hjn)).1
        obtain ⟨u, hlu, hrelay⟩ := h9b p b F nn v i hi (us (i + 1)) hnext
          (hband (i + 1) (by omega) (by omega))
        let updated := Function.update us i u
        have hfiner (j : ℕ) (hj : i < j) : updated j = us j :=
          Function.update_of_ne (Nat.ne_of_gt hj) u us
        refine ⟨updated, (hfiner nn hi).trans htop, ?_⟩
        intro j hij hjn hjband
        rcases Nat.eq_or_lt_of_le hij with rfl | hij
        · rw [show updated i = u from Function.update_self .., hfiner (i + 1) (by omega)]
          exact ⟨hlu, hrelay⟩
        · rw [hfiner j hij, hfiner (j + 1) (by omega)]
          exact hrun j (by omega) hjn fun l hjl hln => by
            simpa only [hfiner l (hij.trans hjl)] using hjband l hjl hln
      · refine ⟨us, htop, ?_⟩
        intro j hij hjn hjband
        rcases Nat.eq_or_lt_of_le hij with rfl | hij
        · exact (hband hjband).elim
        · exact hrun j (by omega) hjn hjband
  obtain ⟨us, htop, hrun⟩ := build 0 (Nat.zero_le nn)
  exact ⟨us, htop ▸ htopBeta, htop ▸ htopEval, fun i => hrun i (Nat.zero_le i)⟩

end Bridge.T9
