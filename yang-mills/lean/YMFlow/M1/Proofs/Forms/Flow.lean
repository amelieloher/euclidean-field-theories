module

public import YMFlow.M1.Statements.Basics
public import YMFlow.M1.Defs.FlowData

/-!
# Forms: facts about flows (defined levels, `β_m ≥ 3`, monotone `β`) and the sequence `K̃_i` of a flow
-/

public section

noncomputable section

namespace YMFlow.M1.Forms

open YMFlow

variable {N : ℕ} {ε : ℝ} {K : Construction N ε}

theorem def_mono (F : Flow K) {m i : ℕ} (h : F.Def m) (hi : i ≤ m) : F.Def i :=
  ⟨hi.trans h.1, fun k hk => h.2 k (lt_of_lt_of_le hk hi)⟩

/-- `β_m ≤ β_i` for `i ≤ m` at a defined level `m` (Statement 2.11). -/
theorem βs_le_of_le (hW : _root_.YMFlow.Weak.Stmt N ε K) (F : Flow K) :
    ∀ (d i : ℕ), F.Def (i + d) → F.βs (i + d) ≤ F.βs i
  | 0, i, _ => le_rfl
  | d + 1, i, h => by
    have h1 := (hW F (i + d) h).1.le
    have h2 := βs_le_of_le hW F d i (def_mono F h (by omega))
    exact h1.trans h2

theorem βs_le (hW : _root_.YMFlow.Weak.Stmt N ε K) (F : Flow K) {m i : ℕ} (hm : F.Def m)
    (hi : i ≤ m) : F.βs m ≤ F.βs i := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hi
  exact βs_le_of_le hW F d i hm

open Classical in
/-- The sequence `K̃_i` of a flow, extended by `K_0` beyond the defined levels. -/
def KtF (F : Flow K) (i : ℕ) : Kern := if h : F.Def i then F.Kt i h else curlKern

theorem KtF_eq (F : Flow K) {i : ℕ} (h : F.Def i) : KtF F i = F.Kt i h := by
  unfold KtF; exact dif_pos h

theorem KtF_zero (F : Flow K) : KtF F 0 = curlKern := by
  unfold KtF
  split_ifs <;> rfl

end YMFlow.M1.Forms
