import YMFlowBridge.Statements.Flow

/-!
# Proof of T9b

Apply the prefix family's advance to the constant input curve on the singleton interval.
-/

namespace Bridge.T9b

open YM YM.RG

theorem proof (n : ℕ) : T9b.Stmt n := by
  intro p b F nn v i hi w hl hb
  have hc : Shoot.Curve ((F.levels nn).budget (i + 1)) (fun _ : ℝ => w)
      (Set.Icc 0 0) := by
    refine ⟨continuousOn_const, continuousOn_const, fun _ _ _ _ => rfl,
      fun _ _ _ _ => rfl, ?_⟩
    intro ε hε x hx
    apply Filter.Eventually.of_forall
    intro y
    refine ⟨fun _ => 0, fun _ => 0, ?_, ?_, ?_, ?_⟩
    · intro j
      exact ⟨le_rfl, by intros; simp⟩
    · intro j
      exact ⟨le_rfl, by intros; simp⟩
    · simp [BudgetPoint.mass, SumBudget, hε.le]
    · simp [BudgetPoint.mass, SumBudget, hε.le]
  obtain ⟨T, -, hT⟩ :=
    (F.ready nn nn v).advances i hi 0 0 le_rfl (fun _ => w) hc (fun _ _ => ⟨hl, hb⟩)
  exact ⟨T 0, hT 0 ⟨le_rfl, le_rfl⟩⟩

end Bridge.T9b
