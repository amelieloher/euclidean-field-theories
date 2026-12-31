module

public import SigmaModel.Proofs.Bg.Laws.Tests.MeasurableTests

/-!
# `NearMaximizer.Stmt`

Measurable selection from the common test family for L4753.

-/

public section

namespace SigmaModel.Bg

private theorem exists_score_near_cappedSup {T : Type*} {D : Set T} {score : T → ℝ}
    {M : EReal} {ε : ℝ} (hε : 0 < ε) (hMtop : M ≠ ⊤) (hMbot : M ≠ ⊥)
    (hM : M ≤ ⨆ b ∈ D, (score b : EReal)) :
    ∃ b ∈ D, M ≤ ((score b + ε : ℝ) : EReal) := by
  lift M to ℝ using ⟨hMtop, hMbot⟩ with m
  have hlt : ((m - ε : ℝ) : EReal) < ⨆ b ∈ D, (score b : EReal) :=
    (EReal.coe_lt_coe_iff.mpr (sub_lt_self m hε)).trans_le hM
  obtain ⟨b, hb⟩ := lt_iSup_iff.mp hlt
  obtain ⟨hbD, hb⟩ := lt_iSup_iff.mp hb
  exact ⟨b, hbD, EReal.coe_le_coe_iff.mpr
    (sub_le_iff_le_add.mp (EReal.coe_lt_coe_iff.mp hb).le)⟩

theorem NearMaximizer.proof : NearMaximizer.Stmt := by
  intro Ω T _ _ _ W score hne hm hc
  classical
  obtain ⟨D, hDW, hDc, hD, hmeas⟩ := MeasurableTests.proof Ω T W score hm hc
  obtain ⟨w, hw⟩ := hne
  obtain ⟨a, ha⟩ := (hDc.insert w).exists_eq_range (Set.insert_nonempty w D)
  have haW (k : ℕ) : a k ∈ W := by
    have hk : a k ∈ insert w D := ha ▸ Set.mem_range_self k
    rcases Set.mem_insert_iff.mp hk with h | h
    · exact h ▸ hw
    · exact hDW h
  refine ⟨a, haW, fun ε N hε => ?_⟩
  let capped (η : Ω) : EReal := min (⨆ b ∈ W, (score η b : EReal)) (N : EReal)
  let p (η : Ω) (k : ℕ) : Prop := capped η ≤ ((score η (a k) + ε : ℝ) : EReal)
  have hp (η : Ω) : ∃ k, p η k := by
    have htop : capped η ≠ ⊤ :=
      ne_top_of_le_ne_top (EReal.coe_ne_top N) (min_le_right _ _)
    have hbot : capped η ≠ ⊥ := by
      have hmin : min (score η w : EReal) (N : EReal) ≤ capped η :=
        min_le_min_right _ (le_iSup₂ (f := fun b (_ : b ∈ W) => (score η b : EReal)) w hw)
      exact ne_of_gt ((lt_min (EReal.bot_lt_coe _) (EReal.bot_lt_coe _)).trans_le hmin)
    have hle : capped η ≤ ⨆ b ∈ D, (score η b : EReal) :=
      hD η ▸ min_le_left _ _
    obtain ⟨b, hb, hscore⟩ := exists_score_near_cappedSup hε htop hbot hle
    obtain ⟨k, rfl⟩ : b ∈ Set.range a := ha ▸ Set.mem_insert_of_mem w hb
    exact ⟨k, hscore⟩
  refine ⟨fun η => Nat.find (hp η), measurable_find hp fun k => ?_,
    fun η => Nat.find_spec (hp η)⟩
  exact measurableSet_le (hmeas.min measurable_const)
    (measurable_coe_real_ereal.comp ((hm (a k) (haW k)).add_const ε))

end SigmaModel.Bg
