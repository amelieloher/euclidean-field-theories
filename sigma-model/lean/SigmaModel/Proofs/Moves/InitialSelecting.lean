module

public import SigmaModel.Statements.Moves.EndpointSelectors
public import SigmaModel.Proofs.Compact.PassExtension.Geometry
public import SigmaModel.Proofs.Compact.Truncation.PenaltyBasics

/-! u.cpt.failure-trigger (P2:L1471–1480). Initial selecting chord. -/

@[expose] public section

open MeasureTheory SigmaModel.Compact

namespace SigmaModel

theorem siteMaxDist_le {R : ℕ} (x y : Site R R) : siteMaxDist x y ≤ siteDist x y := by
  unfold siteMaxDist siteDist
  exact max_le (Nat.le_add_right _ _) (Nat.le_add_left _ _)

theorem siteDist_tip_le {R : ℕ} [NeZero R] (e : Bond R) : siteDist e.tip e.1 ≤ 1 := by
  have h1 : ((1 : ZMod R)).valMinAbs.natAbs ≤ 1 := by
    have := ZMod.natAbs_min_of_le_div_two R (1 : ZMod R).valMinAbs 1 (by simp)
      (ZMod.natAbs_valMinAbs_le _)
    simpa using this
  obtain ⟨x, i⟩ := e
  fin_cases i <;> simpa [Bond.tip, step, siteDist] using h1

theorem mem_ball_of_bond {R : ℕ} [NeZero R] {x : Site R R} {e : Bond R} {r : ℕ}
    (h : bondDistance x e ≤ r) : e.1 ∈ ball x (r + 1) := by
  rw [CompactPass.mem_ball_iff]
  refine (siteMaxDist_le _ _).trans ?_
  rcases min_le_iff.mp h with h | h
  · omega
  · have := Bg.PathGeometry.dist_triangle x e.tip e.1
    have := siteDist_tip_le e
    omega

/-- An initial pass below one has a selecting chord near its centre, P2:L1583–1588. -/
theorem initial_selecting {R n : ℕ} [NeZero R] {d : Tests} (hd : d.Valid)
    (hδ : 2 * d.δ < min d.ε (Real.sqrt (2 * d.δ))) (b : ℝ) (q : Config (Site R R) n)
    (j : InitialLabel R) (h : d.initialPass b q j < 1) :
    ∃ e : Bond R, e.1 ∈ ball ((initialPassData d b :
      PassData (Site R R) Empty (Site R R) (InitialLabel R) n).centre j) (d.rcut + 1) ∧
      2 * d.δ ≤ chord q e := by
  obtain ⟨-, -, -, -, -, -, -, hT, -, -, -, -, -, hδ0, -⟩ := hd
  rcases j with e | x
  · refine ⟨e, ?_, ?_⟩
    · change e.1 ∈ ball e.1 (d.rcut + 1)
      rw [CompactPass.mem_ball_iff]
      simp [siteMaxDist]
    · by_contra hlt
      push Not at hlt
      have h0 : 0 ≤ chord q e := norm_nonneg _
      have hs : chord q e ^ 2 / 2 ≤ d.δ := by
        have h1 : chord q e < Real.sqrt (2 * d.δ) := hlt.trans (hδ.trans_le (min_le_right _ _))
        have := (Real.lt_sqrt h0).mp h1
        linarith
      have : d.initialPass b q (.inl e) = 1 := by
        simp only [Tests.initialPass]
        rw [penalty_zero d hδ0 hs]
        simp
      exact h.ne this
  · by_contra hno
    push Not at hno
    have hE : d.Ezero q x = 0 := by
      unfold Tests.Ezero
      refine Finset.sum_eq_zero fun e _ => ?_
      split_ifs with he
      · have h1 := hno e (mem_ball_of_bond he)
        rw [d.chordCut.one _ (h1.le.trans (hδ.le.trans (min_le_left _ _)))]
        simp
      · rfl
    have : d.initialPass b q (.inr x) = 1 := by
      simp only [Tests.initialPass, Tests.χ, hE, zero_div]
      exact d.cut.one _ zero_le_one
    exact h.ne this

theorem CompactInitialSelecting.proof : CompactInitialSelecting.Stmt := by
  intro n _ d hd hδ R _ b q j h
  exact initial_selecting hd hδ b q j h

end SigmaModel
