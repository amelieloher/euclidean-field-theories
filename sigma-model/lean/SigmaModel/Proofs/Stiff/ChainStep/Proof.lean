module

public import SigmaModel.Proofs.Stiff.ChainStep.Extend

/-!
# `ChainStep.Stmt`: the chain with one more stage, P2:L2993–3032

The thresholds are those of `ClockRules.Steps`, with the side also above `1000 (s₀+1)`, so that
the two grids of level k form a `ClockRules.Pair`. The side conditions are read at the level k+1
with the strength of level k, which the room of the schedule allows.
-/

public section

open MeasureTheory SigmaModel.Compact SigmaModel.Pred SigmaModel.Stiff SigmaModel.Hist
open scoped ENNReal Matrix

namespace SigmaModel

theorem ChainStep.proof : ChainStep.Stmt := by
  intro d _ r _ _ Cinc ρ _ hsteps
  obtain ⟨b₁, B₁, c₁, m₁, hb₁, hB₁, hc₁, hstep⟩ := hsteps
  refine ⟨b₁, max B₁ (1000 * ((r.s₀ : ℝ) + 1)), c₁, m₁, hb₁, lt_max_of_lt_left hB₁, hc₁, ?_⟩
  intro D₀ H β C' R hs hH _ hroom k hk D hD hlow hup
  let j : Fin (r.schedule D₀ H β R).J := ⟨k, hk⟩
  -- the strength of level k
  have hbH : H ≤ D.b (k : ℕ) := hlow k le_rfl
  have hbb : b₁ ≤ D.b (k : ℕ) := hH.trans hbH
  have hb1 : 1 ≤ D.b (k : ℕ) := hb₁.trans hbb
  -- the room at the level k+1
  have hsum : H + (((r.schedule D₀ H β R).J - (k+1) : ℕ) : ℝ) + 1 =
      H + (((r.schedule D₀ H β R).J - k : ℕ) : ℝ) := by
    have : (r.schedule D₀ H β R).J - k = (r.schedule D₀ H β R).J - (k+1) + 1 := by omega
    rw [this]
    push_cast
    ring
  have hside := hroom.side (k+1) hk (D.b (k : ℕ)) hb1
    ((hup k le_rfl).trans (le_of_eq (congrArg (C' * ·) hsum.symm)))
  have hlog : 1 ≤ (1 + Real.log (D.b (k : ℕ)))^m₁ :=
    one_le_pow₀ (by have := Real.log_nonneg hb1; linarith)
  have hlog0 : 0 ≤ (1 + Real.log (D.b (k : ℕ)))^m₁ := zero_le_one.trans hlog
  have hB : B₁ * (1 + Real.log (D.b (k : ℕ)))^m₁ ≤
      ((r.schedule D₀ H β R).grid hs false j).coarse :=
    (mul_le_mul_of_nonneg_right (le_max_left _ _) hlog0).trans hside.1
  have hmargin : 1000 * (r.s₀+1) ≤ ((r.schedule D₀ H β R).grid hs false j).coarse := by
    have h1 : 1000 * ((r.s₀ : ℝ) + 1) ≤
        (((r.schedule D₀ H β R).sideAt false (k+1) : ℕ) : ℝ) :=
      (le_max_right B₁ _).trans ((le_mul_of_one_le_right
        (le_trans (by positivity) (le_max_right B₁ _)) hlog).trans hside.1)
    exact_mod_cast h1
  have hpair : r.Pair ((r.schedule D₀ H β R).grid hs false j)
      ((r.schedule D₀ H β R).grid hs true j) :=
    { legal := ⟨hroom.legal false j, hroom.legal true j⟩
      block := ⟨rfl, rfl⟩
      reference := hroom.reference j
      room := ⟨(hroom.larger k (le_of_lt hk)).1, (hroom.larger (k+1) hk).1⟩
      margin := hmargin }
  -- the estimates of level k
  have hlev := hD.levels j.castSucc le_rfl
  have hlevel : r.Level k (D.b (k : ℕ)) (D.incoming false j).U (D.incoming false j).K
      (D.incoming true j).U (D.incoming true j).K (D.κ j.castSucc) :=
    { actual := hlev.1 false
      reference := hlev.1 true
      symmetry := hlev.2.1.1
      pair := hlev.2.1.2
      bound := hlev.2.2.1
      kernel := hlev.2.2.2.1
      strip := hlev.2.2.2.2.1
      affine := hlev.2.2.2.2.2
      jets := hD.jets j.castSucc le_rfl
      first := fun h0 => by
        have e : j.castSucc = 0 := Fin.ext h0
        subst h0
        rw [e]
        exact hD.first }
  obtain ⟨θ, hθ, N, N', κ', K₁, K₁', hN, hN', hC, hT, hZ, hZ', hS, hS', hL, hinc⟩ :=
    hstep _ _ hpair _ hbb hB hside.2 k (D.incoming false j) (D.incoming true j)
      (D.κ j.castSucc) hlevel
  -- the extended chain
  let M : ∀ ref, StageData ((r.schedule D₀ H β R).grid hs ref j) d :=
    fun ref => match ref with
      | false => N
      | true => N'
  let Q : ∀ ref, Matrix ((r.schedule D₀ H β R).grid hs ref j).Y
      ((r.schedule D₀ H β R).grid hs ref j).Y ℝ :=
    fun ref => match ref with
      | false => K₁
      | true => K₁'
  have hreach := ChainStep.reached_extend D j hD θ hθ M Q κ'
    (fun ref => by cases ref; exacts [hN, hN']) hC hT
    (fun ref => by cases ref; exacts [hZ, hZ'])
    (fun ref => by cases ref; exacts [hS, hS']) hL
  refine ⟨ChainStep.extend D j (θ * D.b (k : ℕ)) M Q κ', hreach, fun i hi => ?_, ?_⟩
  · exact ChainStep.extend_b_of_le D j _ M Q κ' (i : ℤ) (Int.ofNat_le.2 hi)
  · have e : (ChainStep.extend D j (θ * D.b (k : ℕ)) M Q κ').b ((k+1 : ℕ) : ℤ) =
        θ * D.b (k : ℕ) := by
      rw [Nat.cast_add_one]
      exact ChainStep.extend_b_new D j _ M Q κ'
    rw [e]
    exact hinc

end SigmaModel
