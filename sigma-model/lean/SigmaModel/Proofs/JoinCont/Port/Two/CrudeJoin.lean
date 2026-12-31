module

public import SigmaModel.Proofs.JoinCont.Port.Two.PathSupport
public import SigmaModel.Proofs.JoinCont.Port.One.Exterior
public import SigmaModel.Statements.JoinCont.Assembly
public import SigmaModel.Statements.JoinCont.Ring

/-! # `JoinContCrudeJoin`
Form a common collar and contract both interiors at tolerance one
(P2:L4156–4160, L4500–4519, C5).

-/

public section

open Set

namespace SigmaModel

namespace JoinContCrudeJoin

open JoinContExteriorStages (collar_transfer widen_homotopy)

private theorem annulus_subset_ball {a b : ℝ} :
    joinContAnnulus a b ⊆ Metric.ball 0 b := fun x hx => by
  simpa using hx.2

private theorem flat_common {v w : JoinContField} {l r : ℝ} {c : Amb 3}
    (hlr : l < r) (heq : Set.EqOn v w (joinContDisk l)ᶜ) :
    joinFlattenInterior v r c = joinFlattenInterior w r c := by
  funext x
  by_cases h : ‖x‖ < r
  · simp [joinFlattenInterior, h]
  · simp only [joinFlattenInterior, ite_eq_right h]
    refine heq ?_
    simp only [joinContDisk, mem_compl_iff, Metric.mem_closedBall, dist_zero_right]; linarith

/-- Join both ends through the same field flattened inside a common collar. -/
theorem proof_of (hr : JoinContCrudeRing.Stmt) (hi : JoinContContract.Stmt) :
    JoinContCrudeJoin.Stmt := by
  intro ψ hψ l G hl hG
  obtain ⟨F, hF, hr⟩ := hr (l + 1) G (by linarith) hG
  have e4 : 1 < Real.exp 4 := by rw [Real.one_lt_exp_iff]; norm_num
  have e4' : l + 1 < Real.exp 4 * (l + 1) := by nlinarith
  refine ⟨Real.exp 4 * (l + 1) + 1, F + 1, by linarith, by linarith, ?_⟩
  intro R hR D hD v w hv hw hvG _ heq
  have c : Sph 3 := ⟨joinNorth, by simp [joinNorth]⟩
  obtain ⟨v₁, p, r, h1, h2, hp, hcol⟩ := hr R (by linarith) v hv (fun z hz => hvG z (by
    simp only [joinContDisk, Metric.mem_closedBall, dist_zero_right]; linarith [hz.2])) c
  obtain ⟨w₁, p', hp', heq₁, _⟩ :=
    JoinContAnnulusTransfer.proof R l _ _ _ hl (by linarith) e4' (by linarith) v w v₁ p hw heq hp
  have hcol' := collar_transfer (by linarith) heq₁ hcol
  obtain ⟨hv₁, hvE, -⟩ := joinContHomotopyCalculus _ _ _ _ _ _ hp
  obtain ⟨hw₁, hwE, -⟩ := joinContHomotopyCalculus _ _ _ _ _ _ hp'
  obtain ⟨n, hn, hnE⟩ := hi ψ hψ R r 1 D (by linarith) (by linarith) one_pos hD v₁ c hv₁ hcol
  obtain ⟨m, hm, hmE⟩ := hi ψ hψ R r 1 D (by linarith) (by linarith) one_pos hD w₁ c hw₁ hcol'
  have hb : Metric.ball (0:E2) (Real.exp 4 * (l + 1) + 1) ⊆ Metric.ball 0 R :=
    Metric.ball_subset_ball hR.le
  have ha : joinContAnnulus (l + 1) (Real.exp 4 * (l + 1)) ⊆
      Metric.ball 0 (Real.exp 4 * (l + 1) + 1) :=
    annulus_subset_ball.trans (Metric.ball_subset_ball (by linarith))
  have hrb : Metric.ball (0:E2) r ⊆ Metric.ball 0 (Real.exp 4 * (l + 1) + 1) :=
    Metric.ball_subset_ball (by linarith)
  have m1 := le_max_left (joinContEnergy v (joinContDisk R)) (joinContEnergy w (joinContDisk R))
  have m2 := le_max_right (joinContEnergy v (joinContDisk R)) (joinContEnergy w (joinContDisk R))
  rw [← flat_common (by linarith) heq₁] at hm
  refine ⟨(0 + n) + (0 + m), JoinContChain.trans (w := joinFlattenInterior v₁ r c) ?_
    (reverseChain joinContHomotopyCalculus ?_), ?_⟩
  · exact .trans (.hom p (widen_homotopy hp ha (by linarith)))
      (widenChain joinContHomotopyCalculus hn hrb hb (by linarith))
  · exact .trans (.hom p' (widen_homotopy hp' ha (by linarith)))
      (widenChain joinContHomotopyCalculus hm hrb hb (by linarith))
  · push_cast; linarith

end JoinContCrudeJoin
end SigmaModel
