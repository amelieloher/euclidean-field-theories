module

public import SigmaModel.Proofs.Moves.SpinTrace.Initial

/-! The opposite-end trace bound for CompactInitialFlowTests, P2:L1586–1592. -/

public section

namespace SigmaModel.CompactInitialFlowTests

open Compact PairTrace MoveSpinTrace

/-- Point reflection about the centre encoded by twice its position. -/
@[expose] def reflectSite {t w : ℕ} (c x : Site t w) : Site t w := c - x

private theorem reflectSite_involutive {t w : ℕ} (c : Site t w) :
    Function.Involutive (reflectSite c) := by
  intro x
  unfold reflectSite
  abel

private theorem reflectSite_dist {t w : ℕ} (c x y : Site t w) :
    siteMaxDist (reflectSite c x) (reflectSite c y) = siteMaxDist x y := by
  simp only [reflectSite, siteMaxDist, Prod.fst_sub, Prod.snd_sub]
  rw [show c.1 - x.1 - (c.1 - y.1) = -(x.1 - y.1) by abel,
    show c.2 - x.2 - (c.2 - y.2) = -(x.2 - y.2) by abel]
  simp only [ZMod.natAbs_valMinAbs_neg]

/-- Point reflection preserves the torus energy at every inverse temperature. -/
theorem torusEnergy_reflectSite {t w n : ℕ} [NeZero t] [NeZero w]
    (β : ℝ) (c : Site t w) (q : Config (Site t w) n) :
    torusEnergy β (q ∘ reflectSite c) = torusEnergy β q := by
  simp only [torusEnergy, energyOn, bondsMeeting_univ]
  apply Finset.sum_congr rfl
  intro i _
  let f := reflectSite (c - step t w i)
  let E : Site t w ≃ Site t w :=
    ⟨f, f, reflectSite_involutive _, reflectSite_involutive _⟩
  apply Fintype.sum_equiv E
  intro x
  have hbase : E x = reflectSite c (x + step t w i) := by
    change c - step t w i - x = c - (x + step t w i)
    abel
  have htip : E x + step t w i = reflectSite c x := by
    rw [hbase]
    unfold reflectSite
    abel
  rw [bondEnergy, bondEnergy, htip, hbase]
  simp only [Function.comp_apply, norm_sub_rev]

private theorem reflect_cutoff {R : ℕ} (c x y : Site R R) (k : ℕ) :
    logMoveCutoff y k (reflectSite c x) = logMoveCutoff (reflectSite c y) k x := by
  unfold logMoveCutoff
  rw [← reflectSite_dist c (reflectSite c x) y, reflectSite_involutive]

private theorem reflect_trace {R n : ℕ} [NeZero R] (k : ℕ) (c y : Site R R)
    (q : Config (Site R R) n) :
    flowTrace (logMoveCutoff y k) (torusEnergy 1) (q ∘ reflectSite c) =
      flowTrace (logMoveCutoff (reflectSite c y) k) (torusEnergy 1) q := by
  unfold flowTrace
  apply Finset.sum_congr rfl
  intro i _
  congr 2
  funext t
  rw [normalizedExtension_flow, normalizedExtension_flow]
  conv_rhs => rw [← torusEnergy_reflectSite 1 c]
  congr 1
  funext x
  apply Subtype.ext
  simp only [Function.comp_apply, flowConfig, reflect_cutoff]
  rw [reflectSite_involutive c y]

/-- A trace estimate at the base of a bond extends to the cutoff at its tip. -/
theorem trace_bound_at_tip {R n k : ℕ} [NeZero R] (δ a : ℝ) (e : Bond R)
    (q : Config (Site R R) n) (hc : δ ≤ chord q e)
    (h : ∀ p : Config (Site R R) n, δ ≤ chord p e →
      flowTrace (logMoveCutoff e.1 k) (torusEnergy 1) p ≤ -a) :
    flowTrace (logMoveCutoff e.tip k) (torusEnergy 1) q ≤ -a := by
  let c := e.1 + e.tip
  have hbase : reflectSite c e.1 = e.tip := by
    dsimp [c, reflectSite]
    abel
  have htip : reflectSite c e.tip = e.1 := by
    dsimp [c, reflectSite]
    abel
  have hp : chord (q ∘ reflectSite c) e = chord q e := by
    simp only [chord, Function.comp_apply, hbase, htip, norm_sub_rev]
  have ht := h (q ∘ reflectSite c) (hp ▸ hc)
  rwa [reflect_trace, hbase] at ht

end SigmaModel.CompactInitialFlowTests
