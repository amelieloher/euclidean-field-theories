module

public import SigmaModel.Proofs.Cal.CancelContraction.ClippedRemainder

/-!
# Differential of the clipped remainder on the pass plateau, P2:L4956
-/

public section

open Filter
open scoped Topology

namespace SigmaModel.CalCancelContraction

open Compact Cal Bg

private theorem normalized_short_bonds_eventually {X B : Type} [Fintype X] [Fintype B] {n : ℕ}
    (q : Config X n) (bonds : Finset B) (start tip : B → X) {ε : ℝ}
    (hq : ∀ b ∈ bonds, ‖(q (start b) : Amb n) - q (tip b)‖ < ε) :
    ∀ᶠ v : X → Amb n in 𝓝 (ambientConfig q),
      ∀ b ∈ bonds, ‖hat (v (start b)) - hat (v (tip b))‖ < ε := by
  classical
  let p := ambientConfig q
  have hc (z : X) : ContinuousAt (fun v : X → Amb n => hat (v z)) p :=
    (CompactMinimumComparison.hat_smooth
      (norm_ne_zero_iff.1 (by change ‖(q z : Amb n)‖ ≠ 0; simp))).continuousAt.comp
      (f := fun v : X → Amb n => v z) (continuous_apply z).continuousAt
  rw [Filter.eventually_all]
  intro b
  by_cases h : b ∈ bonds
  · have hb := ((hc (start b)).sub (hc (tip b))).norm
    have hh : ‖hat (p (start b)) - hat (p (tip b))‖ < ε := by
      simpa [p, ambientConfig, hat] using hq b h
    exact (hb.eventually (gt_mem_nhds hh)).mono fun _ h' _ => h'
  · exact Eventually.of_forall fun _ hb => False.elim (h hb)

/-- The cutoff has the same differential as the remainder if all its bonds are strictly
inside the pass plateau. -/
theorem clippedRemainder_derivative_eq {s : Schedule} {hs : s.Valid} {l m : ℕ}
    {i : Fin (s.J+1)} {x : s.LevelSite true i} {ε : ℝ} {S : SmoothTests s l}
    (χ : PassProfile 1 2) (hε : 0 < ε) (q : Level s true i)
    (hq : ∀ b ∈ internalBonds hs i x m, chord q b < ε) :
    letI := s.levelNeZero hs true i
    fderiv ℝ (normalizedExtension (clippedRemainder hs S χ i x m ε)) (ambientConfig q) =
      fderiv ℝ (normalizedExtension (S.remainder i x)) (ambientConfig q) := by
  have := s.levelNeZero hs true i
  let p := ambientConfig q
  have hnear : ∀ᶠ v in 𝓝 p, ∀ z, v z ≠ 0 := by
    rw [Filter.eventually_all]
    exact fun z => (continuous_apply z).continuousAt.eventually_ne
      (norm_ne_zero_iff.1 (by change ‖(q z : Amb s.n)‖ ≠ 0; simp))
  have hclose := normalized_short_bonds_eventually q (internalBonds hs i x m)
    Prod.fst Bond.tip hq
  apply Filter.EventuallyEq.fderiv_eq
  filter_upwards [hnear, hclose] with v hnv hcv
  let u : Level s true i := fun z => unitSpin (v z) (hnv z)
  have hz : chordMask χ ε (internalBonds hs i x m) Prod.fst Bond.tip u = 1 :=
    chordMask_plateau χ hε _ _ _ u (fun b hb => (hcv b hb).le)
  unfold normalizedExtension
  rw [dite_eq_left hnv, dite_eq_left hnv]
  change chordMask χ ε (internalBonds hs i x m) Prod.fst Bond.tip u • S.remainder i x u =
    S.remainder i x u
  rw [hz, one_smul]

end SigmaModel.CalCancelContraction
