module

public import SigmaModel.Proofs.Exp.BondTerms.FarGeometry
public import SigmaModel.Proofs.Exp.BondTerms.Mean
public import SigmaModel.Proofs.Exp.BondTerms.PlaneU
import SigmaModel.Proofs.Obs.Fold.BlockSupport
import SigmaModel.Proofs.Obs.Grid.IndexSpread

/-!
# The quadratic normalization defect on an unassigned stencil (L1412–L1416)
For BondTermsSmall.
-/

public section

namespace SigmaModel.BondTerms

open ObsTorus
open scoped Matrix

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ} {G G' : Type} [AddCommGroup G] [AddCommGroup G']
    (X : StepOn 𝕜 n G G') (s : StepState n G G') (f : X.T'.bondsIn s.B)

theorem block_defect_local {A : ℕ → ℝ} (hg : X.g.IsRegular A) (hc : X.T.IsCoarse X.g X.T')
    (hM : 1000 * (X.g.side : ℝ) ≤ X.M) {a : Lattice} {o : G'}
    (ha : X.T'.proj a = o) (hf : NearBase X a 0 (X.g.mat *ᵥ (liftBond X s f).1))
    (hfar : ¬ X.Near s.m 5 (X.g.coarsePlace (liftBond X s f)))
    (hB : wide X.g X.T' X.M 1 {o} ⊆ s.B)
    (hsmall : X.IsSmall s (wide X.g X.T' X.M 1 {o}))
    (hK : 0 ≤ X.Kc) (hu : 0 ≤ X.u) (hKu : 3 * X.Kc * X.u ≤ 1 / 2)
    (Y : Lattice) (hY : NearBase X a 1 (X.g.mat *ᵥ Y)) :
    let y := X.T'.proj Y
    let m := mean X (fun x => (s.q x : Amb n)) y
    let h := X.chosen (fun _ => none) s.q y
    ‖h‖ = 1 ∧ ‖h - (s.V y : Amb n)‖ ≤ 6 * X.Kc * X.u ∧
      |‖m‖ - 1| ≤ (3 * X.Kc * X.u) ^ 2 / 2 ∧ m - h = (‖m‖ - 1) • h := by
  let y := X.T'.proj Y
  let q : Config Lattice n := fun k => s.q (X.T.siteOf X.g X.T' y k)
  have hq (k : Lattice) (hk : k ∈ X.g.block) :
      ‖(q k : Amb n) - s.V y‖ ≤ 3 * X.Kc * X.u := by
    let x := X.g.mat *ᵥ Y + k
    have hk0 := (ObsFold.mem_block hg.lawful k).mp hk
    have hx : X.g.index x = Y := by
      dsimp [x]
      rw [add_comm, hg.lawful.index_add, hk0, zero_add]
    have hnorm : euclNorm k ≤ 2 * X.g.side := by
      have h := (IndexSpread.proof X.g hg.lawful k k).2.1
      rw [hk0] at h
      have hb := base_displacement hg.lawful k 0
      simpa using hb.trans (by linarith)
    have hdist : euclNorm (x - X.g.mat *ᵥ Y) ≤ hop X := by
      dsimp [x]
      rw [add_sub_cancel_left]
      unfold hop
      linarith [Nat.cast_nonneg (α := ℝ) (cutRange X.M), Nat.cast_nonneg (α := ℝ) X.g.side]
    obtain ⟨hfree, hparent⟩ := fine_free X s f hg.lawful hc hM ha hf hfar hB x
      (hY.step X hdist) (by omega)
    have hs := hsmall (X.T.proj x) hfree hparent
    have hsite : X.T.siteOf X.g X.T' y k = X.T.proj x := site_project X.T X.T' hc Y k
    have hp : X.parent s.V (X.T.proj x) = s.V y := by
      rw [StepOn.parent, parent_project X.T X.T' hg.lawful hc, hx]
    unfold StepOn.turnSq at hs
    rw [hp, ← hsite] at hs
    change ‖(q k : Amb n) - s.V y‖ ^ 2 ≤ (3 * X.Kc * X.u) ^ 2 at hs
    exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hs
  have h := mean_defect X.g.block X.g.weight q (s.V y) (by positivity) hKu
    (fun k _ => weight_nonneg hg k) (weight_mass hg) hq
  obtain ⟨hm, hmlo, hh, hdisp, hdef⟩ := h
  let m := mean X (fun x => (s.q x : Amb n)) y
  let hhat := X.chosen (fun _ => none) s.q y
  change ‖m‖ ≤ 1 at hm
  change 1 - (3 * X.Kc * X.u) ^ 2 / 2 ≤ ‖m‖ at hmlo
  change ‖hhat‖ = 1 at hh
  change ‖hhat - (s.V y : Amb n)‖ ≤ 2 * (3 * X.Kc * X.u) at hdisp
  change m - hhat = (‖m‖ - 1) • hhat at hdef
  refine ⟨hh, by linarith, ?_, hdef⟩
  rw [abs_of_nonpos (by linarith : ‖m‖ - 1 ≤ 0)]
  linarith

end SigmaModel.BondTerms
