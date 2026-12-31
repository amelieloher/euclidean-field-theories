module

public import SigmaModel.Proofs.Stiff.GraphGrowth.Blocks
public import SigmaModel.Proofs.Moves.FineMatch.Squares
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Torus adjacency under signed affine maps (for `BlockFineMatch`, P2:L973–978)

The adjacency argument adapts `Proofs/Stiff/GluedFineMatch/Proof.lean` in this repository.
-/

public section

namespace SigmaModel.BlockFineMatch

open FineMatch GluedGraphGrowth

private theorem natAbs_small_iff {R k : ℕ} [NeZero R] (d : ℤ) (hd : d.natAbs + 2 ≤ R)
    (hk : k ≤ 1) : ((d : ZMod R).valMinAbs).natAbs = k ↔ d.natAbs = k := by
  constructor
  · intro h
    have hdvd : (R : ℤ) ∣ d - (d : ZMod R).valMinAbs := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      simp
    have hzero := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hdvd
      (by rw [Int.natAbs_natCast]; omega)
    omega
  · intro h
    rw [natAbs_valMinAbs_intCast d (by omega), h]

/-- A signed affine map preserves adjacency for equal periods. It also preserves adjacency into
a different period if neither period can wrap the coordinate differences into unit steps. -/
theorem signedAffine_adjacency {R R' : ℕ} [NeZero R] [NeZero R']
    {x z : Site R R} {x' z' : Site R' R'} {σ c : Fin 2 → ℤ}
    (hσ : ∀ j, σ j = 1 ∨ σ j = -1)
    (hx : ∀ j, crd x' j = ((σ j * ((crd x j).val : ℤ) + c j : ℤ) : ZMod R'))
    (hz : ∀ j, crd z' j = ((σ j * ((crd z j).val : ℤ) + c j : ℤ) : ZMod R'))
    (h : R = R' ∨ ∀ j, (((crd x j).val : ℤ) - (crd z j).val).natAbs + 2 ≤ min R R') :
    siteDist x' z' = 1 ↔ siteDist x z = 1 := by
  have axis (j : Fin 2) (k : ℕ) (hk : k ≤ 1) :
      ((crd x' j - crd z' j).valMinAbs).natAbs = k ↔
        ((crd x j - crd z j).valMinAbs).natAbs = k := by
    let d : ℤ := ((crd x j).val : ℤ) - (crd z j).val
    have h₁ : crd x j - crd z j = (d : ZMod R) := by simp [d]
    have h₂ : crd x' j - crd z' j = ((σ j * d : ℤ) : ZMod R') := by
      rw [hx j, hz j, ← Int.cast_sub]
      congr 1
      dsimp [d]
      ring
    have h₃ : ((((σ j * d : ℤ) : ZMod R')).valMinAbs).natAbs =
        (((d : ZMod R')).valMinAbs).natAbs := by
      rcases hσ j with hs | hs <;> simp [hs, ZMod.natAbs_valMinAbs_neg]
    rw [h₁, h₂, h₃]
    rcases h with rfl | hshort
    · rfl
    have hd : d.natAbs + 2 ≤ min R R' := hshort j
    rw [natAbs_small_iff d (hd.trans (min_le_right _ _)) hk,
      natAbs_small_iff d (hd.trans (min_le_left _ _)) hk]
  have h00 := axis 0 0 (by omega)
  have h01 := axis 0 1 le_rfl
  have h10 := axis 1 0 (by omega)
  have h11 := axis 1 1 le_rfl
  rw [siteDist_crd, siteDist_crd]
  omega

end SigmaModel.BlockFineMatch
