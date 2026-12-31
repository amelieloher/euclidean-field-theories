module

public import SigmaModel.Proofs.Exp.IntegralBase.Geometry
public import SigmaModel.Proofs.Exp.IntegralBase.ReadSets
public import SigmaModel.Proofs.Exp.IntegralBase.DrawCount
import SigmaModel.Proofs.Obs.Energy.BlockSites

/-! Polynomial sizes in the integrated estimate of SelectionIntegralBase, L1664–L1675. -/

public section

namespace SigmaModel.IntegralBase

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ} {G G' : Type}
    [AddCommGroup G] [AddCommGroup G'] (X : StepOn 𝕜 n G G')

theorem region_site_card (B : Finset G') :
    (X.sites B).card ≤ B.card * X.g.block.card := by
  classical
  calc
    _ ≤ ∑ Y ∈ B, (X.g.block.image (X.T.siteOf X.g X.T' Y)).card := Finset.card_biUnion_le
    _ ≤ ∑ _Y ∈ B, X.g.block.card := Finset.sum_le_sum fun _ _ => Finset.card_image_le
    _ = _ := by simp

theorem block_card_bound (hg : X.g.IsLawful) (L : ℕ)
    (hs : X.g.side = L ∨ X.g.side = 5*L) :
    X.g.block.card ≤ (20*L+1)^2 := by
  have h := ObsEnergy.block_card_le hg
  rw [Fintype.card_coe,ObsEnergy.blockBox,Pi.card_Icc] at h
  have he : (Finset.Icc (-(2*(X.g.side : ℤ))) (2*(X.g.side : ℤ))).card =
      4 * X.g.side + 1 := by rw [Int.card_Icc]; omega
  simp only [he,Finset.prod_const,Finset.card_univ,Fintype.card_fin] at h
  refine h.trans ?_
  apply Nat.pow_le_pow_left
  rcases hs with hs|hs <;> omega

theorem free_card_bound (B : Finset G') (m : Finset (Mark G G')) :
    (X.free B m).card ≤ B.card * X.g.block.card := by
  classical
  exact (Finset.card_filter_le _ _).trans (region_site_card X B)

theorem read_card_bound (B : Finset G') (C : Finset (StepLabel G G')) :
    (readSites X B C).card ≤ B.card * X.g.block.card :=
  (Finset.card_le_card (read_subset_free X B C)).trans (free_card_bound X B _)

end SigmaModel.IntegralBase

