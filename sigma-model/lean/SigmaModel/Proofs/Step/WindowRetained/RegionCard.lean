module

public import SigmaModel.Proofs.Step.WindowRetained.PaddedRegion
public import SigmaModel.Proofs.Tools.Place.Place

/-! Polynomial sizes of the common Gaussian region and all retained row sets,
LowWindowRetainedBound, L2028–L2048. -/

public section

namespace SigmaModel.WindowRetained

open Classical Finset

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ}
  (X : StepOn 𝕜 n Lattice Lattice)

/-- The common padded region has at most quadratic volume in the incoming radius. -/
theorem padded_region_card (hT : X.T' = Periods.plane) (hg : X.g.IsLawful)
    (hM : 1 ≤ X.M) (hMM' : X.M' ≤ X.M) (Y : Lattice) :
    (paddedRegion X Y).card ≤ (14 * X.M + 1) ^ 2 := by
  refine (card_le_card (padded_subset_ball X hT hg hM hMM' Y)).trans ?_
  have h := Tools.projected_ball_card Periods.plane Y ((7 * X.M : ℕ) : ℝ)
  rw [Nat.ceil_natCast] at h
  rw [show 2 * (7 * X.M) = 14 * X.M by omega] at h
  simpa [Periods.ball,Periods.plane] using h

/-- Each fine or coarse site contributes at most two bonds. -/
theorem bondsIn_card_le {G : Type} [AddCommGroup G] (T : Periods G) (P : Finset G) :
    (T.bondsIn P).card ≤ 2 * P.card := by
  unfold Periods.bondsIn
  exact (Finset.card_filter_le _ _).trans_eq (by simp [mul_comm])

/-- The number of selected affine rows is bounded linearly in the fine sites and blocks. -/
theorem rows_card_le (B : Finset Lattice) :
    (X.rows B ∅).card ≤ 4 * (X.sites B).card + B.card := by
  unfold StepOn.rows
  refine (card_filter_le _ _).trans ?_
  rw [card_disjSum,card_product,card_univ,Fintype.card_fin]
  have h : (X.edges B).card ≤ 2 * (X.sites B).card :=
    bondsIn_card_le X.T (X.sites B)
  omega

end SigmaModel.WindowRetained
