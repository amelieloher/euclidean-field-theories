module

public import SigmaModel.Proofs.Exp.WeightSplit.Buffers
public import SigmaModel.Proofs.Exp.Region.Geometry

/-! Separation of read sets in a common Gaussian region, LowWindowRetainedBound, L2012.
The region need only contain the retained supports. -/

public section

namespace SigmaModel.WindowRetained

open Classical Bg.Polymer ExpMarginals
open scoped Matrix

variable {𝕜 G G' : Type} [RCLike 𝕜] [AddCommGroup G] [AddCommGroup G']
  {n : ℕ} (X : StepOn 𝕜 n G G')

/-- The inner read sets have zero cross covariance in any ambient region. -/
theorem separated_read_covariance (hg : X.g.IsLawful) (hc : X.T.IsCoarse X.g X.T')
    (hM : 100 * (X.g.side : ℝ) ≤ X.M) {C D : Finset (StepLabel G G')}
    (hd : Disjoint (supportUnion X.supp C) (supportUnion X.supp D))
    (B : Finset G') (m : Finset (Mark G G')) {x y : G}
    (hx : x ∈ X.sites (ExpRegion.readBlocks X C))
    (hy : y ∈ X.sites (ExpRegion.readBlocks X D)) :
    X.covK B m x y = 0 := by
  apply ExpMarginals.cov_far X
  intro hdist
  have hys : y ∈ X.sites (supportUnion X.supp C) := by
    apply local_site X hg hc hM (ExpRegion.read_buffer X hg hM C) hx
    exact (site_close X.T hdist).mono (by
      linarith [range_le X, Nat.cast_nonneg (α := ℝ) X.M])
  have hyD := sites_mono X (ExpRegion.read_subset_support X hg hM D) hy
  exact Finset.disjoint_left.mp hd ((sites_mem X hg hc _ _).mp hys)
    ((sites_mem X hg hc _ _).mp hyD)

end SigmaModel.WindowRetained
