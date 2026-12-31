module

public import SigmaModel.Proofs.Exp.Marginals.Covariance
public import SigmaModel.Proofs.Step.WindowPolynomial.Marginals
public import SigmaModel.Proofs.Step.WindowTail.Geometry

/-! Padding the finite noise carrier by complete inverse windows, L2040–L2048. -/

public section

namespace SigmaModel.WindowRetained

open Classical Finset ExpMarginals

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ}

/-- A complete covariance window about each free site of a block set fits in its
one-M padding. -/
theorem complete_window_in_wide (X : StepOn 𝕜 n Lattice Lattice)
    (hT : X.T = Periods.plane)
    (hg : X.g.IsLawful) (hc : X.T.IsCoarse X.g X.T')
    (hM : 100 * (X.g.side : ℝ) ≤ X.M) (hr : 3 * (X.range : ℝ) + 3 ≤ X.M / 2)
    (B : Finset Lattice) {x : Lattice} (hx : x ∈ X.free B ∅) :
    planeBall x (3 * X.range + 3) ⊆ X.free (wide X.g X.T' X.M 1 B) ∅ := by
  classical
  intro y hy
  have hx' := (mem_filter.mp hx).1
  have hd : X.T.dist x y ≤ X.M / 2 := by
    rw [hT, ExpReferenceWindows.plane_dist]
    exact ((CentreChords.mem_plane_ball x y _).mp hy).trans hr
  have hs := ExpMarginals.local_site X hg hc hM (U := B)
    (S := wide X.g X.T' X.M 1 B) Finset.Subset.rfl hx'
    (ExpMarginals.site_close X.T hd)
  exact mem_filter.mpr ⟨hs, by simp [StepOn.Near, IsNear]⟩

end SigmaModel.WindowRetained
