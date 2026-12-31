module

public import YMFlow.M1.Defs.Nodes

/-!
# The scalar covariance is bounded by its kernel (from x.gaussianenergy)

From the proof of x.gaussianenergy (M4–M6, `YMFlow.M456.Proofs.GaussianEnergy`, file `Trace.lean`), used also
for l.quadapprox: `|scalarCov C x y| ≤ M` from `|C e e'| ≤ M`.
-/

@[expose] public section

noncomputable section

namespace YMFlow.Lib.Gaussian

open YMFlow

variable {N : ℕ}

theorem abs_scalarCov_le {C : Kern} {M : ℝ} (hM : 0 ≤ M) (hCb : ∀ e e', |C e e'| ≤ M)
    (x y : Link ℤ × LieIdx N) : |scalarCov C x y| ≤ M := by
  unfold scalarCov
  split_ifs
  · exact hCb _ _
  · simpa using hM

end YMFlow.Lib.Gaussian
