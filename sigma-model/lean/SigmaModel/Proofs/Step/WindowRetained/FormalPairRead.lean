module

public import SigmaModel.Proofs.Step.WindowRetained.FormalOriginCumulants
public import SigmaModel.Proofs.Step.WindowRetained.WindowSetup

/-! Common Gaussian readout of each retained weighted pair, LowWindowRetainedBound,
L2040–L2055. -/

public section

namespace SigmaModel.WindowRetained

open Classical

theorem formal_pair_read {n : ℕ} (X₀ : StepData) (Y : Lattice)
    (L : Finset (StepLabel Lattice Lattice)) (hP : FormalWindowPolynomial.Stmt)
    (H : WindowSetup (n := n) X₀ Y L) (hW : RegionalWickData n X₀) :
    let X := X₀.onPlane (𝕜 := ℝ) (n := n) ⟨0,0,0⟩
    let W := lowMomentWindow X₀ Y
    let B := paddedRegion X Y
    ∀ o (V : Config Lattice n) (p : ℕ × ℕ), p.1 ≤ 5 → p.2 ≤ 5 →
      formalPair X₀ Y B W o p V =
        X₀.eps^p.1*X₀.eps^p.2*
          (gramCov n (X₀.shortIn n).ops.cov
            (((X₀.shortIn n).term p.1 Y).inWindow (X.windowLegs W))
            (((X₀.shortIn n).term p.2 o).inWindow (X.windowLegs W))).eval
              (X₀.legs Y V 0) := by
  intro X W B o V p hj hk
  have h := gaussian_window_pair X₀ hP W B Y V
    (free_window_subset_padding X₀ Y) H.complete H.gaussian (hW B).1 (hW B).2 o p.1 p.2 hj hk
  dsimp only at h
  unfold formalPair weightedCoefficient
  rw [integral_covariance_const_mul,h]

end SigmaModel.WindowRetained
