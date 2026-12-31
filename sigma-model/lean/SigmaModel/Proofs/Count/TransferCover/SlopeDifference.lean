module

public import SigmaModel.Defs.Step.Restore

/-! The affine counterterm difference before the mask changes (L7005–L7015). -/

public section

namespace SigmaModel

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ}

/-- The absolute sum of the slope remainders' differences is bounded by the
raw affine differences, the strength difference and the kinetic affine
differences. -/
theorem Restoration.slopeRest_sub_sum_le (R S : Restoration 𝕜 n)
    (μ : Fin 2) (Y : Lattice) :
    let a := fun k : Finset Lattice × Finset (EdgeOf Lattice) =>
      R.testSlope μ Y (R.raw Y k.1 k.2) - S.testSlope μ Y (S.raw Y k.1 k.2)
    let b := fun k : Finset Lattice × Finset (EdgeOf Lattice) =>
      R.testSlope μ Y (R.energyRaw Y k.1 k.2)
    let c := fun k : Finset Lattice × Finset (EdgeOf Lattice) =>
      R.testSlope μ Y (R.energyRaw Y k.1 k.2) - S.testSlope μ Y (S.energyRaw Y k.1 k.2)
    (Summable fun k => ‖a k‖) → (Summable fun k => ‖b k‖) →
    (Summable fun k => ‖c k‖) →
    (Summable fun k : Finset Lattice × Finset (EdgeOf Lattice) =>
      ‖R.slopeRest μ Y k.1 k.2 - S.slopeRest μ Y k.1 k.2‖) ∧
      (∑' k : Finset Lattice × Finset (EdgeOf Lattice),
        ‖R.slopeRest μ Y k.1 k.2 - S.slopeRest μ Y k.1 k.2‖) ≤
      (∑' k, ‖a k‖) + ‖R.shift - S.shift‖ * (∑' k, ‖b k‖) +
        ‖S.shift‖ * (∑' k, ‖c k‖) := by
  intro a b c ha hb hc
  have hdom (k : Finset Lattice × Finset (EdgeOf Lattice)) :
      ‖R.slopeRest μ Y k.1 k.2 - S.slopeRest μ Y k.1 k.2‖ ≤
        ‖a k‖ + ‖R.shift - S.shift‖ * ‖b k‖ + ‖S.shift‖ * ‖c k‖ := by
    have he : R.slopeRest μ Y k.1 k.2 - S.slopeRest μ Y k.1 k.2 =
        a k - (R.shift - S.shift) * b k - S.shift * c k := by
      simp only [Restoration.slopeRest, a, b, c]
      ring
    rw [he]
    exact (norm_sub_le _ _).trans
      (add_le_add ((norm_sub_le _ _).trans (add_le_add le_rfl (norm_mul_le _ _)))
        (norm_mul_le _ _))
  have hb' := hb.mul_left ‖R.shift - S.shift‖
  have hc' := hc.mul_left ‖S.shift‖
  have h := ((ha.add hb').add hc').of_nonneg_of_le (fun _ => norm_nonneg _) hdom
  refine ⟨h, (h.tsum_le_tsum hdom ((ha.add hb').add hc')).trans_eq ?_⟩
  rw [(ha.add hb').tsum_add hc', ha.tsum_add hb', hb.tsum_mul_left, hc.tsum_mul_left]

end SigmaModel
