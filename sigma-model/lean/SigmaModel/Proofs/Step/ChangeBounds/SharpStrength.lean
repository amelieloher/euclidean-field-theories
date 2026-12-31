module

public import SigmaModel.Proofs.Step.ChangeBounds.Affine
public import SigmaModel.Proofs.Step.ChangeBounds.Scalars
public import SigmaModel.Proofs.Step.BulkTests.Proof

/-! Direct affine extraction from the order-two smooth-family budget,
L1722–L1741 and L2116–L2128. -/

public section

namespace SigmaModel.ChangeBudget

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ}

/-- The aligned raw-family budget controls the bulk affine coefficient. -/
theorem norm_shift_le (R : Restoration 𝕜 n) {r : ℕ} {s A : ℝ}
    (hr : 2 ≤ r) (hu : 0 < R.u) (hs : 0 ≤ s)
    (h : R.raw.IsRegular Periods.plane r R.M R.u s A) :
    ‖R.shift‖ ≤ A / R.u^2 := by
  obtain ⟨B, hB, hb⟩ := h.bound
  let I := Finset Lattice × Finset (EdgeOf Lattice)
  let b (p : I) := B 0 p.1 p.2
  have ht (p : I) := term_tests R hr hu R.raw
    ((TermFamily.isRegular_iff _).mp h).2.1 B hB 0 p.1 p.2
  have hpos (p : I) : 0 ≤ b p := (norm_nonneg _).trans (ht p).1
  have hsum (S : Finset I) : ∑ p ∈ S, b p ≤ A := by
    refine (Finset.sum_le_sum fun p _ => ?_).trans (hb 0 S)
    exact le_mul_of_one_le_left (hpos p) (Real.one_le_exp (by positivity))
  have hsb : Summable b := summable_of_sum_le hpos hsum
  have htests := (RawBulkTests.proof 𝕜 n R r s A hr hu hs h) 0
  unfold Restoration.shift
  calc
    _ ≤ ∑' p : I, ‖R.testSlope 0 0 (R.raw 0 p.1 p.2)‖ :=
      norm_tsum_le_tsum_norm (htests.2 0)
    _ ≤ ∑' p : I, b p / R.u^2 :=
      (htests.2 0).tsum_le_tsum (fun p => (ht p).2 0) (hsb.div_const _)
    _ = (∑' p : I, b p) / R.u^2 := tsum_div_const
    _ ≤ _ := div_le_div_of_nonneg_right (hsb.tsum_le_of_sum_le hsum) (by positivity)

/-- The direct order-two budget is enough for both the polynomial strength guard
and a polynomial bound on the shift itself. -/
theorem sharp_strength (X : StepData) (D : BulkPart 𝕜 n)
    {m r : ℕ} {s K Q : ℝ} (hL : X.IsLarge (m+1) Q)
    (hr : 2 ≤ r) (hs : 0 ≤ s) (hK : 1 ≤ K) (hQ : 16*K ≤ Q)
    (hRaw : (X.onPlane D).smoothOut.IsRegular Periods.plane r X.M' X.u' s
      (K * X.eps^2 * X.big^m))
    (e v : Amb n) (hf : IsFrame e v) :
    let R := X.restoration D hf
    ‖R.shift‖ ≤ 4*K*X.big^m ∧ ‖R.strength - (X.b : 𝕜)‖ ≤ X.b/4 := by
  let R := X.restoration D hf
  have hu : 0 < X.u' := hL.ratioU.1.trans_le hL.ratioU.2.1
  have he := hL.normal.eps_pos
  have hb := zero_lt_one.trans_le hL.normal.strength
  have hbe : X.b * X.eps^2 = 1 := by
    rw [StepData.eps, inv_pow, Real.sq_sqrt hb.le]
    exact mul_inv_cancel₀ hb.ne'
  have hraw' : R.raw.IsRegular Periods.plane r R.M R.u s
      (K * X.eps^2 * X.big^m) := hRaw
  have hshift := norm_shift_le R hr hu hs hraw'
  have hmul : X.u'^2 * ‖R.shift‖ ≤ K * X.eps^2 * X.big^m := by
    rw [mul_comm]
    exact (le_div_iff₀ (sq_pos_of_pos hu)).mp hshift
  have hz : ‖R.shift‖ ≤ 4*K*X.big^m := by
    calc
      _ ≤ (4*X.b*X.u'^2) * ‖R.shift‖ :=
        le_mul_of_one_le_left (norm_nonneg _) hL.strength_mul_threshold_sq
      _ = (4*X.b) * (X.u'^2 * ‖R.shift‖) := by ring
      _ ≤ (4*X.b) * (K*X.eps^2*X.big^m) :=
        mul_le_mul_of_nonneg_left hmul (by positivity)
      _ = 4*K*(X.b*X.eps^2)*X.big^m := by ring
      _ = _ := by rw [hbe, mul_one]
  have hsmall := large_factor hL (by positivity : 0 ≤ 16*K) hQ (by omega : m ≤ m+1)
  have hsmall' : (16*K*X.big^m) * X.eps^2 ≤ 1 := by
    rw [pow_two, ← mul_assoc]
    exact (mul_le_mul_of_nonneg_right hsmall he.le).trans
      (by simpa using hL.normal.eps_le_one)
  have hbound : 4*K*X.big^m ≤ X.b/4 := by
    apply (mul_le_mul_iff_right₀ (sq_pos_of_pos he)).mp
    calc
      _ = (16*K*X.big^m*X.eps^2)/4 := by ring
      _ ≤ 1/4 := by gcongr
      _ = X.b/4 * X.eps^2 := by rw [div_mul_eq_mul_div, hbe]
      _ = X.eps^2 * (X.b/4) := by ring
  refine ⟨hz, ?_⟩
  change ‖(X.b : 𝕜) + R.shift - (X.b : 𝕜)‖ ≤ X.b/4
  rw [add_comm, add_sub_cancel_right]
  exact hz.trans hbound

end SigmaModel.ChangeBudget
