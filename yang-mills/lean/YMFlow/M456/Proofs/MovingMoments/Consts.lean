module

public import YMFlow.M456.Proofs.MovingMoments.Tree
public import YMFlow.M456.Statements.Local

/-!
# l.movingmoments: the `ℓ¹` norm of `f̃` (13:270)

"The field $\tilde f_{p,\xi}$ has $\ell^2$ norm at most $Cj^2\le C(1+r)^2$ and is supported by $C(1+r)^4$ links,
so its $\ell^1$ norm is at most $C(1+r)^4$": the restriction of a field to the internal links of `Y_r` has
`ℓ¹` norm at most `|Y_r|^{1/2}` times its `ℓ²` norm, and `|Y_r| ≤ 4(2r+1)⁴`.
-/

@[expose] public section

noncomputable section

namespace YMFlow.M456.Proofs.MovingMoments

open YMFlow YMFlow.M456

variable {N : ℕ}

/-- The `ℓ¹` norm on `Y_r` of a field whose squares have sum at most `X²`. -/
theorem sum_norm_box_le {g : Field ℤ (Lie N)} (r : ℕ) {X : ℝ} (hX : 0 ≤ X)
    (h : ∑' e, ENNReal.ofReal (‖g e‖ ^ 2) ≤ ENNReal.ofReal (X ^ 2)) :
    ∑ e ∈ YMFlow.Lib.Misc.boxLinks r, ‖g e‖ ≤ 2 * (2 * r + 1) ^ 2 * X := by
  have h2 : ∑ e ∈ YMFlow.Lib.Misc.boxLinks r, ‖g e‖ ^ 2 ≤ X ^ 2 := by
    have h1 : ENNReal.ofReal (∑ e ∈ YMFlow.Lib.Misc.boxLinks r, ‖g e‖ ^ 2) ≤ ENNReal.ofReal (X ^ 2) := by
      rw [ENNReal.ofReal_sum_of_nonneg fun e _ => sq_nonneg _]
      exact (ENNReal.sum_le_tsum _).trans h
    exact (ENNReal.ofReal_le_ofReal_iff (sq_nonneg _)).mp h1
  have hcs := sq_sum_le_card_mul_sum_sq (s := YMFlow.Lib.Misc.boxLinks r) (f := fun e => ‖g e‖)
  have hc := YMFlow.Lib.Misc.card_boxLinks_le r
  have hs0 : 0 ≤ ∑ e ∈ YMFlow.Lib.Misc.boxLinks r, ‖g e‖ := Finset.sum_nonneg fun e _ => norm_nonneg _
  have hsq : (∑ e ∈ YMFlow.Lib.Misc.boxLinks r, ‖g e‖) ^ 2 ≤ (2 * (2 * r + 1) ^ 2 * X) ^ 2 := by
    calc (∑ e ∈ YMFlow.Lib.Misc.boxLinks r, ‖g e‖) ^ 2 ≤ (YMFlow.Lib.Misc.boxLinks r).card * ∑ e ∈ YMFlow.Lib.Misc.boxLinks r, ‖g e‖ ^ 2 := hcs
      _ ≤ (4 * (2 * r + 1) ^ 4) * X ^ 2 :=
          mul_le_mul hc h2 (Finset.sum_nonneg fun e _ => sq_nonneg _) (by positivity)
      _ = (2 * (2 * r + 1) ^ 2 * X) ^ 2 := by ring
  exact (pow_le_pow_iff_left₀ hs0 (by positivity) (by norm_num)).mp hsq

/-- The same for the restriction to `Y_r`. -/
theorem sum_norm_restrictBox_le {g : Field ℤ (Lie N)} (r : ℕ) {X : ℝ} (hX : 0 ≤ X)
    (h : ∑' e, ENNReal.ofReal (‖g e‖ ^ 2) ≤ ENNReal.ofReal (X ^ 2)) :
    ∑ e ∈ YMFlow.Lib.Misc.boxLinks r, ‖restrictBox r g e‖ ≤ 2 * (2 * r + 1) ^ 2 * X := by
  rw [Finset.sum_congr rfl fun e he => by
    rw [show restrictBox r g e = g e by simp [restrictBox, YMFlow.Lib.Misc.mem_boxLinks.mp he]]]
  exact sum_norm_box_le r hX h

end YMFlow.M456.Proofs.MovingMoments
