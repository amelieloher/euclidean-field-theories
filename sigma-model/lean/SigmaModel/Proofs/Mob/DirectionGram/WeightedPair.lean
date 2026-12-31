module

public import SigmaModel.Proofs.Mob.TrialGradient.Moments

/-! Weighted scalar comparison in L5555–L5557. -/

public section

namespace SigmaModel.MobTrialPairing

open MobTrialGradientProof

/-- The weighted pairing error is controlled by the averaged scalar errors,
the normalization error, and the error in the counting product. -/
theorem weighted_pair_error {I : Type} [Fintype I] [Nonempty I]
    (w : I → ℂ) (r : I → ℝ) (T : ℂ) (a lam W Cl ε : ℝ)
    (ha : 0 ≤ a) (ha₁ : a ≤ 1) (hlam : 0 ≤ lam) (_hW : 0 ≤ W)
    (hCl : 0 ≤ Cl) (hε : 0 ≤ ε) (hε₁ : ε ≤ 1)
    (hscale : |lam-1| ≤ Cl*ε)
    (hw : ∀ i, ‖w i‖ ≤ (Fintype.card I : ℝ)⁻¹*W)
    (hT : ‖(∑ i, w i)-T‖ ≤ 8*W*ε) :
    ‖(lam : ℂ) * (∑ i, w i * (r i : ℂ)) - (a : ℂ)*T‖ ≤
      (1+Cl)*W*average (fun i => |r i-a|) + (Cl+8)*W*ε := by
  classical
  let N : ℝ := Fintype.card I
  have hN : 0 < N := by dsimp [N]; positivity
  have hsum : ‖∑ i, w i‖ ≤ W := by
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun i _ => hw i).trans_eq ?_)
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    change N * (N⁻¹*W) = W
    field_simp
  have hdiff : ‖∑ i, w i * ((r i-a : ℝ) : ℂ)‖ ≤
      W * average (fun i => |r i-a|) := by
    refine (norm_sum_le _ _).trans ?_
    simp only [norm_mul, Complex.norm_real]
    refine (Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hw i)
      (abs_nonneg _)).trans_eq ?_
    unfold average
    rw [← Finset.mul_sum, smul_eq_mul]
    ring
  have hlam' : lam ≤ 1+Cl := by
    have hh := le_abs_self (lam-1)
    nlinarith [mul_le_mul_of_nonneg_left hε₁ hCl]
  have hne : 0 ≤ average (fun i => |r i-a|) := by
    unfold average
    exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => abs_nonneg _)
  have heq : (lam : ℂ) * (∑ i, w i * (r i : ℂ)) - (a : ℂ)*T =
      (lam : ℂ) * (∑ i, w i * ((r i-a : ℝ) : ℂ)) +
      ((lam-1 : ℝ) : ℂ) * (a : ℂ) * (∑ i, w i) +
      (a : ℂ) * ((∑ i, w i)-T) := by
    push_cast
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
    ring
  rw [heq]
  refine (norm_add_le _ _).trans ((add_le_add (norm_add_le _ _) le_rfl).trans ?_)
  simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hlam, abs_of_nonneg ha]
  calc
    _ ≤ (1+Cl)*(W*average (fun i => |r i-a|)) + (Cl*ε)*1*W + 1*(8*W*ε) := by
      gcongr
    _ = _ := by ring

end SigmaModel.MobTrialPairing
