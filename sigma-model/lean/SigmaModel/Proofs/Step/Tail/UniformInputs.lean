module

public import SigmaModel.Proofs.Exp.CentreMean.Proof
public import SigmaModel.Proofs.Exp.TransferBound.Windows
public import SigmaModel.Proofs.Exp.Precision.Precision
public import SigmaModel.Statements.Exp.AssemblyWeights

/-! Joint scale thresholds for the mean and covariance inputs of MovedTail, L1818–L1823. -/

public section

namespace SigmaModel.StepTail

/-- The centre mean and covariance estimates hold at common disk-step thresholds. -/
theorem tail_common_inputs (hLarge : LargeStep.Stmt) (n : ℕ) (Cl : StepClass)
    (hn : 3 ≤ n) (hCl : Cl.IsValid) :
    ForDiskSteps n Cl fun {_} _ {G G'} _ _ m K _ _ _ X =>
      (∀ (s : StepState n G G') (o : G'),
        0 ≤ X.u ∧ (wide X.g X.T' X.M 1 {o} ⊆ s.B →
          X.IsGood s (wide X.g X.T' X.M 1 {o}) →
          ∀ y ∈ X.free s.B s.m, X.T.blockOf X.g X.T' y = o →
            SigmaModel.JetAt 8 X.u' (fun U => X.mu {s with V := U} y) s.V
              (K * X.big ^ m * X.u))) ∧
      (X.toStepData.IsNormal ∧ 0 < X.eps ∧ 0 < X.u ∧ X.u ≤ X.u' ∧ X.u' ≤ 2 * X.u ∧
        1 ≤ X.p ∧ X.u ≤ 2 * (X.eps * X.p) ∧ X.u' ≤ 1 / 8 ∧
        0 ≤ 3 * X.Kc * X.u ∧ 3 * X.Kc * X.u ≤ 1 / 8 ∧
        ∀ B μ, (∀ x y, |X.covK B μ x y| ≤ K) ∧
          ∀ f : G → ℝ, K⁻¹ * ∑ x ∈ X.free B μ, f x ^ 2 ≤
            ∑ x ∈ X.free B μ, ∑ y ∈ X.free B μ, f x * X.covK B μ x y * f y) := by
  classical
  exact ForDiskSteps.and (by omega : 2 ≤ n) (CentreMean.proof n Cl hn hCl)
    (DensityTransferBound.covariance_scales_uniform PrecisionAt.proof hLarge n Cl hn hCl)
    (by
      intro 𝕜 _ G G' _ _ X m m' K K' r δ κ hnormal _ hm hK hKK h st o
      obtain ⟨hu, h⟩ := h st o
      refine ⟨hu, fun hwin hgood y hy hY => ?_⟩
      obtain ⟨hs, hb⟩ := h hwin hgood y hy hY
      refine ⟨hs, fun j hj A hA => (hb j hj A hA).trans ?_⟩
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul hKK (pow_le_pow_right₀ hnormal.big hm)
          (by positivity [show 0 ≤ X.big from zero_le_one.trans hnormal.big])
          (zero_le_one.trans (hK.trans hKK))) hu)
    (by
      intro 𝕜 _ G G' _ _ X m m' K K' r δ κ _ _ _ hK hKK h
      obtain ⟨hnorm, heps, hu, huu', hu'u, hp, hscale, hu', hcap₀, hcap, hcov⟩ := h
      refine ⟨hnorm, heps, hu, huu', hu'u, hp, hscale, hu', hcap₀, hcap, fun B μ => ?_⟩
      refine ⟨fun x y => ((hcov B μ).1 x y).trans hKK, fun f => ?_⟩
      exact (mul_le_mul_of_nonneg_right (inv_anti₀ (zero_lt_one.trans_le hK) hKK)
        (Finset.sum_nonneg fun _ _ => sq_nonneg _)).trans ((hcov B μ).2 f))

end SigmaModel.StepTail
