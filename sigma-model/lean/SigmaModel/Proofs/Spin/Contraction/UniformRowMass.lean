module

public import SigmaModel.Proofs.Spin.Contraction.Potential
public import SigmaModel.Proofs.Spin.Contraction.RowMass
public import SigmaModel.Statements.Obs.Scalar

/-!
# Uniform sup-norm prediction bounds

L3332 and L3445. Periodization reduces the absolute row sum. A fixed
side therefore bounds the sup-norm of both the mean and its derivative
by the corresponding output field norms.
-/

public section

namespace SigmaModel.SpinContraction

private theorem fold_abs_row {X Y : Type} [AddCommGroup X] [AddCommGroup Y] [Fintype Y]
    (P : Periods X) (Q : Periods Y) (k : Lattice → Lattice → ℝ) (x : X)
    (h : Summable (fun z => ‖k (P.lift x) z‖)) :
    ∑ y, |foldKernel P.lift Q.proj k x y| ≤ ∑' z, ‖k (P.lift x) z‖ := by
  calc
    _ ≤ ∑ y : Y, ∑' z : {z // Q.proj z = y}, ‖k (P.lift x) z.1‖ := by
      apply Finset.sum_le_sum
      intro y _
      rw [← Real.norm_eq_abs, foldKernel]
      exact norm_tsum_le_tsum_norm (h.subtype fun z => Q.proj z = y)
    _ = ∑' y : Y, ∑' z : {z // Q.proj z = y}, ‖k (P.lift x) z.1‖ := (tsum_fintype _).symm
    _ = _ := (h.hasSum.tsum_fiberwise Q.proj).tsum_eq

/-- The sup-norm bound of the actual folded prediction is uniform in the period. -/
theorem realized_abs_row (hPred : Prediction.Stmt) (φ : ℝ → ℝ)
    (A : ℕ → ℝ) (F : FormClass) :
    ∃ (B : ℝ) (L₀ : ℕ), 0 < B ∧ ∀ (L : ℕ) [NeZero L], L₀ ≤ L →
      ∀ (n : ℕ) (b c C : ℝ) (σpoly : ℕ → ℕ → ℝ) (C_L A₀ : ℝ) (d : ℕ)
      (D : SpinAuxiliary L (spinRadius 1 b) n) (O : StepOps Lattice Lattice),
      SpinStepChart φ A F c C b σpoly C_L A₀ d D O →
      ∀ x : (spinAux L (spinRadius 1 b)).Grp 0, ∑ y, |D.ops.pred x y| ≤ B := by
  obtain ⟨a, B, L₀, ha, hB, H⟩ := hPred A F
  refine ⟨B, L₀, hB, ?_⟩
  intro L _ hL n b c C σpoly C_L A₀ d D O hD x
  obtain ⟨_, _, _, _, K, i, κ, C₀, ε, ε', hg, _, hr⟩ := hD
  obtain ⟨hO, hf, _⟩ := hr
  rw [hg] at hO
  let g := ordinaryGrid φ L
  let X := spinAux L (spinRadius 1 b)
  have H₀ := ((H g hO.grid hL κ C₀ hO.form hO.cov).1 [] (by simp)).1
  obtain ⟨hK, hrow⟩ := H₀ ((X.per 0).lift x)
  simp only [latticeDiff, List.length_nil, pow_zero, div_one] at hK hrow
  have hp (y : Lattice) : ‖g.pred C₀ ((X.per 0).lift x) y‖ ≤
      Real.exp (a * (g.centreDist ((X.per 0).lift x) y / g.side)) *
        ‖g.pred C₀ ((X.per 0).lift x) y‖ := by
    refine le_mul_of_one_le_left (norm_nonneg _) (Real.one_le_exp ?_)
    unfold StepGrid.centreDist
    positivity
  have hs := hK.of_nonneg_of_le (fun y => norm_nonneg _) hp
  rw [hf]
  change ∑ y, |foldKernel (X.per 0).lift (X.per 1).proj O.pred x y| ≤ B
  rw [hO.step.2.1]
  exact (fold_abs_row (X.per 0) (X.per 1) (g.pred C₀) x hs).trans
    ((Summable.tsum_le_tsum hp hs hK).trans hrow)

/-- An absolute row sum controls the norm of its application to any uniformly bounded field. -/
theorem row_sup_norm {I E : Type} [Fintype I] [NormedAddCommGroup E] [NormedSpace ℝ E]
    (k : I → ℝ) (w : I → E) {B M : ℝ} (hM : 0 ≤ M)
    (hk : ∑ y, |k y| ≤ B) (hw : ∀ y, ‖w y‖ ≤ M) :
    ‖∑ y, k y • w y‖ ≤ B * M := by
  calc
    _ ≤ ∑ y, ‖k y • w y‖ := norm_sum_le _ _
    _ ≤ ∑ y, |k y| * M := by
      apply Finset.sum_le_sum
      intro y _
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (hw y) (abs_nonneg _)
    _ = (∑ y, |k y|) * M := by rw [Finset.sum_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right hk hM

end SigmaModel.SpinContraction
