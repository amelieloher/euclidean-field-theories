module

public import SigmaModel.Proofs.Spin.Contraction.FoldedRows
public import SigmaModel.Proofs.Spin.Contraction.Potential
public import SigmaModel.Proofs.Spin.Contraction.RowMass

/-!
# Uniform realized prediction velocities

L3439–L3443. Apply the uniform planar bounds to the actual folded
predictor at the chart realization.
-/

public section

namespace SigmaModel.SpinContraction

open DriftHighPrediction

/-- One row constant works for every realized chart and every output quadratic weight. -/
theorem realized_quadratic_rows (hPred : Prediction.Stmt) (n : ℕ) (φ : ℝ → ℝ)
    (A : ℕ → ℝ) (F : FormClass) :
    ∃ (B : ℝ) (L₀ : ℕ), 0 < B ∧ 3 ≤ L₀ ∧
      ∀ (L : ℕ) [NeZero L], L₀ ≤ L →
      ∀ (b c C : ℝ) (σpoly : ℕ → ℕ → ℝ) (C_L A₀ : ℝ) (d : ℕ)
      (D : SpinAuxiliary L (spinRadius 1 b) n) (O : StepOps Lattice Lattice),
      SpinStepChart φ A F c C b σpoly C_L A₀ d D O →
      let X := spinAux L (spinRadius 1 b)
      let P := X.per 0
      let Q := X.per 1
      let g := ordinaryGrid φ L
      ∀ (o : X.Grp 0) (w : X.Grp 1 → Amb n),
        (∀ y, ‖w y‖ ≤ Q.dist (P.blockOf g Q o) y ^ 2) →
        let u := fun x => ∑ y, D.ops.pred x y • w y
        ‖u o‖ ≤ B ∧
          (∀ x, P.dist o x ≤ L → ‖u x - u o‖ ≤ B / L * P.dist o x) ∧
          (∀ x, L ≤ P.dist o x → ‖u x - u o‖ ≤ B / L * P.dist o x ^ 2) := by
  obtain ⟨a, M, T, ha, hM, hpred⟩ := prediction_index_rows hPred A F
  obtain ⟨B, hB, hfolded⟩ := folded_quadratic_rows (E := Amb n) ha hM
  refine ⟨B, max 3 T, hB, le_max_left _ _, ?_⟩
  intro L _ hL b c C σpoly C_L A₀ d D O hD X P Q g o w hw
  obtain ⟨_, _, _, _, K, i, κ, C₀, ε, ε', hg, _, hreal⟩ := hD
  obtain ⟨hO, hfold, _⟩ := hreal
  rw [hg] at hO
  have hT : T ≤ g.side := (le_max_right 3 T).trans hL
  obtain ⟨hv, hd⟩ := hpred g hO.grid hT κ C₀ hO.form hO.cov
  have hs : Summable fun z => |κ z| := by
    apply summable_of_sum_le (fun z => abs_nonneg (κ z))
    intro S
    refine (Finset.sum_le_sum fun z _ => ?_).trans (hO.form.decay S)
    exact le_mul_of_one_le_left (abs_nonneg _) (Real.one_le_exp
      (mul_nonneg F.rate_pos.le (ObsTorus.euclNorm_nonneg z)))
  have ht := prediction_translate hO.grid hs hO.cov
  have H := hfolded g hO.grid.lawful P Q (auxiliary_coarse φ L _) (g.pred C₀) ht hv hd o w hw
  have hP : D.ops.pred = foldKernel P.lift Q.proj (g.pred C₀) := by
    rw [hfold]
    change foldKernel P.lift Q.proj O.pred = _
    rw [hO.step.2.1]
  rw [hP]
  exact H

/-- The actual finite prediction preserves constants. -/
theorem realized_prediction_mass (hPred : Prediction.Stmt) (φ : ℝ → ℝ)
    (A : ℕ → ℝ) (F : FormClass) :
    ∃ L₀ : ℕ, ∀ (L : ℕ) [NeZero L], L₀ ≤ L →
      ∀ (n : ℕ) (b c C : ℝ) (σpoly : ℕ → ℕ → ℝ) (C_L A₀ : ℝ) (d : ℕ)
      (D : SpinAuxiliary L (spinRadius 1 b) n) (O : StepOps Lattice Lattice),
      SpinStepChart φ A F c C b σpoly C_L A₀ d D O →
      ∀ x : (spinAux L (spinRadius 1 b)).Grp 0, ∑ y, D.ops.pred x y = 1 := by
  obtain ⟨a, B, L₀, ha, _, H⟩ := hPred A F
  refine ⟨L₀, ?_⟩
  intro L _ hL n b c C σpoly C_L A₀ d D O hD x
  obtain ⟨_, _, _, _, K, i, κ, C₀, ε, ε', hg, _, hr⟩ := hD
  obtain ⟨hO, hf, _⟩ := hr
  rw [hg] at hO
  let g := ordinaryGrid φ L
  let X := spinAux L (spinRadius 1 b)
  obtain ⟨_, hm, _⟩ := H g hO.grid hL κ C₀ hO.form hO.cov
  rw [hf]
  change (∑ y, foldKernel (X.per 0).lift (X.per 1).proj O.pred x y) = 1
  rw [hO.step.2.1]
  exact folded_mass (X.per 0) (X.per 1) (g.pred C₀)
    (fun x => by
      have hs := (((H g hO.grid hL κ C₀ hO.form hO.cov).1 [] (by simp)).1 x).1
      apply hs.of_nonneg_of_le (fun y => norm_nonneg _) (fun y => ?_)
      exact le_mul_of_one_le_left (norm_nonneg _) (Real.one_le_exp (by
        unfold StepGrid.centreDist
        positivity))) hm x

end SigmaModel.SpinContraction
