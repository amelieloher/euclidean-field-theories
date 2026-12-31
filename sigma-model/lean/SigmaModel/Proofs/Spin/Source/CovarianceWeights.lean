module

public import SigmaModel.Proofs.Tools.Kernels.Folding
public import SigmaModel.Proofs.Spin.Contraction.RealizedCovariance
public import SigmaModel.Proofs.Obs.Covariance.Covariance

/-!
# Exponential covariance row budgets for the auxiliary chart
L3489 and L3494. The fixed-side planar covariance budget is preserved
by periodization and by adjoining independent ambient components.
-/

public section

namespace SigmaModel.SpinSource

open ObsTorus

/-- Periodization of a uniformly exponentially summable covariance row. -/
theorem folded_covariance_row {G : Type} [AddCommGroup G] [Fintype G]
    (T : Periods G) {a B : ℝ} (ha : 0 ≤ a) (C : Lattice → Lattice → ℝ)
    (hC : KernelLe (fun x y => euclNorm (x - y)) a C B B) (x : G) :
    (∑ y, Real.exp (a * T.dist x y) * |foldKernel T.lift T.proj C x y|) ≤ B := by
  have hd (y : Lattice) : a * T.dist x (T.proj y) ≤ a * euclNorm (T.lift x - y) := by
    have h := dist_sub_le T (T.lift x) y
    rw [T.proj_lift] at h
    exact mul_le_mul_of_nonneg_left h ha
  have H := Tools.fold_weighted_row_bound T.lift T.proj C
    (fun x y => euclNorm (x - y)) T.dist x hd (hC.1 (T.lift x))
  simpa only [tsum_fintype, Real.norm_eq_abs] using H.2

/-- The same row budget for the coordinate matrix with independent components. -/
theorem coordinate_covariance_row {G : Type} [Fintype G] {n : ℕ}
    (C : G → G → ℝ) (dist : G → G → ℝ) (a B : ℝ)
    (hC : ∀ x, (∑ y, Real.exp (a * dist x y) * |C x y|) ≤ B) (i : G × Fin n) :
    (∑ j, Real.exp (a * dist i.1 j.1) * |spinCovCoords n C i j|) ≤ B := by
  rw [Fintype.sum_prod_type]
  simp only [spinCovCoords, apply_ite abs, abs_zero, mul_ite, mul_zero,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  exact hC i.1

/-- Uniform planar and auxiliary covariance budgets for the realized spin chart. -/
theorem realized_covariance_weights (n : ℕ) (φ : ℝ → ℝ)
    (A : ℕ → ℝ) (F : FormClass) (L : ℕ) [NeZero L] :
    ∃ a B : ℝ, 0 < a ∧ 0 < B ∧
    ∀ (b c C : ℝ) (σpoly : ℕ → ℕ → ℝ) (C_L A₀ : ℝ) (d : ℕ)
      (D : SpinAuxiliary L (spinRadius 1 b) n) (O : StepOps Lattice Lattice),
      SpinStepChart φ A F c C b σpoly C_L A₀ d D O →
      KernelLe (fun x y => euclNorm (x - y)) a O.cov B B ∧
      ∀ i : (spinAux L (spinRadius 1 b)).Grp 0 × Fin n,
        ∑ j, Real.exp (a * ((spinAux L (spinRadius 1 b)).per 0).dist i.1 j.1) *
          |spinCovCoords n D.ops.cov i j| ≤ B := by
  obtain ⟨a, B, ha, hB, H⟩ := Covariance.proof A F L
  refine ⟨a, B, ha, hB, ?_⟩
  intro b c C σpoly C_L A₀ d D O hD
  obtain ⟨_, _, _, _, K, i, κ, C₀, ε, ε', hg, _, hreal⟩ := hD
  obtain ⟨hO, hfold, _⟩ := hreal
  rw [hg] at hO
  obtain ⟨_, C', _, heq, hbound, _⟩ := H (ordinaryGrid φ L) hO.grid rfl κ hO.form
  have hplan : KernelLe (fun x y => euclNorm (x - y)) a O.cov B B := by
    rw [hO.step.1, heq C₀ hO.cov]
    exact hbound
  refine ⟨hplan, ?_⟩
  apply coordinate_covariance_row
  intro x
  rw [hfold]
  exact folded_covariance_row ((spinAux L (spinRadius 1 b)).per 0) ha.le _ hplan x

end SigmaModel.SpinSource
