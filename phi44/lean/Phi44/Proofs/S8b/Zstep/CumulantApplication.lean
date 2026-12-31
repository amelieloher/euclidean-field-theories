module

public import Phi44.Statements.S8a.Interp

/-! # The pair and triple cumulant estimates in the differentiated step -/

open MeasureTheory
open scoped ContDiff

namespace Phi44.Proofs

variable {N P : ℕ} [NeZero N] [NeZero P]

private theorem zstep_twice_differentiable {F : TorusField N → ℝ} (h : ContDiff ℝ 2 F) :
    Differentiable ℝ F ∧ Differentiable ℝ (fderiv ℝ F) :=
  ⟨h.differentiable (by norm_num),
    (h.fderiv_right (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).differentiable (by norm_num)⟩

/-- Apply the order-two cumulant bound to two individually named observables. -/
public theorem zstep_pair_cumulant {ρ C : ℝ} {μ : TorusField P → Measure (TorusField N)}
    (h : ∀ (k : ℕ), 1 ≤ k → k ≤ 3 →
      ∀ (F : Fin 2 → TorusField N → ℝ) (L : Fin 2 → ℝ),
      (∀ j, Differentiable ℝ (F j) ∧ Differentiable ℝ (fderiv ℝ (F j))) →
      (∀ j, DerivBound ρ 1 (F j) (L j)) → (∀ j, DerivBound ρ 2 (F j) (L j)) →
      (∀ φ, HasJointMoments (μ φ) F) ∧ ContDiff ℝ 8 (fun φ => jointCumulant (μ φ) F) ∧
        DerivBound (2 * ρ) k (fun φ => jointCumulant (μ φ) F) (C * ∏ j, L j))
    (X Y : TorusField N → ℝ) (L₁ L₂ : ℝ)
    (hX : ContDiff ℝ 2 X) (hY : ContDiff ℝ 2 Y)
    (hXj : ∀ j ∈ ({1, 2} : Finset ℕ), DerivBound ρ j X L₁)
    (hYj : ∀ j ∈ ({1, 2} : Finset ℕ), DerivBound ρ j Y L₂) :
    (∀ φ, HasJointMoments (μ φ) ![X, Y]) ∧ ContDiff ℝ 3 (fun φ => jointCumulant (μ φ) ![X, Y]) ∧
      ∀ k, 1 ≤ k → k ≤ 3 → DerivBound (2 * ρ) k (fun φ => jointCumulant (μ φ) ![X, Y]) (C * (L₁ * L₂)) := by
  have hd (j : Fin 2) : Differentiable ℝ (![X, Y] j) ∧ Differentiable ℝ (fderiv ℝ (![X, Y] j)) := by
    fin_cases j
    · exact zstep_twice_differentiable hX
    · exact zstep_twice_differentiable hY
  have hj (k : ℕ) (hk : k ∈ ({1, 2} : Finset ℕ)) (j : Fin 2) :
      DerivBound ρ k (![X, Y] j) (![L₁, L₂] j) := by
    fin_cases j
    · exact hXj k hk
    · exact hYj k hk
  have hh (k : ℕ) (h₁ : 1 ≤ k) (h₃ : k ≤ 3) :=
    h k h₁ h₃ ![X, Y] ![L₁, L₂] hd (hj 1 (by simp)) (hj 2 (by simp))
  refine ⟨(hh 1 le_rfl (by norm_num)).1, (hh 1 le_rfl (by norm_num)).2.1.of_le (by norm_num), ?_⟩
  intro k hk hk'
  simpa only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] using (hh k hk hk').2.2

/-- Apply the order-three cumulant estimate at each interpolation parameter. -/
public theorem zstep_triple_cumulant {ρ C : ℝ} {μ : ℝ → TorusField P → Measure (TorusField N)}
    (h : ∀ (k : ℕ), 1 ≤ k → k ≤ 3 → ∀ u ∈ Set.Icc (0 : ℝ) 1,
      ∀ (F : Fin 3 → TorusField N → ℝ) (L : Fin 3 → ℝ),
      (∀ j, Differentiable ℝ (F j) ∧ Differentiable ℝ (fderiv ℝ (F j))) →
      (∀ j, DerivBound ρ 1 (F j) (L j)) → (∀ j, DerivBound ρ 2 (F j) (L j)) →
      ContDiff ℝ 8 (fun φ => jointCumulant (μ u φ) F) ∧
        DerivBound (2 * ρ) k (fun φ => jointCumulant (μ u φ) F) (C * ∏ j, L j))
    (X Y Z : TorusField N → ℝ) (L₁ L₂ L₃ : ℝ)
    (hX : ContDiff ℝ 2 X) (hY : ContDiff ℝ 2 Y) (hZ : ContDiff ℝ 2 Z)
    (hXj : ∀ j ∈ ({1, 2} : Finset ℕ), DerivBound ρ j X L₁)
    (hYj : ∀ j ∈ ({1, 2} : Finset ℕ), DerivBound ρ j Y L₂)
    (hZj : ∀ j ∈ ({1, 2} : Finset ℕ), DerivBound ρ j Z L₃)
    (u : ℝ) (hu : u ∈ Set.Icc (0 : ℝ) 1) :
    ContDiff ℝ 3 (fun φ => jointCumulant (μ u φ) ![X, Y, Z]) ∧
      ∀ k, 1 ≤ k → k ≤ 3 →
        DerivBound (2 * ρ) k (fun φ => jointCumulant (μ u φ) ![X, Y, Z]) (C * (L₁ * L₂ * L₃)) := by
  have hd (j : Fin 3) : Differentiable ℝ (![X, Y, Z] j) ∧ Differentiable ℝ (fderiv ℝ (![X, Y, Z] j)) := by
    fin_cases j
    · exact zstep_twice_differentiable hX
    · exact zstep_twice_differentiable hY
    · exact zstep_twice_differentiable hZ
  have hj (k : ℕ) (hk : k ∈ ({1, 2} : Finset ℕ)) (j : Fin 3) :
      DerivBound ρ k (![X, Y, Z] j) (![L₁, L₂, L₃] j) := by
    fin_cases j
    · exact hXj k hk
    · exact hYj k hk
    · exact hZj k hk
  have hh (k : ℕ) (h₁ : 1 ≤ k) (h₃ : k ≤ 3) :=
    h k h₁ h₃ u hu ![X, Y, Z] ![L₁, L₂, L₃] hd (hj 1 (by simp)) (hj 2 (by simp))
  refine ⟨(hh 1 le_rfl (by norm_num)).1.of_le (by norm_num), ?_⟩
  intro k hk hk'
  simpa only [Fin.prod_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.tail_cons, Matrix.head_cons, mul_assoc] using (hh k hk hk').2

end Phi44.Proofs
