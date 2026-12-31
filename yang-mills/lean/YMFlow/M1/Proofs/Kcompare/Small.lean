module

public import YMFlow.M1.Statements.OneStep
public import YMFlow.M1.Statements.Gauss
public import YMFlow.M1.Statements.Kernels
import YMFlow.Lib.OneStep.OneStep01

/-!
# Kcompare, helper: the bounded part

Both kernels `K̃_{m+1}` and `(K̃_m)'` have `‖·‖_(4) ≤ C` (Statements 6.1, 4.9(i), 4.6), so their
difference does (the triangle inequality of `‖·‖_(4)`).
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal

namespace YMFlow.M1.Kcompare

variable {N : ℕ} {ε : ℝ} {K : Construction N ε}

/-- The triangle inequality of `‖·‖_(4)` for a difference. -/
theorem norm4_sub_le (K₁ K₂ : Kern) : (K₁ - K₂).norm4 ≤ K₁.norm4 + K₂.norm4 := by
  unfold Kern.norm4
  refine iSup_le fun e => ?_
  calc (∑' e', ENNReal.ofReal ((1 + (ldist e e' : ℝ)) ^ 4) * (‖(K₁ - K₂) e e'‖₊ : ℝ≥0∞))
      ≤ ∑' e', (ENNReal.ofReal ((1 + (ldist e e' : ℝ)) ^ 4) * (‖K₁ e e'‖₊ : ℝ≥0∞) +
          ENNReal.ofReal ((1 + (ldist e e' : ℝ)) ^ 4) * (‖K₂ e e'‖₊ : ℝ≥0∞)) := by
        refine ENNReal.tsum_le_tsum fun e' => ?_
        rw [← mul_add]
        gcongr
        have : (K₁ - K₂) e e' = K₁ e e' - K₂ e e' := rfl
        rw [this, ← ENNReal.coe_add, ENNReal.coe_le_coe]
        exact nnnorm_sub_le _ _
    _ = (∑' e', ENNReal.ofReal ((1 + (ldist e e' : ℝ)) ^ 4) * (‖K₁ e e'‖₊ : ℝ≥0∞)) +
          ∑' e', ENNReal.ofReal ((1 + (ldist e e' : ℝ)) ^ 4) * (‖K₂ e e'‖₊ : ℝ≥0∞) :=
        ENNReal.tsum_add
    _ ≤ _ := add_le_add (le_iSup (fun e => ∑' e', ENNReal.ofReal ((1 + (ldist e e' : ℝ)) ^ 4) *
          (‖K₁ e e'‖₊ : ℝ≥0∞)) e) (le_iSup (fun e => ∑' e', ENNReal.ofReal ((1 + (ldist e e' : ℝ)) ^ 4) *
          (‖K₂ e e'‖₊ : ℝ≥0∞)) e)

/-- **The bounded part**: `‖K̃_{m+1} - (K̃_m)'‖_(4) ≤ C` for every flow and step. -/
theorem bounded_part (hKF : KForm.Stmt N ε K) (hFl : Fluctuation.Stmt N ε K) (hQ : Quadratic.Stmt) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (F : Flow K) (m : ℕ) (hm1 : F.Def (m + 1)),
      (F.Kt (m + 1) hm1 - (F.Kt m hm1.prev).prime K.params).norm4 ≤ ENNReal.ofReal C := by
  obtain ⟨η₀, ν₀, hη₀, hη₁, hν₀, hKF⟩ := hKF
  obtain ⟨c, C, hc, hFl⟩ := hFl η₀ ν₀ hη₀ hη₁ hν₀
  obtain ⟨Cν, hCν, hQ⟩ := hQ.2 (min ν₀ c) (lt_min hν₀ hc)
  refine ⟨Cν * η₀⁻¹ + Cν * max C 0, by positivity, fun F m hm1 => ?_⟩
  have h1 : (F.Kt (m + 1) hm1).norm4 ≤ ENNReal.ofReal (Cν * η₀⁻¹) := by
    refine (hQ _).trans ?_
    rw [ENNReal.ofReal_mul hCν.le]
    gcongr
    exact ((@Lib.OneStep.wnorm_mono _ _ _ (min_le_left _ _))).trans (hKF F (m + 1) hm1).1.wnorm_le
  have h2 : ((F.Kt m hm1.prev).prime K.params).norm4 ≤ ENNReal.ofReal (Cν * max C 0) := by
    refine (hQ _).trans ?_
    rw [ENNReal.ofReal_mul hCν.le]
    gcongr
    exact ((@Lib.OneStep.wnorm_mono _ _ _ (min_le_right _ _))).trans ((hFl _ (hKF F m hm1.prev).1).1.2.2.2.2.2.trans
      (ENNReal.ofReal_le_ofReal (le_max_left _ _)))
  refine (norm4_sub_le _ _).trans ?_
  rw [ENNReal.ofReal_add (by positivity) (by positivity)]
  exact add_le_add h1 h2

end YMFlow.M1.Kcompare
