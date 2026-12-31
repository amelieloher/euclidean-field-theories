module

public import SigmaModel.Statements.Moves.Selection

/-!
# CompactMarkNormalization (P2:L1752–1758)

Scalar normalization, adapted from the archived p2r-moves Statements/Assembly.lean
in this project.
-/

public section

open MeasureTheory

namespace SigmaModel

theorem CompactMarkNormalization.proof : CompactMarkNormalization.Stmt := by
  intro Ω _ ν _ w M hw hwpos a mmin ha ha1 hmmin
  dsimp only
  intro hM hEq
  have hpos : 0 < M (∫ mark, w mark ∂ν) :=
    lt_of_lt_of_le (by positivity) (le_trans (le_max_right _ _) hM)
  have hnon : 0 ≤ ∫ mark, w mark ∂ν := integral_nonneg hwpos
  have hle : (∫ mark, w mark ∂ν) ≤ M (∫ mark, w mark ∂ν) :=
    le_trans (le_max_left _ _) hM
  have hmul : 0 ≤ (1 - a) * (∫ mark, w mark ∂ν) := mul_nonneg (by linarith) hnon
  have hmul' : (1 - a) * (∫ mark, w mark ∂ν) ≤ M (∫ mark, w mark ∂ν) := by
    nlinarith
  refine ⟨fun mark => div_nonneg (mul_nonneg (by linarith) (hwpos mark)) hpos.le,
    (hw.const_mul (1-a)).div_const _, ?_⟩
  rw [integral_div, integral_const_mul]
  refine ⟨sub_nonneg.mpr ((div_le_iff₀ hpos).2 (by simpa using hmul')),
    sub_le_self _ (div_nonneg hmul hpos.le), ?_, ?_⟩
  · rintro (rfl | hm)
    · simp
    · rw [hEq hm, mul_div_cancel_right₀ _ (by linarith)]
      ring
  · intro mark
    have hd : mmin / 2 ≤ M (∫ mark, w mark ∂ν) := (le_max_right _ _).trans hM
    apply (div_le_div_iff₀ hpos hmmin).2
    nlinarith [mul_nonneg ha (hwpos mark), mul_nonneg (hwpos mark) (sub_nonneg.mpr hd),
      mul_nonneg hmmin.le (mul_nonneg ha (hwpos mark))]

end SigmaModel
