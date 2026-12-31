module

public import KPZ.Statements.Sec05.Free
import KPZ.Proofs.Sec05.Free.Transfer

/-!
# Lemma 5.12: free kernels
-/

namespace KPZ

open scoped ENNReal

/-- Lemma 5.12 of the paper. -/
public theorem freeKernels : FreeKernels.Stmt := by
  refine ⟨2 * freeHeatBound + 4, fun l hl hlt => ?_⟩
  have ha : 1 ≤ l.toReal := by exact_mod_cast ENNReal.toReal_mono hlt.ne hl
  have hl₀ : 0 < l := zero_lt_one.trans_le hl
  have ha₀ : l.toReal ≠ 0 := (zero_lt_one.trans_le ha).ne'
  have hC : freeHeatBound ≤ 2 * freeHeatBound + 4 := by linarith [freeHeatBound_pos]
  constructor
  · intro t ht _
    have ht₀ := zero_lt_one.trans_le ht
    refine ⟨(freeHeat_periodized_spatial ha₀ ht₀).1, fun x => ?_⟩
    obtain ⟨h, hx, ht'⟩ := freeHeat_logBounds ha ht x
    have hdx : 0 ≤ torusNorm l x := Metric.infDist_nonneg
    exact ⟨freeHeat_periodized_pos ha₀ ht₀ x, h,
      hx.trans (mul_le_mul_of_nonneg_right hC (by positivity)),
      ht'.trans (mul_le_mul_of_nonneg_right hC (by positivity))⟩
  · intro r t hr hrt _ _
    have hr₀ := zero_lt_one.trans_le hr
    exact ⟨freeTransfer_contDiff ha₀ hr₀ hrt, fun z =>
      ⟨freeTransfer_deriv_integrable hl₀ hlt hr₀ hrt z, freeTransfer_bound hl₀ hlt ha hr hrt z⟩⟩

end KPZ
