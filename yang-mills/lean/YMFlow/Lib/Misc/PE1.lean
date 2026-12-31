module

public import YMFlow.Paper.Defs.AppBLat
public import Mathlib.Analysis.Calculus.Deriv.Basic

/-!
# YMFlow.Lib.Misc.PE1

Shared with M3 Insert: two facts on the cutoff `χ` of Appendix B (`IsCutoff`), moved unchanged except
for the namespace:
`deriv_cutoff_eq_zero` (`χ' = 0` on `(0,1)`) from `YMFlow.M3.Proofs.Kernels` (`Kernels/ExtC.lean`), and
`chiR_abs` (`|χ_R| ≤ 1`) from `YMFlow.M3.Proofs.Reduction` (`Reduction/Kn.lean`).
-/

@[expose] public section

noncomputable section

open Set

namespace YMFlow.Lib.Misc

open YMFlow

lemma deriv_cutoff_eq_zero {χ : ℝ → ℝ} (hχ : IsCutoff χ) {s : ℝ} (h0 : 0 < s) (h1 : s < 1) :
    deriv χ s = 0 := by
  have : χ =ᶠ[nhds s] fun _ => 1 := by
    filter_upwards [Ioo_mem_nhds h0 h1] with r hr
    exact hχ.2.2.1 r hr.1.le hr.2.le
  rw [this.deriv_eq, deriv_const]

section Chi

variable {χ : ℝ → ℝ} (hχ : IsCutoff χ)
include hχ

theorem chiR_abs (R : ℝ) (x : Dir → ℝ) : |chiR χ R x| ≤ 1 := by
  have h := hχ.2.1 (esq x / R ^ 2) (div_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (sq_nonneg R))
  rw [chiR, abs_le]; constructor <;> linarith [h.1, h.2]

end Chi

end YMFlow.Lib.Misc
