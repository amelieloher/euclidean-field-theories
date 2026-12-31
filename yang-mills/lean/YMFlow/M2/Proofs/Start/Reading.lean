module

public import YMFlow.M2.Proofs.Start.EBlock
public import YMFlow.Lib.Misc.PJ3

/-!
# l.start: the reading of the `E`-terms on `ℤ⁴`

`EReading K` from the library's reading of the `E`-block (`YMFlow.Lib.Misc`, module `PJ3`): the coefficients
`eCoef`, the functions `eG`, the supports `eT`, their dependence, smoothness and sup-derivative bounds, the
diameters (`eT_sdiam_le`), the count (`e_count`) and `c s ≤ 2τ` (`c_s_le_tau`).
-/

public section

noncomputable section

namespace YMFlow.M2.Proofs.Start

open YMFlow
open scoped ENNReal NNReal

variable {N : ℕ} {ε : ℝ} {K : Construction N ε}

/-- **The reading of the `E`-block of `𝓡_m` on `ℤ⁴`.** -/
theorem reading (K : Construction N ε) : EReading K := by
  intro F m hm
  refine ⟨YMFlow.Lib.Misc.c_s_le_tau F m hm (by
      have h0 : 0 ≤ F.βs m ^ (-(1 : ℝ) / 2) :=
        Real.rpow_nonneg (by linarith [(F.adm m hm).three_le]) _
      linarith),
    YMFlow.Lib.Misc.eCoef F m, YMFlow.Lib.Misc.eG F m hm, YMFlow.Lib.Misc.eT F m,
    YMFlow.Lib.Misc.eCoef_nonneg F m, fun i hi => ?_,
    fun q c' Cj' W i A => YMFlow.Lib.Misc.remTerm_inl_inr F m hm q W i A,
    YMFlow.Lib.Misc.eG_dep F m hm, fun i U => by exact_mod_cast YMFlow.Lib.Misc.eG_smooth F m hm i U,
    YMFlow.Lib.Misc.eG_supDeriv_le F m hm, YMFlow.Lib.Misc.eT_sdiam_le F m,
    fun e₁ w B hB => YMFlow.Lib.Misc.e_count F m e₁ w B hB⟩
  by_contra h
  exact hi (by simp [YMFlow.Lib.Misc.eCoef, h])

end YMFlow.M2.Proofs.Start
