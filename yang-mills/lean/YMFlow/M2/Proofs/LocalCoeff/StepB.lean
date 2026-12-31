module

public import YMFlow.M2.Proofs.LocalCoeff.StepA
public import YMFlow.Paper.Defs.S12
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import YMFlow.Lib.Poly.PJ3

/-!
# l.localcoeff: the step `𝒮_{i,J}` on the good polynomials

For the flow `Fd`: the formal averages and the steps are additive on the good polynomials (x.formalz
`PartLin`, `compWPoly_add`), they keep goodness, degree and parity (`PartAlg`, l.treepoly (i)), the step
is bounded uniformly in `m` with a polynomial factor in `i` (`stepCoeff_bound`: `PartBound`, l.treepoly (i),
`tau_bound`), and `𝒮_{i,J}` kills the constants for `J ≥ 1` (`stepCoeff_const`).
-/

@[expose] public section

noncomputable section

namespace YMFlow.M2.Proofs.LocalCoeff

open YMFlow Finset Filter M2
open scoped ENNReal Topology

variable {N : ℕ} {ε : ℝ}

/-! ## The numbers `a_{m,h}` -/

theorem a_tendsto {K : Construction N ε} {n : ℕ} (Fd : PertFlow K n) :
    ∀ h ∈ Icc 1 n, Tendsto (fun m => Fd.a m h) atTop (𝓝 (Fd.ainf h)) := by
  intro h hh
  obtain ⟨c', -, hc', -, ⟨C, hC⟩, -⟩ := Fd.isLimit
  rw [mem_Icc] at hh
  have h0 : Tendsto (fun m : ℕ => C * Real.exp (-(c' * m))) atTop (𝓝 0) := by
    have := (Real.tendsto_exp_neg_atTop_nhds_zero.comp
      (tendsto_natCast_atTop_atTop.const_mul_atTop hc')).const_mul C
    rw [mul_zero] at this
    exact this
  refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun _ => norm_nonneg _) (fun m => ?_) h0)
  rw [Real.norm_eq_abs]
  exact hC m h hh.1 hh.2

/-! ## Parities -/

/-! ## Goodness -/

variable (K : Construction N ε) (H : HaarChart N) {n : ℕ} (Fd : PertFlow K n)

/-! ## The step -/

/-! ## The bound (e.sbound) -/

end YMFlow.M2.Proofs.LocalCoeff
