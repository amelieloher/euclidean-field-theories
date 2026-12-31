module
public import YMFlow.M2.Proofs.LocalCoeff.DomEval
public import YMFlow.M2.Statements.Flow
public import Mathlib.Analysis.Analytic.IteratedFDeriv
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import YMFlow.Paper.Defs.S12
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import YMFlow.M2.Statements.Main
public import YMFlow.Lib.Poly.PJ2

/-!
# l.localcoeff: the step `𝒮_{i,J}` as a finite combination

`stepCoeff … i J P = Σ_{k ≤ n} Σ_{j'' ≤ n-k} τ_i(J, k+j'', ·) ⟨(P∘𝒲)_k⟩^{(m+i)}_{j''}` (`stepCoeff_eq`),
where `τ_i(J,p,d)` (`tau`) is the coefficient of `s^J` of `s̃_i^p ϱ̃_i^d`, acting on the kernel of degree `d`
(`dsc`). `T_i = 𝒮_{i,0} = ⟨(·∘𝒲)_0⟩^{(m+i)}_0` (`stepCoeff_zero`), and
`P_{i+1,j} = T_iP_{i,j} + Σ_{j'<j} 𝒮_{i,j-j'}P_{i,j'}` (`Ploc_succ`).
-/

@[expose] public section

noncomputable section

namespace YMFlow.M2.Proofs.LocalCoeff

open YMFlow Finset M2
open scoped ENNReal

variable {N : ℕ} {ε c : ℝ} {Cj : ℕ → ℝ}

/-! ## Degreewise scaling -/

theorem dsc_sub_left (f g : ℕ → ℝ) (R : ZPoly N) : Lib.Poly.dsc f R - Lib.Poly.dsc g R = Lib.Poly.dsc (f - g) R := by
  funext d x; simp [Lib.Poly.dsc, sub_mul]

/-! ## A finite family of rates and constants -/

/-! ## The step -/

variable (K : Construction N ε) (H : HaarChart N) (n : ℕ) (W : ℕ → Fin (n + 1) → LocalAction N c Cj)
  (a : ℕ → ℕ → ℝ)

end YMFlow.M2.Proofs.LocalCoeff
