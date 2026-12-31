module

public import YMFlow.M2.Proofs.LocalCoeff.Ana
public import YMFlow.M2.Proofs.LocalCoeff.StepB
public import YMFlow.M2.Proofs.LocalCoeff.DomEval
public import YMFlow.M2.Statements.Flow
public import Mathlib.Analysis.Analytic.IteratedFDeriv
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import YMFlow.Paper.Defs.S12
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import YMFlow.M2.Statements.Main
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Calculus.ContDiff.Comp
public import Mathlib.GroupTheory.Perm.Sign
public import Mathlib.Topology.Algebra.Module.Multilinear.Topology
public import YMFlow.Defs.Deriv
public import YMFlow.Lib.Poly.PJ2
public import YMFlow.Lib.Poly.PJ3
public import YMFlow.Lib.Poly.PJ4

/-!
# l.localcoeff: the recursion unrolled

`P_{i,j}` is good of degree `j` and of parity `j` (`Ploc_good`). With `Δ_i = Σ_{j'<j} 𝒮_{i,j-j'}P_{i,j'}`
(`Dl`), `P_{i+1,j} = T_{m+i}P_{i,j} + Δ_i` and
`P_{i,j} = T_{[m,m+i)}P_{0,j} + Σ_{i'<i} T_{[m+i'+1,m+i)}Δ_{i'}` (`unroll`). `𝒮_{i,J}`, `J ≥ 1`, only sees
`P - P(0)` (`stepCoeff_nonConst`), so `‖Δ_i‖ ≤ K'e^{-ri}` once `‖P_{i,j'} - P_{i,j'}(0)‖` decays (`delta_bound`).
-/

@[expose] public section

noncomputable section

namespace YMFlow.M2.Proofs.LocalCoeff

open YMFlow Finset M2
open scoped ENNReal

variable {N : ℕ} {ε : ℝ}

/-! ## Constant parts -/

theorem cpart_degLE (P : ZPoly N) : (Lib.Poly.cpart P).DegLE 0 := fun d hd => by
  funext x
  simp [Lib.Poly.cpart, nonConst, show d ≠ 0 by omega]

theorem nonConst_add_cpart (P : ZPoly N) : nonConst P + Lib.Poly.cpart P = P := by
  unfold Lib.Poly.cpart; abel

theorem constTerm_cpart (P : ZPoly N) : constTerm (Lib.Poly.cpart P) = constTerm P := by
  unfold Lib.Poly.cpart; rw [Lib.Poly.constTerm_sub]; simp [constTerm, nonConst]

theorem Good.nonConst {P : ZPoly N} {D : ℕ} (hP : Lib.Poly.Good P D) : Lib.Poly.Good (nonConst P) D := by
  obtain ⟨hD, hS, ν, hν, hn⟩ := hP
  refine ⟨fun d hd => ?_, fun d s σ => ?_, ν, hν, ne_top_of_le_ne_top hn (Lib.Poly.wnorm_nonConst_le ν P)⟩
  · simp [M2.nonConst, hD d hd]
  · unfold M2.nonConst; split_ifs
    · rfl
    · exact hS d s σ

theorem Good.cpart {P : ZPoly N} {D : ℕ} (hP : Lib.Poly.Good P D) : Lib.Poly.Good (Lib.Poly.cpart P) 0 :=
  ⟨cpart_degLE P, (hP.sub (YMFlow.M2.Proofs.LocalCoeff.Good.nonConst hP)).2.1, (hP.sub (YMFlow.M2.Proofs.LocalCoeff.Good.nonConst hP)).2.2⟩

variable (K : Construction N ε) (H : HaarChart N) {n : ℕ} (Fd : PertFlow K n) (F : Field ℤ (SU N) → ℝ)

theorem stepCoeff_nonConst (hT : Lib.Poly.TPF N) (hA : FormalZ.PartAlg K) (hL : FormalZ.PartLin K) {P : ZPoly N}
    {D : ℕ} (hP : Lib.Poly.Good P D) (m i J : ℕ) (hJ : 1 ≤ J) :
    stepCoeff K H n Fd.W Fd.a m i J P = stepCoeff K H n Fd.W Fd.a m i J (nonConst P) := by
  conv_lhs => rw [← nonConst_add_cpart P]
  rw [Lib.Poly.stepCoeff_add K H Fd hT hL (YMFlow.M2.Proofs.LocalCoeff.Good.nonConst hP) ((YMFlow.M2.Proofs.LocalCoeff.Good.cpart hP).mono (Nat.zero_le D)),
    Lib.Poly.stepCoeff_const K H Fd hT hA hL (YMFlow.M2.Proofs.LocalCoeff.Good.cpart hP) m i J hJ, add_zero]

theorem Tm_nonConst (hT : Lib.Poly.TPF N) (hA : FormalZ.PartAlg K) (hL : FormalZ.PartLin K)
    (hW : FormalZ.PartWick K) {P : ZPoly N} {D : ℕ} (hP : Lib.Poly.Good P D) (m' : ℕ) :
    Lib.Poly.Tm K H n Fd.W m' P = Lib.Poly.Tm K H n Fd.W m' (nonConst P) + Lib.Poly.cpart P := by
  conv_lhs => rw [← nonConst_add_cpart P]
  rw [Lib.Poly.Tm_add K H Fd hT hL (YMFlow.M2.Proofs.LocalCoeff.Good.nonConst hP) ((YMFlow.M2.Proofs.LocalCoeff.Good.cpart hP).mono (Nat.zero_le D)), Lib.Poly.Tm_const K H Fd hT hA hW (YMFlow.M2.Proofs.LocalCoeff.Good.cpart hP)]

/-! ## Goodness of `P_{i,j}` -/

/-! ## The remainder `Δ_i` -/

theorem delta_bound (hT : Lib.Poly.TPF N) (hB : FormalZ.PartBound K) (hA : FormalZ.PartAlg K)
    (hL : FormalZ.PartLin K) (X : Finset (Link ℤ)) (hDep : DependsOn F (X : Set (Link ℤ)))
    (hCk : IsCk ((⊤ : ℕ∞) : WithTop ℕ∞) F X) {j : ℕ} (hj : j ≤ n) {ν₀ r₀ C₀ : ℝ} (hν₀ : 0 < ν₀)
    (hr₀ : 0 < r₀) (hC₀ : 0 ≤ C₀) (hIH : ∀ j' < j, ∀ m i : ℕ,
      ZPoly.wnorm ν₀ (nonConst (Ploc K H n Fd.W Fd.a m F i j')) ≤ ENNReal.ofReal (C₀ * Real.exp (-(r₀ * i)))) :
    ∃ ν₁ K' r : ℝ, 0 < ν₁ ∧ 0 ≤ K' ∧ 0 < r ∧ ∀ m i : ℕ,
      ZPoly.wnorm ν₁ (Lib.Poly.Dl K H Fd F m i j) ≤ ENNReal.ofReal (K' * Real.exp (-(r * i))) := by
  obtain ⟨ν₁, CS, MS, hν₁, -, hCS, hS⟩ := Lib.Poly.stepCoeff_bound K H Fd hT hB hA hν₀ n
  obtain ⟨K₁, hK₁, hp⟩ := polyexp MS hr₀
  refine ⟨ν₁, j * (CS * C₀ * K₁), r₀ / 2, hν₁, by positivity, half_pos hr₀, fun m i => ?_⟩
  have hterm : ∀ j' ∈ range j, ZPoly.wnorm ν₁ (stepCoeff K H n Fd.W Fd.a m i (j - j')
      (Ploc K H n Fd.W Fd.a m F i j')) ≤ ENNReal.ofReal (CS * C₀ * K₁ * Real.exp (-(r₀ / 2 * i))) := by
    intro j' hj'
    rw [mem_range] at hj'
    have hG := YMFlow.M2.Proofs.LocalCoeff.Good.nonConst (Lib.Poly.Ploc_good K H Fd F hT hB hA X hDep hCk m i j').1
    rw [stepCoeff_nonConst K H Fd hT hA hL (Lib.Poly.Ploc_good K H Fd F hT hB hA X hDep hCk m i j').1 m i _
      (by omega)]
    have hfin : ZPoly.wnorm ν₀ (nonConst (Ploc K H n Fd.W Fd.a m F i j')) ≠ ⊤ :=
      ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hIH j' hj' m i)
    refine (hS m i (j - j') (by omega) _ (hG.mono (show j' ≤ n by omega)).1 hG.2.1 hfin).trans ?_
    calc ENNReal.ofReal (CS * (1 + (i : ℝ)) ^ MS) *
          ZPoly.wnorm ν₀ (nonConst (Ploc K H n Fd.W Fd.a m F i j'))
        ≤ ENNReal.ofReal (CS * (1 + (i : ℝ)) ^ MS) * ENNReal.ofReal (C₀ * Real.exp (-(r₀ * i))) := by
          gcongr; exact hIH j' hj' m i
      _ = ENNReal.ofReal (CS * C₀ * ((1 + (i : ℝ)) ^ MS * Real.exp (-(r₀ * i)))) := by
          rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; ring
      _ ≤ _ := by
          refine ENNReal.ofReal_le_ofReal ?_
          rw [mul_assoc (CS * C₀)]
          exact mul_le_mul_of_nonneg_left (hp i) (by positivity)
  refine (Lib.Poly.wnorm_sum_le _ _ _).trans ((sum_ofReal_le _ (fun _ _ => by positivity) hterm).trans ?_)
  rw [sum_const, card_range, nsmul_eq_mul, ← mul_assoc]

end YMFlow.M2.Proofs.LocalCoeff
