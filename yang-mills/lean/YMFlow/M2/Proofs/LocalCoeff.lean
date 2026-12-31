module

public import YMFlow.M2.Statements.Linear
public import YMFlow.M1.Statements.Gauss
public import YMFlow.M2.Proofs.LocalCoeff.BdB
public import YMFlow.M2.Proofs.LocalCoeff.LimB
import YMFlow.Lib.Poly.PJ2
import YMFlow.Lib.Poly.PJ3
import YMFlow.Lib.Poly.PJ4

/-!
# l.localcoeff (Lemma 12.5)

The clauses: symmetry, degree and parity (`Ploc_good`: l.treepoly (i), x.formalz `PartAlg`, the jets of
`s̃_i`, `ϱ̃_i`); the bounds (i), (ii) (`bd_all`: the chains through M1 ManySteps, x.formalz `PartWick`,
`PartBound`, `PartLin`); (iii) (`lim_ploc`: x.formalz `PartLim`); the domain (`stepConv_of`: x.formalz
`PartConv`).
-/

public section

namespace YMFlow.M2.Proofs.LocalCoeff

open YMFlow Finset M2

theorem proof : ∀ (N : ℕ) (ε : ℝ) (K : _root_.YMFlow.Construction N ε), (_root_.YMFlow.M2.TreePolyN.Stmt N) →
    (_root_.YMFlow.M2.FlowSeries.Stmt N ε K) → (_root_.YMFlow.M2.ScalingAll.Stmt N ε K) →
    (_root_.YMFlow.M2.KmAll.Stmt N ε K) → (_root_.YMFlow.M2.Perturbative.Stmt N ε K) →
    (_root_.YMFlow.M2.FormalZ.Stmt N ε K) → (_root_.YMFlow.ManySteps.Stmt N ε K) →
    (_root_.YMFlow.Fluctuation.Stmt N ε K) → _root_.YMFlow.M2.LocalCoeff.Stmt N ε K := by
  intro N ε K hTP _ _ _ _ hFZ hMS _
  obtain ⟨hB, hA, hL, hLim, hW, hC⟩ := hFZ
  have hT := Lib.Poly.tpf hTP
  intro n _ Fd F X hDep hCk _ H
  have hbd := bd_all K H Fd F hT hB hA hL hW hMS X hDep hCk
  obtain ⟨r, C, hr, hC0, hU⟩ := Lib.Poly.exists_uniform (range (n + 1)) (fun j r C => 0 ≤ C ∧ ∀ m i : ℕ,
      ZPoly.wnorm r (Ploc K H n Fd.W Fd.a m F i j) ≤ ENNReal.ofReal C ∧
      ZPoly.wnorm r (nonConst (Ploc K H n Fd.W Fd.a m F i j)) ≤ ENNReal.ofReal (C * Real.exp (-(r * i))) ∧
      |constTerm (Ploc K H n Fd.W Fd.a m F (i + 1) j) - constTerm (Ploc K H n Fd.W Fd.a m F i j)| ≤
        C * Real.exp (-(r * i)))
    (fun _ r₁ r₂ C₁ C₂ _ hr hCle hQ => ⟨hQ.1.trans hCle, fun m i =>
      have e := mul_le_mul hCle (exp_mono_rate hr i) (Real.exp_pos _).le (hQ.1.trans hCle)
      ⟨(Lib.Poly.wnorm_mono hr _).trans ((hQ.2 m i).1.trans (ENNReal.ofReal_le_ofReal hCle)),
        (Lib.Poly.wnorm_mono hr _).trans ((hQ.2 m i).2.1.trans (ENNReal.ofReal_le_ofReal e)), (hQ.2 m i).2.2.trans e⟩⟩)
    (fun j hj => by
      obtain ⟨r, C, hr, hC, h⟩ := hbd j (Nat.lt_succ_iff.1 (mem_range.1 hj))
      exact ⟨r, C, hr, hC, hC, h⟩)
  refine ⟨r, r, C, hr, hr, fun m i j hj => ?_, fun i j _ =>
    (lim_ploc K H Fd hT hB hA hL hLim F X hDep hCk i j).const_tendsto, fun m i j _ =>
    stepConv_of H Fd hT hC (Lib.Poly.Ploc_good K H Fd F hT hB hA X hDep hCk m i j).1 (m + i)⟩
  obtain ⟨h1, h2, h3⟩ := (hU j (mem_range.2 (Nat.lt_succ_of_le hj))).2 m i
  have hg := Lib.Poly.Ploc_good K H Fd F hT hB hA X hDep hCk m i j
  have hp : (1 : ℝ) ≤ (1 + (i : ℝ)) ^ (2 * j) := one_le_pow₀ (by linarith [(Nat.cast_nonneg i : (0 : ℝ) ≤ i)])
  have hle : C * Real.exp (-(r * i)) ≤ C * (1 + (i : ℝ)) ^ (2 * j) * Real.exp (-(r * i)) := by
    nlinarith [mul_le_mul_of_nonneg_left hp (mul_nonneg hC0 (Real.exp_pos (-(r * i))).le)]
  exact ⟨hg.1.2.1, hg.1.1, hg.2, h1, h2.trans (ENNReal.ofReal_le_ofReal hle), h3.trans hle⟩

end YMFlow.M2.Proofs.LocalCoeff
