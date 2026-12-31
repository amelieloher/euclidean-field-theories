module

public import YMFlow.M1.Proofs.Taylor.Phi
public import YMFlow.Lib.Misc.Misc11
import YMFlow.Lib.Taylor.Taylor03
public import YMFlow.Lib.Taylor.Taylor10
public import YMFlow.Lib.Taylor.Taylor12

/-!
# The derivative of `φ_{i,j}` at `0` (for Statement 6.5)
-/

@[expose] public section

noncomputable section

namespace YMFlow.M1.Taylor

variable {N : ℕ} {ε : ℝ}

/-- The real or imaginary part of one entry, as a continuous linear form. -/
def compL (N : ℕ) (j : Lib.Misc.Idx N) : (Fin N → Fin N → ℂ) →L[ℝ] ℝ :=
  (if j.2.2 then Complex.imCLM else Complex.reCLM).comp
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N => ℂ) j.2.1).comp
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N => Fin N → ℂ) j.1))

theorem phi_eq_compL (K : Construction N ε) (i : Dir) (j : Lib.Misc.Idx N) (w : Wp K) :
    phi K i j w = compL N j (Psi K i w) := by
  unfold phi compL
  by_cases hb : j.2.2 <;> simp [hb]

theorem differentiableAt_expE : DifferentiableAt ℝ (Lib.Taylor.expE N) 0 :=
  (Lib.Taylor.contDiff_expEntries (N := N)).differentiable (by simp) 0

/-- `D exp(0) = id` (Fact 2.6(d), the first derivative formula). -/
theorem fderiv_expE_zero (hED : Facts.Calc.ExpDerivStmt N) (b : Lie N) :
    fderiv ℝ (Lib.Taylor.expE N) 0 b = fun s t => b.mat s t := by
  have h1 : HasDerivAt (fun t : ℝ => Lib.Taylor.expE N (t • b)) (fderiv ℝ (Lib.Taylor.expE N) 0 b) 0 := by
    have hf : HasDerivAt (fun t : ℝ => t • b) b 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).smul_const b
    have hl : HasFDerivAt (Lib.Taylor.expE N) (fderiv ℝ (Lib.Taylor.expE N) 0) ((fun t : ℝ => t • b) 0) := by
      simpa using differentiableAt_expE.hasFDerivAt
    exact hl.comp_hasDerivAt (0 : ℝ) hf
  have h2 : HasDerivAt (fun t : ℝ => Lib.Taylor.expE N (t • b)) (fun s t => b.mat s t) 0 := by
    refine hasDerivAt_pi.2 fun s => hasDerivAt_pi.2 fun u => ?_
    have := hED 0 b.mat s u
    simp only [zero_add, smul_zero, NormedSpace.exp_zero, one_mul, mul_one,
      intervalIntegral.integral_const, sub_zero, one_smul] at this
    exact this
  exact h1.unique h2

theorem fderiv_phi_zero (K : Construction N ε) (hSU : Facts.SU.Stmt N) (hED : Facts.Calc.ExpDerivStmt N)
    (hEB : Facts.Calc.ExpBoundsStmt N) (i : Dir) (j : Lib.Misc.Idx N) (w : Wp K) :
    fderiv ℝ (phi K i j) 0 w =
      compL N j (fun s t => (w.2).mat s t - fderiv ℝ (Lib.Taylor.qhat K i) 0 w.1 s t) := by
  have h0 : DifferentiableAt ℝ (Lib.Taylor.qhat K i) 0 :=
    (qhat_contDiffAt K hSU hEB i (by simpa using div_pos K.δ₀_pos (by norm_num : (0 : ℝ) < 4))).differentiableAt
      (by norm_num)
  have h1 : HasFDerivAt (fun w : Wp K => Lib.Taylor.expE N w.2)
      ((fderiv ℝ (Lib.Taylor.expE N) 0).comp (ContinuousLinearMap.snd ℝ (Lib.Taylor.Cc K) (Lie N))) 0 :=
    HasFDerivAt.comp (g := Lib.Taylor.expE N) (0 : Wp K) (by simpa using differentiableAt_expE.hasFDerivAt)
      (ContinuousLinearMap.snd ℝ (Lib.Taylor.Cc K) (Lie N)).hasFDerivAt
  have h2 : HasFDerivAt (fun w : Wp K => Lib.Taylor.qhat K i w.1)
      ((fderiv ℝ (Lib.Taylor.qhat K i) 0).comp (ContinuousLinearMap.fst ℝ (Lib.Taylor.Cc K) (Lie N))) 0 :=
    HasFDerivAt.comp (g := Lib.Taylor.qhat K i) (0 : Wp K) (by simpa using h0.hasFDerivAt)
      (ContinuousLinearMap.fst ℝ (Lib.Taylor.Cc K) (Lie N)).hasFDerivAt
  have h3 : HasFDerivAt (Psi K i) ((fderiv ℝ (Lib.Taylor.expE N) 0).comp (ContinuousLinearMap.snd ℝ (Lib.Taylor.Cc K) (Lie N)) -
      (fderiv ℝ (Lib.Taylor.qhat K i) 0).comp (ContinuousLinearMap.fst ℝ (Lib.Taylor.Cc K) (Lie N))) 0 :=
    h1.sub h2
  have h4 : HasFDerivAt (phi K i j) ((compL N j).comp
      ((fderiv ℝ (Lib.Taylor.expE N) 0).comp (ContinuousLinearMap.snd ℝ (Lib.Taylor.Cc K) (Lie N)) -
      (fderiv ℝ (Lib.Taylor.qhat K i) 0).comp (ContinuousLinearMap.fst ℝ (Lib.Taylor.Cc K) (Lie N)))) 0 := by
    have hc : phi K i j = fun w => compL N j (Psi K i w) := funext (phi_eq_compL K i j)
    rw [hc]
    exact (compL N j).hasFDerivAt.comp (0 : Wp K) h3
  rw [h4.fderiv]
  simp only [ContinuousLinearMap.comp_apply, sub_apply,
    ContinuousLinearMap.coe_snd', ContinuousLinearMap.coe_fst']
  rw [fderiv_expE_zero hED]
  rfl

end YMFlow.M1.Taylor
