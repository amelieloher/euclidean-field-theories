module

public import YMFlow.M2.Proofs.GaussAverage.AvgJ
public import YMFlow.M2.Proofs.GaussAverage.Kernel
public import YMFlow.M1.Statements.Gauss
import YMFlow.Lib.Series.Series03

/-!
# l.gaussaverage, helper: the constants of `Γ` and `J` (09:20-21)

The kernels `K = D²W_0(1)` of the data are in the class with `η = Mk⁻¹`, `ν = c/2` (`kernel_inClass`), so
Statement 4.9(i) gives the decay of `Γ` and `J` with constants depending only on `c`, `C_j` and `CW`; the
rows and columns of `J` are summable, `|JB| ≤ M_J |B|`.
-/

public section

noncomputable section

open scoped ENNReal NNReal

namespace YMFlow.M2.Proofs.GaussAverage

open YMFlow YMFlow.M2

variable {N : ℕ} {ε : ℝ}

/-- **The uniform constants of Statement 4.9(i)** for the kernels of the data. -/
theorem fluct_consts {K : Construction N ε} (hFl : Fluctuation.Stmt N ε K) {c CW : ℝ} (hc : 0 < c)
    (Cj : ℕ → ℝ) : ∃ cF CF : ℝ, 0 < cF ∧ 0 ≤ CF ∧ ∀ W : LocalTerms N c Cj, SecondDerivBounds W CW →
      Fluctuation.Variational K.params W.kernel ∧
      (∀ e e', |W.kernel.gamma K.params e e'| ≤ CF * Real.exp (-(cF * ldist e e'))) ∧
      (∀ e f, |W.kernel.jmap K.params e f| ≤
        CF * Real.exp (-(cF * pdist e.1 (coarseZ K.params.b f.1)))) := by
  have hM := one_le_Mk N c CW Cj
  obtain ⟨cF, CF, hcF, hbody⟩ := hFl (Mk N c CW Cj)⁻¹ (c / 2) (inv_pos.2 (by linarith))
    (inv_le_one_of_one_le₀ hM) (by positivity)
  refine ⟨cF, max CF 0, hcF, le_max_right _ _, fun W hW => ?_⟩
  have hI := (hbody W.kernel (kernel_inClass W hW)).1
  refine ⟨hI.2.1, fun e e' => (hI.2.2.2.1 e e').trans ?_, fun e f => (hI.2.2.2.2.1 e f).trans ?_⟩
  · exact mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le
  · exact mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le

/-- The rows of `J` without weight. -/
theorem J_row0 {b : ℕ} (hb : 1 ≤ b) {cJ CJ : ℝ} (hc : 0 < cJ) (hC : 0 ≤ CJ)
    {J : Link ℤ → Link ℤ → ℝ} (hJ : ∀ e f, |J e f| ≤ CJ * Real.exp (-(cJ * pdist e.1 (coarseZ b f.1))))
    (e : Link ℤ) : ∑' f, ENNReal.ofReal |J e f| ≤ ENNReal.ofReal (MJ cJ CJ 0) := by
  have h := J_row_le hb hc hC le_rfl hJ e
  simpa using h

/-- The columns of `J` without weight. -/
theorem J_col0 {b : ℕ} {cJ CJ : ℝ} (hc : 0 < cJ) (hC : 0 ≤ CJ)
    {J : Link ℤ → Link ℤ → ℝ} (hJ : ∀ e f, |J e f| ≤ CJ * Real.exp (-(cJ * pdist e.1 (coarseZ b f.1))))
    (f : Link ℤ) : ∑' e, ENNReal.ofReal |J e f| ≤ ENNReal.ofReal (MJ cJ CJ 0) := by
  have h := J_col_le hc hC le_rfl hJ f
  simpa using h

/-- **`JB` is defined and bounded**: the rows of `J` are summable against `B`, `|JB| ≤ M_0 a`. -/
theorem act_bound {J : Link ℤ → Link ℤ → ℝ} {M0 : ℝ} (hM0 : 0 ≤ M0)
    (hrow : ∀ e, ∑' f, ENNReal.ofReal |J e f| ≤ ENNReal.ofReal M0) {B : Field ℤ (Lie N)} {a : ℝ}
    (hB : ∀ f, ‖B f‖ ≤ a) :
    (∀ e, Summable fun f => ‖J e f • B f‖) ∧ ∀ e, ‖Kern.act J B e‖ ≤ M0 * a := by
  have ha : ∀ f, 0 ≤ a := fun f => (norm_nonneg _).trans (hB f)
  have hr := fun e => Lib.Series.real_of_ennreal_tsum (fun f => abs_nonneg (J e f)) hM0 (hrow e)
  have hle : ∀ e f, ‖J e f • B f‖ ≤ |J e f| * a := fun e f => by
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (hB f) (abs_nonneg _)
  have hs : ∀ e, Summable fun f => ‖J e f • B f‖ := fun e =>
    ((hr e).1.mul_right a).of_nonneg_of_le (fun f => norm_nonneg _) (hle e)
  refine ⟨hs, fun e => ?_⟩
  unfold Kern.act
  refine (norm_tsum_le_tsum_norm (hs e)).trans ?_
  refine ((hs e).tsum_le_tsum (hle e) ((hr e).1.mul_right a)).trans ?_
  rw [tsum_mul_right]
  by_cases h : (∃ f : Link ℤ, True)
  · exact mul_le_mul_of_nonneg_right (hr e).2 (ha h.choose)
  · exact absurd ⟨e, trivial⟩ h

end YMFlow.M2.Proofs.GaussAverage
