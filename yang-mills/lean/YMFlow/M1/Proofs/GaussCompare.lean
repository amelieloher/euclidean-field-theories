module

public import YMFlow.M1.Statements.Covariance
public import YMFlow.M1.Proofs.GaussCompare.Real
public import YMFlow.M1.Proofs.GaussCompare.Sums

/-!
# Statement 4.19 (GaussCompare), the proof (note:1040-1056)

The moments of order at most four of the Gaussian law (`Facts.Gauss.MomentStmt`, `Moments`), the
expansion of a term in the orthonormal basis (`Terms`), the bound of the sum over the links by the
weighted norm of `P` (`Sums`, `Wnorm`), and Fubini--Tonelli for the realizations (`Real`).
-/

public section

namespace YMFlow.M1.GaussCompare

open MeasureTheory ProbabilityTheory YMFlow

variable {N d : ℕ}

/-- `E[P(X)]` is the integral of the absolutely convergent series `P(X)` (note:1053, Fubini--Tonelli). -/
theorem realized (hM : _root_.YMFlow.Facts.Gauss.MomentStmt) {rμ C0 : ℝ} {μ : Field ℤ (Lie N)}
    {Γ : Link ℤ × LieIdx N → Link ℤ × LieIdx N → ℝ} (O : One rμ C0 μ Γ) (hd : d ≤ 4)
    (P : Poly N d) (hP : P.wnorm 0 ≠ ⊤) : _root_.YMFlow.GaussCompare.Realized P μ Γ := by
  intro Ω _ Q _ X hX
  have hAC := gaussPolyAbsConv hM O hd P hP
  have hlev : ∀ l ∈ Finset.range (d + 1),
      (∀ᵐ ω ∂Q, Summable fun es : Fin l → Link ℤ => |P.coef l es (fun i => X ω (es i))|) ∧
      Integrable (fun ω => ∑' es : Fin l → Link ℤ, P.coef l es (fun i => X ω (es i))) Q ∧
      ∫ ω, ∑' es : Fin l → Link ℤ, P.coef l es (fun i => X ω (es i)) ∂Q =
        ∑' es : Fin l → Link ℤ, gaussTermGen Γ μ es (P.coef l es) := fun l hl =>
    level_realized hX (P.coef l) (fun es => ((hAC l hl).1 es).2) (hAC l hl).2
  refine ⟨?_, ?_, ?_⟩
  · have : ∀ l, ∀ᵐ ω ∂Q, Summable fun es : Fin l → Link ℤ => |P.coef l es (fun i => X ω (es i))| := by
      intro l
      by_cases hl : l ≤ d
      · exact (hlev l (Finset.mem_range.2 (by omega))).1
      · refine Filter.Eventually.of_forall fun ω => ?_
        simp [P.coef_eq_zero l (by omega)]
    exact (ae_all_iff.2 this).mono fun ω h => h
  · unfold Poly.eval
    exact integrable_finsetSum _ fun l hl => (hlev l hl).2.1
  · unfold Poly.eval gaussPolyExpGen
    rw [integral_finsetSum _ fun l hl => (hlev l hl).2.1]
    exact Finset.sum_congr rfl fun l hl => (hlev l hl).2.2

/-- **Statement 4.19** (GaussCompare). -/
theorem proof : ∀ (N : ℕ), (_root_.YMFlow.Facts.Gauss.MomentStmt ∧ _root_.YMFlow.Facts.Gauss.IbpStmt ∧
    _root_.YMFlow.Facts.Gauss.ModelIntegralStmt ∧ _root_.YMFlow.Facts.Gauss.LimitStmt ∧
    _root_.YMFlow.Facts.Gauss.RealizeStmt) → _root_.YMFlow.GaussCompare.Stmt N := by
  intro N hF
  have hM := hF.1
  refine ⟨constC N, lt_of_lt_of_le one_pos (one_le_constC N), ?_⟩
  intro d hd1 hd4 rμ C0 δ κ' ν hr hC hδ hκ hν μ μ' Γ Γ' hpsd hμ hΓ hμδ hΓδ P hP
  have O : One rμ C0 μ Γ := ⟨hr, hC, fun l es => (hpsd l es).1, fun e => (hμ e).1, fun q q' => (hΓ q q').1⟩
  have O' : One rμ C0 μ' Γ' :=
    ⟨hr, hC, fun l es => (hpsd l es).2, fun e => (hμ e).2, fun q q' => (hΓ q q').2⟩
  have H : Hyp rμ C0 δ κ' ν μ μ' Γ Γ' := ⟨O, O', hδ, hκ, hν, hμδ, hΓδ⟩
  have hP0 := wnorm_zero_ne_top P (by linarith : 0 ≤ ν) hP
  exact ⟨gaussPolyAbsConv hM O hd4 P hP0, gaussPolyAbsConv hM O' hd4 P hP0,
    abs_expGen_le hM O hd4 P hP0, abs_diff_le hM H hd4 hd1 P hP,
    realized hM O hd4 P hP0, realized hM O' hd4 P hP0⟩

end YMFlow.M1.GaussCompare
