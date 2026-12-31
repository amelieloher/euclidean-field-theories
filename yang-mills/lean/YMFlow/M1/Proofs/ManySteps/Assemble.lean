module

public import YMFlow.M1.Proofs.ManySteps.JexpEq
public import YMFlow.M1.Statements.Covariance

/-!
# The polynomial `Q` for a realization
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory YMFlow

namespace YMFlow.M1.ManySteps

variable {N : ℕ} {Ω₀ : Type} [MeasurableSpace Ω₀]

/-- For a realization with the conclusions of Statement 4.15, the polynomial `Q = Σ_k J^*R^k` has all
the properties of Statement 8.5 except the semigroup law. -/
theorem exists_Q {p : BlockParams} {c C : ℝ} (hJ : JHyp p c C)
    (hMo : _root_.YMFlow.Facts.Gauss.MomentStmt) (hGI : _root_.YMFlow.GradInv.Stmt N)
    {RG : ℝ} (hRG : ∀ m, RowQ (Gseq p m) 0 RG) {Ccov : ℝ} {ν ν' cs Cs : ℝ} (hν : 0 < ν)
    {d : ℕ}
    (hS : ∀ l, 1 ≤ l → l ≤ d → ∀ (m j : ℕ) (F : Form N l), F.VanishesOnGrad → F.onorm ν ≤ 1 →
      (F.pullJ p m j).onorm ν' ≤ ENNReal.ofReal (Cs * Real.exp (-(cs * j))))
    {m i : ℕ} {μ : Measure Ω₀} [IsProbabilityMeasure μ] {Z : Fin i → Ω₀ → Field ℤ (Lie N)}
    (hBody : _root_.YMFlow.Covariance.Body p Ccov m i μ Z) (P : Poly N d)
    (hP1 : P.wnorm ν ≤ 1) (hPv : P.VanishesOnGrad) :
    ∃ Q : Poly N d, Q.VanishesOnGrad ∧
      (∀ B : Field ℤ (Lie N), GrowsPoly B → Jexp p m i P B = Q.eval B) ∧
      |Q.const| ≤ Mtot d (momConst N Ccov) ∧
      Q.wnormNC ν' ≤ ENNReal.ofReal
        (d * (Mtot d (momConst N Ccov) * (Cs * Real.exp (-(cs * i))))) ∧
      Q.wnorm ν' ≠ ⊤ := by
  have hPt : P.wnorm ν ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top hP1
  obtain ⟨-, hZs, -, Zt, Γt, hZt, -, hgrad, hΓt, -⟩ := hBody
  obtain ⟨V, hV⟩ := covMulti_diag_bound hJ.hb hJ.hc hJ.hC hJ.hL hRG i
  obtain ⟨R0, hR0⟩ := jrowQ hJ m i 0
  have hMt : MomBound μ Zt (momConst N Ccov) := gauss_momBound hMo hZt hΓt
  have hZg := ae_growsPoly hZt.1 hMt
  refine ⟨Qpoly μ Zt P p m i hR0 hZt.1 hMt hν hPt, Qpoly_vanishes hJ hR0 hZt.1 hMt hν hPt hPv hZg,
    ?_, Qpoly_const_le hR0 hZt.1 hMt hν hP1, Qpoly_wnormNC_le hR0 hZt.1 hMt hν hP1 hPv hZg hS,
    Qpoly_wnorm_ne_top hR0 hZt.1 hMt hν hP1 hPv hZg hS⟩
  intro B hB
  rw [Qpoly_eval hJ hR0 hZt.1 hMt hν hPt B hB,
    Jexp_eq_integral hJ hMo (fun e => (le_abs_self _).trans (hV m e)) hZs P hν hPt hB]
  have hMs : MomBound μ (_root_.YMFlow.Covariance.Zsum p m Z) (momConst N V) :=
    gauss_momBound hMo hZs (fun e a => by simpa [scalarCov] using (le_abs_self _).trans (hV m e))
  obtain ⟨CB, q, hBb⟩ := hB
  have hCB0 : 0 ≤ CB := GrowsPoly.const_nonneg hBb
  obtain ⟨R, hR⟩ := jrowQ hJ m i q
  have hA := GrowsPoly_act hR hCB0 hBb
  refine integral_congr_ae ?_
  exact gauge_step hGI hZs.1 hZt.1 hMs hMt hgrad hν hPt hPv hA |>.mono fun ω h => h
