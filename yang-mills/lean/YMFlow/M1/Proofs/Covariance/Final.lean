module

public import YMFlow.M1.Proofs.Covariance.Clauses
public import YMFlow.M1.Proofs.Covariance.Close3
public import YMFlow.M1.Proofs.Covariance.Span4
import YMFlow.Lib.Misc.Misc10
import YMFlow.Lib.Misc.Misc13

/-!
# Covariance: the body of Statement 4.15 for a realization
-/

@[expose] public section

noncomputable section

namespace YMFlow.M1.Covariance

open MeasureTheory ProbabilityTheory YMFlow Filter
open scoped Topology ENNReal

variable {N : ℕ} {ε : ℝ}

/-- The constant of the variance bound. -/
def varConst (κ : ℝ) : ℝ := ((2 * Real.pi) ^ 4)⁻¹ * (∫ k in kbox, κ * (hsq k)⁻¹) + 1

theorem varConst_pos {κ : ℝ} (hκ : 0 ≤ κ) : 0 < varConst κ := by
  unfold varConst
  have : 0 ≤ ∫ k in kbox, κ * (hsq k)⁻¹ :=
    integral_nonneg fun k => mul_nonneg hκ (inv_nonneg.2 (Lib.Misc.hsq_nonneg k))
  positivity

theorem body_of {K : Construction N ε} (hL : Facts.Fourier.L1Stmt) (hLap : Facts.LaplacianStmt)
    (hLim : Facts.Gauss.LimitStmt) (hFl : Fluctuation.Stmt N ε K) (hLe : Legendre.Stmt)
    (hUn : Uniform.Stmt N ε K) (hKm : Km.Stmt N ε K) {κ : ℝ} (hκ : 0 < κ)
    (hG : ∀ (m : ℕ) (k : Dir → ℝ), hsq k ≠ 0 → Good κ k ((Kseq K.params m).transInv k))
    (m j : ℕ) {Ω₀ : Type} [MeasurableSpace Ω₀] {P : Measure Ω₀} {Z : Fin j → Ω₀ → Field ℤ (Lie N)}
    (hreal : Covariance.Realization K.params m j P Z) :
    Covariance.Body K.params (varConst κ) m j P Z := by
  haveI : IsProbabilityMeasure P := hreal.1
  obtain ⟨h1, h2, h3⟩ := first_three hFl hLe hUn hKm m j hreal
  obtain ⟨η, ν, hη, hη1, hν, hcl⟩ := hKm.1 m
  obtain ⟨hrow, -⟩ := rowcol_of_class hη hν.le hcl
  set W : Ω₀ → Field ℤ (Lie N) := Covariance.Zsum K.params m Z with hWdef
  have S : Setup P W (Kseq K.params m) :=
    { κ := κ
      R := η⁻¹
      Γ0 := scalarCov (covMulti K.params m j)
      hL := hL
      hLap := hLap
      hLim := hLim
      hκ := hκ.le
      hG := hG m
      hY := hrow
      hW := h2
      hQ := fun f hf a => by
        obtain ⟨-, -, -, h4⟩ := (h3 ⇑f hf).2 a
        have hn := fourierPair_nonneg hκ.le (hG (m + j)) hLap
          ((Jmulti K.params m j).transpose.act ⇑f)
        have : ∫ ω, gcomb W f a ω ^ 2 ∂P = ∫ ω, Covariance.testCoord ⇑f a (W ω) ^ 2 ∂P := by
          congr 1
          funext ω
          rw [testCoord_finsupp]
          rfl
        linarith }
  obtain ⟨L, hm, hl, ht⟩ := exists_limits S
  obtain ⟨R', hR1, hb⟩ := bounds_all hUn m j
  have hZ : IsIndepGaussianFamily P Z (fun i : Fin j => Gseq K.params (m + i)) := hreal.2
  have hZm : ∀ i, Measurable (Z i) := fun i => (hZ.2 i).1
  have hD : ∀ (i : Fin j) (e : Link ℤ), Gseq K.params (m + i) e e ≤ R' := fun i e =>
    (le_abs_self _).trans ((((hb i).2.2.1 e).1.le_tsum e fun _ _ => abs_nonneg _).trans
      ((hb i).2.2.1 e).2)
  have hW' : ∀ e a, InSpan P Z (fun ω => Lib.Misc.yc W e a ω) := fun e a =>
    inSpan_zfield (A := fun i : Fin j => Jmulti K.params m i) hZ (fun i => (hb i).1) hD h1 e a
  refine ⟨h1, h2, h3, tfield L, tcov P L, gaussian_tfield S hm ht,
    isMeanSquareSpan_tfield hm ht hZm hW', ae_gradient S hm ht, fun e a => ?_, fun g a => ?_⟩
  · have h5 := var_le S hm ht (Finsupp.single e 1) a
    have h6 : fourierPair (Kseq K.params m).transInv ⇑(Finsupp.single e (1 : ℝ))
        ⇑(Finsupp.single e (1 : ℝ)) ≤ ((2 * Real.pi) ^ 4)⁻¹ * ∫ k in kbox, κ * (hsq k)⁻¹ :=
      unit_pair_le hκ.le (hG m) hLap e
    have h7 : tcov P L (e, a) (e, a) = ∫ ω, gcomb (tfield L) (Finsupp.single e 1) a ω ^ 2 ∂P := by
      unfold tcov
      congr 1
      funext ω
      rw [gcomb_single, yc_tfield]
      simp only
      ring
    unfold varConst
    rw [h7]
    linarith
  · rw [← quad_expand hl g a]
    exact var_le S hm ht g a

end YMFlow.M1.Covariance
