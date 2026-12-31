module

public import YMFlow.M2.Statements.Linear
public import YMFlow.Paper.Defs.S13
public import YMFlow.Lib.SUChart.SUChart01
public import YMFlow.Lib.Gaussian.PH1

/-!
# l.quadapprox, helper: the entries of `C_m` are bounded uniformly in `m`

From l.km (i): `C_m = ΠĜ_mΠ` with `0 ≤ Ĝ_m ≤ C|h|⁻²`, so `Ĉ_m` is a `GoodSym C` symbol (Lib), and the
quadratic forms of `C_m` on finitely many links are at most `A (Σ|y|)²` with `A = (2π)⁻⁴ C ∫|h|⁻²`
(Lib `qform_le`). Two links: `|C_m(e,e')| ≤ 2A`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Matrix
open scoped ComplexOrder MatrixOrder

namespace YMFlow.M456.Proofs.QuadApprox

open YMFlow

variable {N : ℕ} {ε : ℝ}

theorem goodSym_of_body {c ν C : ℝ} {Kk : Kern} {G : (Dir → ℝ) → Matrix Dir Dir ℂ} (hc : 0 < c) (hC : 0 < C)
    (hB : M2.KmAll.Body c ν C Kk G) : Lib.SUChart.GoodSym C Kk.transInv := by
  have hpos : ∀ k ∈ kbox, k ≠ 0 → 0 < hsq k := fun k hk h0 => Lib.Misc.hsq_pos hk h0
  refine ⟨fun k hk h0 => ?_, hB.2.2.2.2.2.2.2.2.1, fun k hk h0 v => ?_⟩
  · obtain ⟨hT, hlo, -, -⟩ := hB.1 k (hpos k hk h0).ne'
    rw [hT]
    have h0' : (0 : Matrix Dir Dir ℂ) ≤ (c : ℂ) • (((hsq k : ℂ)⁻¹) • (1 : Matrix Dir Dir ℂ)) := by
      rw [smul_smul, nonneg_iff_posSemidef]
      refine PosSemidef.one.smul ?_
      have : (0 : ℝ) ≤ c * (hsq k)⁻¹ := by have := hpos k hk h0; positivity
      exact_mod_cast this
    have hG := h0'.trans hlo
    have := star_left_conjugate_nonneg hG (piK k)
    rwa [star_eq_conjTranspose, piK, Lib.Misc.piOf_herm] at this
  · obtain ⟨hT, -, hG, -⟩ := hB.1 k (hpos k hk h0).ne'
    rw [hT]
    have hG' : G k ≤ ((C * (hsq k)⁻¹ : ℝ) : ℂ) • (1 : Matrix Dir Dir ℂ) := by
      convert hG using 1
      simp only [smul_smul]
      push_cast
      rfl
    have := Lib.SUChart.re_sandwich_le (Lib.Misc.piOf_herm (hvec k)) (Lib.Misc.piOf_idem (hvec k))
      (by have := hpos k hk h0; positivity) hG' v
    exact this

/-- `|C(e,e')| ≤ 2A` for a `GoodSym` symbol. -/
theorem abs_covKernel_le {Cq : ℝ} {Y : (Dir → ℝ) → Matrix Dir Dir ℂ} (hY : Lib.SUChart.GoodSym Cq Y)
    (hCq : 0 ≤ Cq) (e e' : Link ℤ) :
    |covKernel Y e e'| ≤ 2 * (((2 * Real.pi) ^ 4)⁻¹ * (Cq * ∫ k in kbox, (hsq k)⁻¹)) := by
  set A := ((2 * Real.pi) ^ 4)⁻¹ * (Cq * ∫ k in kbox, (hsq k)⁻¹)
  have hI := Lib.Misc.integrableOn_hsq_inv
  have hs := Lib.SUChart.covKernel_symm hY e' e
  have h1 := Lib.SUChart.qform_nonneg hY ![e, e'] ![1, 1]
  have h2 := Lib.SUChart.qform_nonneg hY ![e, e'] ![1, -1]
  have h3 := Lib.SUChart.qform_le hY hCq hI ![e] ![1]
  have h4 := Lib.SUChart.qform_le hY hCq hI ![e'] ![1]
  have h5 := Lib.SUChart.qform_nonneg hY ![e] ![1]
  simp only [Fin.sum_univ_two, Fin.sum_univ_one, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, abs_one, one_mul, mul_one, neg_mul, mul_neg, neg_neg, one_pow] at h1 h2 h3 h4 h5
  rw [abs_le]
  constructor <;> nlinarith

/-- The entries of `C_m` are bounded uniformly in `m`, and `C_m` is symmetric. -/
theorem cm_bound {K : Construction N ε} (hKm : M2.KmAll.Stmt N ε K) :
    ∃ S : ℝ, 0 ≤ S ∧ ∀ m : ℕ, (∀ e e' : Link ℤ, |Cm K.params m e e'| ≤ S) ∧
      ∀ e e' : Link ℤ, Cm K.params m e e' = Cm K.params m e' e := by
  obtain ⟨-, -, c, ν, C, hc, -, -, hC, hall, -⟩ := hKm
  have hY : ∀ m, Lib.SUChart.GoodSym C (Kseq K.params m).transInv := fun m =>
    goodSym_of_body hc hC (hall m 0).1
  refine ⟨2 * (((2 * Real.pi) ^ 4)⁻¹ * (C * ∫ k in kbox, (hsq k)⁻¹)), ?_, fun m =>
    ⟨fun e e' => abs_covKernel_le (hY m) hC.le e e', fun e e' => Lib.SUChart.covKernel_symm (hY m) e e'⟩⟩
  exact (abs_nonneg _).trans (abs_covKernel_le (hY 0) hC.le (default : Link ℤ) default)

end YMFlow.M456.Proofs.QuadApprox
