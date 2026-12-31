module

public import YMFlow.Paper.Defs.S11
public import YMFlow.Paper.Defs.Perturbative
public import YMFlow.Lib.Resolvent.Resolvent06
public import YMFlow.Lib.OneStep.OneStep12
public import YMFlow.Lib.SUChart.XM1

/-!
# The full Maxwell property of a cover form

A form of degree two which is a scalar kernel times the inner product has the full Maxwell property of its kernel
(`hmf_scalar`); hence `coverForm W.a 2` has the full Maxwell property of `W` (`hmf_coverForm`). Taken from
`YMFlow.M2.Proofs.FixedField.P1` (`M2/Proofs/FixedField/P1/Maxwell.lean`), requested for M3 Ends (`maxwellFull_of_local`).
The source's helper `ewave_eq` is the library's `Torus.exp_eq_ewave` read backwards.
-/

@[expose] public section

noncomputable section

namespace YMFlow.Lib.Torus

open YMFlow

variable {N : ℕ}

/-- A scalar kernel times the inner product has the full Maxwell property of the kernel. -/
theorem hmf_scalar {F : Form N 2} {K : Kern} {π : ℝ}
    (hF : ∀ e e' X Y, F ![e, e'] ![X, Y] = K e e' * inner ℝ X Y) (hK : K.HasMaxwell π) :
    F.HasMaxwellFull π := by
  obtain ⟨hrow, C, hC⟩ := hK
  have hs : ∀ p q : Dir × LieIdx N, Summable fun z : Pt ℤ =>
      |F ![((0 : Pt ℤ), p.1), (z, q.1)] ![lieBasis N p.2, lieBasis N q.2]| := fun p q => by
    refine Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun z => ?_) (hrow p.1 q.1)
    rw [hF, abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (YMFlow.Lib.SUChart.abs_inner_lieBasis_le _ _)
  refine ⟨hs, C, fun k => ?_⟩
  have hent : ∀ p q : Dir × LieIdx N, (F.symbolMat k - (π : ℂ) • symbolK0Full N k) p q =
      (if p.2 = q.2 then (K.symbolK k - (π : ℂ) • symbolK0 k) p.1 q.1 else 0) := by
    intro p q
    have hon := orthonormal_iff_ite.1 (lieBasis N).orthonormal p.2 q.2
    simp only [Matrix.sub_apply, Matrix.smul_apply, Form.symbolMat, symbolK0Full, Kern.symbolK,
      Matrix.of_apply, hF, hon]
    split_ifs with h
    · simp only [mul_one, smul_eq_mul]
      congr 1
      refine tsum_congr fun z => ?_
      rw [← exp_eq_ewave]
    · simp
  have hbd : ∀ p q : Dir × LieIdx N, ‖(F.symbolMat k - (π : ℂ) • symbolK0Full N k) p q‖ ≤ C * kEuc k ^ 3 := by
    intro p q
    rw [hent]
    split_ifs
    · refine le_trans ?_ (hC k)
      unfold mnorm
      refine le_trans ?_ (norm_le_pi_norm (fun i j => (K.symbolK k - (π : ℂ) • symbolK0 k) i j) p.1)
      exact norm_le_pi_norm (fun j => (K.symbolK k - (π : ℂ) • symbolK0 k) p.1 j) q.1
    · rw [norm_zero]
      exact (show (0 : ℝ) ≤ mnorm _ from norm_nonneg _).trans (hC k)
  have hC0 : 0 ≤ C * kEuc k ^ 3 := (show (0 : ℝ) ≤ mnorm _ from norm_nonneg _).trans (hC k)
  refine (pi_norm_le_iff_of_nonneg hC0).2 fun p => (pi_norm_le_iff_of_nonneg hC0).2 fun q => hbd p q

variable {c : ℝ} {Cj : ℕ → ℝ}

theorem hmf_coverForm (W : LocalAction N c Cj) {π : ℝ} (h : W.HasMaxwell π) :
    (coverForm W.a 2 one_le_two).HasMaxwellFull π :=
  hmf_scalar (fun e e' X Y => YMFlow.Lib.Resolvent.coverForm_scalar W.toLocalTerms
    (fun e e' X Y => YMFlow.Lib.OneStep.coverForm_eq_hessian' W.toLocalTerms e e' X Y)
    (fun es => YMFlow.Lib.OneStep.coverForm_summable W.toLocalTerms es) e e' X Y) h

end YMFlow.Lib.Torus
