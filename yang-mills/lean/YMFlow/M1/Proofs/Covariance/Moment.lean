module

public import YMFlow.M1.Proofs.Covariance.Var
public import YMFlow.M1.Proofs.Covariance.Law
public import YMFlow.M1.Proofs.Covariance.GSeries
import YMFlow.Lib.Misc.Misc10
import YMFlow.Lib.Series.Series07
public import YMFlow.Lib.Torus.Torus01

/-!
# Covariance: the first and second moments of `⟨f, Z_{m,j}^a⟩`
-/

@[expose] public section

noncomputable section

namespace YMFlow.M1.Covariance

open MeasureTheory ProbabilityTheory YMFlow

variable {N : ℕ} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {j : ℕ}

theorem covK_eq_sum (A Γ : Fin j → Kern) (e e' : Link ℤ) :
    covK A Γ e e' = ∑ i, sandwich (A i) (Γ i) e e' :=
  Finset.sum_congr rfl fun _ _ => (sandwich_apply _ _ _ _).symm

theorem sandwich_diag_le {A Γ : Kern} {R : ℝ} (hAr : Lib.Torus.RowB A R) (hAc : Lib.Torus.ColB A R) (hGr : Lib.Torus.RowB Γ R)
    (e : Link ℤ) : sandwich A Γ e e ≤ R * (R * R) := by
  have h := sandwich_rowB hAr hAc hGr e
  calc sandwich A Γ e e ≤ |sandwich A Γ e e| := le_abs_self _
    _ ≤ ∑' f, |sandwich A Γ e f| := h.1.le_tsum e fun _ _ => abs_nonneg _
    _ ≤ R * (R * R) := h.2

/-- The moments of `⟨f, Z^a_{m,j}⟩`. -/
theorem moment_clause [IsProbabilityMeasure P] {A Γ : Fin j → Kern}
    {Z : Fin j → Ω → Field ℤ (Lie N)} (hZ : IsIndepGaussianFamily P Z Γ) {R : ℝ}
    (hAr : ∀ i, Lib.Torus.RowB (A i) R) (hAc : ∀ i, Lib.Torus.ColB (A i) R) (hGr : ∀ i, Lib.Torus.RowB (Γ i) R)
    (hGc : ∀ i, Lib.Torus.ColB (Γ i) R) (hsym : ∀ i e e', Γ i e e' = Γ i e' e) {f : Field ℤ ℝ}
    (hf : IsTestField f) (a : LieIdx N) :
    (∀ᵐ ω ∂P, Summable fun e => f e * inner ℝ (lieBasis N a) (zfield A Z ω e)) ∧
    MemLp (fun ω => ∑' e, f e * inner ℝ (lieBasis N a) (zfield A Z ω e)) 2 P ∧
    ∫ ω, ∑' e, f e * inner ℝ (lieBasis N a) (zfield A Z ω e) ∂P = 0 ∧
    ∫ ω, (∑' e, f e * inner ℝ (lieBasis N a) (zfield A Z ω e)) ^ 2 ∂P =
      ∑ i, (Γ i).pair ((A i).transpose.act f) ((A i).transpose.act f) := by
  have hD : ∀ i e, Γ i e e ≤ R := fun i e =>
    (le_abs_self _).trans (((hGr i e).1.le_tsum e fun _ _ => abs_nonneg _).trans (hGr i e).2)
  have hY := isCentredGaussianField_zfield hZ hAr hGr hD hsym
  have hDg : ∀ (e : Link ℤ) (b : LieIdx N),
      scalarCov (N := N) (covK A Γ) (e, b) (e, b) ≤ j * (R * (R * R)) := by
    intro e b
    simp only [scalarCov, if_true, covK_eq_sum]
    calc ∑ i, sandwich (A i) (Γ i) e e ≤ ∑ _i : Fin j, R * (R * R) :=
          Finset.sum_le_sum fun i _ => sandwich_diag_le (hAr i) (hAc i) (hGr i) e
      _ = j * (R * (R * R)) := by simp
  obtain ⟨h1, -, h3, h4, h5⟩ := gauss_series hY hDg a (Lib.Series.testField_summable_link hf)
  refine ⟨?_, h4, h3, ?_⟩
  · filter_upwards [h1] with ω hω
    exact summable_abs_iff.1 (hω.congr fun e => by simp [Lib.Misc.yc, abs_mul])
  · refine Eq.trans h5 ?_
    have hs := fun i => (sandwich_series (hAr i) (hAc i) (hGr i) (hGc i) hf).1
    have e1 : ∀ z : Link ℤ × Link ℤ, f z.1 * f z.2 * scalarCov (N := N) (covK A Γ) (z.1, a) (z.2, a) =
        ∑ i, f z.1 * f z.2 * sandwich (A i) (Γ i) z.1 z.2 := by
      intro z
      simp only [scalarCov, if_true, covK_eq_sum, Finset.mul_sum]
    rw [tsum_congr e1, Summable.tsum_finsetSum fun i _ => hs i]
    exact Finset.sum_congr rfl fun i _ =>
      (sandwich_series (hAr i) (hAc i) (hGr i) (hGc i) hf).2

end YMFlow.M1.Covariance
