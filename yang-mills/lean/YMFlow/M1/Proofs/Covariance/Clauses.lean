module

public import YMFlow.M1.Proofs.Covariance.Moment
public import YMFlow.M1.Proofs.Covariance.Iter
public import YMFlow.M1.Proofs.Covariance.Step
public import YMFlow.M1.Statements.Kernels
public import YMFlow.M1.Proofs.Covariance.Real
public import YMFlow.Lib.SUChart.SUChart06
import YMFlow.Lib.SUChart.SUChart08
public import YMFlow.Lib.Torus.Torus01

/-!
# Covariance: the first three clauses of the body of Statement 4.15
-/

@[expose] public section

noncomputable section

namespace YMFlow.M1.Covariance

open MeasureTheory ProbabilityTheory YMFlow

variable {N : ℕ} {ε : ℝ}

theorem variational_of {K : Construction N ε} (hFl : Fluctuation.Stmt N ε K)
    (hKm : Km.Stmt N ε K) (m : ℕ) : Fluctuation.Variational K.params (Kseq K.params m) := by
  obtain ⟨η, ν, hη, hη1, hν, hcl⟩ := hKm.1 m
  obtain ⟨c, C, hc, hB⟩ := hFl η ν hη hη1 hν
  exact (hB _ hcl).1.2.1

theorem kernPsd_gseq {K : Construction N ε} (hFl : Fluctuation.Stmt N ε K)
    (hKm : Km.Stmt N ε K) (m : ℕ) : Lib.SUChart.KernPsd (Gseq K.params m) :=
  Lib.SUChart.gamma_psd (variational_of hFl hKm m)

theorem covMulti_eq (p : BlockParams) (m j : ℕ) :
    covMulti p m j = covK (fun i : Fin j => Jmulti p m i) (fun i : Fin j => Gseq p (m + i)) := by
  funext e e'
  unfold covMulti covK
  exact (Fin.sum_univ_eq_sum_range (fun i => ∑' g, ∑' g',
    Jmulti p m i e g * Gseq p (m + i) g g' * Jmulti p m i e' g') j).symm

/-- Row and column bounds of `J_{m,i}`, `i < j`, and of `Γ_{m+i}`, with one constant. -/
theorem bounds_all {K : Construction N ε} (hUn : Uniform.Stmt N ε K) (m j : ℕ) :
    ∃ R : ℝ, 1 ≤ R ∧ (∀ i : Fin j, Lib.Torus.RowB (Jmulti K.params m i) R ∧ Lib.Torus.ColB (Jmulti K.params m i) R ∧
      Lib.Torus.RowB (Gseq K.params (m + i)) R ∧ Lib.Torus.ColB (Gseq K.params (m + i)) R) := by
  obtain ⟨R, hR1, hR⟩ := uniform_rowcol hUn
  have hJ : ∀ m, Lib.Torus.RowB (Jseq K.params m) R ∧ Lib.Torus.ColB (Jseq K.params m) R :=
    fun m => ⟨(hR m).1, (hR m).2.1⟩
  refine ⟨R ^ (j + 1), one_le_pow₀ hR1, fun i => ?_⟩
  have hle : R ^ (i : ℕ) ≤ R ^ (j + 1) := pow_le_pow_right₀ hR1 (by omega)
  have hRj : R ≤ R ^ (j + 1) := by
    simpa using pow_le_pow_right₀ hR1 (show 1 ≤ j + 1 by omega)
  have hb := jmulti_bounds (m := m) hJ i
  exact ⟨(YMFlow.M1.Covariance.RowB.mono hb.1) hle, (YMFlow.M1.Covariance.ColB.mono hb.2) hle, (YMFlow.M1.Covariance.RowB.mono (hR (m + i)).2.2.1) hRj, (YMFlow.M1.Covariance.ColB.mono (hR (m + i)).2.2.2) hRj⟩

/-- Clauses 1–3 of `Covariance.Body`. -/
theorem first_three {K : Construction N ε} (hFl : Fluctuation.Stmt N ε K) (hLe : Legendre.Stmt)
    (hUn : Uniform.Stmt N ε K) (hKm : Km.Stmt N ε K) (m j : ℕ) {Ω₀ : Type}
    [MeasurableSpace Ω₀] {P : Measure Ω₀} {Z : Fin j → Ω₀ → Field ℤ (Lie N)}
    (hreal : Covariance.Realization K.params m j P Z) :
    (∀ᵐ ω ∂P, ∀ (i : Fin j) (e : Link ℤ),
      Summable fun f => |Jmulti K.params m i e f| * ‖Z i ω f‖) ∧
    IsCentredGaussianField P (Covariance.Zsum K.params m Z)
      (scalarCov (covMulti K.params m j)) ∧
    (∀ f : Field ℤ ℝ, IsTestField f → IsTestField ((Jmulti K.params m j).transpose.act f) ∧
      ∀ a : LieIdx N,
      (∀ᵐ ω ∂P, Summable fun e => f e *
        inner ℝ (lieBasis N a) (Covariance.Zsum K.params m Z ω e)) ∧
      MemLp (fun ω => Covariance.testCoord f a (Covariance.Zsum K.params m Z ω)) 2 P ∧
      ∫ ω, Covariance.testCoord f a (Covariance.Zsum K.params m Z ω) ∂P = 0 ∧
      fourierPair (Kseq K.params m).transInv f f =
        (∫ ω, Covariance.testCoord f a (Covariance.Zsum K.params m Z ω) ^ 2 ∂P) +
          fourierPair (Kseq K.params (m + j)).transInv ((Jmulti K.params m j).transpose.act f)
            ((Jmulti K.params m j).transpose.act f)) := by
  obtain ⟨hP, hZ⟩ := hreal
  obtain ⟨R, hR1, hb⟩ := bounds_all hUn m j
  have hsym : ∀ i : Fin j, ∀ e e', Gseq K.params (m + i) e e' = Gseq K.params (m + i) e' e :=
    fun i => (kernPsd_gseq hFl hKm (m + i)).1
  have hD : ∀ (i : Fin j) (e : Link ℤ), Gseq K.params (m + i) e e ≤ R := fun i e =>
    (le_abs_self _).trans ((((hb i).2.2.1 e).1.le_tsum e fun _ _ => abs_nonneg _).trans
      ((hb i).2.2.1 e).2)
  have hAr : ∀ i : Fin j, Lib.Torus.RowB (Jmulti K.params m i) R := fun i => (hb i).1
  have hGr : ∀ i : Fin j, Lib.Torus.RowB (Gseq K.params (m + i)) R := fun i => (hb i).2.2.1
  refine ⟨clause_one hZ hAr hD, ?_, fun f hf => ?_⟩
  · rw [covMulti_eq]
    exact isCentredGaussianField_zfield hZ hAr hGr hD hsym
  · obtain ⟨R0, -, hR0⟩ := uniform_rowcol hUn
    have hJ : ∀ m, Lib.Torus.RowB (Jseq K.params m) R0 ∧ Lib.Torus.ColB (Jseq K.params m) R0 :=
      fun m => ⟨(hR0 m).1, (hR0 m).2.1⟩
    have hT : ∀ m g, IsTestField g → IsTestField ((Jseq K.params m).transpose.act g) := by
      obtain ⟨c0, C0, hc0, hC0, hall⟩ := hUn
      exact fun m g hg => (hall m).2.2 g hg
    refine ⟨jmulti_testField m hJ hT j hf, fun a => ?_⟩
    obtain ⟨h1, h2, h3, h4⟩ := moment_clause hZ hAr (fun i => (hb i).2.1) hGr
      (fun i => (hb i).2.2.2) hsym hf a
    refine ⟨h1, h2, h3, ?_⟩
    rw [iter_identity hFl hLe hUn hKm m j hf]
    have : ∫ ω, Covariance.testCoord f a (Covariance.Zsum K.params m Z ω) ^ 2 ∂P =
        ∑ i : Fin j, (Gseq K.params (m + i)).pair ((Jmulti K.params m i).transpose.act f)
          ((Jmulti K.params m i).transpose.act f) := h4
    rw [this, Fin.sum_univ_eq_sum_range (fun i => (Gseq K.params (m + i)).pair
      ((Jmulti K.params m i).transpose.act f) ((Jmulti K.params m i).transpose.act f)) j]

end YMFlow.M1.Covariance
