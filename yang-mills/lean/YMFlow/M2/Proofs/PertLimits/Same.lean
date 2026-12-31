module

public import YMFlow.Paper.Defs.S8
public import Mathlib.Analysis.Calculus.ContDiff.CPolynomial
public import Mathlib.Analysis.Calculus.ContDiff.FaaDiBruno
public import Mathlib.Analysis.Calculus.ContDiff.Comp
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import YMFlow.M2.Statements.Flow
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.GroupTheory.Perm.Sign
public import Mathlib.Topology.Algebra.Module.Multilinear.Topology
import YMFlow.Lib.Torus.Torus06
public import Mathlib.Analysis.Analytic.IteratedFDeriv
public import YMFlow.M2.Proofs.PertLimits.Act
public import YMFlow.Defs.LocalTerms
public import YMFlow.M1.Defs.Nodes
public import Mathlib.Topology.Algebra.InfiniteSum.Real
public import Mathlib.Analysis.Normed.Group.InfiniteSum
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import YMFlow.Paper.Defs.Perturbative
public import Mathlib.Analysis.Calculus.SmoothSeries
public import YMFlow.Paper.Defs.S9
public import YMFlow.Defs.Group
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import YMFlow.M1.Statements.Facts
public import Mathlib.Algebra.Order.Chebyshev
public import YMFlow.M1.Defs.Gauge
public import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
public import Mathlib.Analysis.InnerProductSpace.JointEigenspace
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.Matrix.Hermitian
public import Mathlib.Analysis.Complex.Norm
public import Mathlib.LinearAlgebra.UnitaryGroup
public import YMFlow.Lib.Gaussian.Gaussian02
import YMFlow.Lib.Gaussian.Gaussian08
import YMFlow.Lib.Haar.Haar02
import YMFlow.Lib.Haar.Haar06
import YMFlow.Lib.Misc.Misc12
import YMFlow.Lib.Misc.Misc18
import YMFlow.Lib.OneStep.OneStep09
import YMFlow.Lib.Resolvent.Resolvent06
import YMFlow.Lib.SUChart.SUChart01
import YMFlow.Lib.SUChart.SUChart06
import YMFlow.Lib.SUChart.SUChart08
import YMFlow.Lib.Series.Series09
import YMFlow.Lib.Series.Series10

/-!
# x.pertlimits, helper: the invariance properties of the derivatives of a local action

* `partLocal_of_two_le`: the forms `D^lW(1)` are symmetric and gauge invariant up to every order (the first part of
  x.gaugeobs), without hypotheses: the facts on `SU(N)` which its proof reads follow from the diagonalisation of
  unitary matrices (copied from M1).
* `coverForm_congr_diff`: local actions with the same differences `W(V) - W(U)` have the same derivatives: the Taylor
  coefficients of `s ↦ W(exp(sB)) - W(1)` are the values `D^lW(1)(B,…,B)/l!`, and a symmetric form is determined by its
  diagonal.
* `coverForm_symInv_of`: the forms are invariant under the point symmetries.
-/

@[expose] public section

noncomputable section

namespace YMFlow.M2.Proofs.PertLimits

open YMFlow
open scoped ENNReal NNReal

variable {N : ℕ}

theorem suUsed_of_two_le (hN : 2 ≤ N) : ∃ c₁, Lib.Gaussian.SUUsed N c₁ := by
  have h0 : 0 < N := by omega
  have hD : Facts.Calc.DiagStmt N := fun _ hV => Lib.SUChart.diag_unitary hV
  obtain ⟨c₁, hc⟩ := Lib.SUChart.logRadius_exists h0 hD
  exact ⟨c₁, hc, Lib.Resolvent.absSU_mul h0, Lib.Resolvent.absSU_inv, Lib.SUChart.absSU_expSU_le h0⟩

/-- The derivatives of local terms are gauge invariant up to every order (08:34). -/
theorem partLocal_of_two_le (hN : 2 ≤ N) : M2.GaugeDiff.PartLocal N := by
  obtain ⟨c₁, h⟩ := suUsed_of_two_le hN
  exact Lib.Gaussian.partLocal h (by omega)

theorem coverForm_isSymm (hN : 2 ≤ N) {c : ℝ} {Cj : ℕ → ℝ} (W : LocalTerms N c Cj) (l : ℕ) (hl : 1 ≤ l) :
    (coverForm W.a l hl).IsSymm := by
  have := (partLocal_of_two_le hN c Cj W l hl).2.1 l hl le_rfl
  simp only [dif_pos hl] at this
  exact this

/-- A symmetric continuous multilinear map which vanishes on the diagonal is zero. -/
theorem cml_eq_zero_of_diag {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {l : ℕ}
    (M : ContinuousMultilinearMap ℝ (fun _ : Fin l => E) ℝ)
    (hs : ∀ (σ : Equiv.Perm (Fin l)) v, M (v ∘ σ) = M v) (h : ∀ x, M (fun _ => x) = 0) (v : Fin l → E) :
    M v = 0 := by
  have h1 := M.iteratedFDeriv_comp_diagonal 0 v
  have h2 : (fun x => M fun _ => x) = fun _ => 0 := funext h
  rw [h2, iteratedFDeriv_fun_zero] at h1
  have h3 : ∀ σ : Equiv.Perm (Fin l), M (fun i => v (σ i)) = M v := fun σ => hs σ v
  simp only [h3, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul] at h1
  have h4 : (l.factorial : ℝ) ≠ 0 := by exact_mod_cast l.factorial_ne_zero
  exact (mul_eq_zero.1 h1.symm).resolve_left h4

/-- A symmetric form is determined by its values on the diagonal. -/
theorem form_eq_of_diag {l : ℕ} {F G : Form N l} (hF : F.IsSymm) (hG : G.IsSymm)
    (h : ∀ B : Link ℤ →₀ Lie N, F.evalFin (fun _ => B) = G.evalFin (fun _ => B)) : F = G := by
  classical
  have hsub : ∀ A : Fin l → (Link ℤ →₀ Lie N), (F - G).evalFin A = F.evalFin A - G.evalFin A := fun A => by
    unfold Form.evalFin
    rw [← Finset.sum_sub_distrib]
    rfl
  funext es
  ext Xs
  set T : Finset (Link ℤ) := Finset.univ.image es with hT
  have key := cml_eq_zero_of_diag (Lib.Gaussian.evalML (F - G) T) (Lib.Gaussian.evalML_perm (Lib.Misc.isSymm_sub hF hG) T) fun x => by
    let B : Link ℤ →₀ Lie N := Finsupp.onFinset T (fun e => if he : e ∈ T then x ⟨e, he⟩ else 0) fun e he => by
      by_contra hn
      exact he (dif_neg hn)
    have e : x = fun e : T => B e := by
      funext e
      simp [B]
    have h1 := Lib.Gaussian.evalFin_eq_evalML (F - G) T (fun _ => B) fun _ => Finsupp.support_onFinset_subset
    rw [hsub, h, sub_self] at h1
    rw [e]
    exact h1.symm
  have h2 := Lib.Gaussian.evalFin_eq_evalML (F - G) T (fun i => Finsupp.single (es i) (Xs i)) fun i =>
    Finsupp.support_single_subset.trans (by
      rw [Finset.singleton_subset_iff, hT]
      exact Finset.mem_image_of_mem es (Finset.mem_univ i))
  rw [Form.evalFin_single, key] at h2
  exact sub_eq_zero.1 h2

/-- Local actions with the same differences have the same derivatives at the flat field (03:12). -/
theorem coverForm_congr_diff (hN : 2 ≤ N) {c c' : ℝ} {Cj Cj' : ℕ → ℝ} (W : LocalAction N c Cj)
    (W' : LocalAction N c' Cj') (h : ∀ U V : Field ℤ (SU N), FinDiff U V → W.diff U V = W'.diff U V)
    (l : ℕ) (hl : 1 ≤ l) : coverForm W.a l hl = coverForm W'.a l hl := by
  refine form_eq_of_diag (coverForm_isSymm hN W.toLocalTerms l hl) (coverForm_isSymm hN W'.toLocalTerms l hl)
    fun B => ?_
  have h1 := Lib.Series.taylorCoeff_diff W B l hl
  have h2 := Lib.Series.taylorCoeff_diff W' B l hl
  have e : (fun s : ℝ => W.diff 1 (expField (s • (B : Link ℤ → Lie N)))) =
      fun s : ℝ => W'.diff 1 (expField (s • (B : Link ℤ → Lie N))) := funext fun s => h _ _ (Lib.Misc.finDiff_exp B s)
  rw [e, h2] at h1
  have h4 : ((l.factorial : ℝ)⁻¹) ≠ 0 := inv_ne_zero (by exact_mod_cast l.factorial_ne_zero)
  exact (mul_left_cancel₀ h4 h1).symm

theorem coverForm_symInv_of (hN : 2 ≤ N) {c : ℝ} {Cj : ℕ → ℝ} (W : LocalAction N c Cj) (l : ℕ) (hl : 1 ≤ l) :
    (coverForm W.a l hl).SymInv :=
  Lib.Series.coverForm_symInv_LA (fun _ _ _ _ W W' h l hl => coverForm_congr_diff hN W W' h l hl) W l hl

/-- The four invariance properties in l.actions. -/
def Inv4 {l : ℕ} (F : Form N l) : Prop := F.IsSymm ∧ F.TransInv ∧ F.SymInv ∧ F.ConjInv

theorem coverForm_inv4 (hN : 2 ≤ N) {c : ℝ} {Cj : ℕ → ℝ} (W : LocalAction N c Cj) (l : ℕ) (hl : 1 ≤ l) :
    Inv4 (coverForm W.a l hl) :=
  ⟨coverForm_isSymm hN W.toLocalTerms l hl, Lib.OneStep.coverForm_transInv _ W.dep l hl, coverForm_symInv_of hN W l hl,
    Lib.Haar.coverForm_conjInv W.toLocalTerms hl⟩

theorem Inv4.sub {l : ℕ} {F G : Form N l} (hF : Inv4 F) (hG : Inv4 G) : Inv4 (F - G) :=
  ⟨Lib.Misc.isSymm_sub hF.1 hG.1, Lib.Misc.transInv_sub hF.2.1 hG.2.1, Lib.Misc.symInv_sub hF.2.2.1 hG.2.2.1, Lib.Haar.conjInv_sub hF.2.2.2 hG.2.2.2⟩

end YMFlow.M2.Proofs.PertLimits
