module

public import YMFlow.M2.Proofs.FlowSeries.Three2
public import YMFlow.Defs.Group
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Analysis.Normed.Ring.Units
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.Normed.Operator.Basic
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.Topology.Algebra.Module.Determinant
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.ContDiff.Comp
public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import YMFlow.M1.Statements.Facts
public import Mathlib.MeasureTheory.Measure.Haar.Unique
public import Mathlib.MeasureTheory.Group.Measure
public import YMFlow.M1.Defs.Joint
public import Mathlib.MeasureTheory.Function.Jacobian
public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import YMFlow.M1.Defs.Event
public import Mathlib.Analysis.Calculus.Deriv.Abs
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import YMFlow.Lib.SUChart.SUChart06
public import YMFlow.Lib.Haar.Haar01
import YMFlow.Lib.SUChart.SUChart09

/-!
# Part (iv) of l.flowseries (helper)

`K_∞ = D²W_{∞,0}(1)`, the Maxwell coefficients pass to the limit, and `W_∞` reproduces itself: the block
average of `W_∞` (l.output, with any chart of Haar measure) has the coefficients `G'_{∞,h,l}`, which by (e.change)
at `m = ∞` are the coefficients of the expansion of `Σ_h (β')^{1-h} W_{∞,h}` (x.jetform).
-/

@[expose] public section

noncomputable section

namespace YMFlow.M2.Proofs.FlowSeries

open YMFlow Filter Topology
open scoped ENNReal

variable {N : ℕ} {ε : ℝ} {K : Construction N ε} {q : ℕ} {Fd : PertFlow K q}
  {Winf : Fin (q + 1) → LocalAction N Fd.c Fd.Cj} {ainf : ℕ → ℝ}

theorem actionForms_one (hD : DerivNorm.Stmt N) {c : ℝ} {Cj : ℕ → ℝ} (W : Fin (q + 1) → LocalAction N c Cj)
    (h : ℕ) : actionForms W h 1 = 0 := by
  unfold actionForms
  rw [dif_pos le_rfl]
  split_ifs
  · exact coverForm_one hD _
  · rfl

theorem series_eq_jet (hKm : KmAll.Stmt N ε K) (hG : GraphsBound.Stmt N ε K) (hO : Output.Stmt N ε K)
    (hJ : JetForm.Stmt N) (hD : DerivNorm.Stmt N) (hlim : IsLimitActions Fd.a Fd.W Winf ainf)
    (H : HaarChart N) {j : ℕ} (hj : j ≤ 2 * q + 1) (l : ℕ) :
    M2.seriesForms K H q (Winf 0).kernel (actionForms Winf) j l = M2.jetComb q ainf (actionForms Winf) j l := by
  unfold M2.seriesForms M2.jetComb
  split_ifs with hc
  · obtain ⟨hl1, hlj, hpar⟩ := hc
    have hK := isKinf_kernel hD hlim
    by_cases hl : l = 1
    · subst hl
      rw [gprime_one_inf hO hD hlim hK H]
      refine (Finset.sum_eq_zero fun i _ => ?_).symm
      rw [actionForms_one hD, smul_zero]
    · exact jetChange_inf hKm hG hO hJ hD hlim hK H _ l (by omega) (by omega)
  · rfl

theorem reproduces_inf (hKm : KmAll.Stmt N ε K) (hG : GraphsBound.Stmt N ε K) (hO : Output.Stmt N ε K)
    (hJ : JetForm.Stmt N) (hD : DerivNorm.Stmt N) (hlim : IsLimitActions Fd.a Fd.W Winf ainf) :
    M2.Reproduces K q Winf ainf Winf := by
  obtain ⟨H⟩ := Lib.SUChart.haarChart_nonempty N
  refine ⟨M2.seriesForms K H q (Winf 0).kernel (actionForms Winf),
    (hO.1 q Fd.c Fd.Cj Winf (sdb_Winf0 hD hlim) H).2.1, fun j hj l es Xs => ?_⟩
  rw [hJ.1 q Fd.c Fd.Cj ainf Winf j l es Xs, series_eq_jet hKm hG hO hJ hD hlim H hj l]

/-- **Part (iv).** -/
theorem partIV (hKm : KmAll.Stmt N ε K) (hG : GraphsBound.Stmt N ε K) (hO : Output.Stmt N ε K)
    (hJ : JetForm.Stmt N) (hD : DerivNorm.Stmt N) (Fd : PertFlow K q) : M2.FlowSeries.PartIV K Fd := by
  intro Winf ainf hlim
  obtain ⟨_c₀, _ν₀, _Ckm, -, -, -, -, hinf⟩ := km_facts hKm
  exact ⟨isKinf_kernel hD hlim, fun _ hK => hessian_Winf0 hD hlim hK,
    (hinf _ (isKinf_kernel hD hlim)).2.2.1, fun h hh => hasMaxwell_Winf hD hlim h hh,
    reproduces_inf hKm hG hO hJ hD hlim⟩

end YMFlow.M2.Proofs.FlowSeries
