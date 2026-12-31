module

public import YMFlow.M1.Statements.Basics
public import YMFlow.Defs.LocalTerms
public import Mathlib.Analysis.Normed.Group.InfiniteSum
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Calculus.ContDiff.Comp
public import Mathlib.GroupTheory.Perm.Sign
public import Mathlib.Topology.Algebra.Module.Multilinear.Topology
public import YMFlow.Lib.Gaussian.Gaussian06
import YMFlow.Lib.LatticeSym.LatticeSym01
public import YMFlow.Lib.Misc.Misc09
import YMFlow.Lib.OneStep.OneStep01
import YMFlow.Lib.OneStep.OneStep02
import YMFlow.Lib.Taylor.Taylor02
import YMFlow.Lib.Taylor.Taylor12
public import YMFlow.Lib.Torus.Torus06
import YMFlow.Lib.OneStep.OneStep10

/-!
# The forms `D^lW(1)` of local terms (l.flowseries, helper)

Adapted from M2 `GaugeDiff/Cover.lean` and `LaplaceRadius/WHess.lean` (read-only, not importable): the term
`(x, X)` of `coverForm a l` is the derivative form of `a_X` at the links translated by `-x` (`trm_eq`); hence
`coverForm` is translation invariant and symmetric, and in degree two it is the Hessian of the local terms.
The absolute convergence and the uniform bound at the rate `c/2` are M1 DerivNorm (1).
-/

@[expose] public section

noncomputable section

namespace YMFlow.M2.Proofs.FlowSeries

open YMFlow
open scoped ENNReal

variable {N : ℕ} {c : ℝ} {Cj : ℕ → ℝ}

theorem tl_sub (v : Pt ℤ) (e : Link ℤ) : Lib.Misc.tl v (e.1 - v, e.2) = e := by
  simp [Lib.Misc.tl]

theorem shiftL_apply (x : Pt ℤ) (X : Finset (Link ℤ)) (b : shiftLinks x X → Lie N) (e : X) :
    Lib.Gaussian.shiftL x X b e = b (Lib.Torus.shiftEquiv_Normal x X e) := rfl

theorem shiftL_single (x : Pt ℤ) (X : Finset (Link ℤ)) (e : Link ℤ) (he : e ∈ shiftLinks x X)
    (he' : (e.1 - x, e.2) ∈ X) (v : Lie N) :
    Lib.Gaussian.shiftL x X (Pi.single (⟨e, he⟩ : shiftLinks x X) v) = Pi.single (⟨(e.1 - x, e.2), he'⟩ : X) v := by
  funext f
  rw [shiftL_apply]
  by_cases hf : f = ⟨(e.1 - x, e.2), he'⟩
  · subst hf
    have : Lib.Torus.shiftEquiv_Normal x X ⟨(e.1 - x, e.2), he'⟩ = ⟨e, he⟩ := Subtype.ext (tl_sub x e)
    rw [this, Pi.single_eq_same, Pi.single_eq_same]
  · have h1 : Lib.Torus.shiftEquiv_Normal x X f ≠ ⟨e, he⟩ := by
      intro h
      apply hf
      apply Subtype.ext
      have h2 : Lib.Misc.tl x f.1 = e := congrArg Subtype.val h
      subst h2
      simp [Lib.Misc.tl]
    rw [Pi.single_eq_of_ne h1, Pi.single_eq_of_ne hf]

/-- The term `(x, X)` of `coverForm a l` at the links `es` is the derivative form of `a_X` at the links
`es - x`. -/
theorem trm_eq {a : Field ℤ (SU N) → ℝ} {X : Finset (Link ℤ)}
    (hdep : DependsOn a (X : Set (Link ℤ))) (x : Pt ℤ) {l : ℕ} (es : Fin l → Link ℤ) :
    derivForm (fun U => a (translate x U)) (shiftLinks x X) l es =
      derivForm a X l (fun i => ((es i).1 - x, (es i).2)) := by
  unfold derivForm
  by_cases h : ∀ i, es i ∈ shiftLinks x X
  · have h' : ∀ i, ((es i).1 - x, (es i).2) ∈ X := fun i => by
      have := h i
      rw [← tl_sub x (es i)] at this
      exact (Lib.Misc.mem_shiftLinks x X _).1 this
    rw [dif_pos h, dif_pos h']
    ext v
    simp only [ContinuousMultilinearMap.compContinuousLinearMap_apply, ContinuousLinearMap.single_apply]
    unfold derivX
    rw [Lib.Gaussian.chart_shift hdep x, Lib.Taylor.iteratedFDeriv_comp_equiv_right, map_zero]
    simp only [ContinuousMultilinearMap.compContinuousLinearMap_apply, ContinuousLinearEquiv.coe_coe]
    congr 1
    funext i
    exact shiftL_single x X (es i) (h i) (h' i) (v i)
  · have h' : ¬ ∀ i, ((es i).1 - x, (es i).2) ∈ X := fun hh => h fun i => by
      rw [← tl_sub x (es i)]
      exact (Lib.Misc.mem_shiftLinks x X _).2 (hh i)
    rw [dif_neg h, dif_neg h']

/-- `coverForm` as the sum of the derivative forms of the `a_X` at translated links. -/
theorem coverForm_eq_tsum (W : LocalTerms N c Cj) (l : ℕ) (hl : 1 ≤ l) (es : Fin l → Link ℤ) :
    coverForm W.a l hl es =
      ∑' t : Pt ℤ × Finset (Link ℤ), derivForm (W.a t.2) t.2 l (fun i => ((es i).1 - t.1, (es i).2)) :=
  tsum_congr fun t => trm_eq (W.dep t.2) t.1 es

/-- Translation invariance of `D^lW(1)`. -/
theorem coverForm_transInv (W : LocalTerms N c Cj) (l : ℕ) (hl : 1 ≤ l) :
    (coverForm W.a l hl).TransInv := by
  intro v es
  rw [coverForm_eq_tsum, coverForm_eq_tsum]
  let e : Pt ℤ × Finset (Link ℤ) ≃ Pt ℤ × Finset (Link ℤ) :=
    Equiv.prodCongr (Equiv.addRight v) (Equiv.refl _)
  rw [← e.tsum_eq]
  refine tsum_congr fun t => ?_
  obtain ⟨x, X⟩ := t
  show derivForm (W.a X) X l (fun i => ((es i).1 + v - (x + v), (es i).2)) = _
  simp only [add_sub_add_right_eq_sub]

/-! ## M1 DerivNorm for local terms -/

/-- The absolute convergence of `coverForm` (M1 DerivNorm (1) at the rate `c`). -/
theorem coverFormSummable (hD : DerivNorm.Stmt N) (W : LocalTerms N c Cj) (l : ℕ) (hl : 1 ≤ l)
    (es : Fin l → Link ℤ) : CoverFormSummable W.a l es := by
  obtain ⟨C, -, hC⟩ := hD.1 l hl c W.c_pos
  exact (hC W.a W.dep (Lib.OneStep.isCk_of_smooth W l)
    (ne_top_of_le_ne_top ENNReal.ofReal_ne_top (Lib.OneStep.weight_le_Output W l))).1 es

/-- `D^1W(1) = 0` (M1 DerivNorm (2)). -/
theorem coverForm_one (hD : DerivNorm.Stmt N) (W : LocalTerms N c Cj) :
    coverForm W.a 1 le_rfl = 0 :=
  (hD.2 W.a W.dep (Lib.OneStep.isCk_of_smooth W 1) W.gauge).1

theorem summable_trm (hD : DerivNorm.Stmt N) (W : LocalTerms N c Cj) (l : ℕ) (hl : 1 ≤ l)
    (es : Fin l → Link ℤ) :
    Summable fun t : Pt ℤ × Finset (Link ℤ) =>
      derivForm (fun U => W.a t.2 (translate t.1 U)) (shiftLinks t.1 t.2) l es :=
  Summable.of_norm (E := ContinuousMultilinearMap ℝ (fun _ : Fin l => Lie N) ℝ)
    (coverFormSummable hD W l hl es)

theorem coverForm_apply' (hD : DerivNorm.Stmt N) (W : LocalTerms N c Cj) (l : ℕ) (hl : 1 ≤ l)
    (es : Fin l → Link ℤ) (Z : Fin l → Lie N) :
    coverForm W.a l hl es Z = ∑' t : Pt ℤ × Finset (Link ℤ),
      derivForm (W.a t.2) t.2 l (fun i => ((es i).1 - t.1, (es i).2)) Z := by
  show (∑' t : Pt ℤ × Finset (Link ℤ),
      derivForm (fun U => W.a t.2 (translate t.1 U)) (shiftLinks t.1 t.2) l es) Z = _
  rw [Lib.LatticeSym.tsum_cml_apply (summable_trm hD W l hl es)]
  exact tsum_congr fun t => by rw [trm_eq (W.dep t.2) t.1 es]

/-! ## Symmetry -/

/-- Symmetry of `D^lW(1)`. -/
theorem coverForm_symm (hD : DerivNorm.Stmt N) (W : LocalTerms N c Cj) (l : ℕ) (hl : 1 ≤ l) :
    (coverForm W.a l hl).IsSymm := by
  intro σ es X
  rw [coverForm_apply' hD, coverForm_apply' hD]
  refine tsum_congr fun t => ?_
  exact Lib.Gaussian.derivForm_symm (W.smooth t.2 1) σ (fun i => ((es i).1 - t.1, (es i).2)) X

/-! ## Degree two: the Hessian -/

/-- The cover form of degree two is the Hessian of the local terms. -/
theorem coverForm_eq_hessian (hD : DerivNorm.Stmt N) (W : LocalTerms N c Cj) (e e' : Link ℤ)
    (X Y : Lie N) : coverForm W.a 2 one_le_two ![e, e'] ![X, Y] = W.hessian e e' X Y :=
  Lib.OneStep.coverForm_eq_hessian W e e' (coverFormSummable hD W 2 one_le_two ![e, e']) X Y

end YMFlow.M2.Proofs.FlowSeries
