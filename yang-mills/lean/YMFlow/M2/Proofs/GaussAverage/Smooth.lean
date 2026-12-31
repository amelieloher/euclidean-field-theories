module

public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import YMFlow.M2.Statements.Contraction
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import YMFlow.Lib.Taylor.Taylor13

/-!
# l.gaussaverage, helper: the terms are `C³` functions of finitely many coordinates

Copied (not imported) from M2 `Proofs/Localisation/Smooth.lean` and `Meas.lean` (`gX`, `contDiff_gX`,
`sliceL`), generalised: a function `r(A) = g(exp(β^{-1/2} A))` with `g` depending on the links of a finite
set `X` and `C³` there is `gX g X (π A)`, `π A = (β^{-1/2} A_l)_{l ∈ X}`, so its coordinate derivatives are
iterated derivatives of a `C³` function at `π A`, continuous and measurable functions of the field.
-/

public section

noncomputable section

open scoped Matrix.Norms.Frobenius Topology
open Filter

namespace YMFlow.M2.Proofs.GaussAverage

open YMFlow

variable {N : ℕ}

/-! ## A function of finitely many links as a function of their coordinates -/

/-- `π A = (β^{-1/2} A_l)_{l ∈ X}`. -/
@[expose] def projX (β : ℝ) (X : Finset (Link ℤ)) (A : Field ℤ (Lie N)) : X → Lie N :=
  fun l => β ^ (-(1 : ℝ) / 2) • A l.1

theorem projX_slice {j : ℕ} (β : ℝ) (X : Finset (Link ℤ)) (A : Field ℤ (Lie N))
    (V : Fin j → Field ℤ (Lie N)) (s : Fin j → ℝ) :
    projX β X (A + ∑ i, s i • V i) = projX β X A + ∑ i, s i • projX β X (V i) := by
  funext l
  simp only [projX, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_add, Finset.smul_sum]
  congr 1
  exact Finset.sum_congr rfl fun i _ => smul_comm _ _ _

theorem eq_gX {g : Field ℤ (SU N) → ℝ} {X : Finset (Link ℤ)} (hX : DependsOn g (X : Set (Link ℤ)))
    (β : ℝ) (A : Field ℤ (Lie N)) :
    g (expField (β ^ (-(1 : ℝ) / 2) • A)) = Lib.Taylor.gX g X (projX β X A) := by
  unfold Lib.Taylor.gX
  apply hX
  intro l hl
  have hl' : l ∈ X := hl
  simp [expField, extendZero, hl', projX]

theorem measurable_projX (β : ℝ) (X : Finset (Link ℤ)) : Measurable (projX (N := N) β X) :=
  measurable_pi_lambda _ fun l => by
    have h : Measurable fun A : Field ℤ (Lie N) => β ^ (-(1 : ℝ) / 2) • A l.1 :=
      (continuous_const_smul _).measurable.comp (measurable_pi_apply _)
    exact h

variable {r : Field ℤ (Lie N) → ℝ} {g : Field ℤ (SU N) → ℝ} {X : Finset (Link ℤ)} {β : ℝ}

/-- The coordinate derivatives of `r` are the iterated derivatives of `gX` at `π A`. -/
theorem dirDeriv_eq_gX (hg : IsCk 3 g X) (hr : ∀ A, r A = Lib.Taylor.gX g X (projX β X A)) {j : ℕ} (hj : j ≤ 3)
    (A : Field ℤ (Lie N)) (es : Fin j → Link ℤ) (Xs : Fin j → Lie N) :
    dirDeriv r A es Xs = iteratedFDeriv ℝ j (Lib.Taylor.gX g X) (projX β X A)
      (fun i => projX β X (atLink (es i) (Xs i))) := by
  unfold dirDeriv
  set w : Fin j → (X → Lie N) := fun i => projX β X (atLink (es i) (Xs i))
  have hfun : (fun s : Fin j → ℝ => r (A + ∑ i, s i • atLink (es i) (Xs i))) =
      (fun y => Lib.Taylor.gX g X (projX β X A + y)) ∘ Lib.Taylor.sliceL w := by
    funext s
    simp only [Function.comp, hr, projX_slice, Lib.Taylor.sliceL_apply, w]
  have hg' : ContDiff ℝ 3 (fun y => Lib.Taylor.gX g X (projX β X A + y)) :=
    (Lib.Taylor.contDiff_gX hg).comp (contDiff_const.add contDiff_id)
  rw [hfun, (Lib.Taylor.sliceL w).iteratedFDeriv_comp_right hg' 0 (by exact_mod_cast hj),
    iteratedFDeriv_comp_add_left, map_zero, add_zero,
    ContinuousMultilinearMap.compContinuousLinearMap_apply]
  simp only [Lib.Taylor.sliceL_single, w]

/-- The coordinate derivatives of `r` are measurable functions of the field. -/
theorem measurable_dirDeriv_gX (hg : IsCk 3 g X) (hr : ∀ A, r A = Lib.Taylor.gX g X (projX β X A)) {j : ℕ}
    (hj : j ≤ 3) (es : Fin j → Link ℤ) (Xs : Fin j → Lie N) :
    Measurable fun B => dirDeriv r B es Xs := by
  simp_rw [dirDeriv_eq_gX hg hr hj _ es Xs]
  have hc : Continuous fun y => iteratedFDeriv ℝ j (Lib.Taylor.gX g X) y
      (fun i => projX β X (atLink (es i) (Xs i))) :=
    (continuous_eval_const _).comp
      ((Lib.Taylor.contDiff_gX hg).continuous_iteratedFDeriv (by exact_mod_cast hj))
  exact hc.measurable.comp (measurable_projX β X)

end YMFlow.M2.Proofs.GaussAverage
