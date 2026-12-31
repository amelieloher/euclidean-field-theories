module

public import SigmaModel.Defs.Spin.Auxiliary
public import SigmaModel.Proofs.Obs.Fold.NormalEquations
public import SigmaModel.Proofs.Obs.Fold.SquareAverage
public import SigmaModel.Proofs.Obs.Fold.Periodisation
public import SigmaModel.Proofs.Obs.TorusStep.TorusStep
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Folded precision for SpinActionExpansion

L3297–L3301 and L3324 use the actual precision of the auxiliary Gaussian.
The kinetic part is the full, periodized form.
-/

public section

open scoped Matrix

namespace SigmaModel.SpinActionExpansion

noncomputable section

open ObsFold

private theorem kernel_left_inverse_unique {G : Type} [Fintype G] [DecidableEq G]
    {P H H' : G → G → ℝ} (h : kerMul P H = kerOne) (h' : kerMul P H' = kerOne) :
    H = H' := by
  have toMat (U : G → G → ℝ) (hu : kerMul P U = kerOne) :
      Matrix.of P * Matrix.of U = 1 := by
    ext x y
    by_cases hxy : x = y <;>
      simpa [Matrix.mul_apply, Matrix.one_apply, kerMul, kerOne, tsum_fintype, hxy] using
        congrFun (congrFun hu x) y
  have hmat := toMat H h
  have hmat' := toMat H' h'
  have hh : Matrix.of H = Matrix.of H' :=
    (Matrix.inv_eq_right_inv hmat).symm.trans (Matrix.inv_eq_right_inv hmat')
  exact Matrix.of.injective hh

private def gridLinear (g : StepGrid) : Lattice →+ Lattice where
  toFun x := g.mat *ᵥ x
  map_zero' := Matrix.mulVec_zero _
  map_add' := Matrix.mulVec_add _

private theorem folded_left_normal {G H : Type} [AddCommGroup G] [AddCommGroup H]
    (T : Periods G) (U : Periods H) {g : StepGrid} {A : ℕ → ℝ} {F : FormClass}
    {κ : Lattice → ℝ} {P : Lattice → Lattice → ℝ}
    (hg : g.IsRegular A) (hκ : IsForm F κ) (hP : g.IsCovariance κ P)
    (hTU : T.IsCoarse g U) :
    let Q := foldKernel U.lift T.proj g.avg
    kerMul (foldKernel T.lift T.proj P)
      (fun x y => foldKernel T.lift T.proj (convKer κ) x y + kerMul (kerT Q) Q x y) = kerOne := by
  let u : U.proj.ker →+ Lattice := U.proj.ker.subtype
  let t := (gridLinear g).comp u
  have hU (x : Lattice) : U.proj x = 0 ↔ x ∈ Set.range u :=
    ⟨fun hx => ⟨⟨x, hx⟩, rfl⟩, by rintro ⟨z, rfl⟩; exact z.property⟩
  have hT (x : Lattice) : T.proj x = 0 ↔ x ∈ Set.range t := by
    refine (hTU x).trans ⟨?_, ?_⟩
    · rintro ⟨v, hv, rfl⟩
      exact ⟨⟨v, hv⟩, rfl⟩
    · rintro ⟨v, rfl⟩
      exact ⟨v.val, v.property, rfl⟩
  have hQinv (a : U.proj.ker) (y x : Lattice) :
      g.avg (u a + y) (t a + x) = g.avg y x := by
    change g.avg (a.val + y) (g.mat *ᵥ a.val + x) = g.avg y x
    rw [add_comm a.val, add_comm (g.mat *ᵥ a.val), avg_translate]
  have hHinv (a : U.proj.ker) (x y : Lattice) :
      g.precision κ (t a + x) (t a + y) = g.precision κ x y := by
    have hi (z : Lattice) : g.index (t a + z) = g.index z + u a := by
      rw [add_comm]
      exact hg.lawful.index_add z a.val
    simp only [StepGrid.precision, convKer, add_sub_add_left_eq_sub, hi, add_left_inj]
    rw [add_comm (g.index x) (u a), hQinv, hQinv]
  have hQ := avg_abs hg
  have h := fold_mul T T T t t hT hT (cov_abs hP) (precision_abs hg hκ) hHinv
  rw [hP.left, fold_one, precision_eq hg.lawful,
    fold_add T T (conv_abs hκ) (hQ.transpose.mul hQ).2,
    fold_mul T U T u t hU hT hQ.transpose hQ hQinv, fold_avg_transpose hg.lawful T U hTU] at h
  exact h.symm

/-- The folded gram operator is the sum of the full kinetic kernel and the
square of the folded average. -/
theorem regular_folded_gram {G H : Type} [AddCommGroup G] [AddCommGroup H]
    [Fintype G] [DecidableEq G]
    (T : Periods G) (U : Periods H) {g : StepGrid} {A : ℕ → ℝ} {F : FormClass}
    {κ : Lattice → ℝ} {P : Lattice → Lattice → ℝ} {O : StepOps Lattice Lattice}
    {c₀ c B : ℝ} {ε ε' : EdgeCoef}
    (hc : 0 < c) (hO : O.IsRegularStep g A F c₀ c B κ P ε ε')
    (hTU : T.IsCoarse g U) :
    let V := O.fold T U
    V.gram T.step c₀ =
      fun x y => foldKernel T.lift T.proj (convKer κ) x y + kerMul (kerT V.avg) V.avg x y := by
  obtain ⟨a, K, ha, hK⟩ := hO.cov.decay
  have hV := (TorusStep.proof O g c₀ c B a K G H T U hc ha hO.grid.lawful
    hO.step.2.2.1 hO.exact hO.bounded hO.covariant
    ⟨P, ε, ε', hO.step, hK, fun x y Z => cov_translate hO.grid hO.form hO.cov Z x y⟩ hTU).1
  apply kernel_left_inverse_unique hV.cov_left
  simpa only [StepOps.fold, hO.step.1, hO.step.2.2.1] using
    folded_left_normal T U hO.grid hO.form hO.cov hTU

end

end SigmaModel.SpinActionExpansion
