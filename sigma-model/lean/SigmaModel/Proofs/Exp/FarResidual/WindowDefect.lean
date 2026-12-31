module

public import SigmaModel.Defs.Exp.Step
import SigmaModel.Proofs.Obs.Fold.KernelAlgebra

/-!
# Restricted window defect for FarResidual (L1378–L1393)

On columns whose complete row stencils are selected, the finite Gram entries equal
the full truncated precision. Hence the window defect controls the linear inverse error.
-/

public section

namespace SigmaModel.FarResidual

open scoped Matrix

variable {𝕜 : Type} [RCLike 𝕜] {G G' : Type} [AddCommGroup G] [AddCommGroup G']
    {n : ℕ} (X : StepOn 𝕜 n G G') (s : StepState n G G')

private theorem full_gram (y z : G)
    (h : ∀ r ∉ X.rows s.B s.m, X.rowK r y = 0) :
    X.prec y z = ∑ r ∈ X.rows s.B s.m, X.rowK r y * X.rowK r z := by
  classical
  let f (r : RowOf G ⊕ G') := X.rowK r y * X.rowK r z
  have hz (r : RowOf G ⊕ G') (hr : r ∉ X.rows s.B s.m) : f r = 0 := by
    simp [f, h r hr]
  have hs : Summable f := summable_of_ne_finset_zero hz
  have he : ∑' r, f r = ∑ r ∈ X.rows s.B s.m, f r := tsum_eq_sum hz
  change X.prec y z = ∑ r ∈ X.rows s.B s.m, f r
  rw [← he, (hs.comp_injective Sum.inl_injective).tsum_sum
    (hs.comp_injective Sum.inr_injective)]
  unfold StepOn.prec StepOps.gram kerMul kerT
  congr 1
  apply tsum_congr
  intro r
  simp [f, StepOn.rowK]

theorem selected_gram_entry (y z : X.free s.B s.m)
    (h : ∀ r ∉ X.rows s.B s.m, X.rowK r y = 0) :
    ((X.matD s.B s.m)ᵀ * X.matD s.B s.m) y z = X.prec y z := by
  classical
  rw [Matrix.mul_apply, full_gram X s y z h]
  exact Finset.sum_attach (X.rows s.B s.m) (fun r => X.rowK r y * X.rowK r z)

theorem covariance_symm (x y : G) : X.covK s.B s.m x y = X.covK s.B s.m y x := by
  unfold StepOn.covK windowCov
  ring

open Classical in
theorem restricted_defect (x z : X.free s.B s.m)
    (h : ∀ y : X.free s.B s.m, X.covK s.B s.m x y ≠ 0 →
      ∀ r ∉ X.rows s.B s.m, X.rowK r y = 0) :
    (X.matC s.B s.m * ((X.matD s.B s.m)ᵀ * X.matD s.B s.m) -
      (1 : Matrix (X.free s.B s.m) (X.free s.B s.m) ℝ)) x z =
      windowDefect X.prec X.T.dist (X.free s.B s.m) X.range 0 z x := by
  classical
  rw [Matrix.sub_apply, Matrix.mul_apply]
  simp only [windowDefect, z.property, x.property, and_self, ite_true, ite_self, add_zero]
  rw [Finset.sum_subtype (X.free s.B s.m) (fun _ => Iff.rfl)]
  congr 1
  · apply Finset.sum_congr rfl
    intro y _
    change X.covK s.B s.m x y * _ = X.prec z y * X.covK s.B s.m y x
    rw [covariance_symm X s y x]
    by_cases hy : X.covK s.B s.m x y = 0
    · simp [hy]
    · rw [selected_gram_entry X s y z (h y hy)]
      have hs : X.prec y z = X.prec z y := by
        unfold StepOn.prec StepOps.gram kerMul kerT
        congr 1 <;> apply tsum_congr <;> intro r <;> ring
      rw [hs, mul_comm]
  · rw [Matrix.one_apply]
    split_ifs <;> simp_all [eq_comm]

end SigmaModel.FarResidual
