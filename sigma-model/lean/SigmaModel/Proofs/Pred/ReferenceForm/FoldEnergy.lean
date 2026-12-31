module

public import SigmaModel.Proofs.Pred.ReferenceForm.PlaneEnergy
public import SigmaModel.Proofs.Pred.ReferenceForm.FoldDecay
public import SigmaModel.Proofs.Obs.Fold.TorusLaplacian

/-! The folded reference quadratic form, P2:L2384–2404. -/

public section

open scoped Matrix
open SigmaModel.Compact SigmaModel.Pred
open SigmaModel.ObsTorus

namespace SigmaModel.PredReference

/-- The folded Laplacian is the finite forward-difference energy. -/
theorem torusLaplace_energy {R : ℕ} [NeZero R] (f : Site R R → ℝ) :
    quadratic (planeFold R (convKer laplaceForm)) f = dirichlet f := by
  classical
  have h (e : Bond R) : (diffMatrix R *ᵥ f) e = f e.tip - f e.1 := by
    simp only [Matrix.mulVec, dotProduct, diffMatrix, sub_mul, Finset.sum_sub_distrib,
      ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [planeFold, ObsFold.fold_laplace]
  have he : quadratic ((diffMatrix R)ᵀ * diffMatrix R) f =
      f ⬝ᵥ (((diffMatrix R)ᵀ * diffMatrix R) *ᵥ f) := by
    simp only [quadratic, dotProduct, Matrix.mulVec, Finset.mul_sum, mul_assoc]
  rw [he, ← Matrix.mulVec_mulVec, Matrix.dotProduct_transpose_mulVec]
  simp only [dotProduct, pow_two, h, dirichlet]

/-- Absolute summability is preserved by translating a convolution row. -/
theorem conv_abs_row {κ : Lattice → ℝ} (hk : Summable (fun z => |κ z|))
    (x : Lattice) : Summable (fun y => |convKer κ x y|) := by
  simpa only [convKer, Function.comp_def, Equiv.subRight_apply] using
    (Equiv.subRight x).summable_iff.mpr hk

private theorem fold_sub_scale {R : ℕ} [NeZero R] {κ ψ : Lattice → ℝ}
    (hk : Summable (fun z => |κ z|)) (hp : Summable (fun z => |ψ z|)) (a : ℝ)
    (x y : Site R R) :
    planeFold R (convKer (fun z => κ z - a * ψ z)) x y =
      planeFold R (convKer κ) x y - a * planeFold R (convKer ψ) x y := by
  let T := Periods.square R R
  have h₁ := (conv_abs_row hk (T.lift x)).of_abs.subtype (fun z => T.proj z = y)
  have h₂ := (conv_abs_row hp (T.lift x)).of_abs.subtype (fun z => T.proj z = y)
  change (∑' z : {z : Lattice // T.proj z = y},
      (convKer κ (T.lift x) z.val - a * convKer ψ (T.lift x) z.val)) =
    (∑' z : {z : Lattice // T.proj z = y}, convKer κ (T.lift x) z.val) -
      a * (∑' z : {z : Lattice // T.proj z = y}, convKer ψ (T.lift x) z.val)
  exact (h₁.tsum_sub (h₂.mul_left a)).trans (by
    rw [tsum_mul_left]
    simp only [Function.comp_apply])

/-- Ordering of absolutely summable plane convolutions on finite-support fields
passes to the square quotient. -/
theorem fold_compare {R : ℕ} [NeZero R] {κ ψ : Lattice → ℝ} {a : ℝ}
    (hk : Summable (fun z => |κ z|)) (hp : Summable (fun z => |ψ z|))
    (horder : ∀ f : Lattice → ℝ, (Function.support f).Finite →
      a * planeQuadratic (convKer ψ) f ≤ planeQuadratic (convKer κ) f)
    (f : Site R R → ℝ) :
    a * quadratic (planeFold R (convKer ψ)) f ≤ quadratic (planeFold R (convKer κ)) f := by
  classical
  let P := squareQuotient R
  let δ := fun z => κ z - a * ψ z
  have hδ : Summable (fun z => |δ z|) := by
    refine (hk.add (hp.mul_left |a|)).of_nonneg_of_le (fun _ => abs_nonneg _) fun z => ?_
    simpa only [δ, abs_mul] using abs_sub (κ z) (a * ψ z)
  have hi : P.Invariant P (convKer δ) := by
    intro v x y
    change δ ((squarePeriodMap R v + y) - (squarePeriodMap R v + x)) = δ (y - x)
    rw [add_sub_add_left_eq_sub]
  have ha (x : Lattice) : Summable (fun y => ‖convKer δ x y‖) := by
    simpa only [Real.norm_eq_abs] using conv_abs_row hδ x
  have hpos (s : Finset Lattice) (g : Lattice → ℝ) :
      0 ≤ ∑ x ∈ s, ∑ y ∈ s, g x * convKer δ x y * g y := by
    let u x := if x ∈ s then g x else 0
    have hu (x : Lattice) (hx : x ∉ s) : u x = 0 := by simp [u, hx]
    have hfin : (Function.support u).Finite :=
      s.finite_toSet.subset fun x hx => by
        by_contra h
        exact hx (hu x h)
    have hQ (k : Lattice → ℝ) : planeQuadratic (convKer k) u =
        ∑ x ∈ s, ∑ y ∈ s, g x * k (y-x) * g y := by
      rw [planeQuadratic_eq_sum _ _ s hu]
      simp only [u, Subtype.property, ite_true, convKer]
      rw [Finset.sum_coe_sort s (fun x => ∑ y : s, g x * k (y.val-x) * g y)]
      apply Finset.sum_congr rfl
      intro x _
      exact Finset.sum_coe_sort s (fun y => g x * k (y-x) * g y)
    have H := horder u hfin
    rw [hQ ψ, hQ κ] at H
    simp only [convKer, δ, mul_sub, sub_mul, Finset.sum_sub_distrib]
    have h (x y : Lattice) : g x * (a * ψ (y - x)) * g y =
        a * (g x * ψ (y - x) * g y) := by ring
    simp_rw [h, ← Finset.mul_sum]
    exact sub_nonneg.mpr H
  have H := ObsValid.fold_quad_nonneg P (convKer δ) hi ha hpos f
  change 0 ≤ quadratic (planeFold R (convKer δ)) f at H
  simp only [quadratic, δ, fold_sub_scale hk hp, mul_sub, sub_mul, Finset.sum_sub_distrib] at H
  have he (x y : Site R R) : f x * (a * planeFold R (convKer ψ) x y) * f y =
      a * (f x * planeFold R (convKer ψ) x y * f y) := by ring
  simp_rw [he, ← Finset.mul_sum] at H
  unfold quadratic
  linarith

/-- A convolution with positive exponential decay has absolutely summable coefficients. -/
theorem abs_summable_of_decay {rate B : ℝ} (hr : 0 < rate) (hB : 0 ≤ B)
    {κ : Lattice → ℝ} (hκ : ∀ z, |κ z| ≤ B * Real.exp (-rate * stepNorm z)) :
    Summable (fun z => |κ z|) := by
  refine ((DriftMapRegularity.summable_exp_lattice hr).mul_left B).of_nonneg_of_le
    (fun _ => abs_nonneg _) fun z => (hκ z).trans ?_
  exact mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left (ObsLoads.euclNorm_le_stepNorm z)
      (neg_nonpos.mpr hr.le))) hB

/-- Absolute coefficient summability from the plane-form data. -/
theorem planeForm_abs {c B rate : ℝ} (hr : 0 < rate) (hB : 0 ≤ B)
    {κ : Lattice → ℝ} (hκ : PlaneForm c B rate (convKer κ)) :
    Summable (fun z => |κ z|) :=
  abs_summable_of_decay hr hB fun z => by simpa [convKer, stepNorm] using hκ.2.2.1 0 z

end SigmaModel.PredReference
