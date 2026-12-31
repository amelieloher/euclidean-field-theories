module

public import SigmaModel.Proofs.Pin.RotationSource.Kernel

/-! Weighted estimates for the joins of two source trees in L4495–L4502. -/

public section

namespace SigmaModel.PinRotationSource

open MvPolynomial LiftSource

noncomputable section

variable {n L : ℕ} [NeZero L] (D : LiftStepData n L)

theorem affine_shift (A : AffineModel (Arg D)) {r : ℝ} (hr : 0 ≤ r)
    (x y : Fine D ⊕ Coarse D) :
    A.budget (weight D r y) ≤
      Real.exp (r * stepDist D x y) * A.budget (weight D r x) := by
  have h := shift_polyNorm (stepDist D) (sourceDist_triangle _ _ _) (argSite D)
    r hr x y (sourceDist_nonneg _ _ _ _ _) A.linear 1 A.degree
  rw [pow_one] at h
  change |A.constTerm| + liftPolyNorm (weight D r y) A.linear ≤ _
  rw [AffineModel.budget, mul_add]
  exact add_le_add (le_mul_of_one_le_left (abs_nonneg _)
    (Real.one_le_exp (mul_nonneg hr (sourceDist_nonneg _ _ _ _ _)))) h

/-- Two affine factors that meet at one site have a budget on the tree joining
the site and their two anchors. -/
theorem join_product (A B : AffineModel (Arg D)) (x y z : Fine D ⊕ Coarse D)
    {a r C E : ℝ} (hr : 0 ≤ r) (ha : 3*r ≤ a) (hC : 0 ≤ C) (hE : 0 ≤ E)
    (hA : A.budget (weight D a y) ≤ C * Real.exp (-a * stepDist D x y))
    (hB : B.budget (weight D a z) ≤ E * Real.exp (-a * stepDist D x z)) :
    (A.mul B).budget (weight D r z) ≤
      C * E * Real.exp (-r * (stepDist D x z + stepDist D y z)) := by
  have hra : r ≤ a := by linarith
  have hw (s : Fine D ⊕ Coarse D) (i : Arg D) : 0 ≤ weight D r s i :=
    zero_le_one.trans (weight_one D hr _ _)
  have hA' := (affine_shift D A hr y z).trans (mul_le_mul_of_nonneg_left
    ((A.budget_mono (hw y) (weight_mono D hra _)).trans hA) (Real.exp_nonneg _))
  have hB' := (B.budget_mono (hw z) (weight_mono D hra _)).trans hB
  refine ((A.mul_budget B (hw z)).trans
    (mul_le_mul hA' hB' (B.nonneg (hw z)) (by positivity))).trans ?_
  have ht := sourceDist_triangle (liftAux L D.strength) D.grid 0 y x z
  rw [sourceDist_symm _ _ _ y x] at ht
  have hxy := sourceDist_nonneg (liftAux L D.strength) D.grid 0 x y
  have hxz := sourceDist_nonneg (liftAux L D.strength) D.grid 0 x z
  have he : r * stepDist D y z - a * stepDist D x y - a * stepDist D x z ≤
      -r * (stepDist D x z + stepDist D y z) := by
    nlinarith only [mul_le_mul_of_nonneg_left ht hr,
      mul_le_mul_of_nonneg_right ha hxy, mul_le_mul_of_nonneg_right ha hxz,
      mul_nonneg hr hxy]
  calc
    _ = C*E*Real.exp (r * stepDist D y z - a * stepDist D x y - a * stepDist D x z) := by
      rw [sub_eq_add_neg, sub_eq_add_neg, Real.exp_add, Real.exp_add]
      ring_nf
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr he) (mul_nonneg hC hE)

/-- A direction with exponential decay from its own anchor can be measured from
a second anchor at a smaller rate, retaining the joining decay. -/
theorem direction_weight (A : AffineModel (Arg D)) (i : Arg D)
    (y z : Fine D ⊕ Coarse D) {a r C : ℝ} (hr : 0 ≤ r) (ha : 2*r ≤ a) (hC : 0 ≤ C)
    (hA : A.budget (weight D a y) ≤ C * Real.exp (-a * stepDist D (argSite D i) y)) :
    A.budget (weight D r z) ≤
      (C * Real.exp (-r * stepDist D y z)) * weight D (2*r) z i := by
  have hra : r ≤ a := by linarith
  have hw j : 0 ≤ weight D r y j := zero_le_one.trans (weight_one D hr _ _)
  have hA' := (affine_shift D A hr y z).trans (mul_le_mul_of_nonneg_left
    ((A.budget_mono hw (weight_mono D hra _)).trans hA) (Real.exp_nonneg _))
  refine hA'.trans ?_
  have ht := sourceDist_triangle (liftAux L D.strength) D.grid 0 y (argSite D i) z
  rw [sourceDist_symm _ _ _ y (argSite D i)] at ht
  have hi := sourceDist_nonneg (liftAux L D.strength) D.grid 0 (argSite D i) y
  have he : r * stepDist D y z - a * stepDist D (argSite D i) y ≤
      -r * stepDist D y z + (2*r) * stepDist D (argSite D i) z := by
    nlinarith only [mul_le_mul_of_nonneg_left ht hr, mul_le_mul_of_nonneg_right ha hi]
  change _ ≤ C * Real.exp (-r * stepDist D y z) *
    Real.exp ((2*r) * stepDist D (argSite D i) z)
  calc
    _ = C * Real.exp (r * stepDist D y z - a * stepDist D (argSite D i) y) := by
      rw [sub_eq_add_neg, Real.exp_add]
      ring_nf
    _ ≤ C * Real.exp (-r * stepDist D y z + (2*r)*stepDist D (argSite D i) z) :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr he) hC
    _ = _ := by rw [Real.exp_add]; ring

end

end SigmaModel.PinRotationSource
