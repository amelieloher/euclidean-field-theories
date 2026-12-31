module

public import SigmaModel.Defs.Obs.Free
import Mathlib.Analysis.Normed.Group.InfiniteSum

/-!
Folding kernels preserves absolute row bounds and row mass (L782), and preserves
block covariance on compatible periods (L4164). Use these row-only estimates when
the target may be infinite or a two-sided bound is unavailable; for two-sided
weighted bounds use `ObsTorus.PeriodQuotient.fold_bound` and
`LiftChartBounds.fold_conv_bound`, and for a finite convolution action use
`LiftFlatProof.foldConv_row`.
-/

public section

namespace SigmaModel.Tools

open scoped Matrix

/-- Folding a row with lesser weights on the quotient preserves its weighted mass bound. -/
theorem fold_weighted_row_bound
    {X Y X' Y' : Type*} {a r : ℝ}
    (lift : X' → X) (proj : Y → Y') (K : X → Y → ℝ)
    (d : X → Y → ℝ) (d' : X' → Y' → ℝ) (x : X')
    (hd : ∀ y, a * d' x (proj y) ≤ a * d (lift x) y)
    (hr : Summable (fun y => Real.exp (a * d (lift x) y) * ‖K (lift x) y‖) ∧
      (∑' y, Real.exp (a * d (lift x) y) * ‖K (lift x) y‖) ≤ r) :
    Summable (fun y => Real.exp (a * d' x y) * ‖foldKernel lift proj K x y‖) ∧
      (∑' y, Real.exp (a * d' x y) * ‖foldKernel lift proj K x y‖) ≤ r := by
  let b (y : Y) := Real.exp (a * d (lift x) y) * ‖K (lift x) y‖
  let f (y : Y') := Real.exp (a * d' x y) * ‖foldKernel lift proj K x y‖
  have hb (y : Y') : f y ≤ ∑' z : {z : Y // proj z = y}, b z := by
    let w := Real.exp (a * d' x y)
    have hw : 0 < w := Real.exp_pos _
    have hs := hr.1.subtype (fun z => proj z = y)
    have hle (z : {z : Y // proj z = y}) : w * ‖K (lift x) z‖ ≤ b z := by
      apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
      exact Real.exp_le_exp.mpr (by simpa only [w, z.property] using hd z)
    have hn : Summable (fun z : {z : Y // proj z = y} => ‖K (lift x) z‖) :=
      (hs.mul_left w⁻¹).of_nonneg_of_le (fun _ => norm_nonneg _) fun z => by
        rw [← div_eq_inv_mul, le_div_iff₀' hw]
        exact hle z
    calc
      f y ≤ w * ∑' z : {z : Y // proj z = y}, ‖K (lift x) z‖ :=
        mul_le_mul_of_nonneg_left (norm_tsum_le_tsum_norm hn) hw.le
      _ = ∑' z : {z : Y // proj z = y}, w * ‖K (lift x) z‖ := tsum_mul_left.symm
      _ ≤ _ := (hn.mul_left w).tsum_le_tsum hle hs
  let e := Equiv.sigmaFiberEquiv proj
  have he := e.summable_iff.mpr hr.1
  have hf := he.sigma.of_nonneg_of_le (fun y => show 0 ≤ f y by positivity) hb
  exact ⟨hf, (hf.tsum_le_tsum hb he.sigma).trans
    ((he.tsum_sigma.symm.trans (e.tsum_eq b)).le.trans hr.2)⟩

/-- Folding preserves an unweighted absolute row bound, also on an infinite quotient. -/
theorem fold_abs_row_bound
    {X Y X' Y' : Type*} {r : ℝ}
    (lift : X' → X) (proj : Y → Y') (K : X → Y → ℝ) (x : X')
    (hr : Summable (fun y => ‖K (lift x) y‖) ∧ (∑' y, ‖K (lift x) y‖) ≤ r) :
    Summable (fun y => ‖foldKernel lift proj K x y‖) ∧
      (∑' y, ‖foldKernel lift proj K x y‖) ≤ r := by
  simpa only [zero_mul, Real.exp_zero, one_mul] using
    fold_weighted_row_bound (a := 0) lift proj K (fun _ _ => 0) (fun _ _ => 0) x
      (fun _ => le_rfl) (by simpa only [zero_mul, Real.exp_zero, one_mul] using hr)

/-- Folding preserves the sum of an absolutely summable row. -/
theorem fold_row_hasSum {X Y X' Y' : Type*}
    (lift : X' → X) (proj : Y → Y') (K : X → Y → ℝ) (x : X')
    (hs : Summable (fun y => ‖K (lift x) y‖)) :
    HasSum (fun y => foldKernel lift proj K x y) (∑' y, K (lift x) y) :=
  hs.of_norm.hasSum.tsum_fiberwise proj

/-- A folded scalar convolution has row sum equal to the plane mass. -/
theorem fold_conv_row_hasSum {G : Type} [AddCommGroup G] (T : Periods G)
    {κ : Lattice → ℝ} (hκ : Summable fun z => |κ z|) (x : G) :
    HasSum (fun y => foldKernel T.lift T.proj (convKer κ) x y) (∑' z, κ z) := by
  let e := Equiv.subRight (T.lift x)
  have hs : Summable (fun z => ‖convKer κ (T.lift x) z‖) := by
    simpa only [convKer, Real.norm_eq_abs, Function.comp_def, e, Equiv.subRight_apply] using
      e.summable_iff.mpr hκ
  have h := fold_row_hasSum T.lift T.proj (convKer κ) x hs
  change HasSum _ (∑' z, κ (e z)) at h
  rwa [e.tsum_eq κ] at h

/-- A covariant plane kernel folds to a covariant kernel for compatible periods. -/
theorem foldKernel_covariant
    {G G' : Type} [AddCommGroup G] [AddCommGroup G']
    {g : StepGrid} {T : Periods G} {T' : Periods G'} (hT : T.IsCoarse g T')
    (K : Lattice → Lattice → ℝ)
    (hcov : ∀ x Y z, K (x + g.mat *ᵥ z) (Y + z) = K x Y)
    (x : G) (Y : G') (z : Lattice) :
    foldKernel T.lift T'.proj K (x + T.proj (g.mat *ᵥ z)) (Y + T'.proj z) =
      foldKernel T.lift T'.proj K x Y := by
  let x' := x + T.proj (g.mat *ᵥ z)
  have hp : T.proj (T.lift x' - (T.lift x + g.mat *ᵥ z)) = 0 := by
    simp [x', T.proj_lift]
  obtain ⟨w, hw, he⟩ := (hT _).mp hp
  have hx : T.lift x' = T.lift x + g.mat *ᵥ (z + w) := by
    rw [Matrix.mulVec_add, ← he]
    abel
  let e : {v : Lattice // T'.proj v = Y} ≃
      {v : Lattice // T'.proj v = Y + T'.proj z} :=
    { toFun := fun v => ⟨v.val + (z + w), by simp [v.property, hw]⟩
      invFun := fun v => ⟨v.val - (z + w), by simp [v.property, hw]⟩
      left_inv := fun v => Subtype.ext (add_sub_cancel_right _ _)
      right_inv := fun v => Subtype.ext (sub_add_cancel _ _) }
  change (∑' v : {v : Lattice // T'.proj v = Y + T'.proj z}, K (T.lift x') v) = _
  rw [← e.tsum_eq]
  refine tsum_congr fun v => ?_
  change K (T.lift x') (v.val + (z + w)) = K (T.lift x) v.val
  rw [hx, hcov]

end SigmaModel.Tools
