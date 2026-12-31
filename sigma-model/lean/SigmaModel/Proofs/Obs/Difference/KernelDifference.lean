module

public import SigmaModel.Proofs.Obs.Fold.KernelAlgebra
public import SigmaModel.Proofs.Obs.TorusStep.Distance

/-! Absolute kernel resolvent differences and convolution bounds for L6789–L6791. -/

public section

namespace SigmaModel.ObsDifference

open ObsFold ObsTorus

/-- Resolvent identity for absolutely bounded kernels with two compatible inverse equations. -/
theorem resolvent_difference {X : Type} {A A' C C' D : X → X → ℝ}
    (hA : AbsBound A) (hA' : AbsBound A') (hC : AbsBound C) (hC' : AbsBound C')
    (hD : AbsBound D) (hl : kerMul C A = kerOne) (hr : kerMul A' C' = kerOne)
    (he : A = fun x y => A' x y + D x y) :
    (fun x y => C x y - C' x y) = fun x y => -kerMul (kerMul C D) C' x y := by
  have h₁ := kerMul_assoc hC hA hC'
  rw [hl, kerMul_one_left] at h₁
  have h₂ : kerMul A C' = fun x y => kerMul A' C' x y + kerMul D C' x y := by
    rw [he, kerMul_add_left hA' hD hC']
  rw [h₂, kerMul_add_right hC (hA'.mul hC').2 (hD.mul hC').2,
    hr, kerMul_one_right, ← kerMul_assoc hC hD hC'] at h₁
  funext x y
  have h := congrFun (congrFun h₁ x) y
  linarith

/-- Finite exponential coefficient bounds give both row and column bounds of a convolution. -/
theorem convolution_bound {κ : Lattice → ℝ} {a B : ℝ}
    (h : ∀ S : Finset Lattice, ∑ z ∈ S, Real.exp (a * euclNorm z) * |κ z| ≤ B) :
    KernelLe (fun x y => euclNorm (x - y)) a (convKer κ) B B := by
  let f (z : Lattice) := Real.exp (a * euclNorm z) * |κ z|
  have hn (z : Lattice) : 0 ≤ f z := by dsimp [f]; positivity
  have hs := summable_of_sum_le hn h
  have hb := Real.tsum_le_of_sum_le hn h
  have he (x y : Lattice) : euclNorm (x - y) = euclNorm (y - x) := by
    rw [← euclNorm_neg (x - y), neg_sub]
  constructor
  · intro x
    let e := Equiv.subRight x
    simpa only [convKer, Real.norm_eq_abs, Function.comp_def, e, Equiv.subRight_apply, f, he x]
      using And.intro (e.summable_iff.mpr hs) ((e.tsum_eq f).le.trans hb)
  · intro y
    let e := (Equiv.neg Lattice).trans (Equiv.addLeft y)
    have he' (x : Lattice) : e x = y - x := by simp [e, sub_eq_add_neg]
    simpa only [convKer, Real.norm_eq_abs, Function.comp_def, he', f, he]
      using And.intro (e.summable_iff.mpr hs) ((e.tsum_eq f).le.trans hb)

end SigmaModel.ObsDifference
