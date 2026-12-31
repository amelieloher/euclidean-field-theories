module

public import SigmaModel.Proofs.Exp.ResidualTerms.Concrete
public import SigmaModel.Proofs.Exp.ResidualTerms.PadInverse

/-!
# Entrywise identification of the padded physical matrices (L1598–L1604)

The window entries always refer to the same free set in the regional state.
Restriction changes only which matrix indices are present.
-/

public section

namespace SigmaModel.ResidualWalks

open Classical
open scoped Matrix

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ} {G G' : Type} [AddCommGroup G] [AddCommGroup G']
  (X : StepOn 𝕜 n G G') (s : StepState n G G') (hg : X.g.IsLawful)
  (hc : X.T.IsCoarse X.g X.T')

theorem masked_kernel (P : Finset G') (R : Finset P) (K : G → G → ℝ) :
    let J := X.freeIn s P
    let a := blockIn X s hg hc P
    let S := Finset.univ.filter (fun x : J => a x ∈ R)
    let e := freeInEquiv X s hg hc P R
    masked a (Matrix.of fun x y : J => K x y) R =
      pad S ((Matrix.of fun x y : X.freeIn s (R.image Subtype.val) => K x y).submatrix
        e.symm e.symm) := by
  intro J a S e
  rw [masked_eq_pad]
  rfl

theorem masked_precision (P : Finset G') (R : Finset P) :
    let a := blockIn X s hg hc P
    let S := Finset.univ.filter (fun x : X.freeIn s P => a x ∈ R)
    let e := freeInEquiv X s hg hc P R
    masked a (X.walkA s P) R = pad S ((X.walkA s (R.image Subtype.val)).submatrix e.symm e.symm) :=
  masked_kernel X s hg hc P R X.prec

theorem masked_covariance (P : Finset G') (R : Finset P) (v : ℝ) :
    let a := blockIn X s hg hc P
    let S := Finset.univ.filter (fun x : X.freeIn s P => a x ∈ R)
    let e := freeInEquiv X s hg hc P R
    let C := windowCov X.prec X.T.dist (X.free s.B s.m) X.range v
    masked a (Matrix.of fun x y : X.freeIn s P => C x y) R =
      pad S ((Matrix.of fun x y : X.freeIn s (R.image Subtype.val) => C x y).submatrix
        e.symm e.symm) :=
  masked_kernel X s hg hc P R _

theorem masked_defect (P : Finset G') (R : Finset P) (v : ℝ) :
    let a := blockIn X s hg hc P
    let S := Finset.univ.filter (fun x : X.freeIn s P => a x ∈ R)
    let e := freeInEquiv X s hg hc P R
    let U := windowDefect X.prec X.T.dist (X.free s.B s.m) X.range v
    masked a (Matrix.of fun x y : X.freeIn s P => U x y) R =
      pad S ((Matrix.of fun x y : X.freeIn s (R.image Subtype.val) => U x y).submatrix
        e.symm e.symm) :=
  masked_kernel X s hg hc P R _

theorem padded_walkH (P : Finset G') (R : Finset P)
    (hunit : IsUnit (1 + Matrix.of (fun x y : X.freeIn s (R.image Subtype.val) =>
      windowDefect X.prec X.T.dist (X.free s.B s.m) X.range 0 x y))) :
    let a := blockIn X s hg hc P
    let S := Finset.univ.filter (fun x : X.freeIn s P => a x ∈ R)
    let e := freeInEquiv X s hg hc P R
    let U := windowDefect X.prec X.T.dist (X.free s.B s.m) X.range 0
    (1 + masked a (Matrix.of fun x y : X.freeIn s P => U x y) R)⁻¹ * masked a (X.walkA s P) R =
      pad S ((X.walkH s (R.image Subtype.val)).submatrix e.symm e.symm) := by
  intro a S e U
  let L : Matrix (X.freeIn s (R.image Subtype.val)) (X.freeIn s (R.image Subtype.val)) ℝ :=
    fun x y => U x y
  have hL : IsUnit (1 + L) := hunit
  have hadd : 1 + L.submatrix e.symm e.symm = (1 + L).submatrix e.symm e.symm := by
    rw [← Matrix.submatrix_one_equiv e.symm]
    exact (congrArg (fun f => f e.symm e.symm) (Matrix.submatrix_add 1 L)).symm
  have hL' : IsUnit (1 + L.submatrix e.symm e.symm) := by
    rw [hadd, Matrix.isUnit_submatrix_equiv]
    exact hL
  rw [masked_defect X s hg hc P R 0, masked_precision X s hg hc P R]
  change (1 + pad S (L.submatrix e.symm e.symm))⁻¹ *
    pad S ((X.walkA s (R.image Subtype.val)).submatrix e.symm e.symm) = _
  rw [← pad_inverse_mul _ _ _ hL']
  congr 1
  rw [hadd, Matrix.inv_submatrix_equiv, Matrix.submatrix_mul_equiv]
  rfl

end SigmaModel.ResidualWalks

