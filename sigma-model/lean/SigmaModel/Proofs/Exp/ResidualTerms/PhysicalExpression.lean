module

public import SigmaModel.Proofs.Exp.ResidualTerms.ConcreteMatrices
public import SigmaModel.Proofs.Exp.ResidualTerms.LiteralEmbed
public import SigmaModel.Proofs.Exp.ResidualTerms.PowersetTransport

/-!
# The residual exponent is the full raw-support coefficient (L1616–L1625)

All subsets in walkSum are embedded into one free-site carrier. Its full
support coefficient is exactly resExp, with the specified root block retained.
-/

@[expose] public section

namespace SigmaModel.ResidualWalks

open Classical
open scoped Matrix

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ} {G G' : Type} [AddCommGroup G] [AddCommGroup G']
  (X : StepOn 𝕜 n G G') (s : StepState n G G') (hg : X.g.IsLawful)
  (hc : X.T.IsCoarse X.g X.T') (P : Finset G')

noncomputable def stateA (R : Finset P) : Matrix (X.freeIn s P) (X.freeIn s P) ℝ :=
  masked (blockIn X s hg hc P) (X.walkA s P) R

noncomputable def stateC (v : ℝ) (R : Finset P) : Matrix (X.freeIn s P) (X.freeIn s P) ℝ :=
  masked (blockIn X s hg hc P) (fun i j =>
    windowCov X.prec X.T.dist (X.free s.B s.m) X.range v i j) R

noncomputable def stateU (v : ℝ) (R : Finset P) : Matrix (X.freeIn s P) (X.freeIn s P) ℝ :=
  masked (blockIn X s hg hc P) (fun i j =>
    windowDefect X.prec X.T.dist (X.free s.B s.m) X.range v i j) R

noncomputable def stateH (R : Finset P) : Matrix (X.freeIn s P) (X.freeIn s P) ℝ :=
  (1 + stateU X s hg hc P 0 R)⁻¹ * stateA X s hg hc P R

noncomputable def fullResidual (V : Config G' n) (R : Finset P) (i : X.freeIn s P) : ℝ :=
  residualAt X.b (fun v => stateC X s hg hc P v R) (fun v => stateU X s hg hc P v R)
    (stateH X s hg hc P R) (stateA X s hg hc P R)
      (fun j => X.parent V j) (fun j => X.coord V s.q j)
      (fun j => X.mu {s with V := V} j) i

private theorem fullResidual_restrict (V : Config G' n) (R : Finset P)
    (hu : IsUnit (1 + Matrix.of (fun x y : X.freeIn s (R.image Subtype.val) =>
      windowDefect X.prec X.T.dist (X.free s.B s.m) X.range 0 x y)))
    (x : X.freeIn s (R.image Subtype.val)) :
    fullResidual X s hg hc P V R (freeInEquiv X s hg hc P R x).val =
      X.resAt {s with V := V} (R.image Subtype.val) x := by
  let E := X.freeIn s P
  let S := Finset.univ.filter (fun i : E => blockIn X s hg hc P i ∈ R)
  let e := freeInEquiv X s hg hc P R
  let C := fun v => Matrix.of fun i j : X.freeIn s (R.image Subtype.val) =>
    windowCov X.prec X.T.dist (X.free s.B s.m) X.range v i j
  let U := fun v => Matrix.of fun i j : X.freeIn s (R.image Subtype.val) =>
    windowDefect X.prec X.T.dist (X.free s.B s.m) X.range v i j
  have hA : stateA X s hg hc P R = embed S e (X.walkA s (R.image Subtype.val)) :=
    masked_precision X s hg hc P R
  have hC : (fun v => stateC X s hg hc P v R) = fun v => embed S e (C v) :=
    funext fun v => masked_covariance X s hg hc P R v
  have hU : (fun v => stateU X s hg hc P v R) = fun v => embed S e (U v) :=
    funext fun v => masked_defect X s hg hc P R v
  have hH : stateH X s hg hc P R = embed S e (X.walkH s (R.image Subtype.val)) :=
    padded_walkH X s hg hc P R hu
  unfold fullResidual
  rw [hA, hC, hU, hH]
  change residualAt X.b (fun v => embed S e (C v)) (fun v => embed S e (U v))
    (embed S e (X.walkH s (R.image Subtype.val))) (embed S e (X.walkA s (R.image Subtype.val)))
    _ _ _ (e x) = _
  rw [residualAt_embed]
  exact resAt_literal X {s with V := V} (R.image Subtype.val) x

private theorem fullResidual_absent (V : Config G' n) (R : Finset P)
    (hu : IsUnit (1 + Matrix.of (fun x y : X.freeIn s (R.image Subtype.val) =>
      windowDefect X.prec X.T.dist (X.free s.B s.m) X.range 0 x y)))
    (i : X.freeIn s P) (hi : blockIn X s hg hc P i ∉ R) :
    fullResidual X s hg hc P V R i = 0 := by
  let E := X.freeIn s P
  let S := Finset.univ.filter (fun i : E => blockIn X s hg hc P i ∈ R)
  let e := freeInEquiv X s hg hc P R
  let C := fun v => Matrix.of fun i j : X.freeIn s (R.image Subtype.val) =>
    windowCov X.prec X.T.dist (X.free s.B s.m) X.range v i j
  let U := fun v => Matrix.of fun i j : X.freeIn s (R.image Subtype.val) =>
    windowDefect X.prec X.T.dist (X.free s.B s.m) X.range v i j
  have hA : stateA X s hg hc P R = embed S e (X.walkA s (R.image Subtype.val)) :=
    masked_precision X s hg hc P R
  have hC : (fun v => stateC X s hg hc P v R) = fun v => embed S e (C v) :=
    funext fun v => masked_covariance X s hg hc P R v
  have hU : (fun v => stateU X s hg hc P v R) = fun v => embed S e (U v) :=
    funext fun v => masked_defect X s hg hc P R v
  have hH : stateH X s hg hc P R = embed S e (X.walkH s (R.image Subtype.val)) :=
    padded_walkH X s hg hc P R hu
  unfold fullResidual
  rw [hA, hC, hU, hH]
  exact residualAt_embed_absent S e _ _ _ _ _ _ _ _ (by simp [S, hi])

theorem residual_coefficient (V : Config G' n) (o : G')
    (hu : ∀ R : Finset P, IsUnit (1 + Matrix.of (fun x y : X.freeIn s (R.image Subtype.val) =>
      windowDefect X.prec X.T.dist (X.free s.B s.m) X.range 0 x y))) :
    X.resExp {s with V := V} o P =
      coefficient (fun R : Finset P => ∑ i : X.freeIn s P,
        if X.T.blockOf X.g X.T' i = o then fullResidual X s hg hc P V R i else 0)
        Finset.univ := by
  let f (R : Finset G') := ∑ x : X.freeIn s R,
    if X.T.blockOf X.g X.T' x = o then X.resAt {s with V := V} R x else 0
  have he (R : Finset P) : f (R.image Subtype.val) = ∑ i : X.freeIn s P,
      if X.T.blockOf X.g X.T' i = o then fullResidual X s hg hc P V R i else 0 := by
    let S := Finset.univ.filter (fun i : X.freeIn s P => blockIn X s hg hc P i ∈ R)
    let e := freeInEquiv X s hg hc P R
    let g (i : X.freeIn s P) :=
      if X.T.blockOf X.g X.T' i = o then fullResidual X s hg hc P V R i else 0
    calc
      _ = ∑ x : X.freeIn s (R.image Subtype.val), g (e x) := by
        unfold f
        apply Finset.sum_congr rfl
        intro x _
        change (if X.T.blockOf X.g X.T' x = o then
          X.resAt {s with V := V} (R.image Subtype.val) x else 0) =
          if X.T.blockOf X.g X.T' x = o then
            fullResidual X s hg hc P V R (freeInEquiv X s hg hc P R x).val else 0
        rw [fullResidual_restrict X s hg hc P V R (hu R) x]
      _ = ∑ i : S, g i := e.sum_comp (fun i : S => g i)
      _ = ∑ i ∈ S, g i := Finset.sum_coe_sort S g
      _ = ∑ i, g i := by
        apply Finset.sum_subset (Finset.subset_univ _)
        intro i _ hi
        have hi' : blockIn X s hg hc P i ∉ R := by simpa [S] using hi
        simp [g, fullResidual_absent X s hg hc P V R (hu R) i hi']
  simp_rw [← he]
  rw [coefficient_full]
  rfl

end SigmaModel.ResidualWalks
