module

public import SigmaModel.Proofs.Step.FormalContraction.DiagonalSeries
public import SigmaModel.Proofs.Step.FormalContraction.DotBounds
public import Mathlib.Tactic.Module

/-!
# Quadratic dependence on the incoming polynomials
L1930–L1933, L1970, L1986. The retained negative logarithm is affine at
order two and quadratic at order four in the incoming polynomial coefficients.
Three evaluations permit the bounds at fixed rates to be extended to larger boxes.
-/

@[expose] public section

namespace SigmaModel.FormalContraction

open Classical

variable {X X' : Type}

theorem mean_has_add (n : ℕ) (C : X → X → ℝ) {F G : Gram X X'}
    (hf : F.HasMean n C) (hg : G.HasMean n C) : (F+G).HasMean n C := by
  intro m
  refine ((hf m).of_abs.add (hg m).of_abs).abs.congr fun p => ?_
  congr 1
  simp only [map_add, MvPowerSeries.coeff_smul, add_mul]

theorem mean_has_smul (n : ℕ) (C : X → X → ℝ) {F : Gram X X'}
    (hF : F.HasMean n C) (a : ℝ) : (a • F).HasMean n C := by
  intro m
  refine ((hF m).of_abs.mul_left a).abs.congr fun p => ?_
  congr 1
  simp only [MvPowerSeries.coeff_smul, mul_assoc]

theorem mean_add (n : ℕ) (C : X → X → ℝ) {F G : Gram X X'}
    (hf : F.HasMean n C) (hg : G.HasMean n C) :
    gramMean n C (F+G) = gramMean n C F + gramMean n C G := by
  ext m
  unfold gramMean
  rw [map_add, coeff_gramSum, coeff_gramSum, coeff_gramSum,
    ← (hf m).of_abs.tsum_add (hg m).of_abs]
  apply tsum_congr
  intro p
  simp only [map_add, MvPowerSeries.coeff_smul, add_mul]

theorem mean_smul (n : ℕ) (C : X → X → ℝ) (a : ℝ) (F : Gram X X') :
    gramMean n C (a • F) = a • gramMean n C F := by
  ext m
  unfold gramMean
  simp only [MvPowerSeries.coeff_smul, coeff_gramSum, mul_smul, tsum_mul_left]

theorem mean_has_sub (n : ℕ) (C : X → X → ℝ) {F G : Gram X X'}
    (hf : F.HasMean n C) (hg : G.HasMean n C) : (F-G).HasMean n C := by
  rw [sub_eq_add_neg, ← neg_one_smul ℝ G]
  exact mean_has_add n C hf (mean_has_smul n C hg (-1))

theorem family_has_add {ι : Type*} {F G : ι → Gram X X'}
    (hf : Gram.SummableFamily F) (hg : Gram.SummableFamily G) :
    Gram.SummableFamily (fun i => F i + G i) := by
  intro m
  refine ((hf m).of_abs.add (hg m).of_abs).abs.congr fun i => ?_
  rw [map_add]

theorem family_has_smul {ι : Type*} {F : ι → Gram X X'}
    (hF : Gram.SummableFamily F) (a : ℝ) :
    Gram.SummableFamily (fun i => a • F i) := by
  intro m
  refine ((hF m).of_abs.mul_left a).abs.congr fun i => ?_
  rw [MvPowerSeries.coeff_smul]

theorem gramSum_add {ι : Type*} {F G : ι → Gram X X'}
    (hf : Gram.SummableFamily F) (hg : Gram.SummableFamily G) :
    gramSum (fun i => F i + G i) = gramSum F + gramSum G := by
  ext m
  simp only [map_add, coeff_gramSum, (hf m).of_abs.tsum_add (hg m).of_abs]

/-- The coefficients of quadratic interpolation at zero, one and minus one. -/
noncomputable def interp0 (t : ℝ) : ℝ := 1-t^2
noncomputable def interp1 (t : ℝ) : ℝ := (t^2+t)/2
noncomputable def interpNeg (t : ℝ) : ℝ := (t^2-t)/2

noncomputable def interpolate {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (t : ℝ) (a b c : E) : E :=
  interp0 t • a + interp1 t • b + interpNeg t • c

theorem product_interpolate (t : ℝ) (a b c d : Gram X X') :
    (a+t • (b-a))*(c+t • (d-c)) =
      interpolate t (a*c) (b*d) ((a+(-1 : ℝ) • (b-a))*(c+(-1 : ℝ) • (d-c))) := by
  unfold interpolate interp0 interp1 interpNeg
  simp only [add_mul,mul_add,sub_mul,mul_sub,Algebra.smul_mul_assoc,Algebra.mul_smul_comm]
  module

theorem mean_interpolate (n : ℕ) (C : X → X → ℝ) (t : ℝ) (F G H : Gram X X')
    (hF : F.HasMean n C) (hG : G.HasMean n C) (hH : H.HasMean n C) :
    gramMean n C (interpolate t F G H) =
      interpolate t (gramMean n C F) (gramMean n C G) (gramMean n C H) := by
  unfold interpolate
  rw [mean_add n C
      (mean_has_add n C (mean_has_smul n C hF _) (mean_has_smul n C hG _))
      (mean_has_smul n C hH _),
    mean_add n C (mean_has_smul n C hF _) (mean_has_smul n C hG _)]
  simp only [mean_smul]

theorem gramSum_interpolate {ι : Type*} (t : ℝ) (F G H : ι → Gram X X')
    (hF : Gram.SummableFamily F) (hG : Gram.SummableFamily G) (hH : Gram.SummableFamily H) :
    gramSum (fun i => interpolate t (F i) (G i) (H i)) =
      interpolate t (gramSum F) (gramSum G) (gramSum H) := by
  unfold interpolate
  rw [gramSum_add (family_has_add (family_has_smul hF _) (family_has_smul hG _))
      (family_has_smul hH _),
    gramSum_add (family_has_smul hF _) (family_has_smul hG _)]
  ext m
  simp only [map_add, MvPowerSeries.coeff_smul, coeff_gramSum, tsum_mul_left]

section Scale

variable [AddCommGroup X] [AddCommGroup X']

theorem term_mean_scale (I : FormalInput X X') (t : ℝ) (j : ℕ) (Y : X')
    (hI : (I.term j Y).HasMean I.n I.ops.cov)
    (h0 : (({I with poly := 0} : FormalInput X X').term j Y).HasMean I.n I.ops.cov) :
    gramMean I.n I.ops.cov (({I with poly := t • I.poly} : FormalInput X X').term j Y) =
      gramMean I.n I.ops.cov (({I with poly := 0} : FormalInput X X').term j Y) +
      t • (gramMean I.n I.ops.cov (I.term j Y) -
      gramMean I.n I.ops.cov (({I with poly := 0} : FormalInput X X').term j Y)) := by
  rw [term_scale I t j Y, mean_add I.n I.ops.cov h0
    (mean_has_smul I.n I.ops.cov (mean_has_sub I.n I.ops.cov hI h0) t),
    mean_smul, ← gramMean_sub _ _ _ _ hI h0]

theorem term_cov_interpolate (I : FormalInput X X') (t : ℝ) (Y Z : X')
    (hI : (I.term 2 Y).HasCov I.n I.ops.cov (I.term 2 Z))
    (h0 : (({I with poly := 0} : FormalInput X X').term 2 Y).HasCov I.n I.ops.cov
      (({I with poly := 0} : FormalInput X X').term 2 Z))
    (hM : (({I with poly := (-1 : ℝ) • I.poly} : FormalInput X X').term 2 Y).HasCov I.n I.ops.cov
      (({I with poly := (-1 : ℝ) • I.poly} : FormalInput X X').term 2 Z)) :
    let V := fun (a : PolyCoef) => gramCov I.n I.ops.cov
      (({I with poly := a} : FormalInput X X').term 2 Y)
      (({I with poly := a} : FormalInput X X').term 2 Z)
    V (t • I.poly) = interpolate t (V 0) (V I.poly) (V ((-1 : ℝ) • I.poly)) := by
  dsimp only
  have hprod : (({I with poly := t • I.poly} : FormalInput X X').term 2 Y) *
      (({I with poly := t • I.poly} : FormalInput X X').term 2 Z) =
      interpolate t
        ((({I with poly := 0} : FormalInput X X').term 2 Y) *
          (({I with poly := 0} : FormalInput X X').term 2 Z))
        (I.term 2 Y * I.term 2 Z)
        ((({I with poly := (-1 : ℝ) • I.poly} : FormalInput X X').term 2 Y) *
          (({I with poly := (-1 : ℝ) • I.poly} : FormalInput X X').term 2 Z)) := by
    rw [term_scale I t 2 Y, term_scale I t 2 Z, term_scale I (-1) 2 Y, term_scale I (-1) 2 Z]
    exact product_interpolate t _ _ _ _
  have hmean (q : ℝ) (A : X') (hF : (I.term 2 A).HasMean I.n I.ops.cov)
      (hZ : (({I with poly := 0} : FormalInput X X').term 2 A).HasMean I.n I.ops.cov) :=
    term_mean_scale I q 2 A hF hZ
  change gramCov I.n I.ops.cov _ _ = _
  unfold gramCov
  rw [hprod, mean_interpolate _ _ _ _ _ _ h0.2.2 hI.2.2 hM.2.2]
  rw [hmean t Y hI.1 h0.1, hmean t Z hI.2.1 h0.2.1,
    hmean (-1) Y hI.1 h0.1, hmean (-1) Z hI.2.1 h0.2.1, product_interpolate]
  unfold interpolate
  module

theorem second_interpolate (I : FormalInput X X') (t : ℝ) (Y : X')
    (hI : I.HasPairSums) (h0 : ({I with poly := 0} : FormalInput X X').HasPairSums) :
    ({I with poly := t • I.poly} : FormalInput X X').second Y =
      interpolate t (({I with poly := 0} : FormalInput X X').second Y) (I.second Y)
        (({I with poly := (-1 : ℝ) • I.poly} : FormalInput X X').second Y) := by
  unfold FormalInput.second FormalInput.avgNoise
  rw [term_mean_scale I t 2 Y ((hI Y).1 2 (by decide)) ((h0 Y).1 2 (by decide)),
    term_mean_scale I (-1) 2 Y ((hI Y).1 2 (by decide)) ((h0 Y).1 2 (by decide))]
  unfold interpolate interp0 interp1 interpNeg
  module

theorem fourth_interpolate (I : FormalInput X X') (t : ℝ) (Y : X')
    (hI : I.HasPairSums) (h0 : ({I with poly := 0} : FormalInput X X').HasPairSums)
    (hM : ({I with poly := (-1 : ℝ) • I.poly} : FormalInput X X').HasPairSums) :
    ({I with poly := t • I.poly} : FormalInput X X').fourth Y =
      interpolate t (({I with poly := 0} : FormalInput X X').fourth Y) (I.fourth Y)
        (({I with poly := (-1 : ℝ) • I.poly} : FormalInput X X').fourth Y) := by
  let U : FormalInput X X' := {I with poly := 0}
  let V : FormalInput X X' := {I with poly := (-1 : ℝ) • I.poly}
  let F := fun a Z => gramCov I.n I.ops.cov
    (({I with poly := a} : FormalInput X X').term 2 Y)
    (({I with poly := a} : FormalInput X X').term 2 Z)
  have hCov : F (t • I.poly) = fun Z => interpolate t (F 0 Z) (F I.poly Z)
      (F ((-1 : ℝ) • I.poly) Z) := by
    funext Z
    exact term_cov_interpolate I t Y Z
      (((hI Y).2 2 (by decide) 2 (by decide)).1 Z)
      (((h0 Y).2 2 (by decide) 2 (by decide)).1 Z)
      (((hM Y).2 2 (by decide) 2 (by decide)).1 Z)
  have hCovSum : gramSum (F (t • I.poly)) =
      interpolate t (gramSum (F 0)) (gramSum (F I.poly))
        (gramSum (F ((-1 : ℝ) • I.poly))) := by
    rw [hCov, gramSum_interpolate t _ _ _
      ((h0 Y).2 2 (by decide) 2 (by decide)).2
      ((hI Y).2 2 (by decide) 2 (by decide)).2
      ((hM Y).2 2 (by decide) 2 (by decide)).2]
  change -gramMean I.n I.ops.cov (({I with poly := t • I.poly} :
      FormalInput X X').term 4 Y) - (1/2 : ℝ) • gramSum (F (t • I.poly)) =
    interpolate t (-gramMean I.n I.ops.cov (U.term 4 Y) - (1/2 : ℝ) • gramSum (F 0))
      (-gramMean I.n I.ops.cov (I.term 4 Y) - (1/2 : ℝ) • gramSum (F I.poly))
      (-gramMean I.n I.ops.cov (V.term 4 Y) - (1/2 : ℝ) • gramSum (F ((-1 : ℝ) • I.poly)))
  rw [hCovSum, term_mean_scale I t 4 Y ((hI Y).1 4 (by decide))
    ((h0 Y).1 4 (by decide))]
  unfold V U
  rw [term_mean_scale I (-1) 4 Y ((hI Y).1 4 (by decide)) ((h0 Y).1 4 (by decide))]
  unfold interpolate interp0 interp1 interpNeg
  module

end Scale
end SigmaModel.FormalContraction

