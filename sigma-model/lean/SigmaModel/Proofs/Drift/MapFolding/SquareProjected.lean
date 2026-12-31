module

public import SigmaModel.Proofs.Drift.MapFolding.MomentFamilyFolding
public import SigmaModel.Proofs.Drift.MapFolding.PairFamilyFolding

/-!
# The projected finite Gaussian correction entries

L2262–L2271. The actual finite covariance and prediction agree with
the folded entries in the moment and centered-pair sums.
-/

public section

open Finset MeasureTheory SigmaModel.Bg
open scoped Matrix

namespace SigmaModel.DriftMapFold

open Classical in
theorem projected_moment_folded_formula {d n m L s : ℕ} [NeZero L] [NeZero s]
    (φ : ℝ → ℝ) (C K : Lattice → Lattice → ℝ)
    (b : (Fin n → DriftVertexSlot d) → ℝ)
    (Cf : Matrix (Site (L * s) (L * s)) (Site (L * s) (L * s)) ℝ)
    (R : Site (L * s) (L * s) → Site s s → ℝ) (I : Fin m → Site s s) (w : Fin m → Amb d) :
    let P := Periods.square (L * s) (L * s)
    let Q := Periods.square s s
    foldKernel P.lift P.proj C = Cf →
    foldKernel P.lift Q.proj K = R →
    let S : Matrix (Site (L * s) (L * s) × Fin d) (Site (L * s) (L * s) × Fin d) ℝ :=
      fun x y => if x.2 = y.2 then Cf x.1 y.1 else 0
    projectedMomentSquare (L := L) φ C K b s I w =
      ∑ x, driftDerivative (fun v => ∫ z,
        (projectedVertex (ordinaryGrid φ L) P Q b x).eval
          (ActionMonomial.gaussianField R z v) v ∂gaussianCoords 0 S) I w := by
  intro P Q hC hK S
  unfold projectedMomentSquare
  change (∑ x, driftDerivative (fun v => ∫ z,
    (projectedVertex (ordinaryGrid φ L) P Q b x).eval
      (ActionMonomial.gaussianField (foldKernel P.lift Q.proj K) z v) v
        ∂gaussianCoords 0 (fun x y : Site (L * s) (L * s) × Fin d =>
          if x.2 = y.2 then foldKernel P.lift P.proj C x.1 y.1 else 0)) I w) = _
  rw [hC, hK]

open Classical in
theorem projected_pair_folded_formula {d n l m L s : ℕ} [NeZero L] [NeZero s]
    (φ : ℝ → ℝ) (C K : Lattice → Lattice → ℝ)
    (b : (Fin n → DriftVertexSlot d) → ℝ) (b' : (Fin l → DriftVertexSlot d) → ℝ)
    (Cf : Matrix (Site (L * s) (L * s)) (Site (L * s) (L * s)) ℝ)
    (R : Site (L * s) (L * s) → Site s s → ℝ) (I : Fin m → Site s s) (w : Fin m → Amb d) :
    let P := Periods.square (L * s) (L * s)
    let Q := Periods.square s s
    foldKernel P.lift P.proj C = Cf →
    foldKernel P.lift Q.proj K = R →
    let S : Matrix (Site (L * s) (L * s) × Fin d) (Site (L * s) (L * s) × Fin d) ℝ :=
      fun x y => if x.2 = y.2 then Cf x.1 y.1 else 0
    projectedPairSquare (L := L) φ C K b b' s I w =
      ∑ x, ∑ y, driftDerivative
        ((projectedVertex (ordinaryGrid φ L) P Q b x).gaussianPairCovariance
          (projectedVertex (ordinaryGrid φ L) P Q b' y) R S) I w := by
  intro P Q hC hK S
  unfold projectedPairSquare
  change (∑ x, ∑ y, driftDerivative
    ((projectedVertex (ordinaryGrid φ L) P Q b x).gaussianPairCovariance
      (projectedVertex (ordinaryGrid φ L) P Q b' y) (foldKernel P.lift Q.proj K)
      (fun x y : Site (L * s) (L * s) × Fin d =>
        if x.2 = y.2 then foldKernel P.lift P.proj C x.1 y.1 else 0)) I w) = _
  rw [hC, hK]

end SigmaModel.DriftMapFold
