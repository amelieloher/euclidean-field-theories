module

public import SigmaModel.Proofs.Drift.OneStep.CorrectionFamilyLocal
public import SigmaModel.Proofs.Drift.OneStep.ScalarDirection
public import SigmaModel.Proofs.Drift.OneStep.SquareCorrections

/-!
# Localized affine coordinate directions

L2341–L2348, L2418. A finite family records the weighted bounds
on scalar and higher tensor directions used to compare correction jets.
-/

public section

open scoped ENNReal

namespace SigmaModel.DriftMapOneStepBounds

open DriftMapRegularity FreeStep

structure CorrectionCoordinates (d : ℕ) (J : Type) [Fintype J] (h : ℝ) where
  A : DriftTensors d Lattice
  D : J → DriftTensors d Lattice
  k : Lattice → ℝ
  K : J → Lattice → ℝ
  B : J → ℝ
  hB : ∀ j, 0 ≤ B j
  hA : A.K = convKer k
  hK : ∀ j, (D j).K = convKer (K j)
  hk : Summable (fun x => |k x| * Real.exp (h*latticeSize x))
  hKs : ∀ j, Summable (fun x => |K j x| * Real.exp (h*latticeSize x))
  hz : ∀ j, ∑' x, K j x = 0
  hSym : ∀ j x, K j (quarterTurn x) = K j x ∧ K j (swapAxes x) = K j x
  hAff : ∀ j, driftAffine (K j) = 0
  hNorm : ∀ j, driftStripNorm (K j) h ≤ ENNReal.ofReal (B j)
  hAF : IsDriftTensor h A.F
  hAG : IsDriftTensor h A.G
  hDF : ∀ j, IsDriftTensor h (D j).F
  hDG : ∀ j, IsDriftTensor h (D j).G
  hFN : ∀ j, driftTensorNorm (fun x y => euclNorm (y-x)) h (D j).F ≤ ENNReal.ofReal (B j)
  hGN : ∀ j, driftTensorNorm (fun x y => euclNorm (y-x)) h (D j).G ≤ ENNReal.ofReal (B j)

namespace CorrectionCoordinates

variable {d : ℕ} {J : Type} [Fintype J] {h : ℝ}

@[expose] def input (S : CorrectionCoordinates d J h) := correctionFamily S.A S.D
@[expose] def scalar (S : CorrectionCoordinates d J h) := scalarFamily S.k S.K
@[expose] noncomputable def budget (S : CorrectionCoordinates d J h) := coordinateBudget S.B S.hB

theorem budget_nonneg (S : CorrectionCoordinates d J h) (u : J → ℝ) :
    0 ≤ S.budget u := apply_nonneg _ _

theorem input_scalar (S : CorrectionCoordinates d J h) (u : J → ℝ) :
    (S.input u).K = convKer (S.scalar u) :=
  correctionFamily_scalar S.A S.D S.k S.K S.hA S.hK u

theorem input_local (S : CorrectionCoordinates d J h) (u : J → ℝ) :
    IsDriftTensor h (S.input u).F ∧ IsDriftTensor h (S.input u).G :=
  correctionFamily_tensor_local S.A S.D u S.hAF S.hAG S.hDF S.hDG

theorem input_fold (S : CorrectionCoordinates d J h) (hh : 0 < h)
    {X : Type} [AddCommGroup X] (P : Periods X) (u : J → ℝ) :
    (S.input u).fold P = correctionFamily (S.A.fold P) (fun j => (S.D j).fold P) u := by
  have hplain {q : Lattice → ℝ}
      (hq : Summable (fun x => |q x| * Real.exp (h*latticeSize x))) :
      Summable (fun x => |q x|) :=
    hq.of_nonneg_of_le (fun _ => abs_nonneg _) fun x => le_mul_of_one_le_right (abs_nonneg _)
      (Real.one_le_exp (mul_nonneg hh.le (Finset.sum_nonneg fun _ _ => abs_nonneg _)))
  exact correctionFamily_fold P hh S.A S.D u S.k S.K S.hA S.hK
    (hplain S.hk) (fun j => hplain (S.hKs j)) S.hAF S.hAG S.hDF S.hDG

theorem ray (S : CorrectionCoordinates d J h) (u v : J → ℝ) (t : ℝ) :
    S.input (u+t • v) = (S.input u).mix (S.input (u+v)) t :=
  correctionFamily_line S.A S.D u v t

theorem scalar_distance (S : CorrectionCoordinates d J h) (hh : 0 < h) (u v : J → ℝ) :
    driftStripNorm (S.scalar (u+v)-S.scalar u) h ≤ ENNReal.ofReal (S.budget v) := by
  rw [show S.scalar (u+v) - S.scalar u = ∑ j,v j • S.K j by
    funext x
    simp only [scalar, scalarFamily, Pi.sub_apply, Pi.add_apply, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul, add_mul, Finset.sum_add_distrib]
    ring]
  exact (scalar_linear_direction hh S.K v S.B S.hB S.hKs S.hz S.hSym S.hAff S.hNorm).2.2.2.2

theorem tensor_distance (S : CorrectionCoordinates d J h) (u v : J → ℝ) :
    let r := fun x y : Lattice => euclNorm (y-x)
    driftTensorNorm r h ((S.input (u+v)).F-(S.input u).F) ≤ ENNReal.ofReal (S.budget v) ∧
    driftTensorNorm r h ((S.input (u+v)).G-(S.input u).G) ≤ ENNReal.ofReal (S.budget v) := by
  have he (j : J) : (u+v) j-u j = v j := by simp
  have h := correctionFamily_tensor_distance S.A S.D u (u+v)
    S.B S.hB S.hFN S.hGN
  simp only [he] at h
  exact h

end CorrectionCoordinates

end SigmaModel.DriftMapOneStepBounds
