module

public import SigmaModel.Proofs.Drift.OneStep.CorrectionCoordinateData
public import SigmaModel.Proofs.Drift.OneStep.FirstHessianData
import SigmaModel.Proofs.Drift.OneStep.ScalarFormSegment

/-!
# Localized directions from the six coefficient tensors

L2375–2408 and L2418. Base changes and individual scalar or
quartic coefficient directions have zero scalar affine moment.
Their budgets are the sums of the actual component norms.
-/

public section

open scoped ENNReal

namespace SigmaModel.DriftMapOneStepBounds

open FreeStep

structure LocalizedCorrectionDirection (d : ℕ) (h : ℝ) where
  k : Lattice → ℝ
  F : DriftTensor d Lattice 4
  G : DriftTensor d Lattice 6
  hs : Summable (fun x => |k x| * Real.exp (h*latticeSize x))
  hz : ∑' x, k x = 0
  hSym : ∀ x, k (quarterTurn x) = k x ∧ k (swapAxes x) = k x
  hAff : driftAffine k = 0
  hF : IsDriftTensor h F
  hG : IsDriftTensor h G

namespace LocalizedCorrectionDirection

variable {d : ℕ} {h : ℝ}

@[expose] def tensors (V : LocalizedCorrectionDirection d h) : DriftTensors d Lattice :=
  ⟨convKer V.k,V.F,V.G⟩

@[expose] noncomputable def norm (V : LocalizedCorrectionDirection d h) : ℝ≥0∞ :=
  driftStripNorm V.k h + driftTensorNorm (fun x y => euclNorm (y-x)) h V.F +
    driftTensorNorm (fun x y => euclNorm (y-x)) h V.G

theorem norm_finite (hh : 0 < h) (V : LocalizedCorrectionDirection d h) : V.norm ≠ ∞ :=
  ENNReal.add_ne_top.mpr ⟨ENNReal.add_ne_top.mpr ⟨
    DriftSchur.stripNorm_finite hh V.hs (even_of_turn fun x => (V.hSym x).1), V.hF.1.ne⟩,
      V.hG.1.ne⟩

theorem strip_bound (hh : 0 < h) (V : LocalizedCorrectionDirection d h) :
    driftStripNorm V.k h ≤ ENNReal.ofReal V.norm.toReal := by
  rw [ENNReal.ofReal_toReal (V.norm_finite hh)]
  exact (le_add_of_nonneg_right zero_le).trans (le_add_of_nonneg_right zero_le)

theorem F_bound (hh : 0 < h) (V : LocalizedCorrectionDirection d h) :
    driftTensorNorm (fun x y => euclNorm (y-x)) h V.F ≤ ENNReal.ofReal V.norm.toReal := by
  rw [ENNReal.ofReal_toReal (V.norm_finite hh)]
  exact (le_add_of_nonneg_left zero_le).trans (le_add_of_nonneg_right zero_le)

theorem G_bound (hh : 0 < h) (V : LocalizedCorrectionDirection d h) :
    driftTensorNorm (fun x y => euclNorm (y-x)) h V.G ≤ ENNReal.ofReal V.norm.toReal := by
  rw [ENNReal.ofReal_toReal (V.norm_finite hh)]
  exact le_add_of_nonneg_left zero_le

@[expose] def sub (hh : 0 < h) (V W : LocalizedCorrectionDirection d h) :
    LocalizedCorrectionDirection d h where
  k := V.k-W.k
  F := V.F-W.F
  G := V.G-W.G
  hs := DriftSchur.weighted_sub V.hs W.hs
  hz := by
    have hplain {q : Lattice → ℝ}
        (hq : Summable (fun x => |q x| * Real.exp (h*latticeSize x))) : Summable q :=
      hq.of_norm_bounded fun x => by
        rw [Real.norm_eq_abs]
        exact le_mul_of_one_le_right (abs_nonneg _) (Real.one_le_exp
          (mul_nonneg hh.le (Finset.sum_nonneg fun _ _ => abs_nonneg _)))
    change (∑' x : Lattice, (V.k x-W.k x)) = 0
    rw [(hplain V.hs).tsum_sub (hplain W.hs),V.hz,W.hz,sub_zero]
  hSym := fun x => ⟨congrArg₂ (· - ·) (V.hSym x).1 (W.hSym x).1,
    congrArg₂ (· - ·) (V.hSym x).2 (W.hSym x).2⟩
  hAff := by
    rw [affine_sub_of_moments
      (scalar_affine_moment hh V.hs (even_of_turn fun x => (V.hSym x).1))
      (scalar_affine_moment hh W.hs (even_of_turn fun x => (W.hSym x).1)),
      V.hAff,W.hAff,sub_zero]
  hF := tensor_sub_local V.hF W.hF
  hG := tensor_sub_local V.hG W.hG

end LocalizedCorrectionDirection

@[expose] noncomputable def correction_coordinates_of_directions {d : ℕ}
    {J : Type} [Fintype J] {h : ℝ}
    (hh : 0 < h) (T : DriftTensors d Lattice) (k : Lattice → ℝ)
    (hK : T.K = convKer k) (hk : Summable (fun x => |k x| * Real.exp (h*latticeSize x)))
    (hF : IsDriftTensor h T.F) (hG : IsDriftTensor h T.G)
    (V : J → LocalizedCorrectionDirection d h) :
    CorrectionCoordinates d J h where
  A := T
  D := fun j => (V j).tensors
  k := k
  K := fun j => (V j).k
  B := fun j => (V j).norm.toReal
  hB := fun _ => ENNReal.toReal_nonneg
  hA := hK
  hK := fun _ => rfl
  hk := hk
  hKs := fun j => (V j).hs
  hz := fun j => (V j).hz
  hSym := fun j => (V j).hSym
  hAff := fun j => (V j).hAff
  hNorm := fun j => (V j).strip_bound hh
  hAF := hF
  hAG := hG
  hDF := fun j => (V j).hF
  hDG := fun j => (V j).hG
  hFN := fun j => (V j).F_bound hh
  hGN := fun j => (V j).G_bound hh

end SigmaModel.DriftMapOneStepBounds
