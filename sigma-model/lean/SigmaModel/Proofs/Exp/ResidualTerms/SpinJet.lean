module

public import SigmaModel.Defs.Exp.Regular
public import SigmaModel.Proofs.Obs.Jets.RotationDerivOfSpinJet
import SigmaModel.Proofs.Bg.Gauss.Jets.Products
import SigmaModel.Proofs.Bg.Gauss.Jets.Basic

/-!
# Jets of the chord factors at a free-site link (L1608, L1616, L1625)

A scaled rotation changes a unit vector by a jet of order u. An ordinary
precision link uses its small chord, while a residual link can use the unit-vector bound.
-/

public section

namespace SigmaModel.ResidualWalks

open Bg ObsJets ContinuousLinearMap NormedSpace
open scoped Matrix

variable {n m : ℕ} {G : Type}

private theorem generator_le (A : Fin m → Skew n) (u : ℝ) (hu : 0 < u)
    (hA : ∀ j v, ‖Matrix.toEuclideanLin (A j : Matrix (Fin n) (Fin n) ℝ) v‖ ≤ u * ‖v‖) :
    ‖parameterGenerator A (u * (m + 1))⁻¹‖ ≤ 1 := by
  have hA' (j : Fin m) : ‖matrixEnd n (A j)‖ ≤ u := by
    apply opNorm_le_bound _ hu.le
    intro v
    simpa only [matrixEnd_apply] using hA j v
  apply opNorm_le_bound _ zero_le_one
  intro z
  rw [parameterGenerator_apply, one_mul]
  have hpos : 0 < u * (m + 1 : ℝ) := by positivity
  calc
    _ ≤ ∑ j, ‖(z j * (u * (m + 1))⁻¹) • matrixEnd n (A j)‖ := norm_sum_le _ _
    _ ≤ ∑ _ : Fin m, ‖z‖ * (m + 1 : ℝ)⁻¹ := by
      apply Finset.sum_le_sum
      intro j _
      rw [norm_smul, norm_mul, Real.norm_eq_abs ((u * (m + 1))⁻¹), abs_of_pos (inv_pos.mpr hpos)]
      refine (mul_le_mul (mul_le_mul_of_nonneg_right (norm_le_pi_norm z j)
        (inv_nonneg.mpr hpos.le)) (hA' j) (norm_nonneg _) (by positivity)).trans_eq ?_
      field_simp
    _ ≤ ‖z‖ := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp
      nlinarith [norm_nonneg z]

theorem spin_displacement_derivative (A : Fin m → G → Skew n) (V : Config G n) (x : G)
    (u : ℝ) (hu : 0 < u) (hw : u * (m + 1) ≤ 1)
    (hA : ∀ j x v, ‖Matrix.toEuclideanLin (A j x : Matrix (Fin n) (Fin n) ℝ) v‖ ≤ u * ‖v‖)
    (k : ℕ) :
    ‖iteratedFDeriv ℝ k (fun z => (rotateSpins A z V x : Amb n) - V x) 0‖ ≤ u * (m + 1) := by
  let w := u * (m + 1 : ℝ)
  let B := parameterGenerator (fun j => A j x) w⁻¹
  have hw₀ : 0 < w := by dsimp [w]; positivity
  have hB : ‖B‖ ≤ 1 := generator_le (fun j => A j x) u hu (fun j => hA j x)
  have he (z : Fin m → ℝ) : (rotateSpins A z V x : Amb n) - V x =
      w • displacement w (V x) B z := by
    rw [displacement, smul_smul, mul_inv_cancel₀ hw₀.ne', one_smul]
    congr 1
    rw [rotated, rotateSpins_ambient]
    congr 2
    simp only [B, parameterGenerator_apply, Finset.smul_sum, smul_smul]
    apply Finset.sum_congr rfl
    intro j _
    congr 1
    field_simp
  simp_rw [he]
  change ‖iteratedFDeriv ℝ k (w • displacement w (V x) B) 0‖ ≤ w
  rw [iteratedFDeriv_const_smul_apply (displacement_smooth w (V x) B).contDiffAt,
    norm_smul, Real.norm_of_nonneg hw₀.le]
  exact (mul_le_mul_of_nonneg_left (norm_displacement_derivative hw₀ hw (V x) B hB k)
    hw₀.le).trans_eq (mul_one w)

theorem spin_smooth (A : Fin m → G → Skew n) (V : Config G n) (x : G) (r : ℕ) :
    ContDiff ℝ r (fun z => (rotateSpins A z V x : Amb n)) := by
  have he (z : Fin m → ℝ) : (rotateSpins A z V x : Amb n) =
      rotated 1 (V x) (parameterGenerator (fun j => A j x) 1) z := by
    simp [rotateSpins_ambient, rotated, parameterGenerator_apply]
  simp_rw [he]
  exact rotated_smooth _ _ _

theorem spin_displacement_jet (A : Fin m → G → Skew n) (V : Config G n) (x : G)
    (u : ℝ) (hu : 0 < u) (hw : u * (m + 1) ≤ 1)
    (hA : ∀ j x v, ‖Matrix.toEuclideanLin (A j x : Matrix (Fin n) (Fin n) ℝ) v‖ ≤ u * ‖v‖)
    (r : ℕ) :
    jetNorm r (fun z => (rotateSpins A z V x : Amb n) - V x) 0 ≤ (r + 1 : ℕ) * (u * (m + 1)) :=
  jet_le_of_derivatives r _ 0 _ fun k _ => spin_displacement_derivative A V x u hu hw hA k

end SigmaModel.ResidualWalks
