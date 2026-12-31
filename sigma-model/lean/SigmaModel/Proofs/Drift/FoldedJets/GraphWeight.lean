module

public import SigmaModel.Proofs.Drift.FoldedJets.CommonTest
import all SigmaModel.Proofs.Drift.Finite.PartitionJets

/-!
# Reading the exact Gaussian chart weight on bounded scaled fields,
L2219–2229.
-/

public section

namespace SigmaModel.DriftFoldedJets

open DriftFinite
open scoped Matrix

noncomputable section

theorem graph_area_factor {X : Type} [Fintype X] {n : ℕ} (w : X → Amb n)
    (g : ℝ) (hw : ∀ x, g^2*‖w x‖^2 ≤ 1/4) :
    (∏ x, (Real.sqrt (1-‖g • w x‖^2))⁻¹) =
      Real.exp (-(∑ x, areaLog (g^2*‖w x‖^2))/2) := by
  have h (x : X) : (Real.sqrt (1-‖g • w x‖^2))⁻¹ =
      Real.exp (-areaLog (g^2*‖w x‖^2)/2) := by
    rw [norm_smul,mul_pow,Real.norm_eq_abs,sq_abs]
    unfold areaLog clipped
    rw [Real.smoothTransition.one_of_one_le (by linarith [hw x]),mul_one]
    rw [Real.sqrt_eq_rpow, ← Real.rpow_neg (by linarith [hw x] : 0 ≤ 1-g^2*‖w x‖^2),
      Real.rpow_def_of_pos (by linarith [hw x])]
    congr 1
    ring
  simp_rw [h, ← Real.exp_sum]
  congr 1
  rw [← Finset.sum_div, Finset.sum_neg_distrib]

variable {X Y : Type} [Fintype X] [Fintype Y] [AddCommGroup X] [AddCommGroup Y]
    [DecidableEq X] {d : ℕ} (I : SigmaModel.FormalInput X Y) (v : Y → Amb d)

theorem graph_weight_read (κ : Lattice → ℝ) (g : ℝ) (k : ℕ)
    (T : X → Sph (d+1)) (D : Matrix (RowOf X ⊕ Y) X ℝ) (C : Matrix X X ℝ)
    (F : RowOf X ⊕ Y → Amb (d+1)) (w : X → Amb (d+1))
    (q : X → Amb (d+1)) (hq : q = graphAmbient T (g • w))
    (hcap : ambientCap I v g q)
    (hw : ∀ x, g^2*‖w x‖^2 ≤ 1/4)
    (hdet : 0 < (1+C*radialError C T).det) :
    let m := tangentMean D C T F
    scaledGaussianWeight T D C F g (commonTest I v κ g k) w =
      cutoff k (ambientRead I v g q) *
        Real.exp (scaledCoarse I v g -
          commonCost I v κ g (fun x => g⁻¹ • readTail (q x)) +
          (affineNorm D F w - affineNorm D F m)/2 +
          (fieldForm (tangentError D C T) w - fieldForm (tangentError D C T) m)/2 -
          (∑ x, areaLog (g^2*‖w x‖^2))/2 +
          Real.log (1+C*radialError C T).det/2) := by
  intro m
  have hnorm (x : X) : ‖g • w x‖ ≤ 1/2 := by
    have h : ‖g • w x‖^2 = g^2*‖w x‖^2 := by
      rw [norm_smul,mul_pow,Real.norm_eq_abs,sq_abs]
    nlinarith [hw x,norm_nonneg (g • w x)]
  unfold scaledGaussianWeight
  rw [ite_eq_left hnorm, ← hq, commonTest, ite_eq_left hcap, graph_area_factor w g hw]
  rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hdet]
  simp only [← Real.exp_add, mul_assoc]
  congr 1
  congr 1
  ring

end

end SigmaModel.DriftFoldedJets
