module

public import SigmaModel.Proofs.Drift.FiniteJoint.Fold
public import SigmaModel.Proofs.Drift.FiniteJoint.Chart
import SigmaModel.Proofs.Drift.MapContraction.MatchJets
import SigmaModel.Proofs.Bg.Gauss2.Wick.Step

/-!
# Coefficients of the joint action for DriftFiniteJointLaplace, L2190–2191
and L2255–2261.
-/

public section

namespace SigmaModel.DriftFiniteJoint

noncomputable section

open MeasureTheory MvPolynomial
open scoped Matrix

theorem jointAction_coefficients {d : ℕ} {X Y : Type} [AddCommGroup X]
    [Fintype X] [Fintype Y] (P : Periods X)
    (Q : Matrix Y X ℝ) {h : ℝ} {T : DriftSeries d Lattice}
    (hh : 0 < h) (hT : IsDriftJetLocal h T) (u : X → Amb d) (v : Y → Amb d) :
    let K (j : Fin 3) := Matrix.of (foldKernel P.lift P.proj (T.K j))
    let F (j : Fin 2) := (driftFoldTensor P (T.F j)).diag u
    let G := (driftFoldTensor P T.G).diag u
    let A := driftFiniteQuadratic (K 1) u + F 0 / 24 + driftChartTerm 4 Q u v -
      (∑ x, ‖u x‖ ^ 2) / 2 - (∑ y, ‖v y‖ ^ 2) / 2
    let B := driftFiniteQuadratic (K 2) u + F 1 / 24 + G / 720 +
      driftChartTerm 6 Q u v - (∑ x, ‖u x‖ ^ 4) / 4 - (∑ y, ‖v y‖ ^ 4) / 4
    let C := driftFiniteQuadratic (K 0) u + (∑ y, ‖v y - ∑ x, Q y x • u x‖ ^ 2) / 2
    ∀ t, driftFiniteJointAction Q ((T.eval t).fold P) t u v = C + t * A + t ^ 2 * B := by
  intro K F G A B C t
  have hK : driftFiniteQuadratic (Matrix.of ((T.eval t).fold P).K) u =
      ∑ j : Fin 3, t ^ j.val * driftFiniteQuadratic (K j) u := by
    unfold driftFiniteQuadratic
    simp only [Matrix.of_apply, scalar_fold_eval hh hT, Fin.sum_univ_three, Fin.val_zero,
      Fin.val_one, Fin.val_two, pow_zero, pow_one, one_mul, add_mul, Finset.sum_add_distrib,
      mul_assoc, ← Finset.mul_sum, K]
    ring
  have hF : ((T.eval t).fold P).F.diag u = F 0 + t * F 1 := by
    unfold DriftTensor.diag
    simp only [quartic_fold_eval hh hT, Finset.sum_add_distrib, ← Finset.mul_sum, F,
      DriftTensor.diag]
  have hG : ((T.eval t).fold P).G.diag u = G := rfl
  unfold driftFiniteJointAction driftFiniteEnergyAction driftFiniteAreaAction
  rw [hK, hF, hG]
  simp only [Fin.sum_univ_three, Fin.val_zero, Fin.val_one, Fin.val_two, pow_zero, one_mul,
    pow_one, A, B, C]
  ring

theorem jointAction_coeff {d : ℕ} {X Y : Type} [AddCommGroup X]
    [Fintype X] [Fintype Y] (P : Periods X)
    (Q : Matrix Y X ℝ) {h : ℝ} {T : DriftSeries d Lattice}
    (hh : 0 < h) (hT : IsDriftJetLocal h T) (u : X → Amb d) (v : Y → Amb d) :
    let K (j : Fin 3) := Matrix.of (foldKernel P.lift P.proj (T.K j))
    let F (j : Fin 2) := (driftFoldTensor P (T.F j)).diag u
    let G := (driftFoldTensor P T.G).diag u
    let A := driftFiniteQuadratic (K 1) u + F 0 / 24 + driftChartTerm 4 Q u v -
      (∑ x, ‖u x‖ ^ 2) / 2 - (∑ y, ‖v y‖ ^ 2) / 2
    let B := driftFiniteQuadratic (K 2) u + F 1 / 24 + G / 720 +
      driftChartTerm 6 Q u v - (∑ x, ‖u x‖ ^ 4) / 4 - (∑ y, ‖v y‖ ^ 4) / 4
    (driftFiniteCoeff 1 (fun t => driftFiniteJointAction Q ((T.eval t).fold P) t u v) = A) ∧
      driftFiniteCoeff 2 (fun t => driftFiniteJointAction Q ((T.eval t).fold P) t u v) = B := by
  intro K F G A B
  let C := driftFiniteQuadratic (K 0) u + (∑ y, ‖v y - ∑ x, Q y x • u x‖ ^ 2) / 2
  have he : (fun t => driftFiniteJointAction Q ((T.eval t).fold P) t u v) =
      fun t => C + t ^ 1 * A + t ^ 2 * B := by
    funext t
    simpa only [pow_one] using jointAction_coefficients P Q hh hT u v t
  rw [he]
  unfold driftFiniteCoeff
  constructor
  · simpa using DriftMapContraction.quadratic_jet C A B 1
  · have h := DriftMapContraction.quadratic_jet C A B 2
    norm_num at h ⊢
    rw [h]
    ring

theorem energyAction_coefficients {d : ℕ} {X : Type} [AddCommGroup X]
    [Fintype X] (P : Periods X) {h : ℝ} {T : DriftSeries d Lattice}
    (hh : 0 < h) (hT : IsDriftJetLocal h T) (u : X → Amb d) :
    let K (j : Fin 3) := Matrix.of (foldKernel P.lift P.proj (T.K j))
    let F (j : Fin 2) := (driftFoldTensor P (T.F j)).diag u
    let G := (driftFoldTensor P T.G).diag u
    (driftFiniteCoeff 1 (fun t => driftFiniteEnergyAction ((T.eval t).fold P) t u) =
      driftFiniteQuadratic (K 1) u + F 0 / 24) ∧
    driftFiniteCoeff 2 (fun t => driftFiniteEnergyAction ((T.eval t).fold P) t u) =
      driftFiniteQuadratic (K 2) u + F 1 / 24 + G / 720 := by
  intro K F G
  let A := driftFiniteQuadratic (K 1) u + F 0 / 24
  let B := driftFiniteQuadratic (K 2) u + F 1 / 24 + G / 720
  let C := driftFiniteQuadratic (K 0) u
  have he : (fun t => driftFiniteEnergyAction ((T.eval t).fold P) t u) =
      fun t => C + t ^ 1 * A + t ^ 2 * B := by
    funext t
    unfold driftFiniteEnergyAction driftFiniteQuadratic DriftTensor.diag
    simp only [Matrix.of_apply, scalar_fold_eval hh hT, quartic_fold_eval hh hT,
      Fin.sum_univ_three, Fin.val_zero, Fin.val_one, Fin.val_two, pow_zero, pow_one,
      one_mul, add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum, A, B, C, K, F, G]
    unfold driftFiniteQuadratic DriftTensor.diag
    simp only [Matrix.of_apply]
    have hg : ((T.eval t).fold P).G = driftFoldTensor P T.G := rfl
    rw [hg]
    ring
  rw [he]
  unfold driftFiniteCoeff
  constructor
  · simpa using DriftMapContraction.quadratic_jet C A B 1
  · have h := DriftMapContraction.quadratic_jet C A B 2
    norm_num at h ⊢
    rw [h]
    ring

end

end SigmaModel.DriftFiniteJoint
