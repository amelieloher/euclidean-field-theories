module

public import SigmaModel.Proofs.Drift.FiniteJoint.Phase
public import SigmaModel.Proofs.Drift.FiniteJoint.Area

/-! # Scaling the regular joint phase for DriftFiniteJointLaplace, L2217 -/

public section

namespace SigmaModel.DriftFiniteJoint

open DriftFinite DriftTorus

theorem scaledGram_smul {X : Type} {d : ℕ} (u : X → Amb d) (r w : ℝ) :
    scaledGram (r • u) w = fun x y => r ^ 2 * scaledGram u (r ^ 2 * w) x y := by
  funext x y
  exact scaledChord_smul (u x) (u y) r w

theorem radialEnergy_smul {X : Type} [Fintype X] [AddCommGroup X] {d : ℕ}
    (P : Periods X) (κ : Lattice → ℝ) (a : PolyCoef) (u : X → Amb d) (r t w : ℝ) :
    radialEnergy P κ a (r • u) t w = r ^ 2 * radialEnergy P κ a u t (r ^ 2 * w) := by
  unfold radialEnergy
  rw [scaledGram_smul, mul_add]
  have hk : kineticGram (foldKernel P.lift P.proj (convKer κ))
      (fun x y => r ^ 2 * scaledGram u (r ^ 2 * w) x y) =
      r ^ 2 * kineticGram (foldKernel P.lift P.proj (convKer κ)) (scaledGram u (r ^ 2 * w)) := by
    unfold kineticGram
    simp_rw [mul_left_comm (foldKernel _ _ _ _ _) (r ^ 2), ← Finset.mul_sum, mul_div_assoc]
  rw [hk, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun p hp => ?_
  have h (o : X) : scaledTangentGram o w (fun x y => r ^ 2 *
      scaledGram u (r ^ 2 * w) x y) =
      fun x y => r ^ 2 * scaledTangentGram o (r ^ 2 * w) (scaledGram u (r ^ 2 * w)) x y := by
    funext x y
    unfold scaledTangentGram
    ring
  simp_rw [h, anchorPoly_smul, ← Finset.mul_sum, mul_pow]
  have hp' : 1 ≤ p.2 := by
    rcases p with ⟨j,l⟩
    simp [polyOrders, Prod.mk.injEq] at hp ⊢
    omega
  have he : (r ^ 2) ^ p.2 = r ^ 2 * (r ^ 2) ^ (p.2 - 1) := by
    nth_rw 1 [show p.2 = 1 + (p.2 - 1) by omega]
    rw [pow_add, pow_one]
  rw [he]
  ring

theorem scaledObservation_smul {X Y : Type} [Fintype X] [Fintype Y] {d : ℕ}
    (Q : Matrix Y X ℝ) (u : X → Amb d) (v : Y → Amb d) (r w : ℝ) :
    scaledObservation Q (r • u) (r • v) w =
      r ^ 2 * scaledObservation Q u v (r ^ 2 * w) := by
  unfold scaledObservation
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro y _
  simp only [Pi.smul_apply, scaledChord_smul]
  simp_rw [mul_left_comm (Q y _) (r ^ 2), mul_left_comm (Q y _ * Q y _) (r ^ 2),
    ← Finset.mul_sum]
  have he (A : ℝ) : -w * (r ^ 2 * A) = -(r ^ 2 * w) * A := by ring
  rw [he]
  ring

theorem scaledArea_smul {X : Type} [Fintype X] {d : ℕ} (u : X → Amb d) (r w : ℝ) :
    scaledArea (r • u) w = scaledArea u (r ^ 2 * w) := by
  unfold scaledArea
  simp only [Pi.smul_apply, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  congr 2
  exact Finset.sum_congr rfl fun x _ => by
    congr 1
    ring

end SigmaModel.DriftFiniteJoint
