module

public import SigmaModel.Proofs.Exp.TransferBound.Directions
public import SigmaModel.Proofs.Exp.TransferBound.Sampling
public import SigmaModel.Proofs.Lift.FlatScore.JetBounds
public import SigmaModel.Statements.Exp.Prediction

/-!
# Scaled mean jets for DensityTransferBound (L1361, L1514)

The mixed rotation estimates of CentreMean give operator-norm estimates in the
at most eight-dimensional differentiating parameter space.
-/

public section

namespace SigmaModel.DensityTransferBound

local notation "PointJet" => LiftFlatScore.JetAt

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ} {G G' : Type} [AddCommGroup G] [AddCommGroup G']
  (X : StepOn 𝕜 n G G')

/-- The Gaussian mean with a fixed reference field has bounded parameter jets. -/
theorem mean_pointJet (s : StepState n G G') (x : G) (j : ℕ) (hj : j ≤ 8)
    (A : Fin j → G' → Skew n) {C : ℝ} (hC : 0 ≤ C) (hu : 0 ≤ X.u')
    (hA : ∀ i y v, ‖Matrix.toEuclideanLin (A i y : Matrix (Fin n) (Fin n) ℝ) v‖ ≤ X.u' * ‖v‖)
    (h : JetAt 8 X.u' (fun V => X.mu { s with V := V } x) s.V C) :
    PointJet 8 (fun z => X.mu { s with V := rotateSpins A z s.V } x) 0 (9 ^ 8 * C) := by
  let f : (G' → Skew n) → Amb n := fun H =>
    X.mu { s with V := fun y => skewRot (H y) (s.V y) } x
  have heq (k : ℕ) (B : Fin k → G' → Skew n) :
      fieldPullback f B = fun z => X.mu { s with V := rotateSpins B z s.V } x := by
    funext z
    rfl
  refine ⟨h.1 j A, fun i hi => ?_⟩
  have hs : ContDiffAt ℝ i (fieldPullback f A) 0 := by
    rw [heq]
    exact (h.1 j A).of_le (by exact_mod_cast hi)
  have hD := fieldPullback_norm f A hu hC hA hs (fun B hB => by
    rw [heq]
    exact h.2 i hi B hB)
  rw [heq] at hD
  refine hD.trans ?_
  have h₁ : (1 + j : ℝ) ≤ 9 := by exact_mod_cast Nat.add_le_add_left hj 1
  calc
    _ ≤ C * (9 : ℝ) ^ i := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) h₁ _) hC
    _ ≤ C * (9 : ℝ) ^ 8 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) hi) hC
    _ = _ := mul_comm _ _

/-- The sampled mean can be read using fixed reference values at the other sites. -/
theorem withFixed_mean_pointJet (B : Finset G') (μ : Finset (Mark G G'))
    (V : Config G' n) (η : Config (X.fixed B μ) n) (x : G) (j : ℕ) (hj : j ≤ 8)
    (A : Fin j → G' → Skew n) {C : ℝ} (hC : 0 ≤ C) (hu : 0 ≤ X.u')
    (hA : ∀ i y v, ‖Matrix.toEuclideanLin (A i y : Matrix (Fin n) (Fin n) ℝ) v‖ ≤ X.u' * ‖v‖)
    (h : JetAt 8 X.u'
      (fun V' => X.mu ⟨B, μ, V', X.withFixed B μ V η⟩ x) V C) :
    PointJet 8 (fun z =>
      X.mu ⟨B, μ, rotateSpins A z V, X.withFixed B μ (rotateSpins A z V) η⟩ x) 0
      (9 ^ 8 * C) := by
  let s : StepState n G G' := ⟨B, μ, V, X.withFixed B μ V η⟩
  have h' : JetAt 8 X.u' (fun V' => X.mu { s with V := V' } x) s.V C := h
  apply (mean_pointJet X s x j hj A hC hu hA h').congr
  exact Filter.Eventually.of_forall fun z => mu_withFixed X B μ (rotateSpins A z V) V η x

end SigmaModel.DensityTransferBound
