module

public import SigmaModel.Proofs.Pin.RotationSource.LocalModel
public import SigmaModel.Proofs.Pin.RotationSource.Affine
public import SigmaModel.Proofs.Lift.Edge.Polynomial

/-! Affine models for the local common-frame multipliers, L4413–L4428. -/

@[expose] public section

namespace SigmaModel.PinRotationSource

open LiftSource MvPolynomial

noncomputable section

variable {n L : ℕ} [NeZero L] (D : LiftStepData n L)

def localAffine (F : Amb n × (Amb n × Amb n) → ℝ) (e : Sph n)
    (sel : Fin n ⊕ Fin n → Arg D) : AffineModel (Arg D) :=
  ⟨localConst F e, localLin D F e sel, localLinear_degree _ _⟩

/-- A single local multiplier charges only the selected coordinates. -/
theorem localAffine_budget (F : Amb n × (Amb n × Amb n) → ℝ) (e : Sph n)
    (M : ℝ) (hM : 1 ≤ M)
    (hf : ∀ u v : Amb n, ‖u‖ ≤ 1/2 → ‖v‖ ≤ 1/2 → LiftFlatScore.JetAt 2 F (e,u,v) M)
    (sel : Fin n ⊕ Fin n → Arg D) (w : Arg D → ℝ) (hw : ∀ i, 0 ≤ w i)
    (W : ℝ) (hW : 1 ≤ W) (hsel : ∀ k, w (sel k) ≤ W) :
    (localAffine D F e sel).budget w ≤ M * (n + 1 : ℝ)^2 * (1 + 2*n) * W := by
  obtain ⟨h₀,_,h₁,_⟩ := local_model D F e M hM hf sel
  let B := M * (n + 1 : ℝ)^2
  have hsum : ∑ k : Fin n ⊕ Fin n, w (sel k) ≤ 2 * n * W := by
    calc
      _ ≤ ∑ _ : Fin n ⊕ Fin n, W := Finset.sum_le_sum fun k _ => hsel k
      _ = _ := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_sum, Fintype.card_fin, nsmul_eq_mul,
          Nat.cast_add]
        ring
  change |localConst F e| + liftPolyNorm w (localLin D F e sel) ≤ B * (1+2*n)*W
  exact (add_le_add h₀ (h₁ w hw)).trans (by
    have h := mul_le_mul_of_nonneg_left hsum (show 0 ≤ B by dsimp [B]; positivity)
    have h' := le_mul_of_one_le_right (show 0 ≤ B by dsimp [B]; positivity) hW
    nlinarith only [h, h'])

theorem localAffine_error (F : Amb n × (Amb n × Amb n) → ℝ) (e : Sph n)
    (M : ℝ) (hM : 1 ≤ M)
    (hf : ∀ u v : Amb n, ‖u‖ ≤ 1/2 → ‖v‖ ≤ 1/2 → LiftFlatScore.JetAt 2 F (e,u,v) M)
    (sel : Fin n ⊕ Fin n → Arg D) (g R : ℝ) (hg : 0 ≤ g) (hR : 1 ≤ R)
    (hs : g * R ≤ (2 * (n + 1 : ℝ))⁻¹) (p : D.CommonCoords) (hp : ‖p‖ ≤ R) :
    |localScalar F e (g • (args D p ∘ sel)) - (localAffine D F e sel).eval g (args D p)| ≤
      M * (n + 1 : ℝ)^2 * g^2 * R^2 :=
  (local_model D F e M hM hf sel).2.2.2 g R hg hR hs p hp

/-- Uniform evaluation bound for the affine linear coefficient. -/
theorem affine_linear_eval_bound (A : AffineModel (Arg D)) (R T : ℝ)
    (hR : 1 ≤ R) (hA : A.budget (fun _ => 1) ≤ T)
    (p : D.CommonCoords) (hp : ‖p‖ ≤ R) :
    |A.linear.eval (args D p)| ≤ R * T := by
  have hv (i : Arg D) : |args D p i| ≤ R * 1 := by
    rw [mul_one]
    cases i with
    | inl i => exact (norm_le_pi_norm p.2 i).trans ((le_max_right _ _).trans hp)
    | inr i => exact (norm_le_pi_norm p.1 i).trans ((le_max_left _ _).trans hp)
  have h := LiftEdge.eval_bound A.linear (args D p) (fun _ => 1)
    hR (fun _ => zero_le_one) hv 1 A.degree
  rw [pow_one] at h
  exact h.trans (mul_le_mul_of_nonneg_left ((A.linear_le _).trans hA) (by linarith))

end

end SigmaModel.PinRotationSource
