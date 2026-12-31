module

public import SigmaModel.Proofs.Lift.InverseSource.PolynomialJets
public import SigmaModel.Proofs.Lift.FlatCost.PolynomialNorm

/-! Degree-three joint source polynomials admit uniform growth jets,
L4034–L4040. -/

public section

namespace SigmaModel.LiftInverseSource

open LiftFlatScore

variable {I Y : Type*} [Fintype I] [Fintype Y]

private def coordinateRead : I ⊕ Y → ((Y → ℝ) × (I → ℝ)) →L[ℝ] ℝ :=
  Sum.elim (fun i => (ContinuousLinearMap.proj i).comp (ContinuousLinearMap.snd ℝ _ _))
    (fun j => (ContinuousLinearMap.proj j).comp (ContinuousLinearMap.fst ℝ _ _))

private theorem coordinateRead_norm (i : I ⊕ Y) :
    ‖coordinateRead i‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro v
  cases i with
  | inl i =>
    exact (norm_le_pi_norm v.2 i).trans (by rw [one_mul, Prod.norm_def]; exact le_max_right _ _)
  | inr j =>
    exact (norm_le_pi_norm v.1 j).trans (by rw [one_mul, Prod.norm_def]; exact le_max_left _ _)

/-- The evaluation of a joint polynomial is smooth at all orders. -/
theorem jointPolynomial_smooth (f : MvPolynomial (I ⊕ Y) ℝ) :
    ContDiff ℝ (⊤ : ENat) (fun p : (Y → ℝ) × (I → ℝ) => f.eval (Sum.elim p.2 p.1)) := by
  refine contDiff_infty.mpr fun r => contDiff_iff_contDiffAt.mpr fun p => ?_
  have h := polynomial_eval_jet f coordinateRead coordinateRead_norm r f.totalDegree le_rfl p
  have he : (fun q : (Y → ℝ) × (I → ℝ) => f.eval (fun i => coordinateRead i q)) =
      fun q => f.eval (Sum.elim q.2 q.1) := by
    funext q
    congr 2
    funext i
    cases i <;> rfl
  rw [← he]
  exact h.smooth

/-- On the output strip, evaluation of a polynomial of degree at most three
costs at most the cube of the output radius and a cubic growth in the input. -/
theorem jointPolynomial_jet (f : MvPolynomial (I ⊕ Y) ℝ) (hdeg : f.totalDegree ≤ 3)
    (r : ℕ) {B : ℝ} (v : I ⊕ Y → ℝ) (hv : ∀ i, 1 ≤ v i)
    (hf : liftPolyNorm v f ≤ B) {s : ℝ} (hs : 1 ≤ s)
    (p : (Y → ℝ) × (I → ℝ)) (hp : ‖p.1‖ ≤ s ^ 45) :
    JetAt r (fun q => f.eval (Sum.elim q.2 q.1)) p
      ((3 : ℝ) ^ r * (2 : ℝ) ^ (3 * r) * B * s ^ 135 * (1 + ‖p.2‖) ^ 3) := by
  have h := polynomial_eval_jet f coordinateRead coordinateRead_norm r 3 hdeg p
  have he : (fun q : (Y → ℝ) × (I → ℝ) => f.eval (fun i => coordinateRead i q)) =
      fun q => f.eval (Sum.elim q.2 q.1) := by
    funext q
    congr 2
    funext i
    cases i <;> rfl
  rw [he] at h
  have hnorm : liftPolyNorm (fun _ => 1) f ≤ B :=
    (LiftFlat.polyNorm_mono (fun _ => zero_le_one) hv f).trans hf
  have hS : 1 ≤ s ^ 45 := one_le_pow₀ hs
  have hp' : max 1 ‖p‖ ≤ s ^ 45 * (1 + ‖p.2‖) := by
    rw [Prod.norm_def]
    refine max_le ?_ (max_le ?_ ?_)
    · exact one_le_mul_of_one_le_of_one_le hS (by linarith [norm_nonneg p.2])
    · exact hp.trans (le_mul_of_one_le_right (by positivity) (by linarith [norm_nonneg p.2]))
    · nlinarith [mul_le_mul_of_nonneg_right hS (norm_nonneg p.2)]
  have hnorm₀ := LiftFlat.polyNorm_nonneg (fun _ : I ⊕ Y => 1) (fun _ => zero_le_one) f
  refine h.mono ?_
  norm_num only [Nat.cast_ofNat, max_eq_right (by norm_num : (1 : ℝ) ≤ 3)]
  calc
    _ ≤ 3 ^ r * (2 ^ r * (s ^ 45 * (1 + ‖p.2‖))) ^ (3 : ℕ) * B := by
      gcongr
    _ = _ := by
      rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul]
      rw [show r * 3 = 3 * r by omega]
      ring

end SigmaModel.LiftInverseSource

