module

public import SigmaModel.Proofs.Drift.FiniteSide.Average
public import SigmaModel.Proofs.Drift.FiniteSide.KernelTail
public import SigmaModel.Proofs.Drift.FiniteSide.KineticResponse
public import SigmaModel.Proofs.Drift.FiniteSide.Moment
public import SigmaModel.Proofs.Drift.FiniteSide.UniformFree

/-!
# The finite-side kinetic estimate in `DriftFiniteSide`

L2664–L2666 identifies the bulk affine coefficient and compares its
plane displacement weights with the centered torus weights.
-/

public section

namespace SigmaModel.DriftFiniteSide

private theorem folded_kernel_fiber {G : Type} [AddCommGroup G] (T : Periods G)
    (κ : Lattice → ℝ) (x y : G) :
    foldKernel T.lift T.proj (convKer κ) x y =
      ∑' z : {z : Lattice // T.proj z = y - x}, κ z := by
  let e : {z : Lattice // T.proj z = y} ≃ {z : Lattice // T.proj z = y - x} :=
    { toFun z := ⟨z - T.lift x, by simp [z.property, T.proj_lift]⟩
      invFun z := ⟨z + T.lift x, by simp [z.property, T.proj_lift]⟩
      left_inv z := Subtype.ext (sub_add_cancel _ _)
      right_inv z := Subtype.ext (add_sub_cancel_right _ _) }
  exact e.tsum_eq (fun z => κ z.val)

theorem kinetic_response_side_bound (hCov : Covariance.Stmt) {L : ℕ} [NeZero L] {φ : ℝ → ℝ}
    (hφ : IsBump φ) (hL : 8 ≤ L) {S : StepGeometry} {C : ℝ} (hS : S.IsValid φ L C) :
    ∃ c B : ℝ, 0 < c ∧ 0 < B ∧ ∀ (w : ℕ) [NeZero w], 3 ≤ w → ∀ (i n : ℕ)
        (e v : Amb n) (h : IsFrame e v),
      |averageResponse sqNorm (fun x y =>
        angleHessian (fun a : Site w w → ℝ =>
          bareEnergy (Periods.square w w) S i (fun z => tilt h (a z)))
          (Pi.single x 1) (Pi.single y 1)) - 1| ≤ B * Real.exp (-c * w) := by
  obtain ⟨a, A, ha, hA, hforms⟩ := uniform_free_forms hCov hφ hL hS
  let B := 1 / 4 * ((2 / (a / 2) ^ 2) * A)
  refine ⟨a / 4, B, by positivity, by dsimp [B]; positivity, ?_⟩
  intro w _ hw i n e v h
  obtain ⟨F, κ, hκ, hdec, hfold⟩ := hforms i
  let T := Periods.square w w
  let K := freeKernel φ L w i
  have htrans (x y : Site w w) : K x y = K 0 (y - x) := by
    dsimp only [K]
    rw [hfold w, folded_kernel_fiber, folded_kernel_fiber, sub_zero]
  simp only [square_bareEnergy_hessian hφ hL hS i hw h]
  rw [averageResponse_eq_row _ K htrans]
  change |-(1 / 4) * ∑ y, sqNorm y * K 0 y - 1| ≤ _
  have hm := form_trace_moment hκ
  have he : (1 : ℝ) = -(1 / 4) * ∑' x, euclNorm x ^ 2 * κ x := by rw [hm]; norm_num
  rw [show -(1 / 4) * (∑ y, sqNorm y * K 0 y) - 1 =
    -(1 / 4) * ((∑ y, sqNorm y * K 0 y) - ∑' x, euclNorm x ^ 2 * κ x) from by
      rw [mul_sub, ← he], abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)]
  have hf (y : Site w w) : K 0 y = ∑' x : {x : Lattice // T.proj x = y}, κ x := by
    dsimp only [K]
    rw [hfold w, folded_kernel_fiber, sub_zero]
  simp_rw [hf]
  exact (mul_le_mul_of_nonneg_left (folded_weight_error ha κ hdec) (by norm_num)).trans_eq
    (by
      rw [show -(a / 4) * (w : ℝ) = -(a * w / 4) by ring]
      dsimp [B]
      ring)

end SigmaModel.DriftFiniteSide
