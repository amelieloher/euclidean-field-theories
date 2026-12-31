module

public import SigmaModel.Proofs.Step.Taylor.ClippedFields
public import SigmaModel.Proofs.Step.Taylor.BallChords
public import SigmaModel.Proofs.Tools.SpinJet.Relative

/-! Relative jets on the clipped output ball, for ModelTaylor (L2086). -/

public section

namespace SigmaModel.ModelTaylorAux

open Classical Tools

/-- A common chord bound on the clipped field gives relative rotation jets against
 the moving pole. -/
theorem clipped_relative_jet (n r : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (X : StepData) (Y : Lattice) (V : Config Lattice n)
      (u B : ℝ), 0 ≤ u → u ≤ 1 → u ≤ B →
      (∀ x ∈ Periods.plane.ball X.M' Y, ‖(V x : Amb n) - (V Y : Amb n)‖ ≤ B) →
      ∀ x, JetAt r u (fun v => (clipped X Y v x : Amb n) - (v Y : Amb n)) V (C * B) := by
  obtain ⟨D, hD, hrel⟩ := relative_spin_bound n r
  refine ⟨2 * D, by linarith, ?_⟩
  intro X Y V u B hu hu₁ huB hch x
  by_cases hx : x ∈ Periods.plane.ball X.M' Y
  · have h₁ := hrel Lattice V x (V Y : Amb n) u B hu hu₁ huB (hch _ hx)
    have h₂ := hrel Lattice V Y (V Y : Amb n) u B hu hu₁ huB (by
      simpa only [sub_self, norm_zero] using hu.trans huB)
    convert jetAt_sub h₁ h₂ using 1
    · funext v
      rw [clipped_eq v hx]
      abel
    · ring
  · have he : (fun v : Config Lattice n => (clipped X Y v x : Amb n) - (v Y : Amb n)) =
        fun _ => (0 : Amb n) := by
      funext v
      simp [clipped, hx]
    rw [he]
    apply jetAt_mono (jetAt_const (r := r) (u := u) (V := V) (0 : Amb n))
    simp only [norm_zero]
    exact mul_nonneg (by linarith) (hu.trans huB)

/-- The tangent projection against the moving pole has a first-order bound. -/
theorem clipped_tangent_jet (n r : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (X : StepData) (Y : Lattice) (V : Config Lattice n)
      (u B : ℝ), 0 ≤ u → u ≤ 1 → u ≤ B →
      (∀ x ∈ Periods.plane.ball X.M' Y, ‖(V x : Amb n) - (V Y : Amb n)‖ ≤ B) →
      ∀ x, JetAt r u (fun v => tang (v Y : Amb n) (clipped X Y v x : Amb n))
        V (C * B) := by
  obtain ⟨C, hC, hrel⟩ := clipped_relative_jet n r
  obtain ⟨D, hD, hspin⟩ := spin_jet_bound n r
  let Q : ℝ := 2 ^ r * (((r : ℝ) + 1) ^ r) ^ 2
  let E := C * (1 + Q ^ 2 * D ^ 2)
  refine ⟨E, one_le_mul_of_one_le_of_one_le hC (by
    dsimp [Q]
    linarith [mul_nonneg (sq_nonneg (2 ^ r * (((r : ℝ) + 1) ^ r) ^ 2)) (sq_nonneg D)]), ?_⟩
  intro X Y V u B hu hu₁ huB hch x
  have hY := hspin Lattice V Y u hu hu₁
  have hx := hrel X Y V u B hu hu₁ huB hch x
  have hL : ‖(ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] Amb n →L[ℝ] Amb n)‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_lsmul_le
  have hi := jetAt_inner hY hx
  have ht := jetAt_sub hx (jetAt_bilinear _ hL hi hY)
  have he : (fun v : Config Lattice n => tang (v Y : Amb n) (clipped X Y v x : Amb n)) =
      (fun v => ((clipped X Y v x : Amb n) - (v Y : Amb n)) -
        inner ℝ (v Y : Amb n) ((clipped X Y v x : Amb n) - (v Y : Amb n)) • (v Y : Amb n)) := by
    funext v
    unfold tang
    have hh : inner ℝ (v Y : Amb n) (v Y : Amb n) = 1 := by
      rw [real_inner_self_eq_norm_sq]
      simp
    rw [inner_sub_right, hh, sub_smul, one_smul]
    abel
  rw [he]
  apply jetAt_mono ht
  dsimp [E, Q]
  exact le_of_eq (by ring)

end SigmaModel.ModelTaylorAux


