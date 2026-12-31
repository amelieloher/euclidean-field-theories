module

public import SigmaModel.Proofs.Spin.Contraction.WindowRows
public import SigmaModel.Proofs.Spin.Contraction.LiftedOutput

/-!
# Scaling fixed-centre prediction weights

L3439–L3443. Apply the quadratic-weight estimate with the output size
or the velocity ratio as its scaling coefficient.
-/

public section

namespace SigmaModel.SpinContraction

/-- Scale a homogeneous row estimate, including the case of a zero weight. -/
theorem scaled_row_bounds {I X E : Type} [Fintype I]
    [NormedAddCommGroup E] [NormedSpace ℝ E] (k : X → I → ℝ) (o : X) (wgt : I → ℝ)
    (B : ℝ) (D : X → ℝ) (_hB : 0 ≤ B) (_hD : ∀ x, 0 ≤ D x)
    (h : ∀ w : I → E, (∀ y, ‖w y‖ ≤ wgt y) →
      ‖∑ y, k o y • w y‖ ≤ B ∧
      ∀ x, ‖(∑ y, k x y • w y) - ∑ y, k o y • w y‖ ≤ D x)
    {M : ℝ} (hM : 0 ≤ M) (w : I → E) (hw : ∀ y, ‖w y‖ ≤ M * wgt y) :
    ‖∑ y, k o y • w y‖ ≤ M * B ∧
      ∀ x, ‖(∑ y, k x y • w y) - ∑ y, k o y • w y‖ ≤ M * D x := by
  by_cases hzero : M = 0
  · have hwz : w = 0 := by
      funext y
      have hz := hw y
      rw [hzero, zero_mul] at hz
      exact norm_le_zero_iff.mp hz
    simp [hwz, hzero]
  have hp : 0 < M := lt_of_le_of_ne hM (Ne.symm hzero)
  let v := fun y => M⁻¹ • w y
  have hv (y : I) : ‖v y‖ ≤ wgt y := by
    dsimp only [v]
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hM), ← div_eq_inv_mul]
    exact (div_le_iff₀ hp).2 (by simpa only [mul_comm] using hw y)
  obtain ⟨h₁, h₂⟩ := h v hv
  have he (y : I) : w y = M • v y := by simp [v, smul_smul, hzero]
  have hs (x : X) : (∑ y, k x y • w y) = M • ∑ y, k x y • v y := by
    rw [Finset.smul_sum]
    exact Finset.sum_congr rfl fun y _ => by rw [he, smul_comm (k x y) M]
  constructor
  · rw [hs, norm_smul, Real.norm_of_nonneg hM]
    exact mul_le_mul_of_nonneg_left h₁ hM
  · intro x
    rw [hs, hs, ← smul_sub, norm_smul, Real.norm_of_nonneg hM]
    exact mul_le_mul_of_nonneg_left (h₂ x) hM

/-- The two weighted bounds for a lifted output mean and tangent velocity. -/
theorem lifted_mean_velocity_weights {L r n : ℕ} [NeZero L] (D : SpinAuxiliary L r n)
    (g : StepGrid) (o : Lattice) (w h : (spinAux L r).Grp 1 → Amb n)
    {B Sw Sh : ℝ} (hB : 0 ≤ B) (hSw : 0 ≤ Sw) (hSh : 0 ≤ Sh)
    (hw : ∀ y, ‖w y‖ ≤ Sw * euclNorm (((spinAux L r).per 1).lift y) ^ 2)
    (hh : ∀ y, ‖h y‖ ≤ Sh * euclNorm (((spinAux L r).per 1).lift y) ^ 2)
    (hrow : ∀ (v : (spinAux L r).Grp 1 → Amb n),
      (∀ y, ‖v y‖ ≤ euclNorm (((spinAux L r).per 1).lift y) ^ 2) →
      let u := fun x : Lattice => ∑ y, D.ops.pred (inputLabel g o x) y • v y
      ‖u o‖ ≤ B ∧ ∀ x, ‖u x - u o‖ ≤ B / L * euclNorm (x - o) ^ 2) :
    let m := fun x : Lattice => ∑ y, D.ops.pred (inputLabel g o x) y • w y
    let v := fun x : Lattice => ∑ y, D.ops.pred (inputLabel g o x) y • h y
    (‖m o‖ ≤ Sw * B ∧ ∀ x, ‖m x - m o‖ ≤ Sw * (B / L * euclNorm (x - o) ^ 2)) ∧
      ‖v o‖ ≤ Sh * B ∧ ∀ x, ‖v x - v o‖ ≤ Sh * (B / L * euclNorm (x - o) ^ 2) := by
  intro m v
  let k := fun x : Lattice => D.ops.pred (inputLabel g o x)
  let s := fun y => euclNorm (((spinAux L r).per 1).lift y) ^ 2
  let d := fun x => B / L * euclNorm (x - o) ^ 2
  have hd (x : Lattice) : 0 ≤ d x := by dsimp only [d]; positivity
  exact ⟨scaled_row_bounds k o s B d hB hd hrow hSw w hw,
    scaled_row_bounds k o s B d hB hd hrow hSh h hh⟩

end SigmaModel.SpinContraction
