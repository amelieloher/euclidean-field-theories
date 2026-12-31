module

public import SigmaModel.Proofs.Pred.Divergence.Matrix
public import SigmaModel.Proofs.Pred.Divergence.Strip
public import SigmaModel.Proofs.Drift.HighPrediction.Geometry

/-! # Uniform path-matrix bound (P2:L2388–2392). -/

public section

namespace SigmaModel.CutDiv

open SigmaModel.Pred ObsLoads

private theorem norm_sub_comm (x y : Lattice) : stepNorm (x-y) = stepNorm (y-x) := by
  rw [← stepNorm_neg (x-y), neg_sub]

private theorem norm_triangle (x y z : Lattice) :
    stepNorm (x-z) ≤ stepNorm (x-y) + stepNorm (y-z) := by
  simpa only [sub_add_sub_cancel] using stepNorm_add_le (x-y) (y-z)

private theorem path_majorant (r α M : ℝ) (hr : 0 < r) (hα : α ≤ r / 8)
    (hM : 0 ≤ M) (w : Lattice → ℝ) (hw : ∀ x, 0 ≤ w x)
    (htransport : ∀ x z, w x ≤ w z * Real.exp (α * stepNorm (x-z)))
    (K : Lattice → Lattice → ℝ)
    (hK : ∀ x y, |K x y| ≤ M * w x * Real.exp (-r * stepNorm (y-x)))
    (e f : Edge) (p : Lattice × Lattice) :
    |pathTerm K e f p| ≤ M * w e.1 * (16/r)^2 *
      Real.exp (-r * stepNorm (e.1-f.1) / 4) *
      (Real.exp (-(r/16) * stepNorm (p.1-e.1)) *
        Real.exp (-(r/16) * stepNorm (p.2-e.1))) := by
  have hw₀ := hw e.1
  by_cases he : charge p.1 p.2 e = 0
  · simp only [pathTerm, he, mul_zero, zero_mul, abs_zero]
    positivity
  by_cases hf : charge p.1 p.2 f = 0
  · simp only [pathTerm, hf, mul_zero, abs_zero]
    positivity
  let l : ℝ := stepNorm (p.2-p.1)
  have hl : 0 ≤ l := by positivity
  have hx : (stepNorm (p.1-e.1) : ℝ) ≤ l := by
    rw [norm_sub_comm]
    dsimp [l]
    exact_mod_cast charge_support p.1 p.2 e he
  have hy : (stepNorm (p.2-e.1) : ℝ) ≤ 2*l := by
    have ht := norm_triangle p.2 p.1 e.1
    have ht' : (stepNorm (p.2-e.1) : ℝ) ≤ l + stepNorm (p.1-e.1) := by
      dsimp [l]
      exact_mod_cast ht
    linarith
  have hd : (stepNorm (e.1-f.1) : ℝ) ≤ 2*l := by
    have ht := norm_triangle e.1 p.1 f.1
    rw [norm_sub_comm e.1 p.1, norm_sub_comm p.1 f.1] at ht
    have hf' : (stepNorm (f.1-p.1) : ℝ) ≤ l := by
      dsimp [l]
      exact_mod_cast charge_support p.1 p.2 f hf
    have ht' : (stepNorm (e.1-f.1) : ℝ) ≤
        (stepNorm (p.1-e.1) : ℝ) + stepNorm (f.1-p.1) := by exact_mod_cast ht
    linarith
  have hc : l ≤ (16/r) * Real.exp ((r/16)*l) := by
    have hh := Real.add_one_le_exp ((r/16)*l)
    rw [div_mul_eq_mul_div, le_div_iff₀ hr]
    linarith
  have hp : l^2 ≤ (16/r)^2 * Real.exp (r*l/8) := by
    refine (pow_le_pow_left₀ hl hc 2).trans_eq ?_
    rw [mul_pow, pow_two (Real.exp _), ← Real.exp_add]
    congr 2
    ring
  have hα' : α * stepNorm (p.1-e.1) ≤ r*l/8 := by
    have h₁ := mul_le_mul_of_nonneg_right hα (Nat.cast_nonneg (stepNorm (p.1-e.1)))
    have h₂ := mul_le_mul_of_nonneg_left hx (show 0 ≤ r/8 by positivity)
    linarith
  have hentry : |K p.1 p.2| ≤ M * w e.1 * Real.exp (-7*r*l/8) := by
    calc
      _ ≤ M * w p.1 * Real.exp (-r*l) := hK _ _
      _ ≤ M * (w e.1 * Real.exp (α * stepNorm (p.1-e.1))) * Real.exp (-r*l) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (htransport _ _) hM) (Real.exp_nonneg _)
      _ = M * w e.1 * Real.exp (α * stepNorm (p.1-e.1) - r*l) := by
        rw [show α * stepNorm (p.1-e.1) - r*l =
          α * stepNorm (p.1-e.1) + -r*l by ring, Real.exp_add]
        ring
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr _) (mul_nonneg hM hw₀)
        linarith
  have hpath : |pathTerm K e f p| ≤ |K p.1 p.2| * l^2 := by
    unfold pathTerm
    rw [abs_mul, abs_mul, abs_div, abs_neg, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2), pow_two]
    have h₁ : |K p.1 p.2| / 2 ≤ |K p.1 p.2| := div_le_self (abs_nonneg _) (by norm_num)
    have h₂ : |charge p.1 p.2 e| ≤ l := charge_abs _ _ _
    have h₃ : |charge p.1 p.2 f| ≤ l := charge_abs _ _ _
    calc
      _ ≤ |K p.1 p.2| * l * l := by gcongr
      _ = _ := by ring
  calc
    _ ≤ |K p.1 p.2| * l^2 := hpath
    _ ≤ (M * w e.1 * Real.exp (-7*r*l/8)) *
        ((16/r)^2 * Real.exp (r*l/8)) :=
      mul_le_mul hentry hp (sq_nonneg _) (by positivity)
    _ = M * w e.1 * (16/r)^2 * Real.exp (-3*r*l/4) := by
      rw [show -3*r*l/4 = -7*r*l/8 + r*l/8 by ring, Real.exp_add]
      ring
    _ ≤ _ := by
      rw [← Real.exp_add, mul_assoc (M * w e.1 * (16/r)^2), ← Real.exp_add]
      apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr _) (by positivity)
      nlinarith [mul_le_mul_of_nonneg_left hx hr.le,
        mul_le_mul_of_nonneg_left hy hr.le, mul_le_mul_of_nonneg_left hd hr.le]

private theorem summable_step_exp (r : ℝ) (hr : 0 < r) :
    Summable (fun x : Lattice => Real.exp (-r * stepNorm x)) := by
  refine (DriftHighPrediction.lattice_exp_summable hr).of_nonneg_of_le
    (fun _ => Real.exp_nonneg _) (fun x => Real.exp_le_exp.mpr ?_)
  nlinarith [mul_le_mul_of_nonneg_left (euclNorm_le_stepNorm x) hr.le]

noncomputable def boundConstant (r : ℝ) : ℝ :=
  (16/r)^2 * (∑' x : Lattice, Real.exp (-(r/16) * stepNorm x))^2 + 1

theorem boundConstant_pos (r : ℝ) : 0 < boundConstant r := by
  unfold boundConstant
  positivity

/-- Path expansion preserves the strip weight and loses at most a factor four in rate. -/
theorem edgeMatrix_bound (r α M : ℝ) (hr : 0 < r) (hα : α ≤ r / 8)
    (hM : 0 ≤ M) (w : Lattice → ℝ) (hw : ∀ x, 0 ≤ w x)
    (htransport : ∀ x z, w x ≤ w z * Real.exp (α * stepNorm (x-z)))
    (K : Lattice → Lattice → ℝ)
    (hK : ∀ x y, |K x y| ≤ M * w x * Real.exp (-r * stepNorm (y-x)))
    (e f : Edge) :
    Summable (pathTerm K e f) ∧
      |edgeMatrix K e f| ≤ boundConstant r * M * w e.1 *
        Real.exp (-r * stepNorm (e.1-f.1) / 4) := by
  let v : Lattice → ℝ := fun x => Real.exp (-(r/16) * stepNorm (x-e.1))
  let c := M * w e.1 * (16/r)^2 * Real.exp (-r * stepNorm (e.1-f.1)/4)
  have hv : Summable v := by
    simpa [v, Function.comp_def, Equiv.addRight, sub_eq_add_neg] using
      (summable_step_exp (r/16) (by positivity)).comp_injective
        (Equiv.addRight (-e.1)).injective
  have hvsum : (∑' x, v x) = ∑' x : Lattice, Real.exp (-(r/16)*stepNorm x) := by
    simpa [v, Equiv.addRight, sub_eq_add_neg] using
      (Equiv.addRight (-e.1)).tsum_eq (fun x => Real.exp (-(r/16)*stepNorm x))
  have hp := hv.mul_of_nonneg hv (fun _ => Real.exp_nonneg _) (fun _ => Real.exp_nonneg _)
  have hc : Summable (fun p : Lattice × Lattice => c * (v p.1 * v p.2)) := hp.mul_left c
  have hle (p : Lattice × Lattice) : ‖pathTerm K e f p‖ ≤ c * (v p.1 * v p.2) := by
    rw [Real.norm_eq_abs]
    exact path_majorant r α M hr hα hM w hw htransport K hK e f p
  refine ⟨(hc.of_nonneg_of_le (fun _ => norm_nonneg _) hle).of_norm, ?_⟩
  have hb := tsum_of_norm_bounded hc.hasSum hle
  rw [Real.norm_eq_abs, tsum_mul_left, hp.tsum_prod] at hb
  simp only [tsum_mul_left, tsum_mul_right, hvsum] at hb
  refine hb.trans ?_
  dsimp [c, boundConstant, edgeMatrix]
  have hw₀ := hw e.1
  have hnonneg : 0 ≤ M * w e.1 * Real.exp (-r * stepNorm (e.1-f.1)/4) := by positivity
  nlinarith

end SigmaModel.CutDiv

