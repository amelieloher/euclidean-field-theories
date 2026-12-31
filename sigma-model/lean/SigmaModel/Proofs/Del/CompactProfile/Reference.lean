module

public import SigmaModel.Proofs.Del.CompactProfile.Coordinates
public import SigmaModel.Proofs.Drift.FiniteSide.Moment
public import SigmaModel.Proofs.Geom.Sampling.Moment
public import SigmaModel.Proofs.Pred.ReferenceForm.FoldDecay
public import SigmaModel.Proofs.Pred.ShortestLift.Bounds
public import SigmaModel.Proofs.Stiff.Prediction.Free

/-!
# The reference kernel for DelCompactProfileEnergy
P2:L3984–3988. Read the normalized plane moment and its strip error.
-/

public section

namespace SigmaModel.DelCompactProfileEnergy

open Compact SigmaModel.Pred Sampling UniformPrediction

noncomputable section

private theorem cubic_exp_summable {a : ℝ} (ha : 0 < a) :
    Summable (fun z : Lattice => (1 + (stepNorm z : ℝ)) ^ 3 *
      Real.exp (-a * stepNorm z)) := by
  let b := a / 2
  let C := 6 / b ^ 3 * Real.exp b
  have hb : 0 < b := by dsimp [b]; positivity
  refine ((ShortestLift.summable_stepNorm_exp hb).mul_left C).of_nonneg_of_le
    (fun _ => by positivity) fun z => ?_
  have h := Real.pow_div_factorial_le_exp (b * (1 + stepNorm z))
    (by positivity : 0 ≤ b * (1 + stepNorm z)) 3
  have h' : (1 + (stepNorm z : ℝ)) ^ 3 ≤ 6 / b ^ 3 * Real.exp (b * (1 + stepNorm z)) := by
    rw [mul_pow] at h
    norm_num at h
    rw [div_mul_eq_mul_div, le_div_iff₀ (pow_pos hb 3)]
    linarith [show b ^ 3 * (1 + (stepNorm z : ℝ)) ^ 3 / 6 ≤
      Real.exp (b * (1 + stepNorm z)) from h]
  refine (mul_le_mul_of_nonneg_right h' (Real.exp_nonneg _)).trans_eq ?_
  dsimp [C, b]
  rw [mul_assoc, ← Real.exp_add, mul_assoc, ← Real.exp_add]
  congr 2
  ring

private theorem weighted_moment_mono {κ : Lattice → ℝ} {B a : ℝ}
    (hB : 0 ≤ B) (hκ : ∀ z, |κ z| ≤ B * Real.exp (-a * stepNorm z)) (z : Lattice) :
    momentWeight κ z ≤ B * ((1 + (stepNorm z : ℝ)) ^ 3 * Real.exp (-a * stepNorm z)) := by
  calc
    momentWeight κ z ≤ (B * Real.exp (-a * stepNorm z)) * (1 + (stepNorm z : ℝ)) ^ 3 := by
      unfold momentWeight
      exact mul_le_mul (hκ z)
        (pow_le_pow_left₀ (by positivity) (by linarith [latticeVector_norm_le_stepNorm z]) 3)
        (by positivity) (by positivity)
    _ = _ := by ring

private theorem coordinate_moment_le (κ : Lattice → ℝ) (i j : Fin 2) (z : Lattice) :
    |κ z * (z i : ℝ) * (z j : ℝ)| ≤ momentWeight κ z := by
  have h (k : Fin 2) : |(z k : ℝ)| ≤ ‖latticeVector z‖ := by
    simpa [latticeVector, Real.norm_eq_abs] using PiLp.norm_apply_le (latticeVector z) k
  calc
    _ ≤ |κ z| * ‖latticeVector z‖ ^ 2 := by
      rw [abs_mul, abs_mul, pow_two, ← mul_assoc]
      gcongr <;> apply h
    _ ≤ _ := (momentWeight_le κ z).1

private theorem form_moment_exact {F : FormClass} {κ : Lattice → ℝ} (hκ : IsForm F κ)
    (i j : Fin 2) :
    (∑' z : Lattice, κ z * (z i : ℝ) * (z j : ℝ)) + (if i = j then 2 else 0) = 0 := by
  let e : Lattice ≃ Lattice :=
    { toFun := quarterTurn
      invFun := fun x => ![x 1, -x 0]
      left_inv := by intro x; funext k; fin_cases k <;> simp [quarterTurn]
      right_inv := by intro x; funext k; fin_cases k <;> simp [quarterTurn] }
  have h00 : (∑' z : Lattice, κ z * (z 0 : ℝ) * (z 0 : ℝ)) = -2 := by
    have h := DriftFiniteSide.form_affine_one hκ
    unfold driftAffine at h
    rw [show (∑' z : Lattice, κ z * (z 0 : ℝ) * (z 0 : ℝ)) =
      ∑' z : Lattice, (z 0 : ℝ) ^ 2 * κ z from tsum_congr fun _ => by ring]
    linarith
  have h11 : (∑' z : Lattice, κ z * (z 1 : ℝ) * (z 1 : ℝ)) = -2 := by
    rw [← h00, ← e.tsum_eq (fun z => κ z * (z 0 : ℝ) * (z 0 : ℝ))]
    apply tsum_congr
    intro z
    change _ = κ (quarterTurn z) * ((-(z 1) : ℤ) : ℝ) * ((-(z 1) : ℤ) : ℝ)
    rw [hκ.turn, Int.cast_neg]
    ring
  have h01 : (∑' z : Lattice, κ z * (z 0 : ℝ) * (z 1 : ℝ)) = 0 := by
    let g := fun z : Lattice => κ z * (z 0 : ℝ) * (z 1 : ℝ)
    have h (z : Lattice) : g (e z) = -g z := by
      change κ (quarterTurn z) * ((-(z 1) : ℤ) : ℝ) * (z 0 : ℝ) = _
      rw [hκ.turn, Int.cast_neg]
      dsimp [g]
      ring
    have hh := e.tsum_eq g
    simp only [h, tsum_neg] at hh
    change (∑' z, g z) = 0
    linarith
  have h10 : (∑' z : Lattice, κ z * (z 1 : ℝ) * (z 0 : ℝ)) = 0 := by
    rw [← h01]
    exact tsum_congr fun _ => mul_right_comm _ _ _
  fin_cases i <;> fin_cases j <;> norm_num [h00, h11, h01, h10]

/-- A common third moment and folded entry bound, with a quantitative second moment error. -/
theorem reference_bounds (F : FormClass) {h CL : ℝ} (hh : 0 < h) (hCL : 0 < CL) :
    ∃ M J a : ℝ, 0 < M ∧ 0 < J ∧ 0 < a ∧
      ∀ {b : ℝ} {κ κ₀ : Lattice → ℝ}, 1 ≤ b → ReferenceBound F h CL b κ κ₀ →
        (∀ z, κ (-z) = κ z) ∧ (∑' z, κ z) = 0 ∧
        Summable (fun z => |κ z| * (1 + (stepNorm z : ℝ)) ^ 3) ∧
        (∑' z, |κ z| * (1 + (stepNorm z : ℝ)) ^ 3) ≤ M ∧
        (∀ i j : Fin 2, |(∑' z : Lattice, κ z * (z i : ℝ) * (z j : ℝ)) +
          (if i = j then 2 else 0)| ≤ M / b) ∧
        ∀ (R : ℕ) [NeZero R] (x y : Site R R),
          |planeFold R (convKer κ) x y| ≤ J * Real.exp (-a * siteDist x y) := by
  obtain ⟨c, B, _, hB, hfree⟩ := free_planeForm F
  let a := min (F.rate / 8 / 2) (h / 2)
  have ha : 0 < a := lt_min (by linarith [F.rate_pos]) (half_pos hh)
  obtain ⟨J, hJ, hfold⟩ := PredReference.fold_entry_decay ha
  let W := fun z : Lattice => (1 + (stepNorm z : ℝ)) ^ 3 * Real.exp (-a * stepNorm z)
  have hW : Summable W := cubic_exp_summable ha
  have hW0 : 0 ≤ ∑' z, W z := tsum_nonneg fun _ => by dsimp [W]; positivity
  let M := (B + CL) * (1 + ∑' z, W z)
  refine ⟨M, J * (B + CL), a, by dsimp [M]; positivity, by positivity, ha, ?_⟩
  intro b κ κ₀ hb H
  have hb' : 0 < b := by linarith
  have P := pair_of_reference hh (div_nonneg hCL.le hb'.le) H
  have hdec (z : Lattice) : |κ₀ z| ≤ B * Real.exp (-a * stepNorm z) := by
    have hz := (hfree κ₀ H.1).2.2.1 z 0
    simp only [convKer, zero_sub, sub_zero, P.even₀] at hz
    refine hz.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hB.le)
    have ha' : a ≤ F.rate / 8 / 2 := min_le_left _ _
    nlinarith [mul_le_mul_of_nonneg_right ha' (show (0 : ℝ) ≤ stepNorm z by positivity)]
  have hdiff (z : Lattice) : |(κ - κ₀) z| ≤ CL / b * Real.exp (-a * stepNorm z) := by
    refine (P.entry z).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity))
    have ha' : a ≤ h / 2 := min_le_right _ _
    nlinarith [mul_le_mul_of_nonneg_right ha' (show (0 : ℝ) ≤ stepNorm z by positivity)]
  have hk (z : Lattice) : |κ z| ≤ (B + CL) * Real.exp (-a * stepNorm z) := by
    rw [show κ z = (κ - κ₀) z + κ₀ z by simp]
    refine (abs_add_le _ _).trans ((add_le_add (hdiff z) (hdec z)).trans ?_)
    rw [← add_mul]
    exact mul_le_mul_of_nonneg_right (by linarith [div_le_self hCL.le hb]) (Real.exp_nonneg _)
  have hdom {k : Lattice → ℝ} {C : ℝ}
      (hd : ∀ z, |k z| ≤ C * Real.exp (-a * stepNorm z)) (z : Lattice) :
      |k z| * (1 + (stepNorm z : ℝ)) ^ 3 ≤ C * W z :=
    (mul_le_mul_of_nonneg_right (hd z) (by positivity)).trans_eq (by dsimp [W]; ring)
  have hsum := (hW.mul_left (B + CL)).of_nonneg_of_le (fun _ => by positivity) (hdom hk)
  refine ⟨P.even, P.mass, hsum, ?_, ?_, fun R _ => hfold (by positivity) hk⟩
  · refine (hsum.tsum_le_tsum (hdom hk) (hW.mul_left (B + CL))).trans ?_
    rw [tsum_mul_left]
    dsimp [M]
    gcongr
    linarith
  intro i j
  have hs {k : Lattice → ℝ} {C : ℝ} (hC : 0 ≤ C)
      (hd : ∀ z, |k z| ≤ C * Real.exp (-a * stepNorm z)) :
      Summable (fun z => k z * (z i : ℝ) * (z j : ℝ)) :=
    (hW.mul_left C).of_norm_bounded fun z =>
      (coordinate_moment_le k i j z).trans (weighted_moment_mono hC hd z)
  have hdiffsum := hs (by positivity) hdiff
  rw [show (∑' z : Lattice, κ z * (z i : ℝ) * (z j : ℝ)) =
      (∑' z : Lattice, (κ - κ₀) z * (z i : ℝ) * (z j : ℝ)) +
      ∑' z : Lattice, κ₀ z * (z i : ℝ) * (z j : ℝ) by
    rw [← hdiffsum.tsum_add (hs hB.le hdec)]
    exact tsum_congr fun z => by simp [Pi.sub_apply]; ring,
    add_assoc, form_moment_exact H.1, add_zero]
  have hbound := tsum_of_norm_bounded
    (f := fun z : Lattice => (κ - κ₀) z * (z i : ℝ) * (z j : ℝ))
    (hW.mul_left (CL / b)).hasSum fun z => by
      rw [Real.norm_eq_abs]
      exact (coordinate_moment_le (κ - κ₀) i j z).trans
        (weighted_moment_mono (by positivity) hdiff z)
  rw [Real.norm_eq_abs, tsum_mul_left] at hbound
  refine hbound.trans ?_
  rw [mul_comm, ← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ hb'.le
  dsimp [M]
  nlinarith [mul_nonneg hB.le hW0]

end
end SigmaModel.DelCompactProfileEnergy
