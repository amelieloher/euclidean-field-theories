module

public import SigmaModel.Statements.Lift.Assembly

/-! Numerical part of the preliminary estimate (L4260–L4264). -/

public section

namespace SigmaModel.LiftPreliminary

/-- A squared backward recurrence with a cubic logarithmic weight budget yields
the preliminary growth estimate, with constant independent of the horizon. -/
theorem preliminary_gronwall (C D : ℝ) (hC : 0 < C) (hD : 0 < D)
    (G w V : ℕ → ℝ) (a : ℝ) (k : ℕ)
    (ha : 0 ≤ a) (hG : ∀ i ≤ k, 0 ≤ G i) (hw : ∀ j, 0 ≤ w j)
    (hV : ∀ i ≤ k, 0 ≤ V i)
    (hRec : ∀ i ≤ k, G i ^ 2 ≤ C * a ^ 2 + C *
      ∑ j ∈ Finset.Ico i k, w j * G (j+1)^2)
    (hBudget : ∀ i ≤ k, (∑ j ∈ Finset.Ico i k, w j) ≤ D * V i) :
    ∀ i ≤ k, G i ≤ (1+C+C*D) * Real.exp ((1+C+C*D) * V i) * a := by
  intro i hi
  let R := 1+C+C*D
  have hR : 1 ≤ R := by dsimp [R]; linarith [mul_nonneg hC.le hD.le]
  have hR' : 0 ≤ R := zero_le_one.trans hR
  have hCD : C * D ≤ 2 * R := by dsimp [R]; nlinarith
  have hRC : C ≤ R^2 := by dsimp [R]; nlinarith [mul_nonneg hC.le hD.le]
  have H := liftBackwardGronwall (fun j => G j ^ 2) (fun j => C*w j)
    (C*a^2) i k hi (fun _ => sq_nonneg _) (fun j => mul_nonneg hC.le (hw j))
    (fun j hj => by
      simpa only [mul_assoc, ← Finset.mul_sum] using hRec j hj)
  have H' : G i^2 ≤ C*a^2 * Real.exp ((C*D)*V i) := by
    apply H.trans
    rw [← Finset.mul_sum]
    apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr _) (by positivity)
    calc
      C * ∑ j ∈ Finset.Ico i k, w j ≤ C * (D*V i) :=
        mul_le_mul_of_nonneg_left (hBudget i hi) hC.le
      _ = _ := by ring
  apply (sq_le_sq₀ (hG i hi) (by positivity : 0 ≤ R*Real.exp (R*V i)*a)).mp
  calc
    _ ≤ C*a^2 * Real.exp ((C*D)*V i) := H'
    _ ≤ R^2*a^2 * Real.exp ((2*R)*V i) :=
      mul_le_mul
        (mul_le_mul_of_nonneg_right hRC (sq_nonneg _))
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hCD (hV i hi)))
        (Real.exp_nonneg _) (by positivity)
    _ = (R * Real.exp (R*V i) * a)^2 := by
      rw [show (2*R)*V i = R*V i + R*V i by ring, Real.exp_add]
      ring

end SigmaModel.LiftPreliminary
