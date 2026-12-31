module

public import SigmaModel.Proofs.Tools.TorusDist.Sums
public import SigmaModel.Proofs.Tools.TorusDist.Distance
public import SigmaModel.Proofs.Tools.Chain.Scales

/-! Uniform radial moments and scale absorption for LiftOneEdge (L4048). -/

public section

namespace SigmaModel.LiftEdge

open Filter

/-- Polynomial distances are bounded by an arbitrarily small positive exponential rate. -/
theorem pow_le_exp {a : ℝ} (ha : 0 < a) (m : ℕ) (d : ℝ) (hd : 0 ≤ d) :
    (1 + d) ^ m ≤ (m.factorial : ℝ) / a ^ m * Real.exp a * Real.exp (a * d) := by
  have hh := Real.pow_div_factorial_le_exp (a * (1 + d)) (by positivity) m
  have hh' := (div_le_iff₀ (by positivity : 0 < (m.factorial : ℝ))).mp hh
  rw [mul_pow] at hh'
  calc
    _ ≤ (Real.exp (a * (1 + d)) * m.factorial) / a ^ m :=
      (le_div_iff₀ (pow_pos ha _)).mpr (by simpa [mul_comm] using hh')
    _ = _ := by
      rw [show a * (1 + d) = a + a * d by ring, Real.exp_add]
      ring

/-- Uniform polynomial moments of an exponential distance kernel on finite quotients. -/
theorem radial_mass {a : ℝ} (ha : 0 < a) (m : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {G : Type} [AddCommGroup G] [Fintype G]
      (T : Periods G) (x : G), ∑ y, Real.exp (-a * T.dist x y) * (1 + T.dist x y) ^ m ≤ C := by
  obtain ⟨C, hC, hsum⟩ := Tools.sum_exp_dist (half_pos ha)
  let B := (m.factorial : ℝ) / (a / 2) ^ m * Real.exp (a / 2)
  refine ⟨B * C, by dsimp [B]; positivity, ?_⟩
  intro G _ _ T x
  calc
    _ ≤ ∑ y, B * Real.exp (-(a / 2) * T.dist x y) := by
      apply Finset.sum_le_sum
      intro y _
      let d := T.dist x y
      calc
        _ ≤ Real.exp (-a * d) * (B * Real.exp (a / 2 * d)) :=
          mul_le_mul_of_nonneg_left (pow_le_exp (half_pos ha) m d (Tools.dist_nonneg _ _ _))
            (Real.exp_nonneg _)
        _ = _ := by rw [mul_left_comm, ← Real.exp_add]; congr 2; ring
    _ = _ := Finset.mul_sum .. |>.symm
    _ ≤ _ := mul_le_mul_of_nonneg_left (hsum T x) (by dsimp [B]; positivity)

end SigmaModel.LiftEdge
