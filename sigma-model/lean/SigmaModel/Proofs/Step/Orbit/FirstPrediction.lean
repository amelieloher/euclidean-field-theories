module

public import SigmaModel.Proofs.Step.Orbit.PredictionAction
public import SigmaModel.Proofs.Step.Orbit.PredictorJets

/-! The first derivative of a relative prediction gains one inverse grid side (L1833–L1839). -/

public section

namespace SigmaModel.Orbit

open FarPrediction
open scoped Matrix

/-- A difference of prediction rows acting on a rotated output field, expressed in
displacement coordinates, gains one inverse side in its first derivative. -/
theorem first_prediction_derivative (n : ℕ) (c B : ℝ) (hc : 0 < c) (hB : 0 < B) :
    ∃ C : ℝ, 0 < C ∧ ∀ (g : StepGrid), g.IsLawful → ∀ P : Lattice → Lattice → ℝ,
      (∀ ds : List (Fin 2), ds.length ≤ 3 → ∀ (x : Lattice) (S : Finset Lattice),
        ∑ Y ∈ S, Real.exp (c * (g.centreDist x Y / g.side)) *
          |latticeDiff ds (fun x => P x Y) x| ≤ B / (g.side : ℝ) ^ ds.length) →
      ∀ (o r : Lattice) (m : ℕ), m ≤ 8 → ∀ (u : ℝ), 0 ≤ u →
      ∀ (A : Fin m → Lattice → Skew n) (V : Config Lattice n),
        let a := predArray g P o r
        let w := fun z => u * (1 + euclNorm z) ^ 8
        (∀ i j v, ‖Matrix.toEuclideanLin (A j i : Matrix (Fin n) (Fin n) ℝ) v‖ ≤
          w i * ‖v‖) →
        (∀ k ≤ 1, Summable fun i => |a i| * w i ^ k) →
        ‖iteratedFDeriv ℝ 1 (fun t => ∑' z, a z • (rotateSpins A t V z : Amb n)) 0‖ ≤
          C * u * (1 + euclNorm r) ^ 8 / g.side := by
  obtain ⟨σ, K, _, hK, h⟩ := PredictionArray.proof c B hc hB
  obtain ⟨J, hJ, hj⟩ := rotated_spin_bound n 1
  refine ⟨24 * K * J, by positivity, ?_⟩
  intro g hg P hP o r m hm u hu A V a w hA hs
  let w₀ : Lattice → ℝ := fun z => (1 + euclNorm z) ^ 8
  let v (z : Lattice) := iteratedFDeriv ℝ 1 (fun t => (rotateSpins A t V z : Amb n)) 0
  have hw₀ (z : Lattice) : 0 ≤ w₀ z := by dsimp [w₀]; positivity
  have hv (z : Lattice) : ‖v z‖ ≤ (8 * J * u) * w₀ z := by
    have hrot := (hj A V z).2 (w z) (by dsimp [w]; positivity) (hA z) 0 1 le_rfl
    have hm' : (m : ℝ) ≤ 8 := by exact_mod_cast hm
    refine hrot.trans ?_
    simp only [pow_one]
    have hh := mul_le_mul_of_nonneg_left hm' (zero_le_one.trans hJ)
    dsimp [w, w₀]
    calc
      _ ≤ J * 8 * (u * (1 + euclNorm z) ^ 8) :=
        mul_le_mul_of_nonneg_right hh (by positivity)
      _ = _ := by ring
  have hrow (S : Finset Lattice) := h g hg P hP w₀ (Or.inl rfl) o r S
  obtain ⟨h₁, h₁b⟩ := weighted_action_bound hw₀ (by positivity : 0 ≤ 8 * J * u)
    (fun S => (hrow S).1) hv
  obtain ⟨h₂, h₂b⟩ := weighted_action_bound hw₀ (by positivity : 0 ≤ 8 * J * u)
    (fun S => (hrow S).2.1) hv
  obtain ⟨h₃, h₃b⟩ := weighted_action_bound hw₀ (by positivity : 0 ≤ 8 * J * u)
    (fun S => (hrow S).2.2) hv
  rw [predictor_iteratedFDeriv (fun z => by dsimp [w]; positivity) hs A V hA 0 1 le_rfl]
  change ‖∑' z, a z • v z‖ ≤ _
  have he :
      (∑' z, a z • v z) =
        (∑' z, predLinear g P o r z • v z) +
        (∑' z, predQuadratic g P o r z • v z) +
        (∑' z, (a z - predLinear g P o r z - predQuadratic g P o r z) • v z) := by
    rw [← Summable.tsum_add h₁ h₂, ← Summable.tsum_add (h₁.add h₂) h₃]
    congr 1
    funext z
    rw [← add_smul, ← add_smul]
    congr 1
    ring
  rw [he]
  have hside : (1 : ℝ) ≤ g.side := by exact_mod_cast hg.side_pos
  have hr : 0 ≤ euclNorm r := Real.sqrt_nonneg _
  have hw1 : 1 ≤ 1 + euclNorm r := by linarith
  have hwr (k : ℕ) (hk : k ≤ 8) : euclNorm r ^ k ≤ w₀ r := by
    exact (pow_le_pow_left₀ hr (by linarith : euclNorm r ≤ 1 + euclNorm r) k).trans
      (pow_le_pow_right₀ hw1 hk)
  have h₁' : euclNorm r / (g.side : ℝ) ≤ w₀ r / g.side := by
    exact div_le_div_of_nonneg_right (by simpa using hwr 1 (by decide)) (by positivity)
  have h₂' : (euclNorm r / (g.side : ℝ)) ^ 2 ≤ w₀ r / g.side := by
    rw [div_pow]
    exact (div_le_div_of_nonneg_right (hwr 2 (by decide)) (by positivity)).trans
      (div_le_div_of_nonneg_left (hw₀ r) (by positivity) (le_self_pow₀ hside (by decide)))
  have h₃' : w₀ r / (g.side : ℝ) ^ 3 ≤ w₀ r / g.side :=
    div_le_div_of_nonneg_left (hw₀ r) (by positivity) (le_self_pow₀ hside (by decide))
  calc
    _ ≤ K * (euclNorm r / g.side) * (8 * J * u) +
        K * (euclNorm r / g.side) ^ 2 * (8 * J * u) +
        K * w₀ r / (g.side : ℝ) ^ 3 * (8 * J * u) :=
      (norm_add_le _ _).trans (add_le_add
        ((norm_add_le _ _).trans (add_le_add h₁b h₂b)) h₃b)
    _ ≤ K * (w₀ r / g.side) * (8 * J * u) +
        K * (w₀ r / g.side) * (8 * J * u) +
        K * (w₀ r / g.side) * (8 * J * u) := by
      rw [mul_div_assoc]
      gcongr
    _ = _ := by dsimp [w₀]; ring

end SigmaModel.Orbit
