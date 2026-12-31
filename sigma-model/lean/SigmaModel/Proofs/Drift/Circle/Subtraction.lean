module

public import SigmaModel.Proofs.Drift.Circle.Circle
public import SigmaModel.Proofs.Bg.Lattice.GreenBounds.EnergyAsymptotics

/-! # Circle area subtraction, L2578–L2591 -/

public section

namespace SigmaModel

open scoped Matrix

private noncomputable def edgeFourthSum (s : ℕ) [NeZero s] : ℝ :=
  let D := Bg.siteGradient s s
  let G : Matrix (Site s s) (Site s s) ℝ := fun x y => Bg.torusGreen (y - x)
  ∑ e, ∑ f, (D * G * Dᵀ) e f ^ 4

private noncomputable def planeFourthRow (i : Fin 2) : ℝ :=
  ∑' f : Bg.Lattice × Fin 2, Bg.greenDiff [(i, false), (f.2, true)] Bg.planeGreen f.1 ^ 4

private theorem edgeFourthSum_area :
    ∃ K : ℝ, 0 < K ∧ ∀ (s : ℕ) [NeZero s], 3 ≤ s →
      |edgeFourthSum s - (s : ℝ) ^ 2 * ∑ i, planeFourthRow i| ≤ 2 * K := by
  obtain ⟨_, _, K, hK, hbound⟩ := Bg.GreenEnergyAsymptotics.proof
  refine ⟨K, hK, fun s _ hs => ?_⟩
  let D := Bg.siteGradient s s
  let G : Matrix (Site s s) (Site s s) ℝ := fun x y => Bg.torusGreen (y - x)
  let row : Site s s × Fin 2 → ℝ := fun e => ∑ f, (D * G * Dᵀ) e f ^ 4
  have hrow (e) : |row e - planeFourthRow e.2| ≤ K / (s : ℝ) ^ 2 :=
    (hbound s hs).1 e
  have hplane :
      (∑ e : Site s s × Fin 2, planeFourthRow e.2) =
        (s : ℝ) ^ 2 * ∑ i, planeFourthRow i := by
    rw [Fintype.sum_prod_type]
    simp [Site, pow_two, mul_assoc, mul_add]
  rw [← hplane]
  change |(∑ e, row e) - ∑ e : Site s s × Fin 2, planeFourthRow e.2| ≤ _
  rw [← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ e, |row e - planeFourthRow e.2| := Finset.abs_sum_le_sum_abs ..
    _ ≤ ∑ _ : Site s s × Fin 2, K / (s : ℝ) ^ 2 :=
      Finset.sum_le_sum fun e _ => hrow e
    _ = 2 * K := by
      have hn : (s : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne s
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
        nsmul_eq_mul, Nat.cast_mul]
      simp only [ZMod.card, Nat.cast_ofNat]
      field_simp

private theorem circleScalar_area (s : ℕ) [NeZero s] :
    |-(s : ℝ) ^ 2 * driftEdgeVariance s ^ 3 / 24 +
      ((s : ℝ) ^ 2 - 1) * driftEdgeVariance s ^ 2 / 16 - (s : ℝ) ^ 2 / 96| ≤ 1 := by
  have hv : 1 ≤ (s : ℝ) ^ 2 := by
    have hs : 1 ≤ (s : ℝ) := by exact_mod_cast NeZero.pos s
    nlinarith
  let v := (s : ℝ) ^ 2
  let u := v⁻¹
  have hv0 : v ≠ 0 := by positivity
  have hu0 : 0 ≤ u := by positivity
  have hu1 : u ≤ 1 := inv_le_one_of_one_le₀ hv
  have h :
      -v * ((1 - u) / 2) ^ 3 / 24 + (v - 1) * ((1 - u) / 2) ^ 2 / 16 -
        v / 96 = -1 / 32 + u / 32 - u ^ 2 / 96 := by
    dsimp [u]
    field_simp
    ring
  change |-v * ((1 - u) / 2) ^ 3 / 24 + (v - 1) * ((1 - u) / 2) ^ 2 / 16 -
    v / 96| ≤ 1
  rw [h, abs_le]
  constructor <;> nlinarith [sq_nonneg u, mul_nonneg hu0 (sub_nonneg.mpr hu1)]

/-- The planar contribution and the explicit area term cancel under doubling. -/
theorem DriftCircleSubtraction.proof : DriftCircleSubtraction.Stmt := by
  obtain ⟨K, hK, hb⟩ := edgeFourthSum_area
  let a : ℝ := 1 / 96 + (∑ i, planeFourthRow i) / 48
  have hside (s : ℕ) [NeZero s] (hs : 3 ≤ s) :
      |driftMicroB 1 s - (s : ℝ) ^ 2 * a| ≤ 1 + 2 * K / 48 := by
    have he := DriftCircle.proof s hs
    change driftMicroB 1 s = -(s : ℝ) ^ 2 * driftEdgeVariance s ^ 3 / 24 +
      ((s : ℝ) ^ 2 - 1) * driftEdgeVariance s ^ 2 / 16 + edgeFourthSum s / 48 at he
    rw [he]
    have hsplit :
        -(s : ℝ) ^ 2 * driftEdgeVariance s ^ 3 / 24 +
            ((s : ℝ) ^ 2 - 1) * driftEdgeVariance s ^ 2 / 16 + edgeFourthSum s / 48 -
            (s : ℝ) ^ 2 * a =
          (-(s : ℝ) ^ 2 * driftEdgeVariance s ^ 3 / 24 +
            ((s : ℝ) ^ 2 - 1) * driftEdgeVariance s ^ 2 / 16 - (s : ℝ) ^ 2 / 96) +
          (edgeFourthSum s - (s : ℝ) ^ 2 * ∑ i, planeFourthRow i) / 48 := by
      dsimp [a]
      ring
    rw [hsplit]
    refine (abs_add_le ..).trans (add_le_add (circleScalar_area s) ?_)
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 48)]
    exact div_le_div_of_nonneg_right (hb s hs) (by norm_num)
  refine ⟨5 * (1 + 2 * K / 48), by positivity, fun s _ _ hs => ?_⟩
  have hs' : 3 ≤ 2 * s := by omega
  have hsplit : 4 * driftMicroB 1 s - driftMicroB 1 (2 * s) =
      4 * (driftMicroB 1 s - (s : ℝ) ^ 2 * a) -
        (driftMicroB 1 (2 * s) - ((2 * s : ℕ) : ℝ) ^ 2 * a) := by
    push_cast
    ring
  rw [hsplit]
  rw [sub_eq_add_neg]
  refine (abs_add_le ..).trans ?_
  rw [abs_neg]
  rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
  linarith [hside (2 * s) hs', mul_le_mul_of_nonneg_left (hside s hs) (by norm_num : (0 : ℝ) ≤ 4)]

end SigmaModel
