module

public import SigmaModel.Proofs.Step.Exact.EnergySeries

/-! Quartic coefficient of the energy for ModelTaylor (L1934, L2081–L2086).
The coefficient computation adapts sigma-model,
SigmaModel/Proofs/Step/Exact/EnergySeries.lean. -/

public section

namespace SigmaModel.ModelTaylorAux

open Classical FormalContraction

private theorem spin_explicit (Y : Lattice) (a : Leg Lattice Lattice) :
    outSpin Y a =
      (if a = .pole then
        1 - (formalG : Formal Lattice Lattice)^2 * PowerSeries.C
          ((1/2 : ℝ) • letter (.out Y) (.out Y)) -
        formalG^4 * PowerSeries.C ((1/8 : ℝ) • letter (.out Y) (.out Y)^2) -
        formalG^6 * PowerSeries.C ((1/16 : ℝ) • letter (.out Y) (.out Y)^3)
      else 0) + if a = .out Y then formalG else 0 := by
  unfold outSpin formalSqrt
  by_cases ha : a = .pole
  · subst a
    simp [legVec]
    simp only [Algebra.smul_def, PowerSeries.algebraMap_apply, map_mul, map_pow]
    ring
  · by_cases hb : a = .out Y
    · subst a
      simp [legVec]
    · simp [legVec, ha, hb, Pi.single_eq_of_ne]

private theorem spin_two (Y : Lattice) (a : Leg Lattice Lattice) :
    PowerSeries.coeff 2 (outSpin Y a) =
      if a = .pole then -(1/2 : ℝ) • letter (.out Y) (.out Y) else 0 := by
  rw [spin_explicit]
  by_cases ha : a = .pole
  · subst a
    simp [formalG]
  · by_cases hb : a = .out Y
    · subst a
      simp [formalG, PowerSeries.coeff_X]
    · simp [ha, hb]

private theorem spin_three (Y : Lattice) (a : Leg Lattice Lattice) :
    PowerSeries.coeff 3 (outSpin Y a) = 0 := by
  rw [spin_explicit]
  by_cases ha : a = .pole
  · subst a
    simp [formalG]
  · by_cases hb : a = .out Y
    · subst a
      simp [formalG, PowerSeries.coeff_X]
    · simp [ha, hb]

private theorem dual_coeff (I : FormalInput Lattice Lattice) (r : RowOf Lattice)
    (a : Leg Lattice Lattice) (j : ℕ) :
    PowerSeries.coeff j (I.dual r a) =
      gramSum fun Y => I.rows' r Y • PowerSeries.coeff j (outSpin Y a) := by
  simp [FormalInput.dual, kerVec, coeff_formalSum]

private theorem dual_zero (I : FormalInput Lattice Lattice) (r : RowOf Lattice)
    (hm : ∑' Y, I.rows' r Y = 0) (a : Leg Lattice Lattice) :
    PowerSeries.coeff 0 (I.dual r a) = 0 := by
  have h (Y : Lattice) (b : Leg Lattice Lattice) :
      PowerSeries.coeff 0 (outSpin Y b) = MvPowerSeries.C (if b = .pole then 1 else 0) := by
    rw [outSpin_zero]
    split_ifs <;> simp
  rw [FormalInput.dual, coeff_kerVec_const _ _ _ _ h]
  split_ifs <;> simp [hm]

private theorem dual_three (I : FormalInput Lattice Lattice) (r : RowOf Lattice)
    (a : Leg Lattice Lattice) : PowerSeries.coeff 3 (I.dual r a) = 0 := by
  rw [dual_coeff]
  simp [spin_three, gramSum_zero]

/-- The quadratic pole coefficient of the output row in tangent coordinates. -/
@[expose] noncomputable def normalRow (I : FormalInput Lattice Lattice) (r : RowOf Lattice) :
    Gram Lattice Lattice :=
  gramSum fun Y => I.rows' r Y • (-(1/2 : ℝ) • letter (.out Y) (.out Y))

private theorem dual_two (I : FormalInput Lattice Lattice) (r : RowOf Lattice)
    (a : Leg Lattice Lattice) :
    PowerSeries.coeff 2 (I.dual r a) = if a = .pole then normalRow I r else 0 := by
  rw [dual_coeff]
  by_cases ha : a = .pole <;> simp [ha, spin_two, gramSum_zero, normalRow]

private theorem dot_term_coeff (U : FormalVec Lattice Lattice) (j : ℕ)
    (p : Leg Lattice Lattice × Leg Lattice Lattice) :
    PowerSeries.coeff j (U p.1 * U p.2 * PowerSeries.C (letter p.1 p.2)) =
      (∑ q ∈ Finset.antidiagonal j,
        PowerSeries.coeff q.1 (U p.1) * PowerSeries.coeff q.2 (U p.2)) * letter p.1 p.2 := by
  rw [PowerSeries.coeff_mul_C, PowerSeries.coeff_mul]

private theorem row_four_term (I : FormalInput Lattice Lattice) (r : RowOf Lattice)
    (hm : ∑' Y, I.rows' r Y = 0) (p : Leg Lattice Lattice × Leg Lattice Lattice) :
    PowerSeries.coeff 4 (I.dual r p.1 * I.dual r p.2 *
      PowerSeries.C (letter p.1 p.2)) =
      if p = (.pole, .pole) then (normalRow I r)^2 else 0 := by
  rw [dot_term_coeff, Finset.sum_eq_single (2,2)]
  · obtain ⟨a,b⟩ := p
    simp only [dual_two]
    by_cases ha : a = .pole <;> by_cases hb : b = .pole
    · subst a; subst b
      simp [letter, letterPoly, pow_two]
    all_goals simp [ha, hb]
  · intro q hq hne
    have hsum := Finset.mem_antidiagonal.mp hq
    have hc : q.1 = 0 ∨ q.2 = 0 ∨ q.1 = 3 ∨ q.2 = 3 := by
      rcases q with ⟨x,y⟩
      have hn : ¬ (x = 2 ∧ y = 2) := fun hh => hne (Prod.ext hh.1 hh.2)
      omega
    rcases hc with hh | hh | hh | hh
    · rw [hh, dual_zero I r hm, zero_mul]
    · rw [hh, dual_zero I r hm, mul_zero]
    · rw [hh, dual_three I r, zero_mul]
    · rw [hh, dual_three I r, mul_zero]
  · simp

/-- The quartic energy coefficient is the square of the quadratic normal component of the row. -/
theorem row_energy_four (I : FormalInput Lattice Lattice) (r : RowOf Lattice)
    (hm : ∑' Y, I.rows' r Y = 0) :
    PowerSeries.coeff 4 (formalDot (I.dual r) (I.dual r)) = (normalRow I r)^2 := by
  rw [formalDot, coeff_formalSum]
  simp only [row_four_term I r hm]
  ext m
  change (∑' p : Leg Lattice Lattice × Leg Lattice Lattice,
      MvPowerSeries.coeff m (if p = (.pole, .pole) then (normalRow I r)^2 else 0)) = _
  rw [tsum_eq_single (.pole, .pole)]
  · simp
  · intro p hp
    simp [hp]

/-- The quartic energy at zero is a sum of the squares of the quadratic normal rows. -/
theorem energy_four (I : FormalInput Lattice Lattice) (hm : ∀ r, ∑' Y, I.rows' r Y = 0) :
    I.energyCoef 4 = (1/2 : ℝ) • gramSum fun r =>
      I.bondWeight 0 r • (normalRow I r)^2 := by
  unfold FormalInput.energyCoef FormalInput.energyAt
  rw [PowerSeries.coeff_smul, coeff_formalSum]
  simp only [PowerSeries.coeff_smul]
  change (1/2 : ℝ) • gramSum (fun r => I.bondWeight 0 r •
    PowerSeries.coeff 4 (formalDot (I.dual r) (I.dual r))) = _
  simp only [row_energy_four I _ (hm _)]

end SigmaModel.ModelTaylorAux
