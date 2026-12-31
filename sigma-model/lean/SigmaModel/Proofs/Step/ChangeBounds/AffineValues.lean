module

public import SigmaModel.Proofs.Step.ChangeBounds.Affine
public import SigmaModel.Proofs.Step.ChangeBounds.Star

/-! Value majorants for the counterterms and their affine mask changes (L2116–L2135). -/

public section

namespace SigmaModel.ChangeBudget

open Classical

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ} (R : Restoration 𝕜 n)

/-- The first two summands of the restoration change at a smooth key. -/
@[expose] noncomputable def affineKeyChange (Y : Lattice) (P : Finset Lattice)
    (E : Finset (EdgeOf Lattice)) (V : Config Lattice n) : 𝕜 :=
  R.testValue (R.raw Y P E) * (1 - Periods.plane.short R.u E V) +
    ∑ μ, R.slopeRest μ Y P E * (axisSquare μ Y V : 𝕜) *
      (Periods.plane.short R.u (R.star Y) V - Periods.plane.short R.u E V)

/-- The raw coefficients for a key, and the energy coefficients at that key,
provide separate aligned-value, affine and short-value bounds. -/
structure KeyValues (Y : Lattice) (P : Finset Lattice) (E : Finset (EdgeOf Lattice))
    (a b : ℝ) : Prop where
  a_nonneg : 0 ≤ a
  b_nonneg : 0 ≤ b
  value : ‖R.testValue (R.raw Y P E)‖ ≤ a
  rawSlope : ∀ μ, ‖R.testSlope μ Y (R.raw Y P E)‖ ≤ a / R.u ^ 2
  energySlope : ∀ μ, ‖R.testSlope μ Y (R.energyRaw Y P E)‖ ≤ b / R.u ^ 2
  rawUnits : R.raw Y P E ≠ 0 → ∀ μ, (Y, μ) ∈ E ∧ (Y - unitStep μ, μ) ∈ E

private theorem slope_units {Y : Lattice} {P : Finset Lattice} {E : Finset (EdgeOf Lattice)}
    {a b : ℝ} (h : KeyValues R Y P E a b) {μ : Fin 2} (hne : R.slopeRest μ Y P E ≠ 0) :
    (Y, μ) ∈ E ∧ (Y - unitStep μ, μ) ∈ E := by
  by_contra hbad
  have hraw : R.raw Y P E = 0 := by
    by_contra hn
    exact hbad (h.rawUnits hn μ)
  have hen : R.energyRaw Y P E = 0 := by
    by_contra hn
    exact hbad (energyRaw_units R Y P E hn μ)
  apply hne
  simp [Restoration.slopeRest, Restoration.testSlope, hraw, hen]

private theorem slope_axis {Y : Lattice} {P : Finset Lattice} {E : Finset (EdgeOf Lattice)}
    {a b : ℝ} (h : KeyValues R Y P E a b) (hu : 0 < R.u) (μ : Fin 2) (V : Config Lattice n)
    (hV : Periods.plane.Short R.u E V ∨ Periods.plane.Short R.u (R.star Y) V) :
    ‖R.slopeRest μ Y P E * (axisSquare μ Y V : 𝕜)‖ ≤ a + ‖R.shift‖ * b := by
  by_cases hz : R.slopeRest μ Y P E = 0
  · rw [hz, zero_mul, norm_zero]
    exact add_nonneg h.a_nonneg (mul_nonneg (norm_nonneg _) h.b_nonneg)
  have haxis : ‖(axisSquare μ Y V : 𝕜)‖ ≤ R.u ^ 2 := by
    rcases hV with hV | hV
    · exact axisSquare_short μ Y V (hV _ (slope_units R h hz).1)
        (hV _ (slope_units R h hz).2)
    · exact axisSquare_short μ Y V (hV _ (star_units R Y μ).1)
        (hV _ (star_units R Y μ).2)
  have hs : ‖R.slopeRest μ Y P E‖ ≤ (a + ‖R.shift‖ * b) / R.u ^ 2 := by
    unfold Restoration.slopeRest
    calc
      _ ≤ ‖R.testSlope μ Y (R.raw Y P E)‖ +
        ‖R.shift‖ * ‖R.testSlope μ Y (R.energyRaw Y P E)‖ := by
          rw [← norm_mul]
          exact norm_sub_le _ _
      _ ≤ a / R.u ^ 2 + ‖R.shift‖ * (b / R.u ^ 2) :=
        add_le_add (h.rawSlope μ) (mul_le_mul_of_nonneg_left (h.energySlope μ) (norm_nonneg _))
      _ = _ := by ring
  rw [norm_mul]
  calc
    _ ≤ ((a + ‖R.shift‖ * b) / R.u ^ 2) * R.u ^ 2 :=
      mul_le_mul hs haxis (norm_nonneg _) (norm_nonneg _ |>.trans hs)
    _ = _ := div_mul_cancel₀ _ (pow_ne_zero 2 hu.ne')

/-- On the short test, the counterterm's value is controlled by the raw and energy
jet majorants and the polynomial value majorant. -/
theorem counter_value {Y : Lattice} {P : Finset Lattice} {E : Finset (EdgeOf Lattice)}
    {a b c : ℝ} (h : KeyValues R Y P E a b) (hu : 0 < R.u) (V : Config Lattice n)
    (hV : Periods.plane.Short R.u E V) (he : ‖R.energyRaw Y P E V‖ ≤ b)
    (hp : ‖R.polyRaw R.strength Y P E V‖ ≤ c) :
    ‖R.counter Y P E V‖ ≤ 3 * a + 3 * ‖R.shift‖ * b + c := by
  have hs : ‖∑ μ, R.slopeRest μ Y P E * (axisSquare μ Y V : 𝕜)‖ ≤
      2 * (a + ‖R.shift‖ * b) := by
    refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ _ : Fin 2, (a + ‖R.shift‖ * b) := Finset.sum_le_sum fun μ _ =>
        slope_axis R h hu μ V (Or.inl hV)
      _ = _ := by simp [mul_add]
  unfold Restoration.counter
  calc
    _ ≤ (‖R.testValue (R.raw Y P E)‖ +
        ‖∑ μ, R.slopeRest μ Y P E * (axisSquare μ Y V : 𝕜)‖) +
        ‖R.shift * R.energyRaw Y P E V‖ + ‖R.polyRaw R.strength Y P E V‖ :=
      (norm_add_le _ _).trans (add_le_add
        ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)) le_rfl)
    _ ≤ _ := by
      rw [norm_mul]
      linarith [h.value, hs, mul_le_mul_of_nonneg_left he (norm_nonneg R.shift)]

/-- The aligned-value unmasking and the affine mask exchange are bounded on all outputs. -/
theorem affine_value {Y : Lattice} {P : Finset Lattice} {E : Finset (EdgeOf Lattice)}
    {a b : ℝ} (h : KeyValues R Y P E a b) (hu : 0 < R.u) (V : Config Lattice n) :
    ‖affineKeyChange R Y P E V‖ ≤ 3 * a + 2 * ‖R.shift‖ * b := by
  have hc : ‖(1 : 𝕜) - Periods.plane.short R.u E V‖ ≤ 1 := by
    unfold Periods.short
    split <;> simp
  have hs (μ : Fin 2) :
      ‖R.slopeRest μ Y P E * (axisSquare μ Y V : 𝕜) *
        (Periods.plane.short R.u (R.star Y) V - Periods.plane.short R.u E V)‖ ≤
        a + ‖R.shift‖ * b := by
    have hp := add_nonneg h.a_nonneg (mul_nonneg (norm_nonneg R.shift) h.b_nonneg)
    by_cases hE : Periods.plane.Short R.u E V <;>
      by_cases hstar : Periods.plane.Short R.u (R.star Y) V
    · simpa [Periods.short, hE, hstar] using hp
    · simpa [Periods.short, hE, hstar] using slope_axis R h hu μ V (Or.inl hE)
    · simpa [Periods.short, hE, hstar] using slope_axis R h hu μ V (Or.inr hstar)
    · simpa [Periods.short, hE, hstar] using hp
  unfold affineKeyChange
  refine (norm_add_le _ _).trans ?_
  have hv : ‖R.testValue (R.raw Y P E) * (1 - Periods.plane.short R.u E V)‖ ≤ a := by
    rw [norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) hc).trans h.value
  have hsum : ‖∑ μ, R.slopeRest μ Y P E * (axisSquare μ Y V : 𝕜) *
      (Periods.plane.short R.u (R.star Y) V - Periods.plane.short R.u E V)‖ ≤
      2 * (a + ‖R.shift‖ * b) := by
    refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ _ : Fin 2, (a + ‖R.shift‖ * b) := Finset.sum_le_sum fun μ _ => hs μ
      _ = _ := by simp [mul_add]
  linarith

end SigmaModel.ChangeBudget



