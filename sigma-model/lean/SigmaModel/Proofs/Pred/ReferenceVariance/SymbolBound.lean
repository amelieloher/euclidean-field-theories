module

public import SigmaModel.Proofs.Obs.FreeStep.Taylor
public import SigmaModel.Proofs.Bg.Lattice.Green.Fourier

/-!
# Reciprocal reference dispersion
P2:L5461. The quadratic coefficient is one and the remaining
reciprocal error is bounded on the full momentum square. The trigonometric
estimate adapts `SigmaModel/Proofs/Bg/Lattice/Green/Diagonal.lean` in the
sigma-model repository.
-/

public section

namespace SigmaModel.Pred

open Finset FreeStep

private theorem sin_symbol_error (p : ℝ) :
    |p ^ 2 - 4 * Real.sin (p / 2) ^ 2| ≤ p ^ 4 / 12 := by
  have hsum : |p / 2 + Real.sin (p / 2)| ≤ 2 * |p / 2| := by
    calc
      _ ≤ |p / 2| + |Real.sin (p / 2)| := abs_add_le _ _
      _ ≤ _ := by linarith [Real.abs_sin_le_abs (x := p / 2)]
  rw [show p ^ 2 - 4 * Real.sin (p / 2) ^ 2 =
      4 * ((p / 2 - Real.sin (p / 2)) * (p / 2 + Real.sin (p / 2))) by ring,
    abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
  calc
    _ ≤ 4 * (|p / 2| ^ 3 / 6 * (2 * |p / 2|)) := by
      gcongr
      exact Real.abs_sub_sin_le _
    _ = (4 / 3) * |p / 2| ^ 4 := by ring
    _ = _ := by
      rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, sq_abs]
      ring

/-- Fourth order remainder for the lattice Laplacian, with global numerical constant. -/
theorem latticeSymbol_square_error (p : Fin 2 → ℝ) :
    |(∑ i, p i ^ 2) - latticeSymbol p| ≤ (∑ i, p i ^ 2)^2 / 12 := by
  have he (i : Fin 2) : 2 - 2 * Real.cos (p i) = 4 * Real.sin (p i / 2)^2 := by
    conv_lhs => rw [show p i = 2 * (p i / 2) by ring, Real.cos_two_mul_eq_one_sub]
    ring
  simp only [latticeSymbol, he]
  rw [← sum_sub_distrib]
  calc
    _ ≤ ∑ i, |p i ^ 2 - 4 * Real.sin (p i / 2)^2| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, p i ^ 4 / 12 := sum_le_sum fun i _ => sin_symbol_error (p i)
    _ ≤ _ := by
      simp only [Fin.sum_univ_two]
      nlinarith only [mul_nonneg (sq_nonneg (p 0)) (sq_nonneg (p 1))]

/-- Reciprocal bounds for a symbol with the reference relative perturbation estimate. -/
theorem reference_reciprocal (F : FormClass) {κ₀ : Lattice → ℝ} (hκ : IsForm F κ₀)
    (e : ℝ) (he : 0 ≤ e) (he' : e ≤ F.lower / 2)
    (p : Fin 2 → ℝ) (hp : ∀ j, |p j| ≤ Real.pi)
    (hq : 0 < ∑ j, p j ^ 2) (a : ℝ)
    (ha : |a - formSymbol κ₀ p| ≤ e * latticeSymbol p) :
    let q := ∑ j, p j ^ 2
    let d := F.lower * (4 / Real.pi^2) / 2
    let D := (max 0 F.upper + 1 / 12) / d
    d * q ≤ a ∧ a⁻¹ ≤ (1 + e / d) * q⁻¹ + D := by
  let q := ∑ j, p j ^ 2
  let d := F.lower * (4 / Real.pi^2) / 2
  let D := (max 0 F.upper + 1 / 12) / d
  have hq' : q ≠ 0 := ne_of_gt hq
  have hd : 0 < d := by have := F.lower_pos; dsimp [d]; positivity
  have hω := latticeSymbol_ge_square p hp
  have hω₀ : 0 ≤ latticeSymbol p := (mul_nonneg (by positivity) hq.le).trans hω
  have h₀ := (hκ.elliptic p hp).1
  have hl : F.lower / 2 * latticeSymbol p ≤ a := by
    have h := mul_le_mul_of_nonneg_right he' hω₀
    linarith only [(abs_le.mp ha).1, h₀, h]
  have hla : d * q ≤ a := by
    dsimp only [d, q]
    calc
      _ = F.lower / 2 * ((4 / Real.pi^2) * ∑ j, p j ^ 2) := by ring
      _ ≤ _ := (mul_le_mul_of_nonneg_left hω (by have := F.lower_pos; positivity)).trans hl
  have ha₀ : 0 < a := (mul_pos hd hq).trans_le hla
  have hU : 0 ≤ F.upper := by simpa using hκ.decay ∅
  have herr : q - a ≤ e*q + (F.upper + 1/12)*q^2 := by
    have h1 := (abs_le.mp ha).1
    have h2 := (abs_le.mp (hκ.expand p hp)).1
    have h3 := (abs_le.mp (latticeSymbol_square_error p)).2
    have h4 := mul_le_mul_of_nonneg_left (latticeSymbol_le_square p) he
    dsimp only [q]
    linarith only [h1, h2, h3, h4]
  refine ⟨hla, ?_⟩
  have hden : d*q*q ≤ a*q := mul_le_mul_of_nonneg_right hla hq.le
  have H : (a⁻¹ - q⁻¹) ≤ e / d * q⁻¹ + D := by
    rw [show a⁻¹ - q⁻¹ = (q-a)/(a*q) by field_simp [ha₀.ne', hq']]
    calc
      _ ≤ (e*q + (F.upper + 1/12)*q^2)/(a*q) :=
        div_le_div_of_nonneg_right herr (by positivity)
      _ ≤ (e*q + (F.upper + 1/12)*q^2)/(d*q*q) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) hden
      _ = _ := by dsimp only [D]; rw [max_eq_right hU]; field_simp [hd.ne', hq']
  change a⁻¹ ≤ (1 + e/d)*q⁻¹ + D
  linarith only [H]

end SigmaModel.Pred

