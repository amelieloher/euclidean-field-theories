module

public import SigmaModel.Proofs.Loc.PressureNodes.Scalar

/-! LocPressureNodes, conversion of the node errors to the reference scale (L3209–L3211). -/

public section

namespace SigmaModel.LocPressureNodes

open Real

private theorem bulk_rate {B b K T W : ℝ} (E : ℕ) (hB : exp 2 ≤ B)
    (hK : 1 ≤ K) (_hT : 0 ≤ T) (hW : 0 ≤ W)
    (hb : B / 2 ≤ b ∧ b ≤ 2 * B)
    (ht : T ≤ 2 * K * B ^ (1 / 4 : ℝ))
    (hw : W ≤ 2 * K * B ^ (1 / 4 : ℝ)) :
    T * W * b⁻¹ * log b ^ E ≤
      (8 * K ^ 2 * 2 ^ E) * (B ^ (-(1 / 2 : ℝ)) * (1 + log B) ^ E) := by
  have hBp := (exp_pos 2).trans_le hB
  have hbp := (half_pos hBp).trans_le hb.1
  obtain ⟨hl, hlb, hlog⟩ := scale_log_bounds hB hb
  have ha := mul_le_mul ht hw hW (by positivity : 0 ≤ 2 * K * B ^ (1 / 4 : ℝ))
  have ha' : T * W ≤ 4 * K ^ 2 * sqrt B := by
    calc
      _ ≤ _ := ha
      _ = 4 * K ^ 2 * (B ^ (1 / 4 : ℝ)) ^ 2 := by ring
      _ = _ := by rw [quarter_sq hBp.le]
  have hi : b⁻¹ ≤ 2 / B := by
    have h := inv_anti₀ (half_pos hBp) hb.1
    rwa [inv_div] at h
  have hp : log b ^ E ≤ 2 ^ E * (1 + log B) ^ E := by
    calc
      _ ≤ (2 * (1 + log B)) ^ E := pow_le_pow_left₀ (by linarith) (by linarith) _
      _ = _ := mul_pow _ _ _
  have hs : sqrt B / B = B ^ (-(1 / 2 : ℝ)) := by
    rw [rpow_neg hBp.le, ← sqrt_eq_rpow]
    have hs := sq_sqrt hBp.le
    field_simp
    nlinarith
  calc
    _ ≤ (4 * K ^ 2 * sqrt B) * (2 / B) * (2 ^ E * (1 + log B) ^ E) := by
      gcongr
    _ = (8 * K ^ 2 * 2 ^ E) * ((sqrt B / B) * (1 + log B) ^ E) := by ring
    _ = _ := by rw [hs]

private theorem determinant_rate {L A w : ℕ} {B K u W : ℝ} (hK : 1 ≤ K) (hu : 0 < u)
    (hW : u / (2 * K) ≤ W) (hside : u⁻¹ ^ 2 ≤ (L : ℝ) ^ 2 * locPressureErr A w B) :
    W⁻¹ ^ 2 ≤ 4 * K ^ 2 * (L : ℝ) ^ 2 * locPressureErr A w B := by
  have hp : 0 < u / (2 * K) := div_pos hu (by positivity)
  have hi := inv_anti₀ hp hW
  have hsq := pow_le_pow_left₀ (inv_nonneg.mpr (hp.le.trans hW)) hi 2
  rw [inv_div, div_eq_mul_inv, mul_pow, mul_pow] at hsq
  calc
    _ ≤  (2 : ℝ) ^ 2 * K ^ 2 * u⁻¹ ^ 2 := hsq
    _ = 4 * K ^ 2 * u⁻¹ ^ 2 := by ring
    _ ≤ _ := by
      rw [mul_assoc (4 * K ^ 2)]
      exact mul_le_mul_of_nonneg_left hside (by positivity)

/-- A uniform error coefficient for all rectangles of the chosen mesh. -/
theorem reference_rate {n L E w t' w' : ℕ} {B b K c C u X T W : ℝ}
    (hE : 1 ≤ E) (hB : exp 2 ≤ B) (hK : 1 ≤ K) (hc : 0 ≤ c) (hC : 0 ≤ C)
    (hu : 0 < u) (huq : u ≤ B ^ (1 / 4 : ℝ))
    (hb : B / 2 ≤ b ∧ b ≤ 2 * B) (hgap : |b - B| ≤ c * log B)
    (hT : u / (2 * K) ≤ T ∧ T ≤ 2 * K * u)
    (hW : u / (2 * K) ≤ W ∧ W ≤ 2 * K * u)
    (hside : u⁻¹ ^ 2 ≤ (L : ℝ) ^ 2 * locPressureErr E w B)
    (hX : |X - locPressureRef n b t' w'| ≤ C * (T * W * b⁻¹ * log b ^ E + W⁻¹ ^ 2)) :
    |X - locPressureRef n B t' w'| ≤
      (C * (8 * K ^ 2 * 2 ^ E + 4 * K ^ 2 * (L : ℝ) ^ 2) +
        |((n : ℝ) - 1) / 2| * (2 * c)) * locPressureErr E w B := by
  have hBp := (exp_pos 2).trans_le hB
  have hB1 : 1 ≤ B := by linarith [add_one_le_exp 2]
  have hl := log_nonneg hB1
  let R := B ^ (-(1 / 2 : ℝ)) * (1 + log B) ^ E
  let err := locPressureErr E w B
  have hR : R ≤ err := le_add_of_nonneg_left (sq_nonneg _)
  have hT₀ := (div_nonneg hu.le (by positivity : 0 ≤ 2 * K)).trans hT.1
  have hW₀ := (div_nonneg hu.le (by positivity : 0 ≤ 2 * K)).trans hW.1
  have he₂ := bulk_rate E hB hK hT₀ hW₀ hb
    (hT.2.trans (mul_le_mul_of_nonneg_left huq (by positivity)))
    (hW.2.trans (mul_le_mul_of_nonneg_left huq (by positivity)))
  have he₃ := determinant_rate hK hu hW.1 hside
  have hp : log B ≤ (1 + log B) ^ E := by
    calc
      _ ≤ 1 + log B := by linarith
      _ ≤ _ := by
        simpa only [pow_one] using pow_le_pow_right₀ (by linarith : 1 ≤ 1 + log B) hE
  have hi : B⁻¹ ≤ B ^ (-(1 / 2 : ℝ)) := by
    rw [← rpow_neg_one]
    exact rpow_le_rpow_of_exponent_le hB1 (by norm_num)
  have hlog := log_error hBp hb.1 hgap
  have hlog' : |log b - log B| ≤ 2 * c * R := by
    calc
      _ ≤ _ := hlog
      _ = 2 * c * (B⁻¹ * log B) := by ring
      _ ≤ _ := by
        dsimp only [R]
        gcongr
  have href : |locPressureRef n b t' w' - locPressureRef n B t' w'| ≤
      |((n : ℝ) - 1) / 2| * (2 * c) * err := by
    unfold locPressureRef
    rw [show ((n : ℝ) - 1) / 2 * log b + locPressureShape n ((t' : ℝ) / w') -
        (((n : ℝ) - 1) / 2 * log B + locPressureShape n ((t' : ℝ) / w')) =
        ((n : ℝ) - 1) / 2 * (log b - log B) by ring, abs_mul]
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (hlog'.trans
      (mul_le_mul_of_nonneg_left hR (by positivity))) (abs_nonneg _)
  calc
    _ ≤ |X - locPressureRef n b t' w'| +
      |locPressureRef n b t' w' - locPressureRef n B t' w'| :=
        abs_sub_le _ _ _
    _ ≤ C * (T * W * b⁻¹ * log b ^ E + W⁻¹ ^ 2) +
        |((n : ℝ) - 1) / 2| * (2 * c) * err := add_le_add hX href
    _ ≤ _ := by
      have hbnd := he₂.trans (mul_le_mul_of_nonneg_left hR
        (show 0 ≤ 8 * K ^ 2 * 2 ^ E by positivity))
      have hsum := add_le_add hbnd he₃
      rw [← add_mul] at hsum
      rw [add_mul]
      simpa only [mul_assoc] using add_le_add (mul_le_mul_of_nonneg_left hsum hC)
        (le_rfl (a := |((n : ℝ) - 1) / 2| * (2 * c) * err))

end SigmaModel.LocPressureNodes
