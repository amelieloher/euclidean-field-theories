module

public import SigmaModel.Proofs.Loc.LogDetCorrection.Assembly

/-! Cancellation of the volume and pinned determinant in the bulk estimate (L3176–L3185). -/

public section

namespace SigmaModel.LocBulkLower

open Real

/-- At square sides the free orientation contributes at most logarithmically in b. -/
theorem pinnedLog_error (n : ℕ) (F : FormClass) :
    ∃ D : ℝ, 0 < D ∧ ∀ (κ : Lattice → ℝ), IsForm F κ →
      ∀ (v : ℕ) [NeZero v], 3 ≤ v → ∀ b : ℝ, 1 < b → 1 ≤ log b →
      |locPinnedLog n b κ v v - (v : ℝ)^2 * locGaussianBulk n b (locAverageLog κ)| ≤
        D * log b := by
  obtain ⟨C, hC, hdet⟩ := LocLogDetSquare.proof F
  let d := ((n : ℝ) - 1) / 2
  let D := |log (locSphereArea n)| + |d| * (|log (2 * Real.pi)| + 1 + C) + 1
  have hD : 0 < D := by dsimp [D]; positivity
  refine ⟨D, hD, ?_⟩
  intro κ hκ v _ hv b hb hl
  have hv₀ : 0 < (v : ℝ) := by exact_mod_cast NeZero.pos v
  let δ := locReducedLog κ v v - (v : ℝ)^2 * locAverageLog κ - 2 * log v
  have hd := hdet κ hκ v hv
  have hid : locPinnedLog n b κ v v -
      (v : ℝ)^2 * locGaussianBulk n b (locAverageLog κ) =
      log (locSphereArea n) - d * log (2 * Real.pi) + d * log b - d * δ := by
    unfold locPinnedLog locGaussianBulk
    dsimp [d, δ]
    rw [log_mul hv₀.ne' hv₀.ne', log_div (by positivity : 2 * Real.pi ≠ 0)
      (by linarith : b ≠ 0)]
    ring
  rw [hid]
  have hlog : 0 ≤ log b := by linarith
  calc
    _ ≤ |log (locSphereArea n)| + |d * log (2 * Real.pi)| + |d * log b| + |d * δ| := by
      calc
        _ ≤ |log (locSphereArea n) - d * log (2 * Real.pi) + d * log b| + |d * δ| :=
          abs_sub _ _
        _ ≤ _ := add_le_add (abs_add_le _ _ |>.trans
          (add_le_add (abs_sub _ _) le_rfl)) le_rfl
    _ ≤ D * log b := by
      rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg hlog]
      change |δ| ≤ C at hd
      have hA := mul_le_mul_of_nonneg_right hl (abs_nonneg (log (locSphereArea n)))
      have hB := mul_le_mul_of_nonneg_left hl (abs_nonneg (log (2 * Real.pi)))
      have hC' := mul_le_mul_of_nonneg_left hl hC.le
      have hd' := mul_le_mul_of_nonneg_left hd (abs_nonneg d)
      have hBd := mul_le_mul_of_nonneg_left hB (abs_nonneg d)
      have hCd := mul_le_mul_of_nonneg_left hC' (abs_nonneg d)
      dsimp [D]
      nlinarith only [hA, hBd, hCd, hd', hlog]

/-- The orientation correction divided by the current area is within the bulk error. -/
theorem orientation_rate {b v D : ℝ} (hb : 0 < b) (hl : 1 ≤ log b) (hD : 0 ≤ D)
    (hv : b ≤ 16 * v ^ 2 * log b ^ 24) :
    D * log b ≤ v ^ 2 * (16 * D * b⁻¹ * log b ^ 25) := by
  apply (le_of_mul_le_mul_right · hb)
  have h := mul_le_mul_of_nonneg_right hv (show 0 ≤ D * log b by positivity)
  have he : v ^ 2 * (16 * D * b⁻¹ * log b ^ 25) * b =
      16 * v ^ 2 * log b ^ 24 * (D * log b) := by
    field_simp [hb.ne']
  rw [he]
  linarith only [h]

/-- Combine the two pin errors with the orientation correction at an admissible square. -/
theorem pin_to_bulk {b v C₁ C₂ D Z pin cen : ℝ} {E₁ E₂ E : ℕ}
    (hb : 0 < b) (hl : 1 ≤ log b)
    (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂) (hD : 0 ≤ D)
    (hE₁ : E₁ ≤ E) (hE₂ : E₂ ≤ E) (hE : 25 ≤ E)
    (hsize : b ≤ 16 * v ^ 2 * log b ^ 24)
    (h₁ : pin - C₁ * v * v * b⁻¹ * log b ^ E₁ ≤ Z)
    (h₂ : Z ≤ pin + C₂ * v * v * b⁻¹ * log b ^ E₂)
    (hd : |pin - cen| ≤ D * log b) :
    |Z - cen| ≤ v ^ 2 * ((C₁ + C₂ + 16 * D) * b⁻¹ * log b ^ E) := by
  have hp (C : ℝ) (hC : 0 ≤ C) (j : ℕ) (hj : j ≤ E) :
      C * v * v * b⁻¹ * log b ^ j ≤ v ^ 2 * (C * b⁻¹ * log b ^ E) := by
    calc
      _ = v ^ 2 * (C * b⁻¹ * log b ^ j) := by ring
      _ ≤ _ := by gcongr
  have ho := (orientation_rate hb hl hD hsize).trans
    (show v ^ 2 * (16 * D * b⁻¹ * log b ^ 25) ≤ v ^ 2 * (16 * D * b⁻¹ * log b ^ E) by
      gcongr)
  have hlow := hp C₁ hC₁ E₁ hE₁
  have hupp := hp C₂ hC₂ E₂ hE₂
  have hC₁' : 0 ≤ v ^ 2 * (C₁ * b⁻¹ * log b ^ E) := by positivity
  have hC₂' : 0 ≤ v ^ 2 * (C₂ * b⁻¹ * log b ^ E) := by positivity
  rw [abs_le] at hd ⊢
  constructor <;> nlinarith only [hd.1, hd.2, h₁, h₂, hlow, hupp, ho, hC₁', hC₂']

end SigmaModel.LocBulkLower


