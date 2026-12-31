module

public import Phi44.Proofs.S1011.Cum.QuarticReference
public import Phi44.Defs.S8a.Growth
import Phi44.Proofs.S1011.Cum.QuarticBound
import Phi44.Proofs.S8a.StepA.Bounds
import Mathlib.Tactic.Linarith

/-!
# Uniform scale bound for the Wick quartic difference

The quartic part of (H3) in Lemma 11.7, paper lines 3700–3702.
-/

public section

open scoped Matrix

namespace Phi44.Proofs.Cum

theorem quartic_difference_scale (hRef : GaussianReference.Stmt) (hLong : ConsecutiveLevels.Stmt)
    (hTotal : ReferenceTotals.partRef.Stmt) :
    ∃ c > (0 : ℝ), ∃ ρ₀ > (0 : ℝ), ∀ ρ ∈ Set.Ioc (0 : ℝ) ρ₀,
      ∀ (b : ℕ) [NeZero b], 3 ≤ b → Odd b → ∃ K > (0 : ℝ),
      ∀ (N : ℕ) [NeZero N], Even N → ∀ m n : ℕ, 1 ≤ n → m ≤ n →
      ∀ t ∈ Set.Ioc (0 : ℝ) 1, 1 ≤ t * (N : ℝ) ^ 2 →
      ∀ ν ν' : ℝ, ν ∈ Set.Icc (1 / 2 : ℝ) 2 → ν' ∈ Set.Icc (1 / 2 : ℝ) 2 →
      ∀ g g' : ℝ, 0 ≤ g' → g' ≤ 1 → ∀ E : ℝ, |ν - ν'| + |g - g'| ≤ E →
      let H := fun φ => quarticPart b n N ν t g φ - quarticPart b (n - 1) N ν' t g' φ
      let S := K * (E + ((b : ℝ) ^ m) ^ (-c))
      DerivBound (ρ / 4) 1 H S ∧ DerivBound (ρ / 4) 2 H S := by
  obtain ⟨c, hc, ρ₀, hρ₀, href⟩ := quartic_reference_comparison hRef hLong hTotal
  refine ⟨c, hc, ρ₀, hρ₀, fun ρ hρ b _ hb ho => ?_⟩
  obtain ⟨B, hB, h⟩ := href ρ hρ b hb ho
  let D := 27 * (2 + Real.exp 1)
  have hD : 0 ≤ D := by dsimp [D]; positivity
  let K := (81 + 3 * B) * B + 84 * B ^ 2 + 3 * ((D + B) * B + (D + 1) * B ^ 2)
  have hK : 0 < K := by dsimp [K]; positivity
  refine ⟨K, hK, fun N _ hN m n hn hmn t ht hsize ν ν' hν hν' g g' hg' hsm E hE => ?_⟩
  let s := ((b : ℝ) ^ n) ^ (-c)
  let s₀ := ((b : ℝ) ^ m) ^ (-c)
  have hs : 0 < s := Real.rpow_pos_of_pos (by positivity) _
  have hs₀ : s ≤ s₀ := by
    refine Real.rpow_le_rpow_of_nonpos (by positivity) ?_ (neg_nonpos.mpr hc.le)
    exact pow_le_pow_right₀ (by exact_mod_cast (show 1 ≤ b by omega)) hmn
  have hE₀ : 0 ≤ E := (add_nonneg (abs_nonneg _) (abs_nonneg _)).trans hE
  have hu : 0 ≤ E + s₀ := add_nonneg hE₀ (hs.le.trans hs₀)
  obtain ⟨hC, hCD, hP, hQ⟩ := h N hN n hn t ht hsize ν ν' hν hν' g g' hg' hsm
  have hδ : 0 < B * (E + s) := mul_pos hB (add_pos_of_nonneg_of_pos hE₀ hs)
  have hCD' (x y : TorusSite N) : |refCov b n N ν t x y - refCov b (n - 1) N ν' t x y| ≤
      B * (E + s) := (hCD x y).trans (mul_le_mul_of_nonneg_left
        (add_le_add ((le_add_of_nonneg_right (abs_nonneg (g - g'))).trans hE) le_rfl) hB.le)
  obtain ⟨h₁, h₂⟩ := quartic_difference_derivBounds (r := ρ / 4) (g := g) (g' := g')
    (div_nonneg hρ.1.le (by norm_num)) hB.le hδ hC hCD'
  simp only [show 4 * (ρ / 4) = ρ by ring] at h₁ h₂
  let P := fun ys => ν' ^ 2 * g' * quarticProfile b (n - 1) N ν' t ys
  let Q := fun ys => ν ^ 2 * g * quarticProfile b n N ν t ys - P ys
  have hP' : norm4 ρ P ≤ B := hP.trans (by simpa only [mul_one] using
    (mul_le_mul_of_nonneg_left hsm hB.le))
  have hQ' : norm4 ρ Q ≤ B * (E + s₀) := by
    refine hQ.trans (mul_le_mul_of_nonneg_left (add_le_add hE ?_) hB.le)
    exact (mul_le_of_le_one_left hs.le hsm).trans hs₀
  have hcovP : B * (E + s) * norm4 ρ P ≤ B ^ 2 * (E + s₀) := by
    calc
      _ ≤ B * (E + s₀) * B := mul_le_mul (mul_le_mul_of_nonneg_left
        (add_le_add le_rfl hs₀) hB.le) hP' Phi44.Proofs.qdiff_norm_nonneg (by positivity)
      _ = _ := by ring
  have hmain₁ := mul_le_mul_of_nonneg_left hQ' (show 0 ≤ 81 + 3 * B by positivity)
  have hmain₂ := mul_le_mul_of_nonneg_left hQ' (show 0 ≤ D + B by positivity)
  have hcov₁ := mul_le_mul_of_nonneg_left hcovP (by norm_num : (0 : ℝ) ≤ 84)
  have hcov₂ := mul_le_mul_of_nonneg_left hcovP (show 0 ≤ D + 1 by positivity)
  refine ⟨stepA_derivBound_mono h₁ ?_ (mul_nonneg hK.le hu) le_rfl,
    stepA_derivBound_mono h₂ ?_ (mul_nonneg hK.le hu) le_rfl⟩
  · change (81 + 3 * B) * norm4 ρ Q + 84 * (B * (E + s)) * norm4 ρ P ≤ K * (E + s₀)
    calc
      _ ≤ (81 + 3 * B) * (B * (E + s₀)) + 84 * (B ^ 2 * (E + s₀)) := by
        simpa only [mul_assoc] using add_le_add hmain₁ hcov₁
      _ ≤ _ := by
        dsimp only [K]
        nlinarith only [mul_nonneg hu (show 0 ≤ 3 * ((D + B) * B + (D + 1) * B ^ 2) by positivity)]
  · change 3 * ((D + B) * norm4 ρ Q + (D + 1) * (B * (E + s)) * norm4 ρ P) ≤ K * (E + s₀)
    calc
      _ ≤ 3 * ((D + B) * (B * (E + s₀)) + (D + 1) * (B ^ 2 * (E + s₀))) := by
        simpa only [mul_assoc] using mul_le_mul_of_nonneg_left (add_le_add hmain₂ hcov₂)
          (by norm_num : (0 : ℝ) ≤ 3)
      _ ≤ _ := by
        dsimp only [K]
        nlinarith only [mul_nonneg hu (show 0 ≤ (81 + 3 * B) * B + 84 * B ^ 2 by positivity)]

end Phi44.Proofs.Cum
