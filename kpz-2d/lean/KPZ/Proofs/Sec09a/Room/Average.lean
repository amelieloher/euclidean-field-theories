module

public import KPZ.Defs.Sec09a.Level
import KPZ.Proofs.Sec09a.Room.Geometry

/-!
# Averaging the information costs over the level run

The relative entropy bounds are averaged over the cut positions before
being converted to first moments (Step 2 of the proof of Lemma 9.15).
-/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace KPZ.Room

/-- The level run is nonempty at every level size. -/
public theorem levelRun_nonempty_room {N : ℕ} (hN : 64 ≤ N) : (levelRun N).Nonempty := by
  refine ⟨(N + 2) / 3, ?_⟩
  rw [levelRun_eq_Ico_room, Finset.mem_Ico]
  omega

/-- The finite averaging operator is monotone on its run. -/
public theorem levelAverage_le {N : ℕ} {f g : ℕ → ℝ} (h : ∀ k ∈ levelRun N, f k ≤ g k) :
    levelRunAverage N f ≤ levelRunAverage N g :=
  mul_le_mul_of_nonneg_left (Finset.sum_le_sum h) (by positivity)

/-- Constants pass through a nonempty run average. -/
public theorem levelAverage_const {N : ℕ} (hN : (levelRun N).Nonempty) (a : ℝ) :
    levelRunAverage N (fun _ => a) = a := by
  have hc : ((levelRun N).card : ℝ) ≠ 0 := by
    exact_mod_cast hN.card_pos.ne'
  rw [levelRunAverage, Finset.sum_const, nsmul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hc, one_mul]

/-- Additivity of the finite run average. -/
public theorem levelAverage_add (N : ℕ) (f g : ℕ → ℝ) :
    levelRunAverage N (f + g) = levelRunAverage N f + levelRunAverage N g := by
  simp only [levelRunAverage, Pi.add_apply, Finset.sum_add_distrib, mul_add]

/-- Scalar factors pass through the finite run average. -/
public theorem levelAverage_mul (N : ℕ) (f : ℕ → ℝ) (a : ℝ) :
    levelRunAverage N (fun k => a * f k) = a * levelRunAverage N f := by
  simp only [levelRunAverage, ← Finset.mul_sum]
  ring

/-- A finite averaged information bound implies finiteness at each cut,
and the same bound after conversion to real numbers. -/
public theorem levelAverage_info {N : ℕ} (hN : (levelRun N).Nonempty)
    {I : ℕ → ℝ≥0∞} {B : ℝ} (hB : 0 ≤ B)
    (hI : ((levelRun N).card : ℝ≥0∞)⁻¹ * ∑ k ∈ levelRun N, I k ≤ ENNReal.ofReal B) :
    (∀ k ∈ levelRun N, I k ≠ ⊤) ∧ levelRunAverage N (fun k => (I k).toReal) ≤ B := by
  have hc₀ : ((levelRun N).card : ℝ≥0∞) ≠ 0 := by
    exact_mod_cast hN.card_pos.ne'
  have hcT : ((levelRun N).card : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  have hsum : (∑ k ∈ levelRun N, I k) ≠ ⊤ := by
    intro ht
    rw [ht, ENNReal.mul_top (ENNReal.inv_ne_zero.mpr hcT)] at hI
    exact ENNReal.ofReal_ne_top (top_le_iff.mp hI)
  have hfin (k) (hk : k ∈ levelRun N) : I k ≠ ⊤ :=
    ne_top_of_le_ne_top hsum (Finset.single_le_sum (fun _ _ => bot_le) hk)
  refine ⟨hfin, ?_⟩
  have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top hI
  rw [ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast, ENNReal.toReal_sum hfin,
    ENNReal.toReal_ofReal hB] at h
  exact h

/-- The first-moment bounds at the individual cuts yield the
`b√ε` bound in Step 2 of the proof of Lemma 9.15. -/
public theorem levelAverage_deviation {N : ℕ} (hN : (levelRun N).Nonempty)
    {I D : ℕ → ℝ} {ε ℓ b c : ℝ} (hε : 0 < ε) (hℓ : 1 / ε ≤ ℓ)
    (hb : 0 ≤ b) (hc : 0 < c)
    (hI : levelRunAverage N I ≤ ε * ℓ)
    (hD : ∀ k ∈ levelRun N,
      D k ≤ b * (Real.sqrt ε + (I k + Real.log 3) / (c * ℓ / 2 * Real.sqrt ε))) :
    levelRunAverage N D ≤ (1 + 6 / c) * b * Real.sqrt ε := by
  let δ := Real.sqrt ε
  let K := c * ℓ / 2 * δ
  have hδ : 0 < δ := Real.sqrt_pos.mpr hε
  have hℓ₀ : 0 < ℓ := (one_div_pos.mpr hε).trans_le hℓ
  have hK : 0 < K := by dsimp only [K]; positivity
  have hδε : δ ^ 2 = ε := Real.sq_sqrt hε.le
  have hεℓ : 1 ≤ ε * ℓ := by
    have := (div_le_iff₀ hε).mp hℓ
    simpa only [mul_comm] using this
  have hlog : Real.log 3 ≤ 2 := by
    simpa only [show (3 : ℝ) - 1 = 2 by norm_num] using
      Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3)
  have hnum : levelRunAverage N I + Real.log 3 ≤ 3 * (ε * ℓ) := by
    linarith only [hI, hlog, hεℓ]
  have he (k : ℕ) : b * (δ + (I k + Real.log 3) / K) =
      b * δ + (b / K) * (I k + Real.log 3) := by ring
  calc
    _ ≤ levelRunAverage N (fun k => b * (δ + (I k + Real.log 3) / K)) := levelAverage_le hD
    _ = b * δ + (b / K) * (levelRunAverage N I + Real.log 3) := by
      simp_rw [he]
      rw [show (fun k => b * δ + (b / K) * (I k + Real.log 3)) =
        (fun _ => b * δ) + (fun k => (b / K) * (I k + Real.log 3)) from rfl,
        levelAverage_add, levelAverage_const hN, levelAverage_mul,
        show (fun k => I k + Real.log 3) = I + (fun _ => Real.log 3) from rfl,
        levelAverage_add, levelAverage_const hN]
    _ ≤ b * δ + (b / K) * (3 * (ε * ℓ)) :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_left hnum (div_nonneg hb hK.le))
    _ = _ := by
      change b * δ + (b / K) * (3 * (ε * ℓ)) = (1 + 6 / c) * b * δ
      rw [← hδε]
      dsimp only [K]
      field_simp [hc.ne', hℓ₀.ne', hδ.ne']
      ring

end KPZ.Room
