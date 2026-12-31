module

public import SigmaModel.Proofs.Compact.Margins.Kernel
public import SigmaModel.Proofs.Compact.Margins.Jensen

/-! Weighted power transfer and residual energy, P2:L1156–1158. -/

public section

namespace SigmaModel.CompactMargins
open Compact

noncomputable def energyFactor (c : ℝ) : ℝ :=
  (3 : ℝ) ^ (p - 1) * (8 * expMass c) ^ (p - 1) * transferMass c

theorem energyFactor_pos {c : ℝ} (hc : 0 < c) : 0 < energyFactor c := by
  unfold energyFactor
  have := expMass_pos hc
  have := transferMass_pos hc
  positivity

private noncomputable def readChord (g : Grid) (c : ℝ) (t : Bond g.coarse → ℝ)
    (j : Bond g.fine) : ℝ :=
  ∑ e, Real.exp (-c * g.inputDistance (.inl j) e) * t e

private theorem readChord_nonneg (g : Grid) (c : ℝ) (t : Bond g.coarse → ℝ)
    (ht : ∀ e, 0 ≤ t e) (j : Bond g.fine) : 0 ≤ readChord g c t j :=
  Finset.sum_nonneg fun e _ => mul_nonneg (Real.exp_nonneg _) (ht e)

private theorem weighted_power (g : Grid) (hg : g.Legal) {c rate a : ℝ}
    (hc : 0 < c) (hr : 0 < rate) (hr₁ : rate < 1) (hcr : rate < c / 2)
    (ha : 0 ≤ a) (x : g.X) (t : Bond g.coarse → ℝ) (ht : ∀ e, 0 ≤ t e) :
    ∑ j : Bond g.fine, Real.exp (-rate * bondDistance x j) *
      (a * readChord g c t j) ^ p ≤
      a ^ p * ((8 * expMass c) ^ (p - 1) * transferMass c) * (g.L : ℝ) ^ 2 *
        ∑ e : Bond g.coarse, Real.exp (-rate * bondDistance (g.index x) e) * t e ^ p := by
  have hJ (j : Bond g.fine) : (a * readChord g c t j) ^ p ≤
      a ^ p * (8 * expMass c) ^ (p - 1) *
        ∑ e : Bond g.coarse, Real.exp (-c * g.inputDistance (.inl j) e) * t e ^ p := by
    rw [Real.mul_rpow ha (readChord_nonneg g c t ht j), mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg ha _)
    exact weighted_rpow _ _ (by norm_num [p]) (fun _ => Real.exp_nonneg _)
      ht (input_exp_row g hc j)
  let A := a ^ p * (8 * expMass c) ^ (p - 1)
  have hA : 0 ≤ A := mul_nonneg (Real.rpow_nonneg ha _)
    (Real.rpow_nonneg (by have := expMass_pos hc; positivity) _)
  calc
    _ ≤ ∑ j : Bond g.fine, Real.exp (-rate * bondDistance x j) *
        (A * ∑ e : Bond g.coarse, Real.exp (-c * g.inputDistance (.inl j) e) *
          t e ^ p) := Finset.sum_le_sum fun j _ =>
            mul_le_mul_of_nonneg_left (hJ j) (Real.exp_nonneg _)
    _ = A * ∑ j : Bond g.fine, Real.exp (-rate * bondDistance x j) *
        (∑ e : Bond g.coarse, Real.exp (-c * g.inputDistance (.inl j) e) * t e ^ p) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      ring
    _ ≤ _ := by
      have h := weighted_transfer g hg hc hr hr₁ hcr x (fun e => t e ^ p)
        (fun e => Real.rpow_nonneg (ht e) _)
      have hh := mul_le_mul_of_nonneg_left h hA
      dsimp [A] at hh
      linarith

/-- The weighted energy transfers for two independent rates and a uniform residual. -/
theorem energy_of_two_reads (g : Grid) (hg : g.Legal) {n : ℕ}
    (q : Config g.X n) (V : Config g.Y n) {c₁ c₂ rate a b r : ℝ}
    (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hrate : 0 < rate) (hrate₁ : rate < 1)
    (hcr₁ : rate < c₁ / 2) (hcr₂ : rate < c₂ / 2)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hr : 0 ≤ r)
    (h : ∀ j : Bond g.fine, chord q j ≤
      a * (∑ e : Bond g.coarse, Real.exp (-c₁ * g.inputDistance (.inl j) e) * chord V e) +
      b * (∑ e : Bond g.coarse, Real.exp (-c₂ * g.inputDistance (.inl j) e) * chord V e) + r)
    (x : g.X) :
    weightedEnergy rate q x ≤
      (energyFactor c₁ * a ^ p * (g.L : ℝ) ^ 2 +
        energyFactor c₂ * b ^ p * (g.L : ℝ) ^ 2) *
        weightedEnergy rate V (g.index x) +
      (3 : ℝ) ^ (p - 1) * 64 * rate⁻¹ ^ 2 * r ^ p := by
  let f₁ := readChord g c₁ (chord V)
  let f₂ := readChord g c₂ (chord V)
  let w (j : Bond g.fine) := Real.exp (-rate * bondDistance x j)
  let P := (3 : ℝ) ^ (p - 1)
  have hP : 0 ≤ P := Real.rpow_nonneg (by norm_num) _
  have hf₁ (j : Bond g.fine) : 0 ≤ a * f₁ j :=
    mul_nonneg ha (readChord_nonneg g c₁ _ (fun _ => norm_nonneg _) j)
  have hf₂ (j : Bond g.fine) : 0 ≤ b * f₂ j :=
    mul_nonneg hb (readChord_nonneg g c₂ _ (fun _ => norm_nonneg _) j)
  have hpt (j : Bond g.fine) : chord q j ^ p ≤
      P * ((a * f₁ j) ^ p + (b * f₂ j) ^ p + r ^ p) :=
    (Real.rpow_le_rpow (norm_nonneg _) (h j) (by norm_num [p])).trans
      (three_rpow (hf₁ j) (hf₂ j) hr (by norm_num [p]))
  have hsum₁ := weighted_power g hg hc₁ hrate hrate₁ hcr₁ ha x
    (chord V) (fun _ => norm_nonneg _)
  have hsum₂ := weighted_power g hg hc₂ hrate hrate₁ hcr₂ hb x
    (chord V) (fun _ => norm_nonneg _)
  have hm : ∑ j, w j ≤ 64 * rate⁻¹ ^ 2 := by
    have hm := bond_exp_sum hrate x
    rw [expMass_of_le_one hrate₁.le] at hm
    dsimp [w]
    linarith
  have hm' := mul_le_mul_of_nonneg_right hm (Real.rpow_nonneg hr p)
  change (∑ j, w j * chord q j ^ p) ≤ _
  calc
    _ ≤ ∑ j, w j * (P * ((a * f₁ j) ^ p + (b * f₂ j) ^ p + r ^ p)) :=
      Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hpt j) (Real.exp_nonneg _)
    _ = P * ((∑ j, w j * (a * f₁ j) ^ p) + (∑ j, w j * (b * f₂ j) ^ p) +
        (∑ j, w j) * r ^ p) := by
      simp only [mul_left_comm (w _), ← Finset.mul_sum, mul_add,
        Finset.sum_add_distrib, ← Finset.sum_mul]
    _ ≤ _ := by
      have h₁ := mul_le_mul_of_nonneg_left hsum₁ hP
      have h₂ := mul_le_mul_of_nonneg_left hsum₂ hP
      have h₃ := mul_le_mul_of_nonneg_left hm' hP
      change P * (∑ j, w j * (a * f₁ j) ^ p) ≤ _ at h₁
      change P * (∑ j, w j * (b * f₂ j) ^ p) ≤ _ at h₂
      unfold energyFactor weightedEnergy
      dsimp [P] at *
      linarith

end SigmaModel.CompactMargins
