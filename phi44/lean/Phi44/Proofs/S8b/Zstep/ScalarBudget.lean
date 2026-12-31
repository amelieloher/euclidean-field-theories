module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Absorbing the interpolation and stiffness errors at small coupling -/

namespace Phi44.Proofs

/-- Smallness of (K'g) suffices for the uniform remainder coefficient.
The sharper bound on the stiffness change is used only in the mass total. -/
public theorem zstep_scalar_budget
    {g a K' A Z ε δ Dν b U D J V B K M W C₂ C₃ E F : ℝ}
    (hg : 0 < g) (hg₁ : g ≤ 1) (ha : 0 ≤ a) (haA : a ≤ A * g) (hA : 0 ≤ A)
    (hK' : 1 ≤ K') (hkg : K' * g ≤ 1)
    (hZ : 0 ≤ Z) (hε : 0 ≤ ε) (hδ : 0 ≤ δ) (hδg : δ ≤ g) (hδ₂ : δ ≤ Dν * g ^ 2)
    (hb : 1 ≤ b) (hB : 0 ≤ B) (hK : 0 ≤ K) (hM : 0 ≤ M) (hW : 0 ≤ W)
    (_h₂ : 0 ≤ C₂) (h₃ : 0 ≤ C₃) (hE : 0 ≤ E) (hF : 0 ≤ F)
    (hU : U ≤ E * ((K' * g ^ 2 + a) * Z + g * ε))
    (hD : D ≤ C₃ / b * ε + F * g * Z + E * ((K' * g ^ 2 + a) * Z + g * ε))
    (hJ : J ≤ C₂ / b * ε) (hV : V ≤ F * g * Z) :
    let DZ := F + E * (1 + A)
    let YE := E + (C₃ + E) * B
    let YZ := E * (1 + A) + DZ * B + K
    let C := 1 + E + DZ + (YE + YZ + F) * (M * (1 + 9 * W))
    let CR := 9 * M * (YE + E * (K' + 1) + (DZ * B + K) * Dν)
    let Y := U + (D * B + Z * K) * δ
    max D (J + (V + Y) * M * (1 + 9 * W)) ≤
      ((max C₂ C₃ / b) + C * g) * ε + C * g * Z ∧
    9 * Y * M ≤ CR * ((g ^ 2 + a) * Z + g * ε) := by
  dsimp only
  let DZ := F + E * (1 + A)
  let YE := E + (C₃ + E) * B
  let YZ := E * (1 + A) + DZ * B + K
  let P := M * (1 + 9 * W)
  let C := 1 + E + DZ + (YE + YZ + F) * P
  let CR := 9 * M * (YE + E * (K' + 1) + (DZ * B + K) * Dν)
  let Y := U + (D * B + Z * K) * δ
  have hb₀ : 0 < b := zero_lt_one.trans_le hb
  have hDν : 0 ≤ Dν := nonneg_of_mul_nonneg_left (hδ.trans hδ₂) (sq_pos_of_pos hg)
  have hDZ : 0 ≤ DZ := by dsimp [DZ]; positivity
  have hYE : 0 ≤ YE := by dsimp [YE]; positivity
  have hYZ : 0 ≤ YZ := by dsimp [YZ, DZ]; positivity
  have hP : 0 ≤ P := by dsimp [P]; positivity
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hGr : K' * g ^ 2 + a ≤ (1 + A) * g := by
    have hh := mul_le_mul_of_nonneg_right hkg hg.le
    nlinarith only [hh, haA]
  have hUD : U ≤ E * ((1 + A) * g * Z + g * ε) :=
    hU.trans (mul_le_mul_of_nonneg_left
      (add_le_add_left (mul_le_mul_of_nonneg_right hGr hZ) _) hE)
  have hDB : D ≤ C₃ / b * ε + E * g * ε + DZ * g * Z := by
    have hh := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hGr hZ) hE
    dsimp only [DZ]
    nlinarith only [hD, hh]
  have hDL : D ≤ (C₃ + E) * ε + DZ * g * Z := by
    have h₁ := mul_le_mul_of_nonneg_right (div_le_self h₃ hb) hε
    have h₂ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hg₁ hE) hε
    nlinarith only [hDB, h₁, h₂]
  have hDE := mul_le_mul_of_nonneg_right hDL (mul_nonneg hB hδ)
  have hBE := mul_le_mul_of_nonneg_left hδg (show 0 ≤ (C₃ + E) * ε * B by positivity)
  have hZE := mul_le_mul_of_nonneg_left hδg (show 0 ≤ (DZ * g * B + K) * Z by positivity)
  have hZY := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hg₁
    (show 0 ≤ DZ * B by positivity)) (mul_nonneg hZ hg.le)
  have hYrow : Y ≤ YE * g * ε + YZ * g * Z := by
    dsimp only [Y, YE, YZ]
    nlinarith only [hUD, hDE, hBE, hZE, hZY]
  have hCY : YE * P ≤ C ∧ (F + YZ) * P ≤ C ∧ E ≤ C ∧ DZ ≤ C := by
    dsimp only [C]
    have h₁ := mul_nonneg (add_nonneg hYZ hF) hP
    have h₂ := mul_nonneg hYE hP
    have h₃ := mul_nonneg (add_nonneg (add_nonneg hYE hYZ) hF) hP
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  constructor
  · change max D (J + (V + Y) * M * (1 + 9 * W)) ≤ (max C₂ C₃ / b + C * g) * ε + C * g * Z
    rw [mul_assoc (V + Y) M]
    apply max_le
    · have hm := mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_right (le_max_right C₂ C₃) hb₀.le) hε
      have hh := mul_le_mul_of_nonneg_right hCY.2.2.1 (mul_nonneg hg.le hε)
      have hh' := mul_le_mul_of_nonneg_right hCY.2.2.2 (mul_nonneg hg.le hZ)
      nlinarith only [hDB, hm, hh, hh']
    · have hm := mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_right (le_max_left C₂ C₃) hb₀.le) hε
      have hh := mul_le_mul_of_nonneg_right hCY.1 (mul_nonneg hg.le hε)
      have hh' := mul_le_mul_of_nonneg_right hCY.2.1 (mul_nonneg hg.le hZ)
      have hj := mul_le_mul_of_nonneg_right (add_le_add hV hYrow) hP
      nlinarith only [hJ, hm, hh, hh', hj]
  · have hG := mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (a := g ^ 2) ha)
      (show 0 ≤ (DZ * B + K) * Dν * Z by positivity)
    have hν := mul_le_mul_of_nonneg_left hδ₂ (show 0 ≤ (DZ * g * B + K) * Z by positivity)
    have hν' := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hg₁
      (show 0 ≤ DZ * B by positivity)) (show 0 ≤ Z * (Dν * g ^ 2) by positivity)
    have hkg' : K' * g ^ 2 + a ≤ (K' + 1) * (g ^ 2 + a) := by
      nlinarith only [mul_nonneg (zero_le_one.trans hK') ha, sq_nonneg g]
    have hUr := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hkg' hZ) hE
    have hY : Y ≤ YE * (g * ε) + (E * (K' + 1) + (DZ * B + K) * Dν) * ((g ^ 2 + a) * Z) := by
      dsimp only [Y, YE]
      nlinarith only [hU, hDE, hBE, hν, hν', hG, hUr]
    have hR₁ : 0 ≤ YE * ((g ^ 2 + a) * Z) := by positivity
    have hR₂ : 0 ≤ (E * (K' + 1) + (DZ * B + K) * Dν) * (g * ε) := by positivity
    have hsum : Y ≤ (YE + E * (K' + 1) + (DZ * B + K) * Dν) * ((g ^ 2 + a) * Z + g * ε) := by
      nlinarith only [hY, hR₁, hR₂]
    change 9 * Y * M ≤ CR * _
    unfold CR
    simpa only [mul_assoc, mul_comm, mul_left_comm] using
      mul_le_mul_of_nonneg_left hsum (show 0 ≤ 9 * M by positivity)

end Phi44.Proofs
