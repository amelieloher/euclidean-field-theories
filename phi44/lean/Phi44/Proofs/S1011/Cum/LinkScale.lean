module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

/-!
# Scale of the total one-link error

Rescaling the four estimates at paper lines 3718–3735, including the
sum of the two derivative bounds in the nested interpolation.
-/

public section

namespace Phi44.Proofs.Cum

theorem forcing_combined_scale {g s u w D E α β T K A B C L G : ℝ}
    (hg : 0 ≤ g) (hg₁ : g ≤ 1) (hs : 0 ≤ s) (hs₁ : s ≤ 1) (hu : 0 ≤ u) (hu₁ : u ≤ 1)
    (hw : 0 ≤ w) (hD : 0 ≤ D) (hE : 0 ≤ E)
    (hK : 0 ≤ K) (hA : 0 ≤ A) (hB : 0 ≤ B) (hC : 0 ≤ C) (hL : 0 ≤ L) (hG : 0 ≤ G)
    (hD' : D ≤ A * (g ^ 2 + s)) (hE' : E ≤ B * (g + s))
    (hα' : α ≤ C * (g ^ 2 + s + 2 * u)) (hβ' : β ≤ 2 * L * g)
    (hT : T ≤ G * (g ^ 3 + s + w)) :
    K * D * (E + D) + α * (K * E) + β * (K * D) + T ≤
      (4 * K * A * (A + B) + 6 * C * K * B + 2 * L * K * A + G) *
        (g ^ 3 + s + w + g * u) := by
  let Z := g ^ 3 + s + w + g * u
  have hg₂ : g ^ 2 ≤ g := by nlinarith only [mul_nonneg hg (sub_nonneg.mpr hg₁)]
  have hgs := mul_le_of_le_one_left hs hg₁
  have hg₂s := mul_le_of_le_one_left hs (hg₂.trans hg₁)
  have hss := mul_le_of_le_one_left hs hs₁
  have hsu := mul_le_of_le_one_right hs hu₁
  have hZ : g ^ 3 + s + w ≤ Z := le_add_of_nonneg_right (mul_nonneg hg hu)
  have haux : E + D ≤ (A + B) * (g + s) := by
    have hh := mul_le_mul_of_nonneg_left (add_le_add_right hg₂ s) hA
    nlinarith only [hE', hD', hh]
  have hprod₁ : (g ^ 2 + s) * (g + s) ≤ 4 * Z := by
    dsimp only [Z]
    nlinarith only [hgs, hg₂s, hss, hw, mul_nonneg hg hu, show 0 ≤ g ^ 3 by positivity]
  have hprod₂ : (g ^ 2 + s + 2 * u) * (g + s) ≤ 6 * Z := by
    dsimp only [Z]
    nlinarith only [hgs, hg₂s, hss, hsu, hw, mul_nonneg hg hu, show 0 ≤ g ^ 3 by positivity]
  have hprod₃ : g * (g ^ 2 + s) ≤ Z := by
    dsimp only [Z]
    nlinarith only [hgs, hw, mul_nonneg hg hu]
  have h₁ : K * D * (E + D) ≤ (4 * K * A * (A + B)) * Z := calc
    _ ≤ K * (A * (g ^ 2 + s)) * ((A + B) * (g + s)) := by gcongr
    _ = (K * A * (A + B)) * ((g ^ 2 + s) * (g + s)) := by ring
    _ ≤ _ := by convert mul_le_mul_of_nonneg_left hprod₁ (by positivity : 0 ≤ K * A * (A + B)) using 1; ring
  have h₂ : α * (K * E) ≤ (6 * C * K * B) * Z := calc
    _ ≤ (C * (g ^ 2 + s + 2 * u)) * (K * (B * (g + s))) := by gcongr
    _ = (C * K * B) * ((g ^ 2 + s + 2 * u) * (g + s)) := by ring
    _ ≤ _ := by convert mul_le_mul_of_nonneg_left hprod₂ (by positivity : 0 ≤ C * K * B) using 1; ring
  have h₃ : β * (K * D) ≤ (2 * L * K * A) * Z := calc
    _ ≤ (2 * L * g) * (K * (A * (g ^ 2 + s))) := by gcongr
    _ = (2 * L * K * A) * (g * (g ^ 2 + s)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hprod₃ (by positivity)
  have h₄ : T ≤ G * Z := hT.trans (mul_le_mul_of_nonneg_left hZ hG)
  simpa only [add_mul] using add_le_add (add_le_add (add_le_add h₁ h₂) h₃) h₄

end Phi44.Proofs.Cum
