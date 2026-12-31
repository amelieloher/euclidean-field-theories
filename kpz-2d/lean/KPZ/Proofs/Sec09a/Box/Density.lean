module

public import KPZ.Defs.Sec09a.Setting
public import KPZ.Defs.Sec08

/-!
# Lemma 9.4: the free density at the three cuts

From the proof of Lemma 9.4: "The free density `p_t(x)p_t(y-x)p_t(y)/p_{3t}(0)`
is at least `ct^{-2}e^{-3B}`."

The proof of the paper centres both squares by a shear. Here the whole path runs from
`x₀ = 2c₁ - c₂` at time `-t` to `y₀ = 2c₂ - c₁` at time `2t`: its straight line passes
through the centres `c₁`,
`c₂` of the squares at the times `0`, `t`, and the density at `(c₁ + w, c₂ + w')` is that of the
centred problem at `(w, w')` (the cross terms vanish). No change of the noise is needed.
-/

@[expose] public section

open MeasureTheory

namespace KPZ.Box

/-- The three cut times `-t, 0, t, 2t`. -/
def cutTimes (t : ℝ) : Fin 4 → ℝ := ![-t, 0, t, 2 * t]

/-- The left end of the line through the centres. -/
def startPoint (c₁ c₂ : Plane) : Plane := (2 : ℝ) • c₁ - c₂

/-- The right end of the line through the centres. -/
def endPoint (c₁ c₂ : Plane) : Plane := (2 : ℝ) • c₂ - c₁

private theorem norm_sq_eq (x : Plane) : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp [Fin.sum_univ_two]

/-- The free density at the cut positions `(p, q)` near the centres is at least
`3 (2πt)⁻² e^{-3B/2}`. -/
theorem box_density_ge {t B : ℝ} (ht : 0 < t) (hB : 0 ≤ B) {c₁ c₂ p q : Plane} {a₁ a₂ : ℝ}
    (hp : p ∈ closedSquare c₁ a₁) (hq : q ∈ closedSquare c₂ a₂)
    (h₁ : a₁ ≤ Real.sqrt (t * B)) (h₂ : a₂ ≤ Real.sqrt (t * B)) :
    3 * ((2 * Real.pi * t) ^ 2)⁻¹ * Real.exp (-(3 * B / 2)) ≤
      bridgeCutDensity (cutTimes t) (startPoint c₁ c₂) (endPoint c₁ c₂) ![p, q] := by
  have hsq : Real.sqrt (t * B) ^ 2 = t * B := Real.sq_sqrt (mul_nonneg ht.le hB)
  have hp' : ∀ j, |p j - c₁ j| ≤ Real.sqrt (t * B) / 2 := fun j => by
    linarith only [hp j, h₁]
  have hq' : ∀ j, |q j - c₂ j| ≤ Real.sqrt (t * B) / 2 := fun j => by
    linarith only [hq j, h₂]
  -- the exponent
  have key : ‖p - startPoint c₁ c₂‖ ^ 2 + ‖q - p‖ ^ 2 + ‖endPoint c₁ c₂ - q‖ ^ 2 -
      ‖endPoint c₁ c₂ - startPoint c₁ c₂‖ ^ 2 / 3 ≤ 3 * (t * B) := by
    simp only [norm_sq_eq, startPoint, endPoint, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
    have sq_le : ∀ w : ℝ, |w| ≤ Real.sqrt (t * B) / 2 → w ^ 2 ≤ t * B / 4 := fun w hw => by
      have := sq_le_sq' (neg_le_of_abs_le hw) (le_of_abs_le hw)
      linarith only [this, hsq]
    have e0 := sq_le _ (hp' 0)
    have e1 := sq_le _ (hp' 1)
    have f0 := sq_le _ (hq' 0)
    have f1 := sq_le _ (hq' 1)
    linarith only [e0, e1, f0, f1,
      sq_nonneg (p 0 - c₁ 0 + (q 0 - c₂ 0)), sq_nonneg (p 1 - c₁ 1 + (q 1 - c₂ 1))]
  have hnum : (∏ j : Fin (2 + 1), heatKernel (cutTimes t j.succ - cutTimes t j.castSucc)
      (cutPositions (startPoint c₁ c₂) (endPoint c₁ c₂) ![p, q] j.succ -
        cutPositions (startPoint c₁ c₂) (endPoint c₁ c₂) ![p, q] j.castSucc)) =
      heatKernel t (p - startPoint c₁ c₂) * heatKernel t (q - p) *
        heatKernel t (endPoint c₁ c₂ - q) := by
    rw [Fin.prod_univ_three]
    simp [cutTimes, cutPositions, Fin.cons]
    rw [show 2 * t - t = t by ring]
    rfl
  have hlast : cutTimes t (Fin.last (2 + 1)) - cutTimes t 0 = 3 * t := by
    simp [cutTimes]; ring
  have hden : bridgeCutDensity (cutTimes t) (startPoint c₁ c₂) (endPoint c₁ c₂) ![p, q] =
      3 * ((2 * Real.pi * t) ^ 2)⁻¹ * Real.exp (-(‖p - startPoint c₁ c₂‖ ^ 2 + ‖q - p‖ ^ 2 +
        ‖endPoint c₁ c₂ - q‖ ^ 2 - ‖endPoint c₁ c₂ - startPoint c₁ c₂‖ ^ 2 / 3) / (2 * t)) := by
    unfold bridgeCutDensity
    rw [hnum, hlast]
    unfold heatKernel
    set ee := Real.exp (-‖endPoint c₁ c₂ - startPoint c₁ c₂‖ ^ 2 / (2 * (3 * t))) with hee
    have hee0 : ee ≠ 0 := (Real.exp_pos _).ne'
    have h : Real.exp (-‖p - startPoint c₁ c₂‖ ^ 2 / (2 * t)) *
        Real.exp (-‖q - p‖ ^ 2 / (2 * t)) * Real.exp (-‖endPoint c₁ c₂ - q‖ ^ 2 / (2 * t)) =
        Real.exp (-(‖p - startPoint c₁ c₂‖ ^ 2 + ‖q - p‖ ^ 2 + ‖endPoint c₁ c₂ - q‖ ^ 2 -
          ‖endPoint c₁ c₂ - startPoint c₁ c₂‖ ^ 2 / 3) / (2 * t)) * ee := by
      rw [hee, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
      congr 1
      field_simp
      ring
    have hpi : (0 : ℝ) < Real.pi := Real.pi_pos
    calc _ = ((2 * Real.pi * t)⁻¹ * (2 * Real.pi * t)⁻¹ * (2 * Real.pi * t)⁻¹ *
          (Real.exp (-‖p - startPoint c₁ c₂‖ ^ 2 / (2 * t)) *
        Real.exp (-‖q - p‖ ^ 2 / (2 * t)) * Real.exp (-‖endPoint c₁ c₂ - q‖ ^ 2 / (2 * t)))) /
          ((2 * Real.pi * (3 * t))⁻¹ * ee) := by ring
      _ = _ := by rw [h]; field_simp
  rw [hden]
  have hpos : 0 < 3 * ((2 * Real.pi * t) ^ 2)⁻¹ := by positivity
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hpos.le
  rw [neg_div, neg_le_neg_iff, show 3 * B / 2 = 3 * (t * B) / (2 * t) by field_simp]
  exact div_le_div_of_nonneg_right key (by positivity)
