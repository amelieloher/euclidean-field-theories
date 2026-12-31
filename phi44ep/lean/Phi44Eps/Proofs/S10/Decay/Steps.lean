module

public import Phi44Eps.Defs.S10.Weights
import Phi44Eps.Proofs.S10.Decay.Scalar

/-!
# Steps 1 and 2 of the proof of Proposition 10.2, for two functions

Paper `paper/phi44eps.tex`, lines 3491–3506. Here `d` stands for the distance of the two laws, `D` for the difference of the couplings and `a` for the first factor on the right of (e.fix.scalar). The conclusion of Proposition 10.5 with `S = ∞` is
the hypothesis `Comparison`.
-/

public section

open Set
open scoped ENNReal

namespace Phi44Eps.Proofs

namespace CriticalDecay

/-- The conclusion of Proposition 10.5 on the infinite window, for all weights. -/
@[expose] def Comparison (θ C ε : ℝ) (d : ℝ → ℝ≥0∞) (D a : ℝ → ℝ) : Prop :=
  ∀ w : ℝ → ℝ, IsComparisonWeight θ ⊤ w →
    weightedSup ⊤ w d ≤ ENNReal.ofReal C * (comparisonInitial ε ⊤ w (d 1) + weightedSup ⊤ w fun R => ENNReal.ofReal |D R|) ∧
    ∃ f : ℝ → ℝ, (∀ R ∈ lengthWindow ⊤, HasDerivAt D (R⁻¹ * (a R * D R + f R)) R) ∧
      weightedSup ⊤ w (fun R => ENNReal.ofReal |f R|) ≤ ENNReal.ofReal (C * ε ^ 2) * (comparisonInitial ε ⊤ w (d 1) + weightedSup ⊤ w fun R => ENNReal.ofReal |D R|)

private theorem le_div_of_ofReal_mul_le {w B : ℝ} (hw : 0 < w) {x : ℝ≥0∞} (h : ENNReal.ofReal w * x ≤ ENNReal.ofReal B) : x ≤ ENNReal.ofReal (B / w) := by
  rw [ENNReal.ofReal_div_of_pos hw, ENNReal.le_div_iff_mul_le (Or.inl (ENNReal.ofReal_pos.2 hw).ne') (Or.inl ENNReal.ofReal_ne_top), mul_comm]
  exact h

/-- **Step 1** (line 3493): `dist_R ≤ C(ε² + R^{-θ})`. -/
theorem distance_le_waiting {θ C ε A E : ℝ} (hθ : 0 < θ) (hC : 0 ≤ C) (h0 : 0 < ε) (h1 : ε ≤ 1) (hA : 0 ≤ A) (hE : 0 ≤ E) {d : ℝ → ℝ≥0∞} {D a : ℝ → ℝ} (H : Comparison θ C ε d D a)
    (hd : d 1 ≤ ENNReal.ofReal E) (hD : ∀ R, 1 ≤ R → |D R| ≤ A * ε ^ 2) {R : ℝ} (hR : 1 ≤ R) : d R ≤ ENNReal.ofReal (C * (E + 1 + A) * (ε ^ 2 + R ^ (-θ))) := by
  have hpos : ∀ r : ℝ, 1 ≤ r → 0 < ε ^ 2 + r ^ (-θ) := fun r hr => by
    have := Real.rpow_pos_of_pos (one_pos.trans_le hr) (-θ)
    positivity
  have hε2 : ε ^ 2 ≤ 1 := pow_le_one₀ h0.le h1
  obtain ⟨H1, -⟩ := H _ (isComparisonWeight_waiting h0 hθ)
  have e1 : ENNReal.ofReal (ε ^ 2 + (1 : ℝ) ^ (-θ))⁻¹ ≤ 1 := by
    rw [Real.one_rpow, ← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (inv_le_one_of_one_le₀ (by nlinarith))
  have e2 : comparisonInitial ε ⊤ (fun R => (ε ^ 2 + R ^ (-θ))⁻¹) (d 1) ≤ ENNReal.ofReal (E + 1) := by
    rw [comparisonInitial_top, ENNReal.ofReal_add hE zero_le_one]
    exact (mul_le_of_le_one_left zero_le e1).trans (add_le_add hd (ENNReal.ofReal_le_ofReal hε2))
  have e3 : weightedSup ⊤ (fun R => (ε ^ 2 + R ^ (-θ))⁻¹) (fun R => ENNReal.ofReal |D R|) ≤ ENNReal.ofReal A := by
    refine weightedSup_abs_le (fun r hr => (inv_pos.2 (hpos r hr)).le) fun r hr => ?_
    rw [inv_mul_le_iff₀ (hpos r hr)]
    have := mul_nonneg (Real.rpow_nonneg (zero_le_one.trans hr) (-θ)) hA
    linarith [hD r hr]
  have e4 := (le_weightedSup (w := fun R => (ε ^ 2 + R ^ (-θ))⁻¹) (F := d) hR).trans (H1.trans (mul_le_mul' le_rfl (add_le_add e2 e3)))
  rw [← ENNReal.ofReal_add (by linarith) hA, ← ENNReal.ofReal_mul hC] at e4
  have e5 := le_div_of_ofReal_mul_le (inv_pos.2 (hpos R hR)) e4
  rwa [div_inv_eq_mul] at e5

/-- **Step 2** (e.fix.decay, line 3496): `dist_R + |g - g̃| ≤ Cε² R^{-ϖ}`. -/
theorem distance_add_le {θ C C₁ c₁ ε A E : ℝ} (hC : 0 < C) (h0 : 0 < ε) (hA : 0 ≤ A) (hE : 0 ≤ E) {d : ℝ → ℝ≥0∞} {D a : ℝ → ℝ} (H : Comparison θ C ε d D a)
    (hd : d 1 ≤ ENNReal.ofReal (E * ε ^ 2)) (hD : ∀ R, 1 ≤ R → |D R| ≤ A * ε ^ 2) (ha : ∀ R, 1 ≤ R → a R ≤ -(ε - C₁ * ε ^ 2)) (hc : C₁ + 4 * C ≤ c₁)
    (hϖ : 0 < ε - c₁ * ε ^ 2) (hϖθ : ε - c₁ * ε ^ 2 ≤ θ) {R : ℝ} (hR : 1 ≤ R) :
    d R + ENNReal.ofReal |D R| ≤ ENNReal.ofReal ((C + 1) * (2 * A + 2 * E + 2) * ε ^ 2 * R ^ (-(ε - c₁ * ε ^ 2))) := by
  set ϖ := ε - c₁ * ε ^ 2 with hϖdef
  have hε2 : 0 < ε ^ 2 := by positivity
  set w : ℝ → ℝ := fun r => min r R ^ ϖ with hw
  have hmin : ∀ r : ℝ, 1 ≤ r → 0 < min r R := fun r hr => lt_min (by linarith) (by linarith)
  have hwpos : ∀ r : ℝ, 1 ≤ r → 0 < w r := fun r hr => Real.rpow_pos_of_pos (hmin r hr) _
  have hwR : w R = R ^ ϖ := by simp only [hw, min_self]
  have hw1 : w 1 = 1 := by simp only [hw, min_eq_left hR, Real.one_rpow]
  obtain ⟨H1, f, hf, H2⟩ := H w (isComparisonWeight_min hϖ.le hϖθ hR)
  have hI : comparisonInitial ε ⊤ w (d 1) ≤ ENNReal.ofReal ((E + 1) * ε ^ 2) := by
    rw [comparisonInitial_top, hw1, ENNReal.ofReal_one, one_mul, add_mul, one_mul, ENNReal.ofReal_add (by positivity) hε2.le]
    exact add_le_add hd le_rfl
  have hfin : weightedSup ⊤ w (fun R => ENNReal.ofReal |D R|) ≠ ⊤ := by
    refine ne_top_of_le_ne_top ENNReal.ofReal_ne_top (weightedSup_abs_le (B := R ^ ϖ * (A * ε ^ 2)) (fun r hr => (hwpos r hr).le) fun r hr => ?_)
    exact mul_le_mul (Real.rpow_le_rpow (hmin r hr).le (min_le_right _ _) hϖ.le) (hD r hr) (abs_nonneg _) (by positivity)
  set s : ℝ := (weightedSup ⊤ w fun R => ENNReal.ofReal |D R|).toReal with hs
  have hs0 : 0 ≤ s := ENNReal.toReal_nonneg
  set B : ℝ := (E + 1) * ε ^ 2 + s with hB
  have hB0 : 0 < B := by positivity
  have hbd : comparisonInitial ε ⊤ w (d 1) + weightedSup ⊤ w (fun R => ENNReal.ofReal |D R|) ≤ ENNReal.ofReal B := by
    rw [hB, ENNReal.ofReal_add (by positivity) hs0, hs, ENNReal.ofReal_toReal hfin]
    exact add_le_add hI le_rfl
  -- the bound of `f`
  have hf' : ∀ r, 1 ≤ r → |f r| ≤ C * ε ^ 2 * B * min r R ^ (-ϖ) := fun r hr => by
    have h1 := (le_weightedSup (w := w) (F := fun R => ENNReal.ofReal |f R|) hr).trans (H2.trans (mul_le_mul' le_rfl hbd))
    rw [← ENNReal.ofReal_mul (p := C * ε ^ 2) (by positivity)] at h1
    have h2 := (ENNReal.ofReal_le_ofReal_iff (div_nonneg (by positivity) (hwpos r hr).le)).1 (le_div_of_ofReal_mul_le (hwpos r hr) h1)
    rwa [Real.rpow_neg (hmin r hr).le, ← div_eq_mul_inv]
  set K : ℝ := A * ε ^ 2 + B / 2 with hK
  have hK0 : 0 < K := by positivity
  have hgap : 4 * C * ε ^ 2 ≤ ε - C₁ * ε ^ 2 - ϖ := by
    have := mul_le_mul_of_nonneg_right hc hε2.le
    rw [hϖdef]
    linarith
  have hF : C * ε ^ 2 * B < K * (ε - C₁ * ε ^ 2 - ϖ) := by
    have h1 : B / 2 * (4 * C * ε ^ 2) ≤ K * (ε - C₁ * ε ^ 2 - ϖ) := mul_le_mul (by rw [hK]; linarith [mul_nonneg hA hε2.le]) hgap (by positivity) hK0.le
    have h2 : 0 < C * ε ^ 2 * B := by positivity
    linarith
  -- the two parts of the window
  have hleft : ∀ r, 1 ≤ r → r ≤ R → |D r| ≤ K * r ^ (-ϖ) := fun r hr hrR => by
    refine abs_le_barrier (F := C * ε ^ 2 * B) (L := ε - C₁ * ε ^ 2) one_pos hr (fun x hx => hf x (mem_window.2 hx.1)) (fun x hx => ha x hx.1) (fun x hx => ?_) hK0.le hF ?_
    · simpa only [min_eq_left (hx.2.trans hrR)] using hf' x hx.1
    · rw [Real.one_rpow, mul_one]
      exact (hD 1 le_rfl).trans (by rw [hK]; linarith)
  have hP : 0 < R ^ (-ϖ) := Real.rpow_pos_of_pos (by linarith) _
  have hright : ∀ r, R ≤ r → |D r| ≤ K * R ^ (-ϖ) := fun r hr => by
    have h := abs_le_barrier (σ := 0) (F := C * ε ^ 2 * B * R ^ (-ϖ)) (K := K * R ^ (-ϖ)) (L := ε - C₁ * ε ^ 2) (by linarith) hr (fun x hx => hf x (mem_window.2 (hR.trans hx.1)))
      (fun x hx => ha x (hR.trans hx.1)) (fun x hx => ?_) (by positivity) ?_ ?_
    · simpa only [neg_zero, Real.rpow_zero, mul_one] using h
    · simpa only [min_eq_right hx.1, neg_zero, Real.rpow_zero, mul_one] using hf' x (hR.trans hx.1)
    · have h1 := mul_lt_mul_of_pos_right hF hP
      have h2 : 0 ≤ K * R ^ (-ϖ) * ϖ := by positivity
      linarith
    · simpa only [neg_zero, Real.rpow_zero, mul_one] using hleft R hR le_rfl
  have hall : ∀ r, 1 ≤ r → w r * |D r| ≤ K := fun r hr => by
    have h1 : |D r| ≤ K * min r R ^ (-ϖ) := by
      rcases le_total r R with h | h
      · rw [min_eq_left h]; exact hleft r hr h
      · rw [min_eq_right h]; exact hright r h
    rw [Real.rpow_neg (hmin r hr).le, ← div_eq_mul_inv, le_div_iff₀ (hwpos r hr), mul_comm] at h1
    exact h1
  -- absorption
  have hsK : s ≤ K := ENNReal.toReal_le_of_le_ofReal hK0.le (weightedSup_abs_le (fun r hr => (hwpos r hr).le) hall)
  have hBle : B ≤ (2 * A + 2 * E + 2) * ε ^ 2 := by linarith
  have hsle : K ≤ (2 * A + 2 * E + 2) * ε ^ 2 := by linarith [mul_nonneg hE hε2.le]
  have hdR := (le_weightedSup (w := w) (F := d) hR).trans (H1.trans (mul_le_mul' le_rfl hbd))
  rw [← ENNReal.ofReal_mul hC.le] at hdR
  have hdR' := le_div_of_ofReal_mul_le (hwpos R hR) hdR
  rw [hwR, div_eq_mul_inv, ← Real.rpow_neg (by linarith)] at hdR'
  refine (add_le_add hdR' (ENNReal.ofReal_le_ofReal (hleft R hR le_rfl))).trans ?_
  rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← add_mul]
  refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right ?_ hP.le)
  have := mul_le_mul_of_nonneg_left hBle hC.le
  linarith

end CriticalDecay

end Phi44Eps.Proofs
