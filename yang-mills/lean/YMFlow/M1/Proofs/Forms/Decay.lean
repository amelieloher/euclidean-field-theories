module

public import YMFlow.M1.Defs.GaussStep
public import Mathlib.Analysis.SpecificLimits.Normed
import YMFlow.Lib.Misc.Misc07
public import YMFlow.Lib.SUChart.SUChart03
import YMFlow.Lib.SUChart.SUChart11

/-!
# Forms: exponential sums over the links of `ℤ⁴` and the weighted norm of a kernel with two decay rates

`min {a, e^{-c d}} ≤ a^{1-θ} e^{-θ c d}` turns the bound `|D(e,e')| ≤ A min {a, e^{-c₀|e-e'|}}` of
Statement 7.1(iii) into the bound of `‖D‖_ν` of (iv).
-/

public section

noncomputable section

open scoped ENNReal NNReal

namespace YMFlow.M1.Forms

open YMFlow

/-! ## Exponential sums over `ℤ⁴` and its links -/

/-! ## The weighted norm -/

theorem min_le_rpow {a E θ : ℝ} (ha : 0 < a) (hE : 0 < E) (h0 : 0 ≤ θ) (h1 : θ ≤ 1) :
    min a E ≤ a ^ (1 - θ) * E ^ θ := by
  have hm : 0 < min a E := lt_min ha hE
  have e1 : min a E = min a E ^ (1 - θ) * min a E ^ θ := by
    rw [← Real.rpow_add hm]; simp
  rw [e1]
  exact mul_le_mul (Real.rpow_le_rpow hm.le (min_le_left _ _) (by linarith))
    (Real.rpow_le_rpow hm.le (min_le_right _ _) h0) (by positivity) (by positivity)

/-- The sum over `e'` of a function bounded by `B e^{-δ|e-e'|}`. -/
theorem tsum_ofReal_le {g : Link ℤ → ℝ} {B δ : ℝ} (e : Link ℤ) (hδ : 0 < δ) (hB : 0 ≤ B)
    (hg : ∀ e', ENNReal.ofReal (g e') ≤ ENNReal.ofReal (B * Real.exp (-δ * ldist e e'))) :
    ∑' e', ENNReal.ofReal (g e') ≤ ENNReal.ofReal (B * (4 * Lib.SUChart.expSum δ)) := by
  obtain ⟨hs, he⟩ := Lib.SUChart.link_exp_sum δ hδ e
  calc ∑' e', ENNReal.ofReal (g e') ≤ ∑' e', ENNReal.ofReal (B * Real.exp (-δ * ldist e e')) :=
        ENNReal.tsum_le_tsum hg
    _ = ENNReal.ofReal (∑' e', B * Real.exp (-δ * ldist e e')) :=
        (ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) (hs.mul_left B)).symm
    _ = _ := by rw [tsum_mul_left, he]

/-- The pointwise bound: `e^{ν d} |D| ≤ A a^{1-θ} e^{-δ d}`. -/
theorem term_le {A a θ ν c₀ δ x : ℝ} {d : ℕ} (hA : 0 ≤ A) (ha : 0 < a) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1)
    (hδ : ν + δ ≤ θ * c₀) (hx : |x| ≤ A * min a (Real.exp (-(c₀ * d)))) :
    Real.exp (ν * d) * |x| ≤ A * a ^ (1 - θ) * Real.exp (-δ * d) := by
  have h1 := min_le_rpow ha (Real.exp_pos (-(c₀ * (d : ℝ)))) hθ0 hθ1
  rw [← Real.exp_mul] at h1
  have h2 : |x| ≤ A * (a ^ (1 - θ) * Real.exp (-(c₀ * d) * θ)) := hx.trans (mul_le_mul_of_nonneg_left h1 hA)
  have h3 : Real.exp (ν * d) * Real.exp (-(c₀ * d) * θ) ≤ Real.exp (-δ * d) := by
    rw [← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have : (0 : ℝ) ≤ d := Nat.cast_nonneg _
    nlinarith
  calc Real.exp (ν * d) * |x| ≤ Real.exp (ν * d) * (A * (a ^ (1 - θ) * Real.exp (-(c₀ * d) * θ))) :=
        mul_le_mul_of_nonneg_left h2 (Real.exp_pos _).le
    _ = A * a ^ (1 - θ) * (Real.exp (ν * d) * Real.exp (-(c₀ * d) * θ)) := by ring
    _ ≤ A * a ^ (1 - θ) * Real.exp (-δ * d) :=
        mul_le_mul_of_nonneg_left h3 (by positivity)

/-- `‖D‖_ν ≤ A a^{1-θ} · 4 Σ_x e^{-δ|x|}` for `|D(e,e')| ≤ A min {a, e^{-c₀|e-e'|}}`, `ν + δ ≤ θ c₀`. -/
theorem wnorm_decay (D : Kern) {A a θ ν c₀ δ : ℝ} (hA : 0 ≤ A) (ha : 0 < a) (hθ0 : 0 ≤ θ)
    (hθ1 : θ ≤ 1) (hδ0 : 0 < δ) (hδ : ν + δ ≤ θ * c₀)
    (hD : ∀ e e', |D e e'| ≤ A * min a (Real.exp (-(c₀ * ldist e e')))) :
    D.wnorm ν ≤ ENNReal.ofReal (A * a ^ (1 - θ) * (4 * Lib.SUChart.expSum δ)) := by
  have hB : 0 ≤ A * a ^ (1 - θ) := by positivity
  unfold Kern.wnorm
  refine iSup_le fun e => max_le ?_ ?_
  · have : ∀ e', ENNReal.ofReal (Real.exp (ν * ldist e e')) * (‖D e e'‖₊ : ℝ≥0∞) =
        ENNReal.ofReal (Real.exp (ν * ldist e e') * |D e e'|) := fun e' => Lib.Misc.ofReal_exp_mul_nnnorm _ _
    simp only [this]
    refine tsum_ofReal_le e hδ0 hB fun e' => ENNReal.ofReal_le_ofReal ?_
    exact term_le hA ha hθ0 hθ1 hδ (hD e e')
  · have : ∀ e', ENNReal.ofReal (Real.exp (ν * ldist e' e)) * (‖D e' e‖₊ : ℝ≥0∞) =
        ENNReal.ofReal (Real.exp (ν * ldist e' e) * |D e' e|) := fun e' => Lib.Misc.ofReal_exp_mul_nnnorm _ _
    simp only [this]
    refine tsum_ofReal_le e hδ0 hB fun e' => ENNReal.ofReal_le_ofReal ?_
    rw [ldist_comm e e']
    exact term_le hA ha hθ0 hθ1 hδ (hD e' e)

end YMFlow.M1.Forms
