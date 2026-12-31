module

public import Phi44.Proofs.S1314.Ratio.Taylor
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Extracting the stiffness from the two momenta

The common quartic term cancels, leaving the coefficient difference after
division by `12(Rp₁)²`. This is the comparison at paper line 5121.
-/

open Filter
open scoped Topology

namespace Phi44.Proofs.Ratio

/-- After normalization by `R²`, the two comparisons of the symbol at
`t` and `2t` control the stiffness difference. -/
public theorem stiffness_from_two_momenta
    {A : ℝ → ℂ} {ν g R t T E : ℝ} {v : ℂ}
    (hR : 1 ≤ R) (ht : 0 < t) (ht' : t ≤ 1 / 4) (hx : (R * t) ^ 3 = g)
    (hν : |ν| ≤ 2) (hT : 0 ≤ T)
    (hpoly : ‖(R : ℂ) ^ 2 * (16 * A t - A (2 * t) - 15 * A 0 - 12 * v * (t : ℂ) ^ 2)‖ ≤
      T * (R * t) ^ 6)
    (he : ∀ u ∈ ({t, 2 * t} : Set ℝ), ‖(R : ℂ) ^ 2 *
      (A u - A 0 - ((ν * latticeSymbol (axis u) : ℝ) : ℂ))‖ ≤ E * g ^ 2 * (1 + |Real.log g|)) :
    ‖v - (ν : ℂ)‖ ≤ (T + 640 + 17 * E) / 12 * ((R * t) * (1 + |Real.log g|)) * g := by
  let δ (u : ℝ) : ℂ := (R : ℂ) ^ 2 * (A u - A 0 - ((ν * latticeSymbol (axis u) : ℝ) : ℂ))
  let D : ℝ := 16 * latticeSymbol (axis t) - latticeSymbol (axis (2 * t)) - 12 * t ^ 2
  have h₁ : ‖δ t‖ ≤ E * g ^ 2 * (1 + |Real.log g|) := he t (by simp)
  have h₂ : ‖δ (2 * t)‖ ≤ E * g ^ 2 * (1 + |Real.log g|) := he (2 * t) (by simp)
  have hδ : ‖16 * δ t - δ (2 * t)‖ ≤ 17 * E * g ^ 2 * (1 + |Real.log g|) := by
    refine (norm_sub_le ..).trans ?_
    rw [norm_mul, Complex.norm_ofNat]
    linarith only [h₁, h₂]
  have htrig : |D| ≤ 320 * t ^ 6 := by
    simpa only [D, abs_of_pos ht] using lattice_two_momenta t (by rwa [abs_of_pos ht])
  have hD : ‖((R ^ 2 * ν * D : ℝ) : ℂ)‖ ≤ 640 * (R * t) ^ 6 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (sq_nonneg R)]
    calc
      _ ≤ (R ^ 2 * 2) * (320 * t ^ 6) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hν (sq_nonneg R)) htrig (abs_nonneg _) (by positivity)
      _ ≤ _ := by
        have hR6 : R ^ 2 ≤ R ^ 6 := pow_le_pow_right₀ hR (by decide)
        rw [mul_pow]
        nlinarith only [mul_le_mul_of_nonneg_right hR6 (by positivity : 0 ≤ t ^ 6)]
  have hid : (R : ℂ) ^ 2 * (16 * A t - A (2 * t) - 15 * A 0 - 12 * v * (t : ℂ) ^ 2) =
      (16 * δ t - δ (2 * t)) + ((R ^ 2 * ν * D : ℝ) : ℂ) -
        ((12 * (R * t) ^ 2 : ℝ) : ℂ) * (v - ν) := by
    dsimp only [δ, D]
    push_cast
    ring
  have hbudget :
      12 * (R * t) ^ 2 * ‖v - (ν : ℂ)‖ ≤ (T + 640) * (R * t) ^ 6 +
        17 * E * g ^ 2 * (1 + |Real.log g|) := by
    let P := (R : ℂ) ^ 2 * (16 * A t - A (2 * t) - 15 * A 0 - 12 * v * (t : ℂ) ^ 2)
    have htriangle := norm_sub_le (16 * δ t - δ (2 * t) + ((R ^ 2 * ν * D : ℝ) : ℂ)) P
    have hc : 0 ≤ 12 * (R * t) ^ 2 := by positivity
    rw [show (16 * δ t - δ (2 * t) + ((R ^ 2 * ν * D : ℝ) : ℂ)) - P =
      ((12 * (R * t) ^ 2 : ℝ) : ℂ) * (v - ν) by dsimp only [P]; rw [hid]; ring,
      norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hc] at htriangle
    have hinner := norm_add_le (16 * δ t - δ (2 * t)) ((R ^ 2 * ν * D : ℝ) : ℂ)
    exact htriangle.trans (by linarith only [hinner, hpoly, hD, hδ])
  have hxpos : 0 < R * t := mul_pos (zero_lt_one.trans_le hR) ht
  have hxpow : (R * t) ^ 6 = g ^ 2 := by rw [← hx]; ring
  have hcoeff : 0 ≤ (T + 640) * (R * t) ^ 6 := by positivity
  have hlog := le_mul_of_one_le_right hcoeff
    (le_add_of_nonneg_right (abs_nonneg (Real.log g)))
  apply le_of_mul_le_mul_left _ (show 0 < 12 * (R * t) ^ 2 by positivity)
  calc
    _ ≤ (T + 640 + 17 * E) * (R * t) ^ 6 * (1 + |Real.log g|) := by
      rw [← hxpow] at hbudget
      linarith only [hbudget, hlog]
    _ = _ := by rw [← hx]; ring

/-- Mesoscopic momentum scale `x = g_m^{1/3}` and the vanishing
factor in the stiffness error. -/
public theorem cube_root_scales {g : ℕ → ℝ} (hg : ∀ m, 0 < g m)
    (hlim : Tendsto g atTop (𝓝 0)) :
    let x (m : ℕ) := g m ^ (1 / 3 : ℝ)
    (∀ m, 0 < x m ∧ x m ^ (3 : ℕ) = g m) ∧ Tendsto x atTop (𝓝 0) ∧
      Tendsto (fun m => x m * (1 + |Real.log (g m)|)) atTop (𝓝 0) := by
  let x (m : ℕ) := g m ^ (1 / 3 : ℝ)
  have hroot (m : ℕ) : x m ^ (3 : ℕ) = g m := by
    dsimp only [x]
    rw [← Real.rpow_mul_natCast (hg m).le]
    norm_num
  have hxpos (m : ℕ) : 0 < x m := Real.rpow_pos_of_pos (hg m) _
  have hx : Tendsto x atTop (𝓝 0) := by
    have hcont := (Real.continuousAt_rpow_const 0 (1 / 3) (.inr (by norm_num))).tendsto
    rw [Real.zero_rpow (by norm_num : (1 / 3 : ℝ) ≠ 0)] at hcont
    exact hcont.comp hlim
  have hgWithin : Tendsto g atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨hlim, Eventually.of_forall hg⟩
  have hlog := (tendsto_log_mul_rpow_nhdsGT_zero (by norm_num : (0 : ℝ) < 1 / 3)).comp hgWithin
  have hlog' : Tendsto (fun m => x m * |Real.log (g m)|) atTop (𝓝 0) := by
    refine (hlog.abs.congr' (Eventually.of_forall fun m => ?_)).trans_eq (congrArg nhds abs_zero)
    change |Real.log (g m) * x m| = _
    rw [abs_mul, abs_of_pos (hxpos m), mul_comm]
  refine ⟨fun m => ⟨hxpos m, hroot m⟩, hx, ?_⟩
  simpa only [mul_add, mul_one, add_zero] using hx.add hlog'

end Phi44.Proofs.Ratio
