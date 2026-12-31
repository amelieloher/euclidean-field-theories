module

public import Phi44Eps.Statements.S7.WeakStatements
import Phi44Eps.Proofs.S5.Limits.Monotone
import Phi44Eps.Proofs.S6.Bubble.Proof
import Phi44Eps.Proofs.S6.Growth.Proof
import Phi44Eps.Proofs.S7.Running.Proof
import Phi44Eps.Proofs.S7.Weak.Exit

/-!
# The coupling at large lengths and the strip before `R_*`

The first steps of the proof of Theorem 7.8, `paper/phi44eps.tex`: the length `r(θ)` of (e.flow.small), lines 2237–2241, Step 1, lines 2257–2265, and the bound `g_R ≤ 6 R^ε g` of line 2279.
-/

public section

open Set
open scoped ENNReal

namespace Phi44Eps.Proofs.WeakRegion

variable {ε : ℝ} {g : ℝ≥0∞} {lam R : ℝ}

/-- (e.flow.small), line 2240: from the length `r(θ)` on the coupling is at most `θ`, as long as `R^ε ≤ e` and `y_R ≥ 9/10`. -/
theorem exists_small_length {θ : ℝ} (hθ : 0 < θ) : ∃ r : ℝ, 1 ≤ r ∧ ∀ (ε : ℝ) (g : ℝ≥0∞) (lam R : ℝ), IsFlowParam ε g lam → r ≤ R → R ^ ε ≤ Real.exp 1 →
    cutSusceptibility ε g lam R < ⊤ → 9 / 10 ≤ runningMass ε g lam R → runningCoupling ε g lam R ≤ θ := by
  have he := Real.exp_pos 1
  obtain ⟨R₀, -, h⟩ := bubbleGrowth (9 / 10) (by norm_num) (θ / (2 * Real.exp 1)) (by positivity)
  refine ⟨max R₀ 1, le_max_right _ _, fun ε g lam R hp hR hRε hχ hy => ?_⟩
  have h1 := (h ε hp.1 (by linarith only [hp.2.1]) g hp.2.2.1 lam (fun hg => neg_pos.1 (hp.2.2.2 hg)) R ((le_max_left _ _).trans hR) hχ hy).2.2.2
  refine h1.trans ((mul_le_mul_of_nonneg_left hRε (by positivity)).trans_eq ?_)
  field_simp

/-- `R^ε ≤ e` for `1 ≤ R ≤ R_*` if `ε ≤ 1/(1 + log R_*)` (lines 2253–2255). -/
theorem rpow_le_exp {Rstar : ℝ} (hε : 0 ≤ ε) (hR : 1 ≤ R) (hRs : R ≤ Rstar) (h : ε ≤ 1 / (1 + Real.log Rstar)) : R ^ ε ≤ Real.exp 1 := by
  have hR0 : 0 < R := one_pos.trans_le hR
  have hlog : 0 ≤ Real.log Rstar := Real.log_nonneg (hR.trans hRs)
  have h1 : Real.log R ≤ Real.log Rstar := Real.log_le_log hR0 hRs
  rw [le_div_iff₀ (by linarith only [hlog])] at h
  rw [Real.rpow_def_of_pos hR0]
  refine Real.exp_le_exp.2 ?_
  have h2 := mul_le_mul_of_nonneg_right h1 hε
  linarith only [h, h2, hε]

/-- `χ_R` increases with the length (line 2257). -/
theorem susceptibility_lt_top_of_le (hp : IsFlowParam ε g lam) {r : ℝ} (hr : 0 < r) (hrR : r ≤ R) (hχ : cutSusceptibility ε g lam R < ⊤) :
    cutSusceptibility ε g lam r < ⊤ := by
  have hR := hr.trans_le hrR
  have h := freeLawLimitsMonotone ε ⟨hp.1, by linarith only [hp.2.1]⟩ g lam _ hp.2.2 (ENNReal.ofReal_pos.2 hR)
  have hle := (h.2.2.2.2 _ lam (ENNReal.ofReal_pos.2 hr) (ENNReal.ofReal_le_ofReal hrR) le_rfl hp.2.2).1
  rw [chiTop_ofReal ε g lam hr, chiTop_ofReal ε g lam hR] at hle
  exact hle.trans_lt hχ

/-- The equation of `y_R`: at a distance `s > 0` from one with `ρ_R < s`, the number `y_R` moves away from one (lines 2259–2263 and 2277). -/
theorem mass_leaves (hp : IsFlowParam ε g lam) (hR : 0 < R) (hχ : cutSusceptibility ε g lam R < ⊤) {s : ℝ} (hs : 0 < s) (hs1 : s ≤ 1 / 10)
    (hy : |runningMass ε g lam R - 1| = s) (hρ : massLoop ε g lam R ≤ s) :
    ∃ y' : ℝ, HasDerivAt (runningMass ε g lam) y' R ∧ 0 < (runningMass ε g lam R - 1) * (R * y') := by
  obtain ⟨-, hρ0, -, -, -, hd, -⟩ := runningEquations ε g lam R hp hR hχ
  refine ⟨_, hd, ?_⟩
  rw [mul_inv_cancel_left₀ hR.ne']
  set y := runningMass ε g lam R
  set ρ := massLoop ε g lam R
  have hα : 3 / 2 ≤ alphaExp ε := by
    unfold alphaExp
    linarith only [hp.1]
  have hy0 : 0 < y := by linarith only [(abs_le.1 (hy.le.trans hs1)).1]
  have hsq : (y - 1) * (y - 1) = s * s := by rw [← abs_mul_abs_self, hy]
  have h1 : ρ * (y - 1) ≤ s * s := (mul_le_mul_of_nonneg_left (hy ▸ le_abs_self _) hρ0).trans (mul_le_mul_of_nonneg_right hρ hs.le)
  have h2 : 3 / 2 * (s * s) ≤ alphaExp ε * (s * s) := mul_le_mul_of_nonneg_right hα (by positivity)
  have h3 : (y - 1) * (alphaExp ε * y * (y - 1) - ρ * y) = y * (alphaExp ε * ((y - 1) * (y - 1)) - ρ * (y - 1)) := by ring
  rw [h3, hsq]
  exact mul_pos hy0 (by linarith only [h1, h2, mul_pos hs hs])

/-- **Step 1**, lines 2257–2265: the wide strip extends to the lengths before `R_*`. -/
theorem strip_before (hp : IsFlowParam ε g lam) {r₀ Rstar θ : ℝ} (hr : 1 ≤ r₀)
    (hsmall : ∀ R ∈ Icc r₀ Rstar, cutSusceptibility ε g lam R < ⊤ → 9 / 10 ≤ runningMass ε g lam R → runningCoupling ε g lam R ≤ θ)
    (hloop : ∀ R : ℝ, 1 ≤ R → cutSusceptibility ε g lam R < ⊤ → |runningMass ε g lam R - 1| ≤ 1 / 10 → runningCoupling ε g lam R ≤ θ →
      massLoop ε g lam R ≤ 1 / 100)
    (hχ : cutSusceptibility ε g lam Rstar < ⊤) (hy : |runningMass ε g lam Rstar - 1| ≤ 1 / 10) : InStrip (1 / 10) ε g lam (Icc r₀ Rstar) := by
  have hpos (R : ℝ) (hR : R ∈ Icc r₀ Rstar) : 0 < R := one_pos.trans_le (hr.trans hR.1)
  have hfin (R : ℝ) (hR : R ∈ Icc r₀ Rstar) : cutSusceptibility ε g lam R < ⊤ := susceptibility_lt_top_of_le hp (hpos R hR) hR.2 hχ
  have hd (R : ℝ) (hR : R ∈ Icc r₀ Rstar) := (runningEquations ε g lam R hp (hpos R hR) (hfin R hR)).2.2.2.2.2.1
  have hiff (t : ℝ) : (t - 1) ^ 2 ≤ (1 / 10) ^ 2 ↔ |t - 1| ≤ 1 / 10 := by rw [sq_le_sq, abs_of_pos (show (0 : ℝ) < 1 / 10 by norm_num)]
  have hmain := le_of_last_entry (f := fun R => (runningMass ε g lam R - 1) ^ 2) (a := r₀) (b := Rstar) (k := (1 / 10) ^ 2)
    (fun R hR => (((hd R hR).continuousAt.sub continuousAt_const).pow 2).continuousWithinAt) ((hiff _).2 hy) ?_
  · exact fun R hR => ⟨hfin R hR, (hiff _).1 (hmain R hR)⟩
  intro R hR heq
  have hR' : R ∈ Icc r₀ Rstar := ⟨hR.1.le, hR.2⟩
  have hR0 := hpos R hR'
  have habs : |runningMass ε g lam R - 1| = 1 / 10 := by
    rw [← abs_of_pos (show (0 : ℝ) < 1 / 10 by norm_num)]
    exact (sq_eq_sq_iff_abs_eq_abs _ _).1 heq
  have hg := hsmall R hR' (hfin R hR') (by linarith only [(abs_le.1 habs.le).1])
  have hρ := hloop R (hr.trans hR'.1) (hfin R hR') habs.le hg
  obtain ⟨y', hy', hsign⟩ := mass_leaves hp hR0 (hfin R hR') (by norm_num) le_rfl habs (hρ.trans (by norm_num))
  refine ⟨_, ?_, (hy'.sub_const 1).pow 2⟩
  have h1 : 0 < (runningMass ε g lam R - 1) * y' := by
    refine pos_of_mul_pos_right (a := R) ?_ hR0.le
    linarith only [hsign, mul_left_comm R (runningMass ε g lam R - 1) y']
  simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
  linarith only [h1]

/-- The upper bound in (ii), line 2279: `g_R ≤ C min(g,1)` if `R^ε ≤ e` and `g_R ≤ 1`. -/
theorem coupling_le_min (hp : IsFlowParam ε g lam) (hR : 0 < R) (hχ : cutSusceptibility ε g lam R < ⊤) (hRε : R ^ ε ≤ Real.exp 1)
    (h1 : runningCoupling ε g lam R ≤ 1) : runningCoupling ε g lam R ≤ 6 * Real.exp 1 * (min g 1).toReal := by
  have he : 1 ≤ Real.exp 1 := Real.one_le_exp zero_le_one
  rcases le_total 1 g with hg | hg
  · rw [min_eq_right hg, ENNReal.toReal_one]
    linarith only [he, h1]
  · rw [min_eq_left hg]
    have hgtop : g ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top hg
    obtain ⟨G, hG, rfl⟩ : ∃ G : ℝ, 0 < G ∧ g = ENNReal.ofReal G :=
      ⟨g.toReal, ENNReal.toReal_pos hp.2.2.1.ne' hgtop, (ENNReal.ofReal_toReal hgtop).symm⟩
    rw [ENNReal.toReal_ofReal hG.le]
    have hgR := (runningEquations ε _ lam R hp hR hχ).1.coupling_pos
    set γ := runningCoupling ε (ENNReal.ofReal G) lam R
    have h2 := (couplingBubble ε hp.1 (by linarith only [hp.2.1]) _ hp.2.2.1 lam (fun hg => neg_pos.1 (hp.2.2.2 hg)) R hR hχ).2.2.2.2
    have hB : 1 / (3 * G) ≤ bubble ε (ENNReal.ofReal G) lam R := by
      rw [bubble_ofReal hG]
      exact le_add_of_nonneg_right (tsum_nonneg fun _ => sq_nonneg _)
    have hRpos : 0 < R ^ ε := Real.rpow_pos_of_pos hR ε
    rw [Real.rpow_neg hR.le] at h2
    have h3 := (mul_le_mul_of_nonneg_left hB (by positivity : 0 ≤ (R ^ ε)⁻¹ * γ)).trans h2
    have h4 : γ ≤ 6 * R ^ ε * G := by
      have h5 : (R ^ ε)⁻¹ * γ * (1 / (3 * G)) = γ / (R ^ ε * (3 * G)) := by field_simp
      rw [h5, div_le_iff₀ (by positivity)] at h3
      linarith only [h3]
    exact h4.trans (by gcongr)

end Phi44Eps.Proofs.WeakRegion
