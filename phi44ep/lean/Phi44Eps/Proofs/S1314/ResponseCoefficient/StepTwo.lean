module

public import Phi44Eps.Proofs.S1314.ResponseCoefficient.StepOne
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

/-!
# Step 2 of the proof of Proposition 14.1

Paper `paper/phi44eps.tex`, lines 5124–5137 (e.therm.step2): the Fourier transform of `V₂'` is `ψ = 2 θ u χ⁻³ Ĝ² (χ + Ĝ)`, up to an error `C (1 + S|p|)(g_S + r/S) θ u`. With `w = Ĝ/χ` and
`N = θ u = Y V/X` it is `ψ = 2 N w² (1 + w)`.
-/

public section

open Set

namespace Phi44Eps.Proofs.ResponseWave

open InsertionResponse

/-- The error of the equation of `ψ`, divided by `2N`. -/
private theorem abs_err {w ρ σ ι z T : ℝ} (hw : |w| ≤ 1) (hρ : 0 ≤ ρ) (hσ : 0 ≤ σ) (hι : 0 ≤ ι) (hρ' : ρ ≤ T) (hσ' : σ ≤ T) (hι' : ι ≤ T) (hz : |z| ≤ 2 * T) :
    |w ^ 2 * (1 + w) * (ρ - ι - σ) + w ^ 2 * (2 + 3 * w) * ρ - (2 * w + 3 * w ^ 2) * z / 2| ≤ 14 * T := by
  have hT : 0 ≤ T := hρ.trans hρ'
  have w2 : |w ^ 2| ≤ 1 := by rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) hw
  have a1 : |1 + w| ≤ 2 := (abs_add_le _ _).trans (by rw [abs_one]; linarith)
  have a2 : |2 + 3 * w| ≤ 5 := (abs_add_le _ _).trans (by rw [abs_mul, abs_two, abs_of_pos (by norm_num : (0 : ℝ) < 3)]; linarith)
  have a3 : |2 * w + 3 * w ^ 2| ≤ 5 := (abs_add_le _ _).trans (by rw [abs_mul, abs_mul, abs_two, abs_of_pos (by norm_num : (0 : ℝ) < 3)]; linarith)
  have a4 : |ρ - ι - σ| ≤ 2 * T := abs_le.2 ⟨by linarith, by linarith⟩
  have b1 : |w ^ 2 * (1 + w) * (ρ - ι - σ)| ≤ 1 * 2 * (2 * T) := by
    rw [abs_mul, abs_mul]
    exact mul_le_mul (mul_le_mul w2 a1 (abs_nonneg _) zero_le_one) a4 (abs_nonneg _) (by norm_num)
  have b2 : |w ^ 2 * (2 + 3 * w) * ρ| ≤ 1 * 5 * T := by
    rw [abs_mul, abs_mul, abs_of_nonneg hρ]
    exact mul_le_mul (mul_le_mul w2 a2 (abs_nonneg _) zero_le_one) hρ' hρ (by norm_num)
  have b3 : |(2 * w + 3 * w ^ 2) * z / 2| ≤ 5 * (2 * T) / 2 := by
    rw [abs_div, abs_mul, abs_two]
    exact div_le_div_of_nonneg_right (mul_le_mul a3 hz (abs_nonneg _) (by norm_num)) zero_le_two
  refine (abs_sub _ _).trans ((add_le_add ((abs_add_le _ _).trans (add_le_add b1 b2)) b3).trans ?_)
  linarith

/-- The four terms of the forcing. -/
private theorem forcing_two {q k X Y V H a w e t' g m B N L E₀ : ℝ} (hX : 0 < X) (hY : 0 < Y) (hV : 0 < V) (hg : 0 < g) (hq : 0 < q) (hm : 0 ≤ m) (hB : 1 ≤ B) (hL : 0 ≤ L)
    (hN : N = Y * V / X) (hqX : q * X ≤ 17 / 10) (hk : |k| ≤ 1) (hk2 : |k| * L ^ 2 ≤ B) (hw : |w| ≤ 1) (hH : |H| ≤ Y)
    (ha : |a - V * w ^ 2| ≤ B * L * (g * V)) (he : |e| ≤ 10 * B ^ 2 * L ^ 2 * (g + m) * Y) (ht : |t'| ≤ B * g * N) (hE : |E₀| ≤ 14 * (B * g)) :
    |2 * (q * Y + q * k * H) * (a - V * w ^ 2) + 2 * (q * k) * e * (V * w ^ 2) - 1 / 2 * t' - 2 * N * E₀| ≤ 70 * B ^ 3 * ((1 + L) * (g + m) * N) := by
  have hB0 : 0 < B := one_pos.trans_le hB
  have hN0 : 0 < N := by rw [hN]; positivity
  have eN : Y * V = N * X := by rw [hN]; field_simp
  have w2 : |w ^ 2| ≤ 1 := by rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) hw
  have c1 : |2 * (q * Y + q * k * H) * (a - V * w ^ 2)| ≤ 4 * (q * Y) * (B * L * (g * V)) := by
    rw [abs_mul]
    refine mul_le_mul ?_ ha (abs_nonneg _) (by positivity)
    have : |q * k * H| ≤ q * Y := by
      rw [abs_mul, abs_mul, abs_of_pos hq, mul_assoc]
      exact mul_le_mul_of_nonneg_left ((mul_le_mul hk hH (abs_nonneg _) zero_le_one).trans_eq (one_mul _)) hq.le
    rw [abs_mul, abs_two]
    have h2 := abs_add_le (q * Y) (q * k * H)
    rw [abs_of_pos (mul_pos hq hY)] at h2
    linarith
  have c2 : |2 * (q * k) * e * (V * w ^ 2)| ≤ 2 * q * (10 * B ^ 2 * B * (g + m) * Y) * V := by
    have h1 : |k| * |e| ≤ 10 * B ^ 2 * B * (g + m) * Y := by
      refine (mul_le_mul_of_nonneg_left he (abs_nonneg _)).trans ?_
      have := mul_le_mul_of_nonneg_left hk2 (show 0 ≤ 10 * B ^ 2 * (g + m) * Y by positivity)
      linarith
    have h2 : |V * w ^ 2| ≤ V := by
      rw [abs_mul, abs_of_pos hV]
      exact (mul_le_mul_of_nonneg_left w2 hV.le).trans_eq (mul_one _)
    rw [show 2 * (q * k) * e * (V * w ^ 2) = 2 * q * (k * e) * (V * w ^ 2) by ring, abs_mul, abs_mul, abs_mul k e, abs_of_pos (by positivity : 0 < 2 * q)]
    exact mul_le_mul (mul_le_mul_of_nonneg_left h1 (by positivity)) h2 (abs_nonneg _) (by positivity)
  have c3 : |1 / 2 * t'| ≤ 1 / 2 * (B * g * N) := by
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    linarith
  have c4 : |2 * N * E₀| ≤ 2 * N * (14 * (B * g)) := by
    rw [abs_mul, abs_of_pos (by positivity : 0 < 2 * N)]
    exact mul_le_mul_of_nonneg_left hE (by positivity)
  refine (abs_sub _ _).trans ((add_le_add ((abs_sub _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add c1 c2)) c3)) c4).trans ?_)
  have e1 : 4 * (q * Y) * (B * L * (g * V)) = 4 * (q * X) * (B * (L * g * N)) := by linear_combination (4 * q * B * L * g) * eN
  have e2 : 2 * q * (10 * B ^ 2 * B * (g + m) * Y) * V = 20 * (q * X) * (B ^ 3 * ((g + m) * N)) := by linear_combination (20 * q * B ^ 3 * (g + m)) * eN
  rw [e1, e2]
  have hB3 : B ≤ B ^ 3 := le_self_pow₀ hB (by norm_num)
  have d1 := mul_le_mul_of_nonneg_right hqX (show 0 ≤ B * (L * g * N) by positivity)
  have d2 := mul_le_mul_of_nonneg_right hqX (show 0 ≤ B ^ 3 * ((g + m) * N) by positivity)
  have d3 := mul_le_mul_of_nonneg_right hB3 (show 0 ≤ L * g * N by positivity)
  have d4 := mul_le_mul_of_nonneg_right hB3 (show 0 ≤ g * N by positivity)
  have d5 : 0 ≤ B ^ 3 * (L * m * N) := by positivity
  have d6 : 0 ≤ B ^ 3 * (m * N) := by positivity
  have d7 : 0 ≤ B ^ 3 * (g * N) := by positivity
  have d8 : 0 ≤ B ^ 3 * (L * g * N) := by positivity
  linarith

/-- The barrier grows faster than the solution. -/
private theorem barrier_two {A L g m N γ y ρ σ ι kG : ℝ} (hA : 0 < A) (hL : 0 ≤ L) (hg : 0 < g) (hm : 0 < m) (hN : 0 < N) (hγ : -(1 / 8) ≤ γ) (hy : 4 / 3 ≤ y) (hρ : 0 ≤ ρ)
    (hσ : σ ≤ 1 / 100) (hι : ι ≤ 1 / 4) (hk : kG ≤ y) :
    A * ((1 + L) * (g + m) * N) + 2 * (y + kG) * (20 * A * ((1 + L) * (g + m) * N)) <
      20 * A * ((L * (g + m) + (1 + L) * (γ * g - m) + (1 + L) * (g + m) * (5 * y + ρ - ι - σ)) * N) := by
  have hU : 0 < A * ((1 + L) * (g + m) * N) := by positivity
  have h1 := mul_le_mul_of_nonneg_right hk hU.le
  have h2 : 0 ≤ (y + ρ - ι - σ - 107 / 100) * (A * ((1 + L) * (g + m) * N)) := mul_nonneg (by linarith) hU.le
  have h3 : 0 ≤ (γ + 1 / 8) * (A * ((1 + L) * g * N)) := mul_nonneg (by linarith) (by positivity)
  have h4 : 0 ≤ A * (L * (g + m) * N) := by positivity
  have h5 : 0 < A * ((1 + L) * g * N) := by positivity
  have h6 : 0 < A * ((1 + L) * m * N) := by positivity
  linarith

namespace WaveSystem

variable {X Y V G H a b q k ρ σ ι g γ s s' t' : ℝ → ℝ} {r R P B : ℝ}

/-- **Step 2** (e.therm.step2). -/
theorem step_two (h : WaveSystem X Y V G H a b q k ρ σ ι g γ s s' t' r R P B) (hrR : r ≤ R) :
    ∀ S ∈ Icc r R, |b S - 2 * (Y S * V S / X S) * ((G S / X S) ^ 2 * (1 + G S / X S))| ≤ 20 * (70 * B ^ 3) * ((1 + S * P) * (g S + r / S) * (Y S * V S / X S)) := by
  have hB0 : 0 < B := one_pos.trans_le h.hB
  have hS0 (S : ℝ) (hS : S ∈ Icc r R) : 0 < S := h.hr.trans_le hS.1
  have hr₀ : r ∈ Icc r R := ⟨le_rfl, hrR⟩
  have hw (S : ℝ) (hS : S ∈ Icc r R) : |G S / X S| ≤ 1 := by
    have hX := (h.pos S hS).1
    rw [abs_div, abs_of_pos hX]
    exact div_le_one_of_le₀ (h.bG S hS).1 hX.le
  refine abs_le_barrier (c := fun S => 2 * (q S * X S + q S * k S * G S))
    (E := fun S => 2 * (q S * Y S + q S * k S * H S) * (a S - V S * (G S / X S) ^ 2) + 2 * (q S * k S) * (H S - Y S * (G S / X S) ^ 2) * (V S * (G S / X S) ^ 2) - 1 / 2 * t' S -
      2 * (Y S * V S / X S) * ((G S / X S) ^ 2 * (1 + G S / X S) * (ρ S - ι S - σ S) + (G S / X S) ^ 2 * (2 + 3 * (G S / X S)) * ρ S -
        (2 * (G S / X S) + 3 * (G S / X S) ^ 2) * (s S / X S) / 2))
    (h' := fun S => 20 * (70 * B ^ 3) * ((S * P * (g S + r / S) + (1 + S * P) * (γ S * g S - r / S) + (1 + S * P) * (g S + r / S) * (5 * (q S * X S) + ρ S - ι S - σ S)) *
      (Y S * V S / X S))) h.hr (fun S hS => ?_) (fun S hS => ?_) ?_ fun S hS => ?_
  · have hX := (h.pos S hS).1
    have hG := HasDerivAt.div (h.dG S hS) (h.dX S hS) hX.ne'
    have hN := HasDerivAt.div (HasDerivAt.mul (h.dY S hS) (h.dV S hS)) (h.dX S hS) hX.ne'
    have h1 := (h.db S hS).sub ((hN.const_mul 2).mul ((hG.pow 2).mul (hG.const_add 1)))
    refine h1.congr_deriv ?_
    have := (hS0 S hS).ne'
    simp only [Pi.div_apply, Pi.pow_apply, Pi.mul_apply, Nat.reduceSub, pow_one, Nat.cast_ofNat]
    field_simp
    ring
  · have hX := (h.pos S hS).1
    have hS1 := (hS0 S hS).ne'
    have hN := HasDerivAt.div (HasDerivAt.mul (h.dY S hS) (h.dV S hS)) (h.dX S hS) hX.ne'
    have hm := (hasDerivAt_inv hS1).const_mul r
    have h1 := (((((hasDerivAt_id S).mul_const P).const_add 1).mul (HasDerivAt.add (h.dg S hS) hm)).mul hN).const_mul (20 * (70 * B ^ 3))
    refine (h1.congr_deriv ?_)
    simp only [Pi.div_apply, Pi.mul_apply, Pi.add_apply, id]
    field_simp
    ring
  · obtain ⟨hX, hY, hV, hg, -⟩ := h.pos r hr₀
    have hN : 0 < Y r * V r / X r := by positivity
    have h1 := h.bb r hr₀
    have h2 : |2 * (Y r * V r / X r) * ((G r / X r) ^ 2 * (1 + G r / X r))| ≤ 2 * (Y r * V r / X r) * (1 * 2) := by
      rw [abs_mul, abs_of_pos (by positivity : 0 < 2 * (Y r * V r / X r)), abs_mul]
      refine mul_le_mul_of_nonneg_left (mul_le_mul ?_ ?_ (abs_nonneg _) zero_le_one) (by positivity)
      · rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) (hw r hr₀)
      · exact (abs_add_le _ _).trans (by rw [abs_one]; linarith [hw r hr₀])
    refine (abs_sub _ _).trans ((add_le_add h1 h2).trans ?_)
    rw [div_self h.hr.ne']
    have hB3 : 1 ≤ B ^ 3 := one_le_pow₀ h.hB
    have h3 := mul_le_mul_of_nonneg_right hB3 hN.le
    have hL : 0 ≤ r * P := mul_nonneg h.hr.le h.hP
    have h4 : 0 ≤ B ^ 3 * ((r * P * (g r + 1) + g r) * (Y r * V r / X r)) := by positivity
    linarith
  · obtain ⟨hX, hY, hV, hg, hq⟩ := h.pos S hS
    obtain ⟨hρ, hσ, hσ1, hι, hι4⟩ := h.loops S hS
    obtain ⟨hρ', hσ', hι'⟩ := h.small S hS
    have hS1 := hS0 S hS
    have hL : 0 ≤ S * P := mul_nonneg hS1.le h.hP
    have hm : 0 < r / S := div_pos h.hr hS1
    have hN : 0 < Y S * V S / X S := by positivity
    have hz : |s S / X S| ≤ 2 * (B * g S) := by
      rw [abs_div, abs_of_pos hX, div_le_iff₀ hX]
      exact (h.bs S hS).1.trans (mul_le_mul_of_nonneg_right (by linarith) hX.le)
    have he : |H S - Y S * (G S / X S) ^ 2| ≤ 10 * B ^ 2 * (S * P) ^ 2 * (g S + r / S) * Y S := by
      refine (h.step_one hrR S hS).trans_eq ?_
      field_simp
    have h1 := forcing_two hX hY hV hg hq hm.le h.hB hL rfl (h.mass S hS).2 (h.symbol S hS).1 (h.symbol S hS).2 (hw S hS) (h.bH S hS).1 (h.ba S hS) he (h.bt' S hS)
      (abs_err (hw S hS) hρ hσ hι hρ' hσ' hι' hz)
    have h2 : q S * k S * G S ≤ q S * X S := by
      rw [mul_assoc]
      refine mul_le_mul_of_nonneg_left ((le_abs_self _).trans ?_) hq.le
      rw [abs_mul]
      exact (mul_le_mul (h.symbol S hS).1 (h.bG S hS).1 (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
    have h3 := barrier_two (show 0 < 70 * B ^ 3 by positivity) hL hg hm hN (abs_le.1 (h.rate S hS)).1 (h.mass S hS).1 hρ hσ1 hι4 h2
    exact (add_le_add h1 le_rfl).trans_lt h3

end WaveSystem

end Phi44Eps.Proofs.ResponseWave
