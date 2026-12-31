module

public import Phi44Eps.Proofs.S9.Derivatives.Setup
import Phi44Eps.Proofs.S9.Derivatives.Cutoff
import Phi44Eps.Proofs.S9.Derivatives.Local
import Phi44Eps.Proofs.S9.Derivatives.Series

/-!
# Smallness of the higher derivatives at a source with finite support

Paper `paper/phi44eps.tex`, lines 2827–2832 and 2859–2890 (proof of Proposition 9.4). With `s = g_R^{-1/32}`, `a = |h|_{R,x₁}` and `t = diam(x)/R` the Taylor series serves for `s ≥ s₀`, `a ≤ s⁴` and `t ≤ s/4` (`exists_series`, after the source is cut
off with `exists_cut`); in all other cases the bound follows from (e.src.local).

The source has finite support, so `h - h'` is a finite sum of probes. `Small.lean` passes to an arbitrary source.
-/

public section

open Finset MeasureTheory
open scoped ENNReal

namespace Phi44Eps.Proofs.Derivatives

variable {c C ε : ℝ} {Cnk : ℕ → ℕ → ℝ} {g : ℝ≥0∞} {lam R : ℝ}

/-- An exponential is smaller than every power. -/
theorem exists_pow_mul_exp_le {κ : ℝ} (hκ : 0 < κ) (n : ℕ) : ∃ P : ℝ, 0 ≤ P ∧ ∀ t : ℝ, 0 ≤ t → (1 + t) ^ n * Real.exp (-(κ * t)) ≤ P := by
  refine ⟨n.factorial / κ ^ n * Real.exp κ, by positivity, fun t ht => ?_⟩
  have h1 := Real.pow_div_factorial_le_exp (κ * (1 + t)) (by positivity) n
  have hn : (0 : ℝ) < n.factorial := by exact_mod_cast Nat.factorial_pos n
  rw [div_le_iff₀ hn, mul_pow] at h1
  have h2 : (1 + t) ^ n ≤ n.factorial / κ ^ n * Real.exp (κ * (1 + t)) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    linarith
  calc _ ≤ n.factorial / κ ^ n * Real.exp (κ * (1 + t)) * Real.exp (-(κ * t)) := mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le
    _ = _ := by rw [mul_assoc, ← Real.exp_add]; ring_nf

private theorem algebra_far (K E T D W : ℝ) (N : ℕ) : K * E * T ^ N * (D * T ^ 128 * W) = K * D * W * (T ^ (N + 128) * E) := by
  rw [pow_add]
  ring

private theorem algebra_cut (K E V W : ℝ) (N : ℕ) : K * V ^ 4 * E * V ^ N * (V ^ 128 * W) = K * W * (V ^ (N + 132) * E) := by
  rw [show N + 132 = 4 + N + 128 by omega, pow_add, pow_add]
  ring

/-- **(e.src.small)** for sources with finite support (lines 2859–2890). -/
theorem exists_small_finite (hc : 0 < c) (C : ℝ) (Cnk : ℕ → ℕ → ℝ) (l N : ℕ) (hl1 : 1 ≤ l) (hl : l + 1 ≤ 9) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ {ε : ℝ} {g : ℝ≥0∞} {lam R : ℝ}, WeakData c C Cnk ε g lam R → ∀ h : Field, h.support.Finite →
      ∀ (x : Fin (l + 1) → Space) (q : Fin (l + 1) → Field), (∀ i, IsUnitProbe ε R (x i) (q i)) →
        |logZDeriv (cutLaw ε g lam R h) q| * (1 + configDiam x / R) ^ N ≤
          B * (runningCoupling ε g lam R ^ ((l + 1 + 1) / 2 - 1) * (1 + sourceAmplitude ε R (x 0) h) ^ 40) := by
  obtain ⟨K, c₁, hK, hc₁, hlocal⟩ := exists_diam_decay hc C (l + 1) (by omega)
  obtain ⟨K₂, c₂, hK₂, hc₂, hcut⟩ := exists_cut hc C (l + 1) (by omega)
  obtain ⟨s₀, B₃, hs₀, hB₃, hseries⟩ := exists_series hc.le C Cnk l N hl
  obtain ⟨P₁, hP₁, h1⟩ := exists_pow_mul_exp_le hc₁ N
  obtain ⟨P₂, hP₂, h2⟩ := exists_pow_mul_exp_le hc₁ (N + 128)
  obtain ⟨P₃, hP₃, h3⟩ := exists_pow_mul_exp_le hc₂ (N + 132)
  obtain ⟨D, hD⟩ : ∃ D : ℝ, D = 4 ^ 128 := ⟨_, rfl⟩
  have hD0 : 0 ≤ D := hD ▸ by positivity
  have hs₀' : 1 ≤ s₀ ^ 128 := one_le_pow₀ (by linarith)
  have hA₁ : 0 ≤ K * P₁ * s₀ ^ 128 := by positivity
  have hA₂ : 0 ≤ K * P₂ * D := by positivity
  have hA₃ : 0 ≤ K₂ * P₃ := by positivity
  refine ⟨K * P₁ * s₀ ^ 128 + K * P₂ * D + K₂ * P₃ + B₃, by positivity, fun {ε g lam R} H h hh x q hq => ?_⟩
  have hR := H.pos
  have hhs := isSource_of_finite hh
  set a := sourceAmplitude ε R (x 0) h with ha
  have ha0 : 0 ≤ a := amplitudeFrom_nonneg hR fun _ => norm_nonneg _
  set t := configDiam x / R with ht
  have ht0 : 0 ≤ t := div_nonneg (configDiam_nonneg x) hR.le
  set G := runningCoupling ε g lam R with hG
  have hG0 : 0 < G := H.coupling_pos
  have hG1 : G ≤ 1 := H.coupling_le
  -- the number `s`
  obtain ⟨s, hs1, hsG⟩ : ∃ s : ℝ, 1 ≤ s ∧ s ^ 32 * G = 1 := by
    refine ⟨G ^ (-(1 / 32) : ℝ), Real.one_le_rpow_of_pos_of_le_one_of_nonpos hG0 hG1 (by norm_num), ?_⟩
    rw [← Real.rpow_natCast, ← Real.rpow_mul hG0.le]
    norm_num
    rw [Real.rpow_neg_one, inv_mul_cancel₀ hG0.ne']
  have hs0 : 0 < s := by linarith
  have hsG4 : s ^ 128 * G ^ 4 = 1 := by
    calc _ = (s ^ 32 * G) ^ 4 := by ring
      _ = 1 := by rw [hsG, one_pow]
  set W := G ^ ((l + 1 + 1) / 2 - 1) * (1 + a) ^ 40 with hW
  have hGW : G ^ 4 * (1 + a) ^ 40 ≤ W := mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hG0.le hG1 (by omega)) (by positivity)
  have hGW' : G ^ 4 ≤ W := (le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by linarith))).trans hGW
  have hW0 : 0 ≤ W := (by positivity : (0 : ℝ) ≤ G ^ 4).trans hGW'
  have hloc : |logZDeriv (cutLaw ε g lam R h) q| ≤ K * Real.exp (-(c₁ * t)) := by
    have := hlocal H.toDecaying h hhs x q hq
    rwa [mul_div_assoc] at this
  -- (e.src.local) is enough if one of the three conditions fails
  have hloc1 : |logZDeriv (cutLaw ε g lam R h) q| * (1 + t) ^ N ≤ K * P₁ := by
    calc _ ≤ K * Real.exp (-(c₁ * t)) * (1 + t) ^ N := mul_le_mul_of_nonneg_right hloc (by positivity)
      _ = K * ((1 + t) ^ N * Real.exp (-(c₁ * t))) := by rw [mul_assoc, mul_comm (Real.exp _)]
      _ ≤ _ := mul_le_mul_of_nonneg_left (h1 t ht0) hK
  by_cases hs : s < s₀
  · have h4 : K * P₁ ≤ K * P₁ * s₀ ^ 128 * W := by
      calc K * P₁ = K * P₁ * (s ^ 128 * G ^ 4) := by rw [hsG4, mul_one]
        _ ≤ K * P₁ * (s₀ ^ 128 * W) := mul_le_mul_of_nonneg_left (mul_le_mul (pow_le_pow_left₀ hs0.le hs.le _) hGW' (by positivity) (by positivity)) (by positivity)
        _ = _ := by ring
    refine (hloc1.trans h4).trans (mul_le_mul_of_nonneg_right ?_ hW0)
    linarith
  by_cases has : s ^ 4 < a
  · have h4 : 1 ≤ W := by
      calc (1 : ℝ) = G ^ 4 * s ^ 128 := by rw [mul_comm, hsG4]
        _ ≤ G ^ 4 * s ^ 160 := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hs1 (by norm_num)) (by positivity)
        _ = G ^ 4 * (s ^ 4) ^ 40 := by ring
        _ ≤ G ^ 4 * (1 + a) ^ 40 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (by linarith) 40) (by positivity)
        _ ≤ W := hGW
    have h5 : K * P₁ ≤ K * P₁ * s₀ ^ 128 := le_mul_of_one_le_right (by positivity) hs₀'
    calc _ ≤ K * P₁ * W := hloc1.trans (le_mul_of_one_le_right (by positivity) h4)
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) hW0
  by_cases hts : s / 4 < t
  · have h4 : |logZDeriv (cutLaw ε g lam R h) q| * (1 + t) ^ N ≤ K * P₂ * D * W := by
      calc _ ≤ K * Real.exp (-(c₁ * t)) * (1 + t) ^ N := mul_le_mul_of_nonneg_right hloc (by positivity)
        _ = K * Real.exp (-(c₁ * t)) * (1 + t) ^ N * (s ^ 128 * G ^ 4) := by rw [hsG4, mul_one]
        _ ≤ K * Real.exp (-(c₁ * t)) * (1 + t) ^ N * (D * (1 + t) ^ 128 * W) := by
            refine mul_le_mul_of_nonneg_left (mul_le_mul ?_ hGW' (by positivity) (by positivity)) (by positivity)
            rw [hD, ← mul_pow]
            exact pow_le_pow_left₀ hs0.le (by linarith) _
        _ = K * D * W * ((1 + t) ^ (N + 128) * Real.exp (-(c₁ * t))) := algebra_far _ _ _ _ _ _
        _ ≤ K * D * W * P₂ := mul_le_mul_of_nonneg_left (h2 t ht0) (by positivity)
        _ = _ := by ring
    exact h4.trans (mul_le_mul_of_nonneg_right (by linarith) hW0)
  -- the Taylor series at the cut off source
  rw [not_lt] at hs has hts
  set h' := cutAround (x 0) (s * R) h with hh'
  have hle (z : Site) : |h' z| ≤ |h z| := abs_cutAround_le _ _ _ _
  have hh'f : h'.support.Finite := hh.subset fun z hz hz' => hz (abs_nonpos_iff.1 ((hle z).trans_eq (by rw [hz', abs_zero])))
  have h4 : |logZDeriv (cutLaw ε g lam R h') q| * (1 + t) ^ N ≤ B₃ * W :=
    hseries H s hs hsG a ha0 has x q hq hts h' hh'f (fun z => (hle z).trans (abs_le_amplitudeFrom hR (fun _ => norm_nonneg _) (hhs.bddAbove ε hR (x 0)) z))
      fun z hz => cutAround_eq_zero h hz
  have h5 : |logZDeriv (cutLaw ε g lam R h) q - logZDeriv (cutLaw ε g lam R h') q| * (1 + t) ^ N ≤ K₂ * P₃ * W := by
    calc _ ≤ K₂ * a * Real.exp (-(c₂ * s)) * (1 + t) ^ N := mul_le_mul_of_nonneg_right (hcut H.toDecaying h hh x q hq 0 s) (by positivity)
      _ ≤ K₂ * (1 + s) ^ 4 * Real.exp (-(c₂ * s)) * (1 + s) ^ N := by
          have h6 : a ≤ (1 + s) ^ 4 := has.trans (pow_le_pow_left₀ hs0.le (by linarith) 4)
          exact mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h6 hK₂) (Real.exp_pos _).le) (pow_le_pow_left₀ (by positivity) (by linarith) N)
            (by positivity) (by positivity)
      _ = K₂ * (1 + s) ^ 4 * Real.exp (-(c₂ * s)) * (1 + s) ^ N * (s ^ 128 * G ^ 4) := by rw [hsG4, mul_one]
      _ ≤ K₂ * (1 + s) ^ 4 * Real.exp (-(c₂ * s)) * (1 + s) ^ N * ((1 + s) ^ 128 * W) :=
          mul_le_mul_of_nonneg_left (mul_le_mul (pow_le_pow_left₀ hs0.le (by linarith) _) hGW' (by positivity) (by positivity)) (by positivity)
      _ = K₂ * W * ((1 + s) ^ (N + 132) * Real.exp (-(c₂ * s))) := algebra_cut _ _ _ _ _
      _ ≤ K₂ * W * P₃ := mul_le_mul_of_nonneg_left (h3 s hs0.le) (by positivity)
      _ = _ := mul_right_comm _ _ _
  have h6 : |logZDeriv (cutLaw ε g lam R h) q| ≤ |logZDeriv (cutLaw ε g lam R h) q - logZDeriv (cutLaw ε g lam R h') q| + |logZDeriv (cutLaw ε g lam R h') q| := by
    have := abs_add_le (logZDeriv (cutLaw ε g lam R h) q - logZDeriv (cutLaw ε g lam R h') q) (logZDeriv (cutLaw ε g lam R h') q)
    rwa [sub_add_cancel] at this
  calc _ ≤ (|logZDeriv (cutLaw ε g lam R h) q - logZDeriv (cutLaw ε g lam R h') q| + |logZDeriv (cutLaw ε g lam R h') q|) * (1 + t) ^ N :=
        mul_le_mul_of_nonneg_right h6 (by positivity)
    _ ≤ K₂ * P₃ * W + B₃ * W := by rw [add_mul]; exact add_le_add h5 h4
    _ ≤ _ := by
        rw [← add_mul]
        exact mul_le_mul_of_nonneg_right (by linarith) hW0

end Phi44Eps.Proofs.Derivatives
