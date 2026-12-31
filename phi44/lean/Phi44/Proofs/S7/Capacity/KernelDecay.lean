module

public import Phi44.Proofs.S7.Capacity.SymbolDecay
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Kernel bounds for phases and phase differences

Paper line 1064. Test the extension multiplier against a phase, a phase
times an increment, and a phase times two increments. The second test
consumes one alias power and the last test consumes three halves.
-/

open Complex
open scoped BigOperators

namespace Phi44.Proofs

/-- Multiplier of the first offset difference. -/
@[expose] public noncomputable def capacityFineDifference (u v : Site) (p : Fin 4 → ℂ) : ℂ :=
  capacityFineWave u p * (capacityFineWave v p - 1)

/-- Multiplier of a difference of two offset differences. -/
@[expose] public noncomputable def capacityFineSecondDifference (u v w : Site) (p : Fin 4 → ℂ) : ℂ :=
  capacityFineDifference u v p * (capacityFineWave w p - 1)

private theorem capacity_fineWave_differentiable (v : Site) :
    Differentiable ℂ (capacityFineWave v) := by
  unfold capacityFineWave
  fun_prop

private theorem capacity_offset_tests {b : ℕ} [NeZero b] {x : Fin 4 → ℝ} {q : Fin 4 → ℂ}
    (hx : ∀ j, |x j| ≤ Real.pi) (hq : ∀ j, ‖q j - (x j : ℂ)‖ ≤ 1 / 256)
    (k u : Site) (hu : capacityOffsetSize u ≤ 8 * b) :
    let R := 1 + capacityOffsetSize k
    let p := complexAliasMomentum b q k
    ‖capacityFineWave u p‖ ≤ 2 * R ^ (3 / 2 : ℝ) ∧
    ∀ v, capacityOffsetSize v ≤ b →
      ‖capacityFineDifference u v p‖ ≤ (54 * (capacityOffsetSize v / b)) * R ^ (3 / 2 : ℝ) ∧
    ∀ w, capacityOffsetSize w ≤ b →
      ‖capacityFineSecondDifference u v w p‖ ≤
        (486 * (capacityOffsetSize v / b) * Real.sqrt (capacityOffsetSize w / b)) * R ^ (3 / 2 : ℝ) := by
  intro R p
  have hR : 1 ≤ R := le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => abs_nonneg _)
  have ha (v : Site) : 0 ≤ capacityOffsetSize v / b :=
    div_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _) (Nat.cast_nonneg _)
  have he (v : Site) : capacityFineWave v p = exp (capacityPhase b q k v) := rfl
  obtain ⟨hb₀, hi⟩ := capacity_phase_bounds (b := b) hx hq k
  have hb : ‖capacityFineWave u p‖ ≤ 2 := by rw [he]; exact hb₀ u hu
  have hpow : R ≤ R ^ (3 / 2 : ℝ) := by
    conv_lhs => rw [← Real.rpow_one R]
    exact Real.rpow_le_rpow_of_exponent_le hR (by norm_num)
  refine ⟨hb.trans (by linarith only [hR, hpow]), fun v hv => ?_⟩
  have h₁ : ‖capacityFineDifference u v p‖ ≤ 54 * R * (capacityOffsetSize v / b) := by
    rw [capacityFineDifference, norm_mul, he v]
    exact (mul_le_mul hb (hi v hv).1 (norm_nonneg _) (by norm_num)).trans_eq (by ring)
  refine ⟨h₁.trans ?_, fun w hw => ?_⟩
  · rw [mul_right_comm 54 R]
    exact mul_le_mul_of_nonneg_left hpow (mul_nonneg (by norm_num) (ha v))
  · rw [capacityFineSecondDifference, norm_mul, he w]
    have h := mul_le_mul h₁ (hi w hw).2 (norm_nonneg _) (mul_nonneg (mul_nonneg (by norm_num)
      (zero_le_one.trans hR)) (ha v))
    refine h.trans_eq ?_
    have hR' : R * Real.sqrt R = R ^ (3 / 2 : ℝ) := by
      conv_lhs => rw [Real.sqrt_eq_rpow, ← Real.rpow_one R]
      -- Rewrite the first factor back to the intended power.
      simp only [Real.rpow_one]
      calc
        R * R ^ (1 / 2 : ℝ) = R ^ (1 : ℝ) * R ^ (1 / 2 : ℝ) := by rw [Real.rpow_one]
        _ = _ := by rw [← Real.rpow_add (zero_lt_one.trans_le hR)]; norm_num
    calc
      _ = (486 * (capacityOffsetSize v / b) * Real.sqrt (capacityOffsetSize w / b)) *
          (R * Real.sqrt R) := by ring
      _ = _ := by rw [hR']

/-- The extension's inverse Fourier kernels for zero, first, and second
offset differences have the decay and scaling in paper lines 1064–1076. -/
public theorem capacity_extension_kernel_decay :
    ∃ a σ B : ℝ, 0 < a ∧ 0 < σ ∧ 0 < B ∧
      ∀ r > (0 : ℝ), ∃ K > (0 : ℝ),
      ∀ (b s N : ℕ) [NeZero b] [NeZero s] [NeZero N], Odd b → Odd s → 8 * (1 / 256 : ℝ) ≤ r * b →
      ∀ τ ∈ Set.Icc (0 : ℝ) 2, ∀ ν ∈ Set.Icc (1 / 2 : ℝ) 2, ∀ t > (0 : ℝ), (b : ℝ) ^ 2 * t ≤ 1 →
      ∀ (F : Matrix (TorusSite N) (TorusSite N) ℝ) (ε : ℝ), 0 ≤ ε →
      (b : ℝ) ^ 2 * (K * ε) ≤ σ →
      (∀ z, |F 0 z| ≤ ε * env r 1 ![(0 : TorusSite N), z]) →
      ∀ (N' : ℕ) [NeZero N'] (x y : TorusSite N') (u : Site), capacityOffsetSize u ≤ 8 * b →
      let H := capacityExtensionSymbol b s τ ν t F
      ‖capacitySymbolKernel (H (capacityFineWave u)) x y‖ ≤ B * Real.exp (-a * torusDist x y) ∧
      ∀ v, capacityOffsetSize v ≤ b →
        ‖capacitySymbolKernel (H (capacityFineDifference u v)) x y‖ ≤
          B * (capacityOffsetSize v / b) * Real.exp (-a * torusDist x y) ∧
        ∀ w, capacityOffsetSize w ≤ b →
          ‖capacitySymbolKernel (H (capacityFineSecondDifference u v w)) x y‖ ≤
            B * (capacityOffsetSize v / b) * Real.sqrt (capacityOffsetSize w / b) *
              Real.exp (-a * torusDist x y) := by
  obtain ⟨a, σ, C, ha, hσ, hC, h⟩ := capacity_extension_symbol_decay
  refine ⟨a, σ, 486 * C, ha, hσ, by positivity, ?_⟩
  intro r hr
  obtain ⟨K, hK, hd⟩ := h r hr
  refine ⟨K, hK, ?_⟩
  intro b s N _ _ _ hb hs hbr τ hτ ν hν t ht hm F ε hε hεσ hF N' _ x y u hu H
  have hd' := hd b s N hb hs hbr τ hτ ν hν t ht hm F ε hε hεσ hF
  have hD (v : Site) : Differentiable ℂ (capacityFineDifference u v) :=
    (capacity_fineWave_differentiable u).mul ((capacity_fineWave_differentiable v).sub_const _)
  have hn (v : Site) : 0 ≤ capacityOffsetSize v / b :=
    div_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _) (Nat.cast_nonneg _)
  refine ⟨?_, fun v hv => ⟨?_, fun w hw => ?_⟩⟩
  · refine (hd' (capacityFineWave u) (capacityFineWave_translate u) (capacity_fineWave_differentiable u)
      2 (by norm_num) (fun x q hx hq k _ => (capacity_offset_tests hx hq k u hu).1) N' x y).trans ?_
    exact mul_le_mul_of_nonneg_right (by linarith only [hC]) (Real.exp_pos _).le
  · refine (hd' (capacityFineDifference u v) (by simp [capacityFineDifference, capacityFineWave_translate])
      (hD v) (54 * (capacityOffsetSize v / b)) (mul_nonneg (by norm_num) (hn v))
      (fun x q hx hq k _ => ((capacity_offset_tests hx hq k u hu).2 v hv).1) N' x y).trans ?_
    have hle : C * 54 ≤ 486 * C := by linarith only [hC]
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hle (hn v)) (Real.exp_pos _).le
  · have hdiff : Differentiable ℂ (capacityFineSecondDifference u v w) :=
      (hD v).mul ((capacity_fineWave_differentiable w).sub_const _)
    have hper (p : Fin 4 → ℂ) (n : Site) :
        capacityFineSecondDifference u v w (capacityMomentumShift p n) = capacityFineSecondDifference u v w p := by
      simp only [capacityFineSecondDifference, capacityFineDifference, capacityFineWave_translate]
    refine (hd' (capacityFineSecondDifference u v w) hper hdiff
      (486 * (capacityOffsetSize v / b) * Real.sqrt (capacityOffsetSize w / b))
      (mul_nonneg (mul_nonneg (by norm_num) (hn v)) (Real.sqrt_nonneg _))
      (fun x q hx hq k _ => ((capacity_offset_tests hx hq k u hu).2 v hv).2 w hw) N' x y).trans_eq ?_
    ring

end Phi44.Proofs
