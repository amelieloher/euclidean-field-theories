module

public import Phi44.Proofs.S7.Capacity.SymbolAnalytic
import Phi44.Proofs.Foundations.Fnd.Contour
import Phi44.Proofs.Foundations.Fnd.Fourier.Poisson
import Phi44.Proofs.S7.Ref.Periodization
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Exponential decay of the discrete extension multipliers

Paper lines 1064–1076. Apply the shifted-contour estimate and
periodization on the coarse torus, where the strip has absolute width.
-/

open Complex MeasureTheory
open scoped BigOperators

namespace Phi44.Proofs

/-- Inverse finite Fourier transform on the coarse torus. -/
@[expose] public noncomputable def capacitySymbolKernel {N : ℕ} [NeZero N]
    (H : (Fin 4 → ℂ) → ℂ) (x y : TorusSite N) : ℂ :=
  ((N : ℂ) ^ 4)⁻¹ * ∑ j : TorusSite N,
    H (fun k => (torusMomentum j k : ℂ)) * exp (wavePhase j x * I) * exp (-(wavePhase j y * I))

private theorem capacity_symbol_period_one {b s N : ℕ} [NeZero b] [NeZero s] [NeZero N]
    (τ ν t : ℝ) (F : Matrix (TorusSite N) (TorusSite N) ℝ) (g : (Fin 4 → ℂ) → ℂ)
    (hg : ∀ p n, g (capacityMomentumShift p n) = g p) (q : Fin 4 → ℂ) (k : Fin 4) :
    capacityExtensionSymbol b s τ ν t F g (Function.update q k (q k + 2 * Real.pi)) =
      capacityExtensionSymbol b s τ ν t F g q := by
  let n : Site := Pi.single k 1
  have he : Function.update q k (q k + 2 * Real.pi) = capacityMomentumShift q n := by
    funext j
    by_cases hj : j = k
    · subst j
      simp only [Function.update_self, capacityMomentumShift, n, Pi.single_eq_same,
        Int.cast_one, one_mul]
    · simp only [Function.update_of_ne hj, capacityMomentumShift, n, Pi.single_eq_of_ne hj,
        Int.cast_zero, zero_mul, add_zero]
  rw [he, capacityExtensionSymbol_translate τ ν t F g hg q n]

private theorem capacity_contour_average {ρ B : ℝ} (hρ : 0 < ρ) (H : (Fin 4 → ℂ) → ℂ)
    (hH : DifferentiableOn ℂ H (complexStrip (2 * ρ)))
    (hper : ∀ q ∈ complexStrip (2 * ρ), ∀ k, H (Function.update q k (q k + 2 * Real.pi)) = H q)
    (hB : ∀ q ∈ complexStrip (2 * ρ), ‖H q‖ ≤ B)
    (q' : Fin 4 → ℝ) (hq' : ∀ k, |q' k| ≤ ρ) :
    (2 * Real.pi)⁻¹ ^ 4 * ∫ q in brillouinZone, ‖H (shiftedMomentum q q')‖ ≤ B := by
  have hi := ((contourShiftPeriodic ρ H hρ hH hper).1 0 q' hq').1
  simp only [Pi.zero_apply, Int.cast_zero, mul_zero, Finset.sum_const_zero, zero_mul, exp_zero, mul_one] at hi
  have hfin : volume brillouinZone ≠ ⊤ := by
    unfold brillouinZone
    exact isCompact_Icc.measure_lt_top.ne
  have hvol : volume.real brillouinZone = (2 * Real.pi) ^ 4 := by
    unfold brillouinZone Measure.real
    rw [Real.volume_Icc_pi_toReal (fun _ => neg_le_self Real.pi_pos.le)]
    simp only [sub_neg_eq_add, Finset.prod_const, Finset.card_univ, Fintype.card_fin, two_mul]
  have hb (q : Fin 4 → ℝ) (_ : q ∈ brillouinZone) : ‖H (shiftedMomentum q q')‖ ≤ B := by
    apply hB
    intro k
    simp only [shiftedMomentum, add_im, ofReal_im, mul_im, ofReal_re, I_re, I_im,
      mul_one, mul_zero, add_zero, zero_add]
    linarith only [hq' k, hρ]
  have h := setIntegral_mono_on hi.norm (integrableOn_const (C := B) hfin) measurableSet_Icc hb
  rw [setIntegral_const, smul_eq_mul, hvol] at h
  refine (mul_le_mul_of_nonneg_left h (by positivity)).trans_eq ?_
  rw [← mul_assoc, inv_pow, inv_mul_cancel₀ (pow_ne_zero _ Real.two_pi_pos.ne'), one_mul]

/-- Every periodic holomorphic fine-momentum test of the stated size
gives a coarse kernel bounded by that size times an exponential. -/
public theorem capacity_extension_symbol_decay :
    ∃ a σ B : ℝ, 0 < a ∧ 0 < σ ∧ 0 < B ∧
      ∀ r > (0 : ℝ), ∃ K > (0 : ℝ),
      ∀ (b s N : ℕ) [NeZero b] [NeZero s] [NeZero N], Odd b → Odd s → 8 * (1 / 256 : ℝ) ≤ r * b →
      ∀ τ ∈ Set.Icc (0 : ℝ) 2, ∀ ν ∈ Set.Icc (1 / 2 : ℝ) 2, ∀ t > (0 : ℝ), (b : ℝ) ^ 2 * t ≤ 1 →
      ∀ (F : Matrix (TorusSite N) (TorusSite N) ℝ) (ε : ℝ), 0 ≤ ε →
      (b : ℝ) ^ 2 * (K * ε) ≤ σ →
      (∀ z, |F 0 z| ≤ ε * env r 1 ![(0 : TorusSite N), z]) →
      ∀ (g : (Fin 4 → ℂ) → ℂ), (∀ p n, g (capacityMomentumShift p n) = g p) →
      Differentiable ℂ g → ∀ M ≥ (0 : ℝ),
      (∀ (x : Fin 4 → ℝ) (q : Fin 4 → ℂ), (∀ j, |x j| ≤ Real.pi) →
        (∀ j, ‖q j - (x j : ℂ)‖ ≤ 1 / 256) → ∀ k ∈ centredBlock b,
        ‖g (complexAliasMomentum b q k)‖ ≤ M * (1 + capacityOffsetSize k) ^ (3 / 2 : ℝ)) →
      ∀ (N' : ℕ) [NeZero N'] (x y : TorusSite N'),
        ‖capacitySymbolKernel (capacityExtensionSymbol b s τ ν t F g) x y‖ ≤
          B * M * Real.exp (-a * torusDist x y) := by
  obtain ⟨ρ, σ, C, hρ, hσ, hC, hstrip⟩ := capacity_extension_symbol_analytic
  obtain ⟨D, hD, hdec⟩ := torus_symbol_decay_of torusPoissonSummation contourShiftPeriodic hρ
  refine ⟨ρ / 2, σ, D * C, half_pos hρ, hσ, mul_pos hD hC, ?_⟩
  intro r hr
  obtain ⟨K, hK, h⟩ := hstrip r hr
  refine ⟨K, hK, ?_⟩
  intro b s N _ _ _ hb hs hbr τ hτ ν hν t ht hm F ε hε hεσ hF g hg hgDiff M hM htest N' _ x y
  let H := capacityExtensionSymbol b s τ ν t F g
  have hs' (q : Fin 4 → ℂ) (hq : q ∈ complexStrip (2 * ρ)) :=
    h b s N hb hs hbr τ hτ ν hν t ht hm F ε hε hεσ hF g hg hgDiff M hM htest q hq
  have hH : DifferentiableOn ℂ H (complexStrip (2 * ρ)) :=
    fun q hq => (hs' q hq).1.differentiableWithinAt
  have hper (q : Fin 4 → ℂ) (_ : q ∈ complexStrip (2 * ρ)) (k : Fin 4) :=
    capacity_symbol_period_one (b := b) (s := s) τ ν t F g hg q k
  have havg := capacity_contour_average hρ H hH hper (fun q hq => (hs' q hq).2)
  have he := hdec N' 1 one_pos (Nat.one_le_cast_iff_ne_zero.mpr (NeZero.ne N')) H (C * M)
    (mul_nonneg hC.le hM) (by rwa [div_one]) (by rwa [div_one]) (by rwa [div_one]) x y
  simpa only [capacitySymbolKernel, mul_one, neg_div, mul_assoc] using he

end Phi44.Proofs
