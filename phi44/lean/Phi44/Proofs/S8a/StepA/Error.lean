module

public import Phi44.Statements.S8a.Interp
import Phi44.Proofs.S8a.StepA.Covariance
import Phi44.Proofs.S8a.StepA.InterpolationBound
import Phi44.Proofs.S7.Convex.Envelope
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The interpolation error of one step

Subtract the retained quartic variance in the identity of Step 1 and
bound the two mixed cumulants and the integrated cubic cumulant
(paper lines 2031–2039).
-/

open Filter MeasureTheory

namespace Phi44.Proofs

variable {N : ℕ} [NeZero N] {Ω : Type*} [MeasurableSpace Ω]

/-- Assemble the three terms of the interpolation error from their
derivative bounds. The Taylor weight is between zero and one on the
integration interval. -/
public theorem stepA_errorBounds {r B₁ B₂ B₃ : ℝ} (hB₃ : 0 ≤ B₃)
    (V Q W : Ω → ℝ) (hV : ∀ u, V u = Q u + W u)
    (μ : ℝ → TorusField N → Measure Ω)
    (E : TorusField N → ℝ) (hE : ContDiff ℝ 8 E)
    (c : ℝ) (hEval : ∀ φ, E φ = -(1 / 2) * (jointCumulant (μ 0 φ) ![V, V] -
      jointCumulant (μ 0 φ) ![Q, Q]) +
      (∫ u in (0 : ℝ)..1, (1 - u)^2 / 2 * jointCumulant (μ u φ) ![V, V, V]) + c)
    (hWV : ∀ φ, HasJointMoments (μ 0 φ) ![W, V])
    (hQW : ∀ φ, HasJointMoments (μ 0 φ) ![Q, W])
    (hQQ : ∀ φ, HasJointMoments (μ 0 φ) ![Q, Q])
    (hC₁ : ContDiff ℝ 8 (fun φ => jointCumulant (μ 0 φ) ![W, V]))
    (hC₂ : ContDiff ℝ 8 (fun φ => jointCumulant (μ 0 φ) ![Q, W]))
    (hC₃ : ∀ u ∈ Set.Icc (0 : ℝ) 1, ContDiff ℝ 8 (fun φ => jointCumulant (μ u φ) ![V, V, V]))
    (hI : ∀ φ, IntervalIntegrable (fun u => jointCumulant (μ u φ) ![V, V, V]) volume 0 1)
    (hb₁ : ∀ k, 1 ≤ k → k ≤ 8 → DerivBound r k (fun φ => jointCumulant (μ 0 φ) ![W, V]) B₁)
    (hb₂ : ∀ k, 1 ≤ k → k ≤ 8 → DerivBound r k (fun φ => jointCumulant (μ 0 φ) ![Q, W]) B₂)
    (hb₃ : ∀ k, 1 ≤ k → k ≤ 8 → ∀ u ∈ Set.Icc (0 : ℝ) 1,
      DerivBound r k (fun φ => jointCumulant (μ u φ) ![V, V, V]) B₃) :
    ∀ k, 1 ≤ k → k ≤ 8 → DerivBound r k E ((B₁ + B₂) / 2 + B₃) := by
  let C₁ := fun φ => jointCumulant (μ 0 φ) ![W, V]
  let C₂ := fun φ => jointCumulant (μ 0 φ) ![Q, W]
  let w (u : ℝ) := (1 - u)^2 / 2
  let F (u : ℝ) (φ : TorusField N) := w u * jointCumulant (μ u φ) ![V, V, V]
  let R := E + (1 / 2 : ℝ) • (C₁ + C₂) - fun _ => c
  have hC : ContDiff ℝ 8 (C₁ + C₂) := hC₁.add hC₂
  have hR : ContDiff ℝ 8 R := by
    change ContDiff ℝ 8 (fun φ => E φ + (1 / 2 : ℝ) • (C₁ + C₂) φ - c)
    exact (hE.add (hC.const_smul (1 / 2 : ℝ))).sub contDiff_const
  have hReq (φ : TorusField N) : R φ = ∫ u in (0 : ℝ)..1, F u φ := by
    change E φ + 1 / 2 * (C₁ φ + C₂ φ) - c = _
    rw [hEval φ, stepA_covariance_difference V Q W hV (hWV φ) (hQW φ) (hQQ φ)]
    change _ = ∫ u in (0 : ℝ)..1, (1 - u)^2 / 2 * jointCumulant (μ u φ) ![V, V, V]
    dsimp only [C₁, C₂]
    ring
  have hF (u : ℝ) (hu : u ∈ Set.Icc (0 : ℝ) 1) : ContDiff ℝ 8 (F u) := (hC₃ u hu).const_smul (w u)
  have hFI (φ : TorusField N) : IntervalIntegrable (fun u => F u φ) volume 0 1 :=
    (hI φ).continuousOn_mul (show Continuous w by unfold w; fun_prop).continuousOn
  have hFb (k : ℕ) (hk : 1 ≤ k) (hn : k ≤ 8) (u : ℝ) (hu : u ∈ Set.Icc (0 : ℝ) 1) :
      DerivBound r k (F u) B₃ := by
    intro φ xs
    have hw : w u ≤ 1 := by
      have hh := pow_le_pow_left₀ (sub_nonneg.mpr hu.2) (show 1 - u ≤ 1 by linarith only [hu.1]) 2
      change (1 - u)^2 / 2 ≤ 1
      linarith only [hh]
    have hw₀ : 0 ≤ w u := by unfold w; positivity
    change |derivEntry k (w u • fun φ => jointCumulant (μ u φ) ![V, V, V]) φ xs| ≤ _
    rw [derivEntry, iteratedFDeriv_const_smul_apply ((hC₃ u hu).of_le (by exact_mod_cast hn)).contDiffAt,
      smul_apply, smul_eq_mul, abs_mul, abs_of_nonneg hw₀]
    refine (mul_le_mul_of_nonneg_left (hb₃ k hk hn u hu φ xs) hw₀).trans ?_
    exact mul_le_of_le_one_left (mul_nonneg hB₃ (by
      unfold envGrowth
      exact Finset.sum_nonneg fun _ _ => by simp only [Pi.one_apply, one_mul]; positivity)) hw
  have hRb := stepA_intervalDerivBound hB₃ F R hF hR hFI hReq hFb
  intro k hk hn φ xs
  have hk₀ : k ≠ 0 := by omega
  have hcn : ContDiff ℝ k (C₁ + C₂) := hC.of_le (by exact_mod_cast hn)
  have hEn : ContDiff ℝ k E := hE.of_le (by exact_mod_cast hn)
  have h₁ : ContDiff ℝ k C₁ := hC₁.of_le (by exact_mod_cast hn)
  have h₂ : ContDiff ℝ k C₂ := hC₂.of_le (by exact_mod_cast hn)
  have he : derivEntry k R φ xs = derivEntry k E φ xs +
      (1 / 2) * (derivEntry k C₁ φ xs + derivEntry k C₂ φ xs) := by
    unfold derivEntry R
    have hcst : ContDiffAt ℝ k (fun _ : TorusField N => c) φ := contDiffAt_const
    have hadd : ContDiffAt ℝ k (E + (1 / 2 : ℝ) • (C₁ + C₂)) φ :=
      (hEn.add (hcn.const_smul (1 / 2 : ℝ))).contDiffAt
    have hsmul : ContDiffAt ℝ k ((1 / 2 : ℝ) • (C₁ + C₂)) φ :=
      (hcn.const_smul (1 / 2 : ℝ)).contDiffAt
    rw [iteratedFDeriv_sub_apply hadd hcst, iteratedFDeriv_add_apply hEn.contDiffAt hsmul,
      iteratedFDeriv_const_smul_apply hcn.contDiffAt, iteratedFDeriv_add_apply h₁.contDiffAt h₂.contDiffAt]
    simp only [iteratedFDeriv_const_of_ne hk₀, Pi.zero_apply,
      add_apply, smul_apply, smul_eq_mul, sub_zero]
  have hrew : derivEntry k E φ xs = derivEntry k R φ xs -
      (1 / 2) * (derivEntry k C₁ φ xs + derivEntry k C₂ φ xs) := by linarith only [he]
  rw [hrew]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  calc
    _ ≤ B₃ * envGrowth r 1 xs φ +
        1 / 2 * (B₁ * envGrowth r 1 xs φ + B₂ * envGrowth r 1 xs φ) :=
      add_le_add (hRb k hk hn φ xs) (mul_le_mul_of_nonneg_left
        ((abs_add_le ..).trans (add_le_add (hb₁ k hk hn φ xs) (hb₂ k hk hn φ xs))) (by norm_num))
    _ = _ := by ring

end Phi44.Proofs
