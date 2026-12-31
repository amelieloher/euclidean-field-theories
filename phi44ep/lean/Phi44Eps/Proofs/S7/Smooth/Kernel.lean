module

public import Phi44Eps.Proofs.S7.Smooth.Families
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.TangentCone.Prod
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Phi44Eps.Proofs.Foundations.Kernels.Heat
import Phi44Eps.Proofs.S5.FiniteSet.Groups
import Phi44Eps.Proofs.S5.FiniteSet.Periodic
import Phi44Eps.Proofs.S5.Sources.Decay
import Phi44Eps.Proofs.S5.Sources.Test
import Phi44Eps.Proofs.S7.Series.Kernel

/-!
# The kernel of the flow is smooth in the length, with summable derivatives

Paper `paper/phi44eps.tex`, line 1743: "The argument for `R` is the same, because `K_R(x) ≤ Ce^{-|x|}` uniformly for `R` in a compact subset of `(0,R₁]`." For the derivatives of higher order the same bound is
used for `∂_R K_R = 2R Δ K_R`, by induction.

* `smoothKernel_const`: a kernel that does not depend on `(R,s)`.
* `smoothKernel_flowKernel`: the kernel `α d_R K_R`.
-/

public section

open Finset
open scoped ENNReal ContDiff

namespace Phi44Eps.Proofs.FlowSmooth

open FlowSeries

variable {K : Set (ℝ × ℝ)} {c : ℝ} {k : ℕ}

theorem smoothKernel_const {Q : Site → ℝ} (h : ∑' z, ‖Q z‖ₑ * expWeight c z ≠ ⊤) : SmoothKernel K c k fun z _ => Q z :=
  ⟨fun z => ‖Q z‖ₑ, h, fun z => boundedSmooth_const K k (Q z)⟩

private theorem SmoothKernel.mul_fun (hd : UniqueDiffOn ℝ K) {q : Site → ℝ × ℝ → ℝ} (h : SmoothKernel K c k q) {φ : ℝ × ℝ → ℝ} {C : ℝ≥0∞} (hC : C ≠ ⊤)
    (hφ : BoundedSmooth K k φ C) : SmoothKernel K c k fun z p => φ p * q z p := by
  obtain ⟨u, hu, hq⟩ := h
  refine ⟨fun z => 2 ^ k * C * u z, ?_, fun z => (hφ.mul hd (hq z)).mono (mul_assoc _ _ _).ge⟩
  simp only [mul_assoc _ (u _)]
  rw [ENNReal.tsum_mul_left]
  exact ENNReal.mul_ne_top (ENNReal.mul_ne_top (by simp) hC) hu

private theorem SmoothKernel.add (hd : UniqueDiffOn ℝ K) {q q' : Site → ℝ × ℝ → ℝ} (h : SmoothKernel K c k q) (h' : SmoothKernel K c k q') :
    SmoothKernel K c k fun z p => q z p + q' z p := by
  obtain ⟨u, hu, hq⟩ := h
  obtain ⟨u', hu', hq'⟩ := h'
  refine ⟨fun z => u z + u' z, ?_, fun z => (hq z).add hd (hq' z)⟩
  simp only [add_mul]
  rw [ENNReal.tsum_add]
  exact ENNReal.add_ne_top.2 ⟨hu, hu'⟩

private theorem SmoothKernel.shift (hc : 0 ≤ c) {q : Site → ℝ × ℝ → ℝ} (h : SmoothKernel K c k q) (e : Site) : SmoothKernel K c k fun z => q (z + e) := by
  obtain ⟨u, hu, hq⟩ := h
  refine ⟨fun z => u (z + e), ?_, fun z => hq _⟩
  have h1 (z : Site) : u (z + e) * expWeight c z ≤ expWeight c e * (u (z + e) * expWeight c (z + e)) := by
    rw [mul_left_comm]
    refine mul_le_mul_right ?_ _
    rw [expWeight_eq, expWeight_eq, expWeight_eq, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, ← mul_add]
    refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left ?_ hc))
    have h2 := Sources.siteNorm_add_le (z + e) (0 - e)
    rw [Sources.siteNorm_sub_comm, sub_zero, add_sub, add_zero, add_sub_cancel_right] at h2
    linarith
  refine ne_top_of_le_ne_top (ENNReal.mul_ne_top (ENNReal.ofReal_ne_top (r := Real.exp (c * siteNorm e))) hu) ((ENNReal.tsum_le_tsum h1).trans (le_of_eq ?_))
  rw [ENNReal.tsum_mul_left]
  exact congrArg _ ((Equiv.addRight e).tsum_eq fun z => u z * expWeight c z)

section Rectangle

variable {r₀ R₁ s₁ : ℝ}

private theorem isCompact_rect : IsCompact (Set.Icc r₀ R₁ ×ˢ Set.Icc 0 s₁) := isCompact_Icc.prod isCompact_Icc

theorem uniqueDiffOn_rect (h : r₀ < R₁) (hs : 0 < s₁) : UniqueDiffOn ℝ (Set.Icc r₀ R₁ ×ˢ Set.Icc 0 s₁) :=
  UniqueDiffOn.prod (uniqueDiffOn_Icc h) (uniqueDiffOn_Icc hs)

/-- `K_R` with all its derivatives in `R`. -/
private theorem smoothKernel_smoothing (h0 : 0 ≤ r₀) (h : r₀ < R₁) (hs : 0 < s₁) (hc : 0 ≤ c) (hc1 : c < 1) (k : ℕ) :
    SmoothKernel (Set.Icc r₀ R₁ ×ˢ Set.Icc 0 s₁) c k fun z p => smoothingKernel p.1 z := by
  have hd := uniqueDiffOn_rect h hs
  obtain ⟨C, hC0, hC⟩ := exists_smoothingKernel_le R₁
  let u₀ : Site → ℝ≥0∞ := fun z => ENNReal.ofReal (C * Real.exp (-siteNorm z))
  have hu₀ : ∑' z, u₀ z * expWeight c z ≠ ⊤ := by
    have h1 (z : Site) : u₀ z * expWeight c z = ENNReal.ofReal C * ENNReal.ofReal (Real.exp (-((1 - c) * siteNorm z))) := by
      rw [ofReal_mul_expWeight, ← ENNReal.ofReal_mul hC0, mul_assoc, ← Real.exp_add]
      congr 3
      ring
    simp only [h1]
    rw [ENNReal.tsum_mul_left]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (FiniteSet.tsum_exp_siteNorm_lt_top (by linarith)).ne
  have hb (z : Site) (p : ℝ × ℝ) (hp : p ∈ Set.Icc r₀ R₁ ×ˢ Set.Icc 0 s₁) : ‖smoothingKernel p.1 z‖ₑ ≤ u₀ z := by
    rw [← ofReal_norm, Real.norm_of_nonneg (smoothingKernel_nonneg _ z)]
    exact ENNReal.ofReal_le_ofReal (hC p.1 (h0.trans hp.1.1) hp.1.2 z)
  induction k with
  | zero =>
    refine ⟨u₀, hu₀, fun z => boundedSmooth_zero ?_ (hb z)⟩
    exact ((Kernels.continuous_heatKernel z).comp (continuous_fst.pow 2)).continuousOn
  | succ k ih =>
    obtain ⟨C₂, hC₂, h2⟩ := exists_boundedSmooth (isCompact_rect (r₀ := r₀) (R₁ := R₁) (s₁ := s₁)) hd (f := fun p => 2 * p.1) (by fun_prop) k
    have h3 (j : Fin 3) := ((ih.shift hc (Pi.single j 1)).add hd (ih.shift hc (-Pi.single j 1))).add hd (ih.mul_fun hd (by simp) (boundedSmooth_const _ k (-2)))
    obtain ⟨u, hu, hq⟩ := (((h3 0).add hd (h3 1)).add hd (h3 2)).mul_fun hd hC₂ h2
    refine ⟨fun z => u₀ z + (u z + ‖(0 : ℝ)‖ₑ), ?_, fun z => .succ_of_hasFDerivWithinAt hd (fun p _ => ?_) (hb z) (hq z) (boundedSmooth_const _ k 0)⟩
    · simp only [enorm_zero, add_zero, add_mul]
      rw [ENNReal.tsum_add]
      exact ENNReal.add_ne_top.2 ⟨hu₀, hu⟩
    · have h4 := (Kernels.hasDerivAt_heatKernel (p.1 ^ 2) z).comp p.1 (hasDerivAt_pow 2 p.1)
      have h5 := (h4.comp_hasFDerivAt p (hasFDerivAt_fst : HasFDerivAt Prod.fst (ContinuousLinearMap.fst ℝ ℝ ℝ) p)).hasFDerivWithinAt (s := Set.Icc r₀ R₁ ×ˢ Set.Icc 0 s₁)
      refine h5.congr_fderiv ?_
      rw [zero_smul, add_zero]
      congr 1
      simp only [Fin.sum_univ_three, smoothingKernel, sub_eq_add_neg]
      push_cast
      ring

/-- The kernel `α d_R K_R` with all its derivatives in `R`. -/
theorem smoothKernel_flowKernel (ε : ℝ) (h0 : 0 < r₀) (h : r₀ < R₁) (hs : 0 < s₁) (hc : 0 ≤ c) (hc1 : c < 1) (k : ℕ) :
    SmoothKernel (Set.Icc r₀ R₁ ×ˢ Set.Icc 0 s₁) c k fun z p => flowKernel ε p.1 z := by
  have hd := uniqueDiffOn_rect h hs
  have h1 : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => alphaExp ε * cutMass ε p.1) (Set.Icc r₀ R₁ ×ˢ Set.Icc 0 s₁) :=
    contDiffOn_const.mul ((contDiffOn_fst.rpow_const_of_ne fun p hp => (h0.trans_le hp.1.1).ne').div_const _)
  obtain ⟨C, hC, h2⟩ := exists_boundedSmooth isCompact_rect hd h1 k
  exact (smoothKernel_smoothing h0.le h hs hc hc1 k).mul_fun hd hC h2

/-- The factor `R⁻¹` of the equation in `R`. -/
theorem exists_boundedSmooth_inv (h0 : 0 < r₀) (h : r₀ < R₁) (hs : 0 < s₁) (k : ℕ) :
    ∃ C, C ≠ ⊤ ∧ BoundedSmooth (Set.Icc r₀ R₁ ×ˢ Set.Icc 0 s₁) k (fun p => p.1⁻¹) C :=
  exists_boundedSmooth isCompact_rect (uniqueDiffOn_rect h hs) (contDiffOn_fst.inv fun _ hp => (h0.trans_le hp.1.1).ne') k

end Rectangle

end Phi44Eps.Proofs.FlowSmooth
