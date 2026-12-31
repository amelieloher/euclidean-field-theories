module

public import YMFlow.M2.Proofs.CriticalField.LZ.Ctr
public import YMFlow.Lib.Resolvent.Resolvent04
public import YMFlow.Lib.Resolvent.Resolvent06

/-!
# l.criticalfield, helper: the Taylor coefficients of the logarithm along a curve of kernels

`coeff_curve`: for kernels `H(s) = H(0) + s h₁ + s² h₂ + O(s³)` (bounds `K e^{-c d}`), a circle `C(c', ρ)` outside of
which `z - opR H(0)` is invertible with `‖(z - H(0))⁻¹‖ ≤ B`, and a `C²` function `f` equal to `-Re logI` of `H(s)`
over this circle near `s = 0`, the Taylor coefficients of `f` are `-Re aC k`.
-/

@[expose] public section

noncomputable section

open scoped Topology ENNReal
open Filter Metric

namespace YMFlow.M2.Proofs.CriticalField

open YMFlow

variable {ι : Type} {d : ι → ι → ℝ} {Sd : ℝ → ℝ}

theorem small_s {L B s : ℝ} (hL : 0 ≤ L) (hB : 0 ≤ B) (hs : |s| < 1 / (6 * L * B + 1)) :
    3 * L * |s| * B ≤ 1 / 2 := by
  have h1 : 0 < 6 * L * B + 1 := by positivity
  rw [lt_div_iff₀ h1] at hs
  have h0 := abs_nonneg s
  nlinarith [mul_nonneg (mul_nonneg hL hB) h0]

theorem re_cubic_le {w a0 a1 a2 : ℂ} {s D : ℝ} (h : ‖w - a0 - (s : ℂ) * a1 - (s : ℂ) ^ 2 * a2‖ ≤ D) :
    |-w.re - (-a0.re + -a1.re * s + -a2.re * s ^ 2)| ≤ D := by
  have e : -w.re - (-a0.re + -a1.re * s + -a2.re * s ^ 2) = -(w - a0 - (s : ℂ) * a1 - (s : ℂ) ^ 2 * a2).re := by
    rw [← Complex.ofReal_pow]
    simp only [Complex.sub_re, Complex.re_ofReal_mul]
    ring
  rw [e, abs_neg]
  exact (Complex.abs_re_le_norm _).trans h

/-- **The Taylor coefficients of `-Re logI` along the curve.** -/
theorem coeff_curve (hS : Lib.Resolvent.ERows d Sd) {H : ℝ → ι → ι → ℝ} {h1 h2 : ι → ι → ℝ} {K c δ : ℝ}
    (hc : 0 < c) (hK : 0 ≤ K) (h0b : ∀ p q, |H 0 p q| ≤ K * Real.exp (-(c * d p q)))
    (h1b : ∀ p q, |h1 p q| ≤ K * Real.exp (-(c * d p q))) (h2b : ∀ p q, |h2 p q| ≤ K * Real.exp (-(c * d p q)))
    (hrem : ∀ s, |s| < δ → ∀ p q,
      |H s p q - (H 0 p q + h1 p q * s + h2 p q * s ^ 2)| ≤ K * Real.exp (-(c * d p q)) * |s| ^ 3)
    (hδ : 0 < δ) {c' ρ B : ℝ} (hρ : 0 < ρ) (hρc : ρ < c') (hB0 : 0 ≤ B)
    (hext : ∀ z : ℂ, ρ ≤ ‖z - c'‖ → z ∈ resolventSet ℂ (Lib.Resolvent.opR (H 0)) ∧ ‖resolvent (Lib.Resolvent.opR (H 0)) z‖ ≤ B)
    (p q : ι) {f : ℝ → ℝ} (hf : ContDiffAt ℝ 2 f 0) {δ' : ℝ} (hδ' : 0 < δ')
    (hfL : ∀ s, |s| < δ' → (∀ z : ℂ, ρ ≤ ‖z - c'‖ → z ∈ resolventSet ℂ (Lib.Resolvent.opR (H s))) →
      f s = -(Lib.Resolvent.logI (Lib.Resolvent.entL p q) (Lib.Resolvent.opR (H s)) c' ρ).re) (k : Fin 3) :
    taylorCoeff k f = -(aC (H 0) h1 h2 c' ρ p q k).re := by
  set L := K * Sd c
  have hL : 0 ≤ L := mul_nonneg hK (hS c hc).1
  obtain ⟨Cl, hCl0, hCl⟩ := Lib.Resolvent.exists_log_bound hρc
  set δ₀ := min (min δ δ') (min 1 (1 / (6 * L * B + 1)))
  have hδ₀ : 0 < δ₀ := lt_min (lt_min hδ hδ') (lt_min one_pos (by positivity))
  set Mc := B ^ 2 * L + 2 * B ^ 3 * (3 * L) ^ 2 + 2 * B ^ 4 * (3 * L) ^ 3
  have hmain : ∀ s, |s| < δ₀ → |f s - (-(aC (H 0) h1 h2 c' ρ p q 0).re + -(aC (H 0) h1 h2 c' ρ p q 1).re * s +
      -(aC (H 0) h1 h2 c' ρ p q 2).re * s ^ 2)| ≤ ρ * (Cl * Mc) * |s| ^ 3 := by
    intro s hs
    have hsδ : |s| < δ := hs.trans_le ((min_le_left _ _).trans (min_le_left _ _))
    have hsδ' : |s| < δ' := hs.trans_le ((min_le_left _ _).trans (min_le_right _ _))
    have hs1 : |s| ≤ 1 := (hs.trans_le ((min_le_right _ _).trans (min_le_left _ _))).le
    have hsB : 3 * L * |s| * B ≤ 1 / 2 :=
      small_s hL hB0 (hs.trans_le ((min_le_right _ _).trans (min_le_right _ _)))
    have hcur : ∀ z : ℂ, ρ ≤ ‖z - c'‖ → z ∈ resolventSet ℂ (Lib.Resolvent.opR (H s)) ∧
        ‖resolvent (Lib.Resolvent.opR (H s)) z - resP (resolvent (Lib.Resolvent.opR (H 0)) z) (Lib.Resolvent.opR h1) (Lib.Resolvent.opR h2) (s : ℂ)‖ ≤ Mc * |s| ^ 3 := by
      intro z hz
      obtain ⟨hz0, hzB⟩ := hext z hz
      obtain ⟨h1', -, h3'⟩ := res_curve hS hc hK h0b h1b h2b hrem hz0 hzB hsδ hs1 hsB
      refine ⟨h1', h3'.trans (le_of_eq ?_)⟩
      rw [Complex.norm_real, Real.norm_eq_abs]
    have hsph : ∀ z ∈ sphere (c' : ℂ) ρ, ρ ≤ ‖z - c'‖ := fun z hz => by
      rw [← dist_eq_norm]; exact (mem_sphere.1 hz).ge
    rw [hfL s hsδ' fun z hz => (hcur z hz).1]
    have hE := logI_expand (A := Lib.Resolvent.opR (H 0)) (A' := Lib.Resolvent.opR (H s)) (A₁ := Lib.Resolvent.opR h1) (A₂ := Lib.Resolvent.opR h2) hρ hρc
      (fun z hz => (hext z (hsph z hz)).1) (fun z hz => (hcur z (hsph z hz)).1) hCl (s : ℂ)
      (fun z hz => (hcur z (hsph z hz)).2) p q
    have := re_cubic_le hE
    refine this.trans (le_of_eq ?_)
    ring
  have hT := taylorCoeff_of_cubic hf hδ₀ hmain k (by have := k.isLt; omega)
  rw [hT]
  fin_cases k <;> simp

end YMFlow.M2.Proofs.CriticalField
