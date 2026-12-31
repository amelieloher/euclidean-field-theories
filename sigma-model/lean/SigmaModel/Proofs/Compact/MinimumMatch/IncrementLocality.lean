module

public import SigmaModel.Proofs.Compact.MinimumMatch.Smooth
public import SigmaModel.Proofs.Compact.MinimumMatch.Copy
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Agreement of one-site increments at identical locations, P2:L1074.

The first-jet agreement in the incoming data compares the derivatives along
a common one-site path.
-/

public section

namespace SigmaModel.CompactMinimumComparison

open Compact

theorem smooth_at_spin {R n : ℕ} [NeZero R] {τ : ℝ}
    {U : Config (Site R R) n → ℝ} (hU : ContDiffOn ℝ (↑(⊤ : ℕ∞)) (normalizedExtension U)
      (ambientChart (chart τ))) {q : Config (Site R R) n} (hq : q ∈ chart τ) :
    ContDiffAt ℝ (↑(⊤ : ℕ∞)) (normalizedExtension U) (fun x => (q x : Amb n)) := by
  have hm : (fun x => (q x : Amb n)) ∈ ambientChart (chart τ) := by
    refine ⟨fun x => norm_ne_zero_iff.mp (by simp), ?_⟩
    convert hq using 1
    funext x
    exact Subtype.ext (hat_coe (q x))
  exact hU.contDiffAt ((ambientChart_open τ).mem_nhds hm)

theorem fderiv_agreement {R n : ℕ} [NeZero R] {τ C rate : ℝ}
    {U : Config (Site R R) n → ℝ} (hU : IsRegularEnergy τ C rate U)
    {q q' : Config (Site R R) n} (hq : q ∈ chart τ) (hq' : q' ∈ chart τ)
    (x : Site R R) (s : ℕ) (hagree : ∀ y, siteDist y x ≤ s → q y = q' y)
    (v : Amb n) :
    |fderiv ℝ (normalizedExtension U) (fun y => (q y : Amb n)) (Pi.single x v) -
        fderiv ℝ (normalizedExtension U) (fun y => (q' y : Amb n)) (Pi.single x v)| ≤
      C * Real.exp (-rate * s) * ‖v‖ := by
  by_cases hv : v = 0
  · simp [hv]
  have hp : 0 < ‖v‖ := norm_pos_iff.mpr hv
  let w := ‖v‖⁻¹ • v
  have hw : ‖w‖ ≤ 1 := by
    dsimp only [w]
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hp.le),
      inv_mul_cancel₀ hp.ne']
  have h := hU.2.2.2 q hq q' hq' 1 (by norm_num) (by norm_num)
    ![x] ![w] (fun j => by fin_cases j; simpa using hw) 0 s (by simpa using hagree)
  simp only [jet, iteratedFDeriv_one_apply, Matrix.cons_val_zero] at h
  have he : v = ‖v‖ • w := by dsimp only [w]; rw [smul_smul, mul_inv_cancel₀ hp.ne', one_smul]
  conv_lhs => rw [he]
  simp only [Pi.single_smul, map_smul, smul_eq_mul, ← mul_sub, abs_mul, abs_of_nonneg hp.le]
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_right h hp.le

/-- Exact matching of a common local path gives exponentially close increments. -/
theorem common_site_path {R n : ℕ} [NeZero R] {τ C rate M : ℝ}
    {U : Config (Site R R) n → ℝ} (hU : IsRegularEnergy τ C rate U)
    (x : Site R R) (s : ℕ) (p : ℝ → Amb n) (d : ℝ → Amb n)
    (q q' : ℝ → Config (Site R R) n)
    (hq : ∀ t ∈ Set.Icc (0 : ℝ) 1, q t ∈ chart τ)
    (hq' : ∀ t ∈ Set.Icc (0 : ℝ) 1, q' t ∈ chart τ)
    (hp : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt p (d t) t)
    (hd : ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖d t‖ ≤ M)
    (hC : 0 ≤ C)
    (hpx : ∀ t ∈ Set.Icc (0 : ℝ) 1, (q t x : Amb n) = p t ∧ (q' t x : Amb n) = p t)
    (hfixed : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ y ≠ x, q t y = q 0 y ∧ q' t y = q' 0 y)
    (hagree : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ y, siteDist y x ≤ s → q t y = q' t y) :
    |(U (q 1) - U (q 0)) - (U (q' 1) - U (q' 0))| ≤ C * Real.exp (-rate * s) * M := by
  let a : Site R R → Amb n := fun y => (q 0 y : Amb n)
  let a' : Site R R → Amb n := fun y => (q' 0 y : Amb n)
  let P (a : Site R R → Amb n) (t : ℝ) := a + Pi.single x (p t - a x)
  have hP (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
      P a t = (fun y => (q t y : Amb n)) ∧ P a' t = (fun y => (q' t y : Amb n)) := by
    constructor <;> funext y <;> by_cases hy : y = x
    · subst hy
      simp [P, a, (hpx t ht).1]
    · simp [P, a, Pi.single_eq_of_ne hy, (hfixed t ht y hy).1]
    · subst hy
      simp [P, a', (hpx t ht).2]
    · simp [P, a', Pi.single_eq_of_ne hy, (hfixed t ht y hy).2]
  let f t := normalizedExtension U (P a t) - normalizedExtension U (P a' t)
  have hderiv (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
      HasDerivAt f (fderiv ℝ (normalizedExtension U) (P a t) (Pi.single x (d t)) -
        fderiv ℝ (normalizedExtension U) (P a' t) (Pi.single x (d t))) t := by
    let L := ContinuousLinearMap.single ℝ (fun _ : Site R R => Amb n) x
    have hpath (b : Site R R → Amb n) : HasDerivAt (P b) (Pi.single x (d t)) t := by
      exact (L.hasFDerivAt.comp_hasDerivAt t ((hp t ht).sub_const (b x))).const_add b
    have h₁ : DifferentiableAt ℝ (normalizedExtension U) (P a t) := by
      rw [(hP t ht).1]
      exact (smooth_at_spin hU.1 (hq t ht)).differentiableAt (by norm_num)
    have h₂ : DifferentiableAt ℝ (normalizedExtension U) (P a' t) := by
      rw [(hP t ht).2]
      exact (smooth_at_spin hU.1 (hq' t ht)).differentiableAt (by norm_num)
    exact (h₁.hasFDerivAt.comp_hasDerivAt t (hpath a)).sub
      (h₂.hasFDerivAt.comp_hasDerivAt t (hpath a'))
  have hcont : DifferentiableOn ℝ f (Set.Icc (0 : ℝ) 1) :=
    fun t ht => (hderiv t ht).differentiableAt.differentiableWithinAt
  obtain ⟨t, ht, he⟩ := exists_deriv_eq_slope f (by norm_num : (0 : ℝ) < 1)
    hcont.continuousOn (hcont.mono Set.Ioo_subset_Icc_self)
  have ht' := Set.Ioo_subset_Icc_self ht
  rw [(hderiv t ht').deriv, (hP t ht').1, (hP t ht').2] at he
  have hb := fderiv_agreement hU (hq t ht') (hq' t ht') x s (hagree t ht') (d t)
  have he' : |f 1 - f 0| ≤ C * Real.exp (-rate * s) * M := by
    simp only [sub_zero, div_one] at he
    rw [← he]
    exact hb.trans (mul_le_mul_of_nonneg_left (hd t ht') (by positivity))
  have h0 : f 0 = U (q 0) - U (q' 0) := by
    dsimp only [f]
    rw [(hP 0 (by simp)).1, (hP 0 (by simp)).2, normalizedExtension_coe, normalizedExtension_coe]
  have h1 : f 1 = U (q 1) - U (q' 1) := by
    dsimp only [f]
    rw [(hP 1 (by simp)).1, (hP 1 (by simp)).2, normalizedExtension_coe, normalizedExtension_coe]
  rw [h0, h1] at he'
  convert he' using 1
  ring

end SigmaModel.CompactMinimumComparison

