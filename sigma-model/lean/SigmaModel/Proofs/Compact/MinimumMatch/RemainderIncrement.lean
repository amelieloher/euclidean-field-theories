module

public import SigmaModel.Proofs.Compact.MinimumMatch.IncrementLocality
public import SigmaModel.Statements.Compact.Kernels
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Small one-site increments of the quartic remainder, P2:L1025 and L1068.
-/

public section

namespace SigmaModel.CompactMinimumComparison

open Compact Filter
open scoped Topology

theorem normalized_sub {X : Type*} {n : ℕ} (U V : Config X n → ℝ) :
    normalizedExtension (fun q => U q - V q) =
      fun p => normalizedExtension U p - normalizedExtension V p := by
  funext p
  by_cases h : ∀ x, p x ≠ 0
  · simp [normalizedExtension, h]
  · simp [normalizedExtension, h]

theorem quadratic_smooth {X : Type*} [Fintype X] {n : ℕ} (K : Matrix X X ℝ)
    (q : Config X n) :
    ContDiffAt ℝ (↑(⊤ : ℕ∞)) (normalizedExtension (spinQuadratic K))
      (fun x => (q x : Amb n)) := by
  let p : X → Amb n := fun x => (q x : Amb n)
  let f (w : X → Amb n) : ℝ :=
    (∑ x, ∑ y, K x y * inner ℝ (hat (w x)) (hat (w y))) / 2
  have hhat (x : X) : ContDiffAt ℝ (↑(⊤ : ℕ∞)) (fun w : X → Amb n => hat (w x)) p := by
    let P : (X → Amb n) →L[ℝ] Amb n := ContinuousLinearMap.proj x
    exact (hat_smooth (norm_ne_zero_iff.mp (by simp [p]))).comp (g := hat)
      (f := fun w : X → Amb n => w x) p P.contDiff.contDiffAt
  have hf : ContDiffAt ℝ (↑(⊤ : ℕ∞)) f p := by
    apply ContDiffAt.div_const
    apply ContDiffAt.sum
    intro x _
    apply ContDiffAt.sum
    intro y _
    exact contDiffAt_const.mul ((hhat x).inner ℝ (hhat y))
  have hnon : ∀ᶠ w : X → Amb n in 𝓝 p, ∀ x, w x ≠ 0 := by
    rw [Filter.eventually_all]
    intro x
    exact (continuous_apply x).continuousAt.eventually_ne (norm_ne_zero_iff.mp (by simp [p]))
  apply hf.congr_of_eventuallyEq
  filter_upwards [hnon] with w hw
  simp [normalizedExtension, hw, spinQuadratic, f, unitSpin]

theorem remainder_smooth {R n : ℕ} [NeZero R] {τ : ℝ}
    (U : Config (Site R R) n → ℝ) (K : Matrix (Site R R) (Site R R) ℝ)
    (hU : ContDiffOn ℝ (↑(⊤ : ℕ∞)) (normalizedExtension U) (ambientChart (chart τ)))
    (q : Config (Site R R) n) (hq : q ∈ chart τ) :
    ContDiffAt ℝ (↑(⊤ : ℕ∞)) (normalizedExtension (remainder K U))
      (fun x => (q x : Amb n)) := by
  unfold remainder
  rw [normalized_sub]
  exact (smooth_at_spin hU hq).sub (quadratic_smooth K q)

/-- A site derivative bound on unit vectors extends to all ambient directions. -/
theorem first_jet_scale {X : Type*} [Fintype X] [DecidableEq X] {n : ℕ}
    (F : Config X n → ℝ) (q : Config X n) (x : X) (A : ℝ)
    (h : ∀ v : Amb n, ‖v‖ ≤ 1 → |jet F q ![x] ![v]| ≤ A) (v : Amb n) :
    |fderiv ℝ (normalizedExtension F) (fun y => (q y : Amb n)) (Pi.single x v)| ≤
      A * ‖v‖ := by
  by_cases hv : v = 0
  · simp [hv]
  have hp := norm_pos_iff.mpr hv
  let w := ‖v‖⁻¹ • v
  have hw : ‖w‖ ≤ 1 := by
    dsimp only [w]
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hp.le),
      inv_mul_cancel₀ hp.ne']
  have h' := h w hw
  simp only [jet, iteratedFDeriv_one_apply, Matrix.cons_val_zero] at h'
  have he : v = ‖v‖ • w := by dsimp only [w]; rw [smul_smul, mul_inv_cancel₀ hp.ne', one_smul]
  conv_lhs => rw [he]
  rw [Pi.single_smul, map_smul, smul_eq_mul, abs_mul, abs_of_nonneg hp.le, mul_comm]
  exact mul_le_mul_of_nonneg_right h' hp.le

/-- Integrate a first-jet bound along a one-site spin path. -/
theorem first_jet_increment {X : Type*} [Fintype X] [DecidableEq X] {n : ℕ}
    (F : Config X n → ℝ) (x : X) (p : ℝ → Amb n) (d : ℝ → Amb n)
    (q : ℝ → Config X n) {A M : ℝ} (hA : 0 ≤ A)
    (hs : ∀ t ∈ Set.Icc (0 : ℝ) 1, DifferentiableAt ℝ (normalizedExtension F)
      (fun y => (q t y : Amb n)))
    (hp : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt p (d t) t)
    (hd : ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖d t‖ ≤ M)
    (hpx : ∀ t ∈ Set.Icc (0 : ℝ) 1, (q t x : Amb n) = p t)
    (hfixed : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ y ≠ x, q t y = q 0 y)
    (hjet : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ v : Amb n, ‖v‖ ≤ 1 →
      |jet F (q t) ![x] ![v]| ≤ A) :
    |F (q 1) - F (q 0)| ≤ A * M := by
  let a : X → Amb n := fun y => (q 0 y : Amb n)
  let P (t : ℝ) := a + Pi.single x (p t - a x)
  have hP (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
      P t = (fun y => (q t y : Amb n)) := by
    funext y
    by_cases hy : y = x
    · subst y
      simp [P, a, hpx t ht]
    · simp [P, a, Pi.single_eq_of_ne hy, hfixed t ht y hy]
  let f t := normalizedExtension F (P t)
  have hderiv (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
      HasDerivAt f (fderiv ℝ (normalizedExtension F) (P t) (Pi.single x (d t))) t := by
    let L := ContinuousLinearMap.single ℝ (fun _ : X => Amb n) x
    have hpath : HasDerivAt P (Pi.single x (d t)) t :=
      (L.hasFDerivAt.comp_hasDerivAt t ((hp t ht).sub_const (a x))).const_add a
    have h₁ : DifferentiableAt ℝ (normalizedExtension F) (P t) := by
      rw [hP t ht]
      exact hs t ht
    exact h₁.hasFDerivAt.comp_hasDerivAt t hpath
  have hcont : DifferentiableOn ℝ f (Set.Icc (0 : ℝ) 1) :=
    fun t ht => (hderiv t ht).differentiableAt.differentiableWithinAt
  obtain ⟨t, ht, he⟩ := exists_deriv_eq_slope f (by norm_num : (0 : ℝ) < 1)
    hcont.continuousOn (hcont.mono Set.Ioo_subset_Icc_self)
  have ht' := Set.Ioo_subset_Icc_self ht
  rw [(hderiv t ht').deriv, hP t ht'] at he
  have hb := first_jet_scale F (q t) x A (hjet t ht') (d t)
  simp only [sub_zero, div_one] at he
  have he' : |f 1 - f 0| ≤ A * M := by
    rw [← he]
    exact hb.trans (mul_le_mul_of_nonneg_left (hd t ht') hA)
  have h0 : f 0 = F (q 0) := by
    dsimp only [f]; rw [hP 0 (by simp), normalizedExtension_coe]
  have h1 : f 1 = F (q 1) := by
    dsimp only [f]; rw [hP 1 (by simp), normalizedExtension_coe]
  rwa [h0, h1] at he'

end SigmaModel.CompactMinimumComparison
