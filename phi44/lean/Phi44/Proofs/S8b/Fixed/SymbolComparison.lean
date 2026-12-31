module

public import Phi44.Statements.S8a.Reference
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Changing the reference mass in the Fourier symbols

Lemma 8.2 gives two bounds for the difference of each nonzero-momentum
symbol in `p.fixed`, line 2432. The size estimate and the mean value
estimate give the minimum of the two bounds.
-/

open Filter Set
open scoped ContDiff Topology

namespace Phi44.Proofs.Fixed

private theorem abs_sub_le_min {f : ℝ → ℝ} {a C t t' : ℝ} (hC : 0 ≤ C)
    (ht : t ∈ Ioc (0 : ℝ) 1) (ht' : t' ∈ Ioc (0 : ℝ) 1)
    (hsize : ∀ u ∈ Ioc (0 : ℝ) 1, |f u| ≤ C * a⁻¹)
    (hder : ∀ u ∈ Ioc (0 : ℝ) 1, HasDerivWithinAt f (deriv f u) (Ioc (0 : ℝ) 1) u)
    (hderBound : ∀ u ∈ Ioc (0 : ℝ) 1, |deriv f u| ≤ C / a ^ 2) :
    |f t - f t'| ≤ (2 * C) * min a⁻¹ (|t - t'| / a ^ 2) := by
  rw [mul_min_of_nonneg _ _ (by positivity)]
  refine le_min ?_ ?_
  · calc
      _ ≤ |f t| + |f t'| := by
        simpa only [sub_zero, zero_sub, abs_neg] using abs_sub_le (f t) 0 (f t')
      _ ≤ C * a⁻¹ + C * a⁻¹ := add_le_add (hsize t ht) (hsize t' ht')
      _ = _ := by ring
  · have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hder
      (fun u hu => by rw [Real.norm_eq_abs]; exact hderBound u hu)
      (convex_Ioc 0 1) ht' ht
    simp only [Real.norm_eq_abs] at h
    exact h.trans (by
      calc
        _ = C * (|t - t'| / a ^ 2) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (le_mul_of_one_le_left hC one_le_two)
          (div_nonneg (abs_nonneg _) (sq_nonneg _)))

/-- The nonzero-mode estimates on the covariance symbol and its stiffness
derivative, with one constant for both bounds. -/
public theorem refSymbol_mass_comparison (hS : ReferenceSymbols.Stmt) :
    ∃ C > (0 : ℝ), ∀ (b : ℕ) [NeZero b], 3 ≤ b → Odd b →
    ∀ (m : ℕ) (ν : ℝ), ν ∈ Icc (1 / 2 : ℝ) 2 →
    ∀ q ∈ momentumBox, q ≠ 0 → ∀ t t' : ℝ, t ∈ Ioc (0 : ℝ) 1 → t' ∈ Ioc (0 : ℝ) 1 →
    let a := ∑ j, q j ^ 2
    let B := C * min a⁻¹ (|t - t'| / a ^ 2)
    |refSymbol b m ν t q - refSymbol b m ν t' q| ≤ B ∧
      |deriv (fun v => refSymbol b m v t q) ν - deriv (fun v => refSymbol b m v t' q) ν| ≤ B := by
  obtain ⟨_, _, C, hC, hS⟩ := hS
  refine ⟨4 * C, by positivity, ?_⟩
  intro b _ hb hodd m ν hν q hq hq0 t t' ht ht'
  let a := ∑ j, q j ^ 2
  have ha : 0 < a := by
    obtain ⟨j, hj⟩ : ∃ j, q j ≠ 0 := by
      by_contra! h
      exact hq0 (funext h)
    exact (sq_pos_of_ne_zero hj).trans_le
      (Finset.single_le_sum (f := fun j => q j ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ _))
  let F : ℝ × ℝ → ℝ := fun p => refSymbol b m p.1 p.2 q
  let f : ℝ → ℝ := fun u => F (ν, u)
  let g : ℝ → ℝ := fun u => deriv (fun v => F (v, u)) ν
  let U := Ioc (0 : ℝ) 1
  have hsym (u : ℝ) (hu : u ∈ U) :=
    (hS b hb hodd m ν hν).1 u ⟨hu.1.le, hu.2⟩ q hq (Or.inr hq0)
  have h1 : (1 : ℕ) ∈ ({1, 2} : Finset ℕ) := by simp
  have hbound (u : ℝ) (hu : u ∈ U) :
      f u ≤ C / (a + u) ∧ |deriv f u| + |deriv g u| ≤ C / (a + u) ^ 2 ∧ |g u| ≤ 2 * f u := by
    have hh := (hsym u hu).2.2.1 1 h1
    norm_num [iteratedDeriv_one] at hh
    exact ⟨(hsym u hu).2.1, hh⟩
  have ha_le (u : ℝ) (hu : u ∈ U) : a ≤ a + u := le_add_of_nonneg_right hu.1.le
  have hsize (u : ℝ) (hu : u ∈ U) : |f u| ≤ C * a⁻¹ := by
    have h := hbound u hu
    have hn : 0 ≤ f u := nonneg_of_mul_nonneg_right ((abs_nonneg _).trans h.2.2) two_pos
    rw [abs_of_nonneg hn, ← div_eq_mul_inv]
    exact h.1.trans (div_le_div_of_nonneg_left hC.le ha (ha_le u hu))
  have hdBound (u : ℝ) (hu : u ∈ U) : |deriv f u| + |deriv g u| ≤ C / a ^ 2 :=
    (hbound u hu).2.1.trans
      (div_le_div_of_nonneg_left hC.le (pow_pos ha _) (pow_le_pow_left₀ ha.le (ha_le u hu) _))
  have hf (u : ℝ) (hu : u ∈ U) : HasDerivWithinAt f (deriv f u) U u := by
    have hs : DifferentiableAt ℝ F (ν, u) := (hsym u hu).1.differentiableAt (by simp)
    exact (hs.comp u (((hasDerivAt_const u ν).prodMk (hasDerivAt_id u)).differentiableAt)).hasDerivAt.hasDerivWithinAt
  have hg (u : ℝ) (hu : u ∈ U) : HasDerivWithinAt g (deriv g u) U u := by
    let G : ℝ → ℝ := fun s => fderiv ℝ F (ν, s) (1, 0)
    have hG : DifferentiableAt ℝ G u := by
      have hs : ContDiffAt ℝ 1 (fderiv ℝ F) (ν, u) :=
        (hsym u hu).1.fderiv_right (by simp)
      have hd := (hs.clm_apply (contDiffAt_const (c := ((1, 0) : ℝ × ℝ)))).differentiableAt one_ne_zero
      exact hd.comp u (((hasDerivAt_const u ν).prodMk (hasDerivAt_id u)).differentiableAt)
    have hnear : g =ᶠ[𝓝 u] G := by
      have hF : ContDiffAt ℝ 1 F (ν, u) := (hsym u hu).1.of_le (by simp)
      have hd := hF.eventually (by simp)
      have htend : Tendsto (fun s : ℝ => (ν, s)) (𝓝 u) (𝓝 (ν, u)) :=
        (continuous_const.prodMk continuous_id).tendsto u
      filter_upwards [htend.eventually hd] with s hs
      have hh : DifferentiableAt ℝ F (ν, s) := hs.differentiableAt one_ne_zero
      exact (hh.hasFDerivAt.comp_hasDerivAt ν
        ((hasDerivAt_id ν).prodMk (hasDerivAt_const ν s))).deriv
    exact (hG.congr_of_eventuallyEq hnear).hasDerivAt.hasDerivWithinAt
  have hmain := abs_sub_le_min hC.le ht ht' hsize hf
    (fun u hu => (le_add_of_nonneg_right (abs_nonneg (deriv g u))).trans (hdBound u hu))
  have hstiff := abs_sub_le_min (a := a) (show 0 ≤ 2 * C by positivity) ht ht'
    (fun u hu => by
      have hh : f u ≤ C * a⁻¹ := (le_abs_self _).trans (hsize u hu)
      exact ((hbound u hu).2.2.trans (mul_le_mul_of_nonneg_left hh two_pos.le)).trans_eq (by ring))
    hg (fun u hu => by
      have hh := (le_add_of_nonneg_left (abs_nonneg (deriv f u))).trans (hdBound u hu)
      exact hh.trans ((le_mul_of_one_le_left (div_nonneg hC.le (sq_nonneg a)) one_le_two).trans_eq
        (by ring)))
  change |f t - f t'| ≤ 4 * C * min _ _ ∧ |g t - g t'| ≤ 4 * C * min _ _
  have hscale : 2 * C ≤ 4 * C := mul_le_mul_of_nonneg_right (by norm_num) hC.le
  refine ⟨hmain.trans (mul_le_mul_of_nonneg_right hscale ?_), ?_⟩
  · exact le_min (inv_nonneg.mpr ha.le) (div_nonneg (abs_nonneg _) (sq_nonneg _))
  · simpa only [← mul_assoc, show (2 : ℝ) * 2 = 4 by norm_num] using hstiff

end Phi44.Proofs.Fixed
