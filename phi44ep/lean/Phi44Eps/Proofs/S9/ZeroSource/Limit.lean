module

public import Phi44Eps.Defs.S7.WeakRegion
public import Phi44Eps.Statements.S9.Amplitude
public import Phi44Eps.Proofs.S9.ZeroSource.CoshPoly
import Phi44Eps.Proofs.S5.KernelBounds.Heat
import Phi44Eps.Proofs.S7.Bounds.ProfileSums
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# The limit of the truncated weights, and the weights of the statement

Paper `paper/phi44eps.tex`, line 2768: "We let `N → ∞`, and we use this for multiples `b` of the three unit vectors." The exponential of the norm or of the diameter is at most a finite sum of hyperbolic cosines
of coordinates of differences of points.
-/

public section

open Finset Filter
open scoped Topology

namespace Phi44Eps.Proofs.ZeroSource

/-- The limit `N → ∞` of a bound that does not depend on `N`. -/
theorem summable_cosh {X : Type*} {w s : X → ℝ} {A : ℝ} (hw : ∀ x, 0 ≤ w x) (h : ∀ N, (Summable fun x => w x * coshN N (s x)) ∧ ∑' x, w x * coshN N (s x) ≤ A) :
    (Summable fun x => w x * Real.cosh (s x)) ∧ ∑' x, w x * Real.cosh (s x) ≤ A := by
  have h0 (x : X) : 0 ≤ w x * Real.cosh (s x) := mul_nonneg (hw x) (Real.cosh_pos _).le
  have h1 (S : Finset X) : ∑ x ∈ S, w x * Real.cosh (s x) ≤ A := by
    refine le_of_tendsto' (tendsto_finsetSum S fun x _ => (tendsto_coshN (s x)).const_mul (w x)) fun N => ?_
    exact ((h N).1.sum_le_tsum S fun x _ => mul_nonneg (hw x) (coshN_nonneg _ _)).trans (h N).2
  have h2 := summable_of_sum_le h0 h1
  exact ⟨h2, h2.tsum_le_of_sum_le h1⟩

/-- A weight that is at most a finite sum of hyperbolic cosines. -/
theorem summable_directions {X κ : Type*} [Fintype κ] {w E : X → ℝ} {t : κ → X → ℝ} {A : ℝ} (hw : ∀ x, 0 ≤ w x) (hE0 : ∀ x, 0 ≤ E x) (hE : ∀ x, E x ≤ 2 * ∑ a, Real.cosh (t a x))
    (h : ∀ a, (Summable fun x => w x * Real.cosh (t a x)) ∧ ∑' x, w x * Real.cosh (t a x) ≤ A) :
    (Summable fun x => E x * w x) ∧ ∑' x, E x * w x ≤ 2 * (Fintype.card κ * A) := by
  have h1 : HasSum (fun x => 2 * ∑ a, w x * Real.cosh (t a x)) (2 * ∑ a, ∑' x, w x * Real.cosh (t a x)) := (hasSum_sum fun a _ => (h a).1.hasSum).mul_left 2
  have h2 (x : X) : E x * w x ≤ 2 * ∑ a, w x * Real.cosh (t a x) := by
    refine (mul_le_mul_of_nonneg_right (hE x) (hw x)).trans_eq ?_
    rw [← mul_sum]; ring
  have h3 : Summable fun x => E x * w x := h1.summable.of_nonneg_of_le (fun x => mul_nonneg (hE0 x) (hw x)) h2
  refine ⟨h3, (hasSum_le h2 h3.hasSum h1).trans (mul_le_mul_of_nonneg_left ?_ zero_le_two)⟩
  refine (sum_le_card_nsmul univ _ _ fun a _ => (h a).2).trans_eq ?_
  rw [card_univ, nsmul_eq_mul]

theorem exp_abs_le (s : ℝ) : Real.exp |s| ≤ 2 * Real.cosh s := by
  rw [← Real.cosh_abs s, Real.cosh_eq]
  linarith [Real.exp_pos (-|s|)]

theorem exists_coord (x : Site) : ∃ k : Fin 3, siteNorm x ≤ 3 * |(x k : ℝ)| := by
  obtain ⟨k, hk⟩ := Finite.exists_max fun k : Fin 3 => |(x k : ℝ)|
  refine ⟨k, (KernelBounds.siteNorm_le_siteOneNorm x).trans ?_⟩
  have h : (siteOneNorm x : ℝ) = ∑ k, |(x k : ℝ)| := by simp [siteOneNorm, Nat.cast_natAbs]
  rw [h]
  refine (sum_le_card_nsmul univ _ _ fun j _ => hk j).trans_eq ?_
  simp

theorem exp_coord_le {b R t : ℝ} (hb : 0 ≤ b) (hR : 0 < R) (x : Site) (ht : t ≤ siteNorm x) : ∃ k : Fin 3, Real.exp (b / 3 * t / R) ≤ 2 * Real.cosh (b * (x k : ℝ) / R) := by
  obtain ⟨k, hk⟩ := exists_coord x
  refine ⟨k, le_trans (Real.exp_le_exp.2 ?_) (exp_abs_le _)⟩
  rw [abs_div, abs_mul, abs_of_nonneg hb, abs_of_pos hR]
  refine div_le_div_of_nonneg_right ?_ hR.le
  have := mul_le_mul_of_nonneg_left (ht.trans hk) (show 0 ≤ b / 3 by positivity)
  linarith

/-- The exponential of the norm of a site. -/
theorem exp_norm_le {b R : ℝ} (hb : 0 ≤ b) (hR : 0 < R) (x : Site) : Real.exp (b / 3 * siteNorm x / R) ≤ 2 * ∑ k : Fin 3, Real.cosh (b * (x k : ℝ) / R) := by
  obtain ⟨k, hk⟩ := exp_coord_le hb hR x le_rfl
  exact hk.trans (mul_le_mul_of_nonneg_left (single_le_sum (f := fun k : Fin 3 => Real.cosh (b * (x k : ℝ) / R)) (fun _ _ => (Real.cosh_pos _).le) (mem_univ k)) zero_le_two)

/-- The diameter of a finite family is at most one of the distances. -/
theorem exists_siteDiam_le {ι : Type*} [Finite ι] [Nonempty ι] (x : ι → Site) : ∃ i j, siteDiam x ≤ siteNorm (x i - x j) := by
  obtain ⟨p, hp⟩ := Finite.exists_max fun p : ι × ι => siteNorm (x p.1 - x p.2)
  refine ⟨p.1, p.2, Metric.diam_le_of_forall_dist_le (norm_nonneg _) ?_⟩
  rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩
  rw [dist_eq_norm, ← Phi44Eps.siteNorm_sub]
  exact hp (i, j)

theorem siteDiam_nonneg {ι : Type*} (x : ι → Site) : 0 ≤ siteDiam x := Metric.diam_nonneg

/-- The exponential of the diameter. -/
theorem exp_diam_le {ι : Type*} [Fintype ι] [Nonempty ι] {b R : ℝ} (hb : 0 ≤ b) (hR : 0 < R) (x : ι → Site) :
    Real.exp (b / 3 * siteDiam x / R) ≤ 2 * ∑ a : ι × ι × Fin 3, Real.cosh (b * ((x a.1 a.2.2 : ℝ) - x a.2.1 a.2.2) / R) := by
  obtain ⟨i, j, hij⟩ := exists_siteDiam_le x
  obtain ⟨k, hk⟩ := exp_coord_le hb hR (x i - x j) hij
  rw [Pi.sub_apply, Int.cast_sub] at hk
  let f : ι × ι × Fin 3 → ℝ := fun a => Real.cosh (b * ((x a.1 a.2.2 : ℝ) - x a.2.1 a.2.2) / R)
  have h0 (a : ι × ι × Fin 3) : 0 ≤ f a := (Real.cosh_pos _).le
  have h1 : f (i, j, k) ≤ ∑ a, f a := single_le_sum (f := f) (fun a _ => h0 a) (mem_univ _)
  exact hk.trans (mul_le_mul_of_nonneg_left h1 zero_le_two)

/-- The polynomial weight of (e.src.moments) and the one of (e.flow.moments). -/
theorem one_add_diam_pow_le {m : ℕ} [Nonempty (Fin m)] {R : ℝ} (hR : 0 < R) (x : Fin m → Site) (k : ℕ) :
    (1 + siteDiam x / R) ^ k ≤ 2 ^ k * (1 + pairDistSum k fun i => scaledSite R (x i)) := by
  have hterm (i j : Fin m) : 0 ≤ ‖scaledSite R (x i) - scaledSite R (x j)‖ ^ k := by positivity
  have hsum : 0 ≤ pairDistSum k fun i => scaledSite R (x i) := sum_nonneg fun i _ => sum_nonneg fun j _ => hterm i j
  obtain ⟨i, j, hij⟩ := exists_siteDiam_le x
  have h0 : 0 ≤ siteDiam x / R := div_nonneg (siteDiam_nonneg x) hR.le
  have hn : siteNorm (x i - x j) / R = ‖scaledSite R (x i) - scaledSite R (x j)‖ := by
    rw [Phi44Eps.siteNorm_sub, scaledSite, scaledSite, ← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hR), div_eq_inv_mul]
  have h1 : siteDiam x / R ≤ ‖scaledSite R (x i) - scaledSite R (x j)‖ := hn ▸ div_le_div_of_nonneg_right hij hR.le
  have hle (i j : Fin m) (h : i < j) : ‖scaledSite R (x i) - scaledSite R (x j)‖ ^ k ≤ pairDistSum k fun i => scaledSite R (x i) :=
    (single_le_sum (f := fun j => ‖scaledSite R (x i) - scaledSite R (x j)‖ ^ k) (fun j _ => hterm i j) (mem_Ioi.2 h)).trans
      (single_le_sum (f := fun i => ∑ j ∈ Ioi i, ‖scaledSite R (x i) - scaledSite R (x j)‖ ^ k) (fun i _ => sum_nonneg fun j _ => hterm i j) (mem_univ i))
  rcases le_total (siteDiam x / R) 1 with h | h
  · refine (pow_le_pow_left₀ (by positivity) (by linarith : 1 + siteDiam x / R ≤ 2) k).trans ?_
    exact le_mul_of_one_le_right (by positivity) (le_add_of_nonneg_right hsum)
  · have h2 : (siteDiam x / R) ^ k ≤ pairDistSum k fun i => scaledSite R (x i) := by
      refine (pow_le_pow_left₀ h0 h1 k).trans ?_
      rcases lt_trichotomy i j with h3 | h3 | h3
      · exact hle i j h3
      · subst h3
        rw [sub_self, norm_zero] at h1
        linarith
      · rw [norm_sub_rev]
        exact hle j i h3
    calc _ ≤ (2 * (siteDiam x / R)) ^ k := pow_le_pow_left₀ (by positivity) (by linarith) k
      _ = 2 ^ k * (siteDiam x / R) ^ k := mul_pow _ _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left (h2.trans (le_add_of_nonneg_left zero_le_one)) (by positivity)

end Phi44Eps.Proofs.ZeroSource
